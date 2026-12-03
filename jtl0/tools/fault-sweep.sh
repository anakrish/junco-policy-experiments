#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# The **per-(arm, test) isolation sweep**: one row per (fault arm, test), and the
# classification is made from a run in which that test is the **only test in the process**.
#
# Why this exists (and why the per-binary table it supersedes was not evidence).
# The sweep published, per arm, `failing_tests` and `failing_bins` out of a whole-tree
# `cargo test --features <arm>`. A binary counts as red if *any* test in it failed, and a test
# that failed inside a multi-test process is not the same observation as a test that fails
# alone: the allocation-counting gates register a **process-wide** `#[global_allocator]`, so a
# measurement window in a multi-test binary can be charged for allocations that belong to libtest
# or to a sibling test. itself recorded that `g41_ingest_bound`'s pool arm "reddens under 3
# arms only via sibling-test window contamination (0.000 + green when run alone)". A red that
# disappears when the test runs alone is not that fault's redness, so it is not coverage. This
# runner grades each arm against each **test**, run alone with an exact filter, and reports
# batch-only redness as a **coverage gap with the gap named**.
#
# What it enumerates, from the build rather than from prose (the G47 lesson — a documented
# `fault-alloc-count` arm that never existed):
#
#   arms — `grep -oE '^fault-[a-z-]+' Cargo.toml` (the same pipeline tools/gates-run.sh uses)
#   pairs — `cargo test --release --offline -- --list`, keeping each `Running tests/<bin>.rs
#           (<path>)` header with every `<name>: test` under it, so a row is a (binary, test)
#           pair and the executable is the one the build just produced for that arm
#
# If either enumeration comes out empty the runner **refuses** (exit 2) instead of printing an
# empty table: an empty enumeration that reads green is the phantom-arm failure mode.
#
# The three observations per (arm, test):
#
#   batch — did the test fail inside the arm's whole-binary run (`--no-fail-fast`)?
#   alone — did it fail as `--test <bin> -- --exact <test> --test-threads=1`, i.e. the only
#            test in its process, with the only measurement window open? (`DIRECT=1`, the
#            default, runs the same `<bin> -- --exact <test> --test-threads=1` command against
#            the executable `--list` named for that arm, so 199 x 19 runs do not each pay a
#            cargo freshness check; `DIRECT=0` goes through cargo for every run.)
#   class — `REDS ALONE` (alone FAIL: real coverage), `only in batch` (batch FAIL, alone PASS:
#            contamination — a named gap, not coverage), `no effect`
#
# A baseline pass runs the same alone enumeration with **no features**: every test must be green
# alone, otherwise an arm-alone red could not be attributed to the arm.
#
# Exit status: 0 = every fault arm reddens >= 1 test alone and the control is labelled;
#              1 = a fault arm reddens nothing alone (a gap: fix the arm, never the table);
#              2 = refusal (empty enumeration, baseline not green alone, a filter that matched
#                  no test, or an arm that does not build).
#
#   tools/fault-sweep.sh # full sweep (19 arms x 199 tests, alone)
#   arms are re-read from Cargo.toml every run: `fault-declared-capacity` was added late (19th arm,
#   gates G50/G43), so the width of the sweep can never drift from the declared arm set.
#   ONLY=fault-key-truncate,fault-tuple-routing tools/fault-sweep.sh
#   SKIP_ =1 tools/fault-sweep.sh # reuse the last baseline.tsv
#   DIRECT=0 tools/fault-sweep.sh # every alone run through cargo
#   LOG=/tmp/my-sweep tools/fault-sweep.sh
set -uo pipefail
cd "$(dirname "$0")/.."
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/jtl0-target}"
CARGO=${CARGO:-cargo}
TMO=${TMO:-1200}                                   # enumeration / batch run
ARM_BUILD_TMO=${ARM_BUILD_TMO:-2400}               # `--no-run` for one arm
RUN_TMO=${RUN_TMO:-180}                            # one alone-run of one test
DIRECT=${DIRECT:-1}                                # run the built test binary directly
LOG=${LOG:-/tmp/jtl0-fault-sweep}
mkdir -p "$LOG"
CONTROL=${CONTROL:-fault-forward-build}            # labelled control, not a fault

load_stamp() { printf 'load=%s psi_cpu=%s\n' "$(cut -d' ' -f1-3 /proc/loadavg)" "$(grep -m1 'some' /proc/pressure/cpu 2>/dev/null | awk '{print $2}')"; }

# ---------------------------------------------------------------- enumerations (from the build)
mapfile -t ARMS < <(grep -oE '^fault-[a-z-]+' Cargo.toml | sort -u)
if [ "${#ARMS[@]}" -eq 0 ]; then
    echo "FAULT-SWEEP REFUSE: no fault-* feature found in Cargo.toml — the arm list must come from the build" >&2
    exit 2
fi
if [ -n "${ONLY:-}" ]; then
    mapfile -t WANT < <(printf '%s\n' "$ONLY" | tr ',' '\n')
    mapfile -t ARMS < <(printf '%s\n' "${ARMS[@]}" | grep -xF -f <(printf '%s\n' "${WANT[@]}"))
    if [ "${#ARMS[@]}" -eq 0 ]; then
        echo "FAULT-SWEEP REFUSE: ONLY= matched no declared arm" >&2
        exit 2
    fi
fi

# `--list` per feature set, so the executable paths are the ones that arm's build produced.
# Columns of pairs.tsv: bin, test, path.
list_pairs() { # $1 = arm ("" = default features) -> writes $2 (tsv)
    timeout "$TMO" "$CARGO" test --release --offline ${1:+--features "$1"} -- --list > "$LOG/list-${1:-default}.log" 2>&1
    awk '
        /^ *Running / { split($2, a, "/"); split(a[length(a)], b, "."); bin = b[1]; p3 = $0; sub(/^[^(]*\(/, "", p3); sub(/\)$/, "", p3); next }
        /: test$/ { name=$0; sub(/: test$/, "", name); if (bin != "") print bin "\t" name "\t" p3 }
    ' "$LOG/list-${1:-default}.log" > "$2"
}

# ---------------------------------------------------------------- one alone-run
# Echoes PASS / FAIL / NOMATCH / BUILD-ERROR. NOMATCH and BUILD-ERROR are enumeration errors,
# never a green: a filter that matched no test must not be scored as "that test passed".
classify() { # $1 = rc, $2 = output
    local rc=$1 out=$2 tag
    tag=$(printf '%s' "$out" | grep -m1 '^test result:' | sed 's/^test result: //')
    if [ -z "$tag" ]; then echo BUILD-ERROR; return; fi
    case "$tag" in
        "FAILED."*) echo FAIL; return ;;
        "ok. 1 passed;"*) if [ "$rc" -eq 0 ]; then echo PASS; else echo BUILD-ERROR; fi; return ;;
        "ok. 0 passed;"*) echo NOMATCH; return ;;
        *) echo BUILD-ERROR; return ;;
    esac
}

run_alone() { # $1=bin $2=test $3=path $4=arm("" = default features)
    local out rc
    if [ "$DIRECT" = "1" ] && [ -x "$3" ]; then
        out=$(timeout "$RUN_TMO" "$3" --exact "$2" --test-threads=1 2>&1)
    else
        out=$(timeout "$RUN_TMO" "$CARGO" test --release --offline ${4:+--features "$4"} \
            --test "$1" -- --exact "$2" --test-threads=1 2>&1)
    fi
    rc=$?
    classify "$rc" "$out"
}

# ---------------------------------------------------------------- baseline (no features, alone)
list_pairs "" "$LOG/pairs.tsv"
NPAIRS=$(wc -l < "$LOG/pairs.tsv")
if [ "$NPAIRS" -eq 0 ]; then
    echo "FAULT-SWEEP REFUSE: \`cargo test --release -- --list\` enumerated 0 tests — a table built from nothing is the phantom-arm failure mode" >&2
    exit 2
fi
NBINS=$(cut -f1 "$LOG/pairs.tsv" | sort -u | wc -l)
echo "fault-sweep: arms=${#ARMS[@]} (control=$CONTROL) pairs=$NPAIRS bins=$NBINS | $(load_stamp)"

if [ "${SKIP_BASELINE:-0}" = "1" ] && [ -s "$LOG/baseline.tsv" ]; then
    echo "baseline: reused $LOG/baseline.tsv (SKIP_BASELINE=1)"
else
    echo "--- baseline: every test alone, no features (must be green alone) ---"
    : > "$LOG/baseline.tsv"
    while IFS=$'\t' read -r bin test path; do
        r=$(run_alone "$bin" "$test" "$path" "")
        printf '%s\t%s\t%s\n' "$bin" "$test" "$r" >> "$LOG/baseline.tsv"
        [ "$r" = "NOMATCH" ] && { echo "FAULT-SWEEP REFUSE: --exact $test matched no test in $bin"; exit 2; }
        [ "$r" = "BUILD-ERROR" ] && { echo "FAULT-SWEEP REFUSE: the default-feature run of $bin :: $test produced no test result"; exit 2; }
    done < "$LOG/pairs.tsv"
    notgreen=$(awk -F'\t' '$3!="PASS"' "$LOG/baseline.tsv" | wc -l)
    echo "baseline alone: $(wc -l < "$LOG/baseline.tsv") pairs, not-green=$notgreen | $(load_stamp)"
    if [ "$notgreen" -ne 0 ]; then
        awk -F'\t' '$3!="PASS" { print "  not green alone: " $1 " :: " $2 " (" $3 ")" }' "$LOG/baseline.tsv"
        echo "FAULT-SWEEP REFUSE: the default suite is not green test-by-test in isolation — an arm-alone red could not be attributed to the arm" >&2
        exit 2
    fi
fi

# ---------------------------------------------------------------- per-arm sweep
: > "$LOG/sweep.tsv"
: > "$LOG/summary.tsv"
gaps=0
for arm in "${ARMS[@]}"; do
    echo "--- arm $arm ---"
    # Build the arm once, so the alone runs below grade that build and do not recompile.
    timeout "$ARM_BUILD_TMO" "$CARGO" test --release --offline --no-run --features "$arm" > "$LOG/build-$arm.log" 2>&1
    if [ $? -ne 0 ]; then
        echo "FAULT-SWEEP REFUSE: arm $arm does not build (see $LOG/build-$arm.log)" >&2
        exit 2
    fi
    list_pairs "$arm" "$LOG/pairs-$arm.tsv"
    if [ "$(wc -l < "$LOG/pairs-$arm.tsv")" -ne "$NPAIRS" ]; then
        echo "FAULT-SWEEP REFUSE: arm $arm enumerates $(wc -l < "$LOG/pairs-$arm.tsv") tests, the default build enumerates $NPAIRS — the pair set must be the same table on both sides" >&2
        exit 2
    fi
    # batch: the observation, kept visible so the size of the inflation is countable.
    timeout "$TMO" "$CARGO" test --release --offline --no-fail-fast --features "$arm" > "$LOG/batch-$arm.log" 2>&1
    awk '
        /^[[:space:]]*Running / { split($2, a, "/"); split(a[length(a)], b, "."); bin = b[1]; next }
        /^test .* (ok|FAILED)$/ { t=$2; s=$NF; print bin "\t" t "\t" (s=="FAILED" ? "FAIL" : "PASS") }
    ' "$LOG/batch-$arm.log" > "$LOG/batch-$arm.tsv"
    bfail=$(awk -F'\t' '$3=="FAIL"' "$LOG/batch-$arm.tsv" | wc -l)
    bbins=$(awk -F'\t' '$3=="FAIL" { if (!($1 in s)) { s[$1]=1; n++ } } END { print n+0 }' "$LOG/batch-$arm.tsv")
    nb=$(( $(grep -cE '^test .* (ok|FAILED)$' "$LOG/batch-$arm.log") ))
    if [ "$nb" -ne "$NPAIRS" ]; then
        echo "FAULT-SWEEP REFUSE: arm $arm's batch run reported $nb test results for $NPAIRS enumerated tests — a batch column over an incomplete run is not evidence" >&2
        exit 2
    fi
    # alone: the observation, one process per test.
    while IFS=$'\t' read -r bin test path; do
        r=$(run_alone "$bin" "$test" "$path" "$arm")
        [ "$r" = "NOMATCH" ] && { echo "FAULT-SWEEP REFUSE: --exact $test matched no test in $bin under $arm"; exit 2; }
        [ "$r" = "BUILD-ERROR" ] && { echo "FAULT-SWEEP REFUSE: arm $arm produced no test result for $bin :: $test"; exit 2; }
        printf '%s\t%s\t%s\t%s\n' "$arm" "$bin" "$test" "$r" >> "$LOG/sweep.tsv"
    done < "$LOG/pairs-$arm.tsv"
    alone=$(awk -F'\t' -v a="$arm" '$1==a && $4=="FAIL"' "$LOG/sweep.tsv" | wc -l)
    # batch-only = red in a multi-test process, green alone: contamination, a named gap.
    awk -F'\t' '$3=="FAIL"' "$LOG/batch-$arm.tsv" > "$LOG/tmp-b.tsv"
    awk -F'\t' -v a="$arm" '$1==a && $4=="FAIL" { seen[$2 "\t" $3]=1 }
         END { while ((getline l < B) > 0) { split(l, f, "\t"); if (!((f[1] "\t" f[2]) in seen)) print f[1] "\t" f[2] } }' \
        B="$LOG/tmp-b.tsv" "$LOG/sweep.tsv" > "$LOG/batchonly-$arm.tsv"
    only=$(wc -l < "$LOG/batchonly-$arm.tsv")
    class=REDS-ALONE
    if [ "$alone" -eq 0 ]; then
        class=GAP
        [ "$arm" != "$CONTROL" ] && gaps=$((gaps+1))
    fi
    printf '%s\t%s\t%s\t%s\t%s\n' "$arm" "$bfail" "$bbins" "$alone" "$only" >> "$LOG/summary.tsv"
    printf 'arm %-26s batch failing_tests=%-3s batch failing_bins=%-3s | REDS ALONE=%-3s only-in-batch=%-3s %s\n' \
        "$arm" "$bfail" "$bbins" "$alone" "$only" "$class"
    [ "$alone" -gt 0 ] && awk -F'\t' -v a="$arm" '$1==a && $4=="FAIL" { print "    REDS ALONE:  " $2 " :: " $3 }' "$LOG/sweep.tsv"
    [ "$only" -gt 0 ] && awk -F'\t' '{ print "    ONLY IN BATCH (gap): " $1 " :: " $2 }' "$LOG/batchonly-$arm.tsv"
done
echo "fault-sweep done | $(load_stamp)"

# ---------------------------------------------------------------- the published table
# Markdown, so the log carries exactly what the runner printed.
{
    printf '| arm | batch tests | batch bins | REDS ALONE | only in batch | verdict |\n'
    printf '|---|---|---|---|---|---|\n'
    while IFS=$'\t' read -r arm bfail bbins alone only; do
        v=REDS-ALONE
        [ "$alone" -eq 0 ] && v=GAP
        [ "$arm" = "$CONTROL" ] && v="$v (control)"
        printf '| `%s` | %s | %s | **%s** | %s | %s |\n' "$arm" "$bfail" "$bbins" "$alone" "$only" "$v"
    done < "$LOG/summary.tsv"
} > "$LOG/table.md"
cat "$LOG/table.md"

# The per-(arm, test) rows: every pair that went red in either mode, with both observations.
# This is the artifact gate G48 grades — a table of *tests*, not of binaries.
{
    printf '| arm | test (binary :: name) | alone | batch | class |\n'
    printf '|---|---|---|---|---|\n'
    while IFS=$'\t' read -r arm bin test r; do
        b=$(awk -F'\t' -v B="$bin" -v T="$test" '$1==B && $2==T { print $3 }' "$LOG/batch-$arm.tsv")
        [ "$r" = "FAIL" ] && c=REDS-ALONE || c=alone-green
        [ "$r" = "PASS" ] && [ "$b" = "FAIL" ] && c="only-in-batch (contamination)"
        [ "$c" = "alone-green" ] && [ "$b" != "FAIL" ] && continue
        printf '| `%s` | `%s :: %s` | %s | %s | %s |\n' "$arm" "$bin" "$test" "$r" "$b" "$c"
    done < <(sort -k1,1 "$LOG/sweep.tsv")
} > "$LOG/rows.md"
echo "per-test rows written: $LOG/rows.md ($(wc -l < "$LOG/rows.md") lines)"

n_arms=${#ARMS[@]}
arms_with_red=$(awk -F'\t' '$4>0' "$LOG/summary.tsv" | wc -l)
faults=$(printf '%s\n' "${ARMS[@]}" | grep -vc "^$CONTROL\$")
faults_with_red=$(awk -F'\t' -v c="$CONTROL" '$1!=c && $4>0' "$LOG/summary.tsv" | wc -l)
echo "arms=$n_arms ($faults faults + 1 control) with a test that reddens alone: total=$arms_with_red faults=$faults_with_red/$faults"
if [ "$gaps" -ne 0 ]; then
    echo "FAULT-SWEEP FAIL: $gaps fault arm(s) redden no test alone — the fix is to make the arm bite, never to delete the gate or the arm"
    exit 1
fi
echo "FAULT-SWEEP PASS arms=$n_arms faults=$faults faults_reddening_alone=$faults_with_red pairs=$NPAIRS | $(load_stamp)"
exit 0
