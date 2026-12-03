#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# GATE G51 — the keyed decide must be FLAT in the resident key count.
#
# The wall-clock half of `tests/g51_decide_flat.rs`, graded here because the ceiling is a
# nanosecond claim and `cargo test` runs 47 test binaries concurrently: an un-pinned ns
# ceiling follows the box, not the fault). Same shared harness as G41/G42/G45: `load_gate`
# (exit 3 = NOT RUN, never a green and never a red), `run_pinned` (flock + systemd-run scope +
# `taskset -c 8-15` + timeout), REP reps, medians, load stamped around every published number.
#
# The claim, from the external scaling table: `OnCommit` decide
# costs 2 050 / 8 080 / 35 790 / 164 530 ns per decision at 1 025 / 4 097 / 16 385 / 65 648 resident
# keys — `≈ 500 ns + 2.5 ns x keys_live`. The external engine's refund stream is 135-210 ns per
# decision, FLAT. The
# bars this gate sets:
#
#   DECIDE_CEILING_NS = 400 every rung, flat, no key-count term
#   SLOPE_FACTOR = 2 worst rung <= 2x best rung (a slope is the defect)
#
# Controls, so the gate cannot be satisfied by measuring nothing:
#
#   * the load-time refusal must still fire at the default `max_route_copy_bytes`
#     (`G51 tag=default_refusal refusals=1 kind=TooManyKeys`) — the big rungs are admitted by
#     *declaring* the loader's own number, and the ceiling that protects a caller who did not
#     declare it must not have been loosened to make this gate pass;
#   * every rung must publish deny=96 / uncertified=0 / keys_over_cap=0 / route_copy_refused=0 /
#     partial_carrier_keys=0: the shape is certified, so a cheap green cannot come from refusals;
#   * ceiling liveness: `DECIDE_CEILING_NS=1 tools/g51-run.sh` goes RED on the number itself.
#
#   tools/g51-run.sh # REP=3 reps, load-gated, pinned
#   MAX_LOAD1=8 REP=3 tools/g51-run.sh # this change's gate
#   DECIDE_CEILING_NS=1 tools/g51-run.sh # ceiling-liveness red demonstration
set -uo pipefail
cd "$(dirname "$0")/.."
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/measure-lib.sh"
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$HOME/.cache/jtl0-target}

DECIDE_CEILING_NS=${DECIDE_CEILING_NS:-400}
# Which arm is graded (both are, with the same bar): `decide_warm` is a resident-key read,
# `decide_after_commit` is a read after a mutation (the arm that re-walked the table earlier).
ARMS=${ARMS:-"decide_warm decide_after_commit"}
SLOPE_FACTOR=${SLOPE_FACTOR:-2}
MAX_LOAD1=${MAX_LOAD1:-8}
KEYS=${KEYS:-"1025 4097 16385 65536"}

if [ -z "${G51_LOCKED:-}" ]; then
    export G51_LOCKED=1
    exec timeout 3600 flock "$LOCK" bash "$0" "$@"
fi

LOG=${LOG:-/tmp/jtl0-g51-run}; mkdir -p "$LOG"
load_gate g51 || { echo "G51 NOT RUN (measurement refused: not a green and not a red)"; exit 3; }

RUN_RC=0
run_pinned_once() { # $1 = rep number
    local attempt rc
    attempt=1
    while [ "$attempt" -le $((REP + 2)) ]; do
        JTL0_NS_ARMS=1 run_pinned cargo test --release --offline --test g51_decide_flat -- \
            --nocapture > "$LOG/run.$1.$attempt.log" 2>&1
        rc=$?
        if grep -q '^test result:' "$LOG/run.$1.$attempt.log"; then
            RUN_RC=$rc
            return 0
        fi
        if grep -q 'MEASURE REFUSED' "$LOG/run.$1.$attempt.log"; then
            echo "G51 NOT RUN: the in-test publish gate refused ($(grep -m1 'MEASURE REFUSED' "$LOG/run.$1.$attempt.log"))"
            return 3
        fi
        echo "G51 retry rep=$1 attempt=$attempt (no test result produced; rc=$rc) $(cut -d' ' -f1-3 /proc/loadavg)"
        attempt=$((attempt + 1))
    done
    echo "G51 RED: no test result after $((REP + 2)) pinned attempts (last rc=$rc)"
    return 1
}

rep=1
while [ "$rep" -le "$REP" ]; do
    run_pinned_once "$rep" || exit $?
    cat "$LOG"/run.$rep.*.log > "$LOG/rep.$rep.all"
    grep -hE '^G51 tag=(decide_warm|decide_after_commit|ingested) ' "$LOG/rep.$rep.all" > "$LOG/rep.$rep.kv" || true
    if [ ! -s "$LOG/rep.$rep.kv" ]; then
        echo "G51 RED: rep $rep produced no decide arm line — nothing to grade"
        exit 1
    fi
    grep -h '^G51 tag=default_refusal' "$LOG/rep.$rep.all" >> "$LOG/rep.$rep.kv" || true
    rep=$((rep + 1))
done
cat "$LOG"/rep.*.kv > "$LOG/green.kv"

num() { grep -oE "(^| )$1=[0-9]+" "$2" | awk -F= '{print $2}'; }
med() { num "$1" "$2" | sort -n | awk -v k="$1" '{v[NR]=$1} END { if (NR==0) {print "NA"; exit} m=(NR%2)?v[(NR+1)/2]:(v[NR/2]+v[NR/2+1])/2; printf "%d (n=%d, %d..%d)\n", m, NR, v[1], v[NR] }'; }

echo "--- G51 decide sweep: ns/decision per arm, medians over $REP pinned reps ---"
for k in $KEYS; do
    grep -E "^G51 tag=(decide_warm|decide_after_commit|ingested) cell=$k " "$LOG/green.kv" > "$LOG/k$k.kv" || true
    if [ ! -s "$LOG/k$k.kv" ]; then
        echo "G51 keys=$k NO SAMPLE (the run is red before that rung, or the rung was not run)"
        continue
    fi
    for a in $ARMS; do
        grep "tag=$a " "$LOG/k$k.kv" > "$LOG/k$k.$a.kv" || true
        echo "G51 keys=$k arm=$a ns_per_decision=$(med ns_per_decision "$LOG/k$k.$a.kv") keys_live=$(med keys_live "$LOG/k$k.$a.kv") key_table_bytes=$(med key_table_bytes "$LOG/k$k.$a.kv") definite=$(med definite "$LOG/k$k.$a.kv") uncertified=$(med uncertified "$LOG/k$k.$a.kv") partition_rebuilds=$(med partition_rebuilds "$LOG/k$k.$a.kv")"
    done
done
echo "G51 control: default-cap refusals=$(grep -c '^G51 tag=default_refusal' "$LOG/green.kv")/$REP reps"
load_stamp after

fails=0
SLOPES=$LOG/slopes.txt; : > "$SLOPES"
for k in $KEYS; do
    grep -E "^G51 tag=(decide_warm|decide_after_commit|ingested) cell=$k " "$LOG/green.kv" > "$LOG/k$k.kv" || true
    [ -s "$LOG/k$k.kv" ] || continue
    for a in $ARMS; do
        grep "tag=$a " "$LOG/k$k.kv" > "$LOG/k$k.$a.kv" || true
        [ -s "$LOG/k$k.$a.kv" ] || { echo "G51 RED: keys=$k arm=$a produced no line"; fails=$((fails+1)); continue; }
        d=$(med ns_per_decision "$LOG/k$k.$a.kv" | awk '{print $1}')
        awk -v d="$d" -v c="$DECIDE_CEILING_NS" -v k="$k" -v a="$a" 'BEGIN{ if (d+0>c+0) {printf "G51 RED: keys=%s arm=%s decide = %s ns/decision over the %s ns flat ceiling\n", k, a, d, c; exit 1} printf "G51 ok: keys=%s arm=%s decide %s ns/decision <= %s\n", k, a, d, c }' || fails=$((fails+1))
        for f in definite uncertified keys_over_cap route_copy_refused partial_carrier_keys partition_rebuilds; do
            case "$f" in
                definite) want=96 ;;
                *) want=0 ;;
            esac
            got=$(num "$f" "$LOG/k$k.$a.kv" | head -1)
            awk -v g="$got" -v w="$want" -v f="$f" -v k="$k" -v a="$a" 'BEGIN{ if (g+0!=w+0) {printf "G51 RED: keys=%s arm=%s %s = %s, expected %s (the shape must stay certified, with no carrier rebuild\n", k, a, f, g, w; exit 1}}' || fails=$((fails+1))
        done
        echo "$a $k $d" >> "$SLOPES"
    done
done
# the slope arm grades what the claim is about — the RESIDENT KEY COUNT. The documented defect
# is "a decide whose cost grows with how many *other* keys happen to be resident", so the slope is
# measured WITHIN an arm across the rungs: worst rung <= SLOPE_FACTOR x best rung inside
# `decide_warm`, and separately inside `decide_after_commit`. Before this arm pooled the two
# arms, which compared a read (68 ns) against a read-plus-commit (217 ns) and therefore graded "a
# commit does work" rather than a key-count slope — a measurement bug, not a failing bound. The
# ceiling checks above are untouched. The pooled spread is still published, as information: the
# warm-vs-after-commit gap is a real number about publish work (the ~130 ns residual leaves),
# and a reader should see it rather than have it deleted.
for a in $ARMS; do
    grep "^$a " "$SLOPES" > "$LOG/slope.$a.txt" || true
    if [ ! -s "$LOG/slope.$a.txt" ]; then
        echo "G51 RED: arm $a produced no rung sample to grade a slope on"; fails=$((fails+1)); continue
    fi
    lo=$(awk '{print $3}' "$LOG/slope.$a.txt" | sort -n | head -1)
    hi=$(awk '{print $3}' "$LOG/slope.$a.txt" | sort -n | tail -1)
    first=$(awk 'NR==1{print $2" keys " $3" ns"}' "$LOG/slope.$a.txt")
    last=$(awk 'END{print $2" keys " $3" ns"}' "$LOG/slope.$a.txt")
    awk -v hi="$hi" -v lo="$lo" -v f="$SLOPE_FACTOR" -v a="$a" -v first="$first" -v last="$last" 'BEGIN{
        if (lo+0==0) {printf "G51 RED: arm %s best rung read 0 ns/decision — the arm measured no work\n", a; exit 1}
        if (hi+0 > f*lo+0) {printf "G51 RED: %s slope: %s -> %s, worse than %sx over the key-count sweep (the defect is a decide that costs more because OTHER keys are resident)\n", a, first, last, f; exit 1}
        printf "G51 ok: %s slope: %s -> %s, within %sx — flat in the resident key count\n", a, first, last, f }' || fails=$((fails+1))
done
if [ -s "$SLOPES" ]; then
    pmin=$(awk '{print $3}' "$SLOPES" | sort -n | head -1)
    pmax=$(awk '{print $3}' "$SLOPES" | sort -n | tail -1)
    awk -v pmax="$pmax" -v pmin="$pmin" 'BEGIN{printf "G51 info: pooled_spread = %s ns (slowest arm) vs %s ns (fastest arm) = %.1fx ACROSS arms — that gap is commit work (the after-commit arm includes the commit pass and its publish), NOT a key-count slope; graded per arm above\n", pmax, pmin, pmax/pmin}'
fi
refusals=$(grep -c '^G51 tag=default_refusal' "$LOG/green.kv")
if [ "$refusals" -lt "$REP" ]; then
    echo "G51 RED: the default max_route_copy_bytes refused in $refusals of $REP reps — the load-time refusal that keeps an undeclared cap honest stopped firing (a loosened cap is not a fix)"; fails=$((fails+1))
fi

if [ "$fails" -eq 0 ]; then
    echo "G51 GREEN (wall-clock arm, $DECIDE_CEILING_NS ns/decision flat + ${SLOPE_FACTOR}x slope; counts/caps/refusal arm: cargo test --test g51_decide_flat)"
    exit 0
fi
echo "G51 RED: $fails check(s) failed"; exit 1
