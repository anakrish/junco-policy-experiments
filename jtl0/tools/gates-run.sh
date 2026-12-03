#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# One command for the whole gate run. Everything the change contract asks a pass to prove,
# in order, each block `timeout`-wrapped, with a single PASS/FAIL line at the end.
#
#   tools/gates-run.sh # suite + fault sweep + bare-metal + G9 + G16
#   TMO=1200 tools/gates-run.sh # longer per-block timeout
#
# What it runs, and why in this order:
#
#   1. `cargo test --release` — the reference mode. A **debug** `cargo test` is
#                                               now multi-minute on this tree (the G39 sweep in
#                                               `tests/g39_repr_invariance.rs` dominates) and
#                                               returns a *partial* count under the usual
#                                               timeouts, so it is not the reference: `--release`
#                                               is.
#   2. the per-(arm, test) isolation sweep — `tools/fault-sweep.sh`: every `fault-*` feature in
#                                               Cargo.toml (enumerated from the build, never from a
#                                               list) against every test the build enumerates, each
#                                               run **alone** (`--test <bin> -- --exact <test>
#                                               --test-threads=1`). An arm that reddens nothing
#                                               alone is a gate that stopped discriminating, and a
#                                               test that reddens only inside a multi-test process
#                                               is contamination rather than coverage, so the
#                                               runner prints the superseded per-binary counts
#                                               (`failing_tests` / `failing_bins`) next to the
#                                               per-test verdicts (`REDS ALONE` / `only-in-batch`)
#                                               and exits 1 on a gap. The
#                                               isolation-corrected fault sweep".
#   3. tools/check-bare-metal.sh — G8: the no_std *proof* (a green test suite links
#                                               std and cannot see an un-imported prelude type).
#   4. tools/check-no-std.sh — G9: the early grep signal.
#   5. tools/check-panic-discipline.sh — G16: no unwrap/expect on an input path.
#   5b. tools/check-default-surface.sh — the reference surface stays out of the default API: a
#        default-feature consumer crate cannot name oracle / gen / rng; with the feature on it can.
#
#   6. tools/g10-run.sh, tools/g41-run.sh, tools/g42-run.sh, tools/g45-run.sh, tools/g46-run.sh,
#      tools/keyed-ask-ns-run.sh
#                                              the wall-clock/footprint arms: G10's denial-vs-allow
#                                              delta, G41/G42 (ns ceilings), G45 (the
#                                              live-byte heap-footprint probe and its
#                                              `fault-unaccounted-carrier` red control),
#                                              G46 (the ingest field-arena decision) and the two
#                                              keyed hot-ask ns legs migrated out of `cargo test`
#                                              (G57's resident-hot-key p50 ceiling, G63's
#                                              flat-ladder p50 ceiling).
#                                              They refuse to publish above a stated load/PSI
#                                              threshold, pin the CPU set, retry a
#                                              non-producing rep with a bounded, logged retry
#                                              count, and print the load every published number
#                                              was taken under (`tools/measure-lib.sh`). Skippable
#                                              with SKIP_TIMING=1, e.g. on a busy box — a skip is
#                                              printed, never reported as green.
#
# Measured arms (G17/G18, the carrier / intern / convergence / ingest examples, the pinned harnesses) are deliberately NOT here:
# they are timing measurements, they need the containment (`flock /tmp/bench.lock`,
# `systemd-run --user --scope -p MemoryMax=6G -p CPUQuota=300%`, `taskset -c 8-15`, >= 3 reps),
# and they belong in their own runners (`tools/ingest-commit-cost-run.sh` and friends) so a slow box can never
# turn a cost claim into a false red.
set -uo pipefail
cd "$(dirname "$0")/.."
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/jtl0-target}"
CARGO=${CARGO:-cargo}
TMO=${TMO:-1200}
FAULT_TMO=${FAULT_TMO:-900}
LOG=${LOG:-/tmp/jtl0-gates-run}
mkdir -p "$LOG"

fails=0
summary=()

counts() { # sum passed/failed/ignored out of `test result:` lines
    awk '/^test result/{ for (i=1;i<=NF;i++) { if ($i=="passed;") p+=$(i-1); if ($i=="failed;") f+=$(i-1); if ($i=="ignored;") g+=$(i-1) } } END { printf "%d/%d/%d", p+0, f+0, g+0 }'
}

echo "=== 1. cargo test --release (the reference mode; debug is multi-minute and partial) ==="
timeout "$TMO" "$CARGO" test --release --offline --no-fail-fast > "$LOG/suite.log" 2>&1
rc=$?
c=$(counts < "$LOG/suite.log")
echo "suite counts=$c exit=$rc log=$LOG/suite.log"
if [ "$rc" -ne 0 ] || [ "${c#*/}" = "" ]; then fails=$((fails+1)); echo "SUITE FAIL"; fi
if [ "$c" != "${c%%/*}/0/0" ]; then fails=$((fails+1)); echo "SUITE FAIL (nonzero failures)"; fi
summary+=("suite=$c")
# The arm count comes from Cargo.toml, the same pipeline tools/fault-sweep.sh uses, so the summary
# line cannot claim a sweep width the build does not have.
FAULT_ARMS=$(grep -cE '^fault-[a-z-]+' Cargo.toml)
summary+=("fault_arms=$FAULT_ARMS")

echo "=== 2. per-(arm, test) isolation sweep (each fault arm must redden >= 1 test run ALONE) ==="
# tools/fault-sweep.sh enumerates the arms from Cargo.toml and the tests from
# `cargo test --release -- --list`, runs each (arm, test) pair alone with an exact filter, and
# exits 1 if a fault arm reddens nothing alone or 2 if it refuses. The superseded per-binary
# counts (failing_tests / failing_bins) are still printed by that runner, so the inflation is
# countable from the same log.
timeout "$((FAULT_TMO * 4))" ./tools/fault-sweep.sh > "$LOG/fault-sweep.log" 2>&1
rc=$?
grep -E '^fault-sweep:|^arm |^    (REDS ALONE|ONLY IN BATCH)|^arms=|^baseline|^FAULT-SWEEP' "$LOG/fault-sweep.log"
case $rc in
    0) summary+=("fault_sweep=green") ;;
    2) summary+=("fault_sweep=refused"); fails=$((fails+1)); echo "fault sweep NOT RUN (refused: empty enumeration, a baseline test not green alone, or an arm that does not build) — not a green" ;;
    *) summary+=("fault_sweep=RED"); fails=$((fails+1)) ;;
esac

echo "=== 3. G8 bare metal ==="
timeout "$TMO" ./tools/check-bare-metal.sh > "$LOG/bare-metal.log" 2>&1
rc=$?
tail -1 "$LOG/bare-metal.log"
if [ "$rc" -ne 0 ]; then fails=$((fails+1)); fi
summary+=("bare_metal=$([ "$rc" -eq 0 ] && echo green || echo RED)")

echo "=== 4. G9 no-std ==="
timeout "$TMO" ./tools/check-no-std.sh > "$LOG/no-std.log" 2>&1
rc=$?
tail -1 "$LOG/no-std.log"
if [ "$rc" -ne 0 ]; then fails=$((fails+1)); fi
summary+=("no_std=$([ "$rc" -eq 0 ] && echo green || echo RED)")

echo "=== 5. G16 panic discipline ==="
timeout "$TMO" ./tools/check-panic-discipline.sh > "$LOG/panic.log" 2>&1
rc=$?
tail -1 "$LOG/panic.log"
if [ "$rc" -ne 0 ]; then fails=$((fails+1)); fi
summary+=("panic_discipline=$([ "$rc" -eq 0 ] && echo green || echo RED)")

echo "=== 5b. default public surface (no oracle / gen / rng) ==="
timeout "$TMO" ./tools/check-default-surface.sh > "$LOG/default-surface.log" 2>&1
rc=$?
tail -1 "$LOG/default-surface.log"
if [ "$rc" -ne 0 ]; then fails=$((fails+1)); fi
summary+=("default_surface=$([ "$rc" -eq 0 ] && echo green || echo RED)")

echo "=== 6. G10/G41/G42 wall-clock timing arms + G45/G46 footprint arms (load-gated, pinned) ==="
if [ "${SKIP_TIMING:-0}" = "1" ]; then
    echo "TIMING/FORCE-ARMS SKIPPED (SKIP_TIMING=1) — G10's denial-vs-allow delta, the G41/G42 ns ceilings, the G57/G63 keyed hot-ask ns ceilings and the G45/G46 measurement arms were NOT run; this line is not a green for them"
    summary+=("timing=skipped")
else
    # the timing block now exercises **every** wall-clock ceiling in the tree, including the
    # two that used to be asserted only inside `cargo test` (g36's us/key bar, migrated here at the
    # same value) and the one that was asserted in code nothing executed (g33's 505 us/key bar under
    # JTL0_NS_ARMS, plus g12's two ms ceilings) and, the same way again, the two keyed hot-ask ns
    # legs (g57's resident-hot-key p50 ceiling, g63's flat-ladder p50 ceiling: their charged-step,
    # rebuild-event, examined-position and carry legs stay in the suite, and outside a pinned run
    # those arms print `NS LEG DID NOT RUN` beside the number instead of asserting it).
    # A step that exits 3 prints NOT RUN and marks the
    # summary `refused`: never a green for that arm, and never a PASS for the line.
    for g in g10 g12 g33 g36 g41 g42 g45 g46 g51 g52 keyed-ask-ns; do
        timeout "$((TMO * 3))" ./tools/$g-run.sh > "$LOG/$g-wallclock.log" 2>&1
        rc=$?
        tail -2 "$LOG/$g-wallclock.log"
        case $rc in
            0) summary+=("$g=green") ;;
            3) summary+=("$g=refused"); fails=$((fails+1)); echo "$g NOT RUN: measurement refused (not a green, not a red)" ;;
            *) summary+=("$g=RED"); fails=$((fails+1)); ;;
        esac
    done
fi

echo
if [ "$fails" -eq 0 ]; then
    echo "GATES-RUN PASS $(IFS=' '; echo "${summary[*]}")"
    exit 0
fi
echo "GATES-RUN FAIL blocks_failed=$fails $(IFS=' '; echo "${summary[*]}")"
exit 1
