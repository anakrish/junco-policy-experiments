#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# GATE G36 — the eager first touch, as a **wall-clock** arm.
#
# Why it moved. `tests/g36_eager_first_touch.rs` carried four load-sensitive bars inside `cargo
# test`: eager first touch `<= 1.0 us/key`, lazy first touch `> 1 500 us/key`, a 10x steady-path
# ratio and a 100x eager-vs-lazy factor. That is the exact failure mode removed from G41/G42
# and removed from G33's us/key bar and G41's 12 ns kind probe: a whole-suite run
# executes 45 test binaries concurrently, so on a busy box the number follows the box and not the
# fault. the earlier own evidence is the flip — two isolation sweeps of the same tree read **83** and
# **79** alone-reds, and the rows that moved were `g36_eager_first_touch ::
# g36_eager_first_touch_is_the_steady_path_...` under `fault-key-collision` / `fault-forward-build`
# plus `g33` x2. A red that needs a loaded process is not that arm's coverage, so the nanoseconds
# move here, where a number cannot be produced unless the box is fit to produce one: `load_gate`
# (exit 3 = NOT RUN, never a green and never a red), `run_pinned` (flock + systemd-run scope +
# `taskset -c 8-15` + timeout), >= 3 reps, medians, load stamped on every published number.
#
# The bars are **carried at the same values, not loosened**: 1.0 us/key = **1 000 ns/key** is the
# bar the in-tree assert used, and the lazy floor is the same **1 500 000 ns/key** (section 9's red
# baseline is 2 511 us/key). What `cargo test` keeps is the load-independent half: `rebuild_events`,
# `partition_rebuilds`, `bounded_builds` / `full_builds` (the lazy arm runs 51 whole-store builds,
# the eager arm zero — the deterministic form of "the red baseline reproduces"), the caps, the
# `predicted == measured == held` reserve triple, and the verdict classes.
#
# How this arm is still seen red — two ways, both run by this script, neither by loosening a bar:
#
#   1. **the named control** (`CONTROL`, default `fault-key-collision`): the same binary under that
#      declared fault arm must go RED, and this runner says so if it does not. `fault-key-collision`
#      collapses two keys into one carrier, so no key converges to a definite answer inside the 6
#      metered sweeps and the test fails on `converged_call > 0` — a counter, not a clock. Stated
#      rather than papered over: **no fault arm in the tree moves the eager ns/key number itself**
#      (`fault-partial-carrier` leaves the first-touch arm green at ~150 ns/key), which is exactly
#      why (2) is not optional.
#   2. **ceiling liveness**: `US_PER_KEY_CEILING_NS=1 tools/g36-run.sh` goes RED on the number
#      itself (`G36 RED: eager_first_touch_ns_per_key = ... over 1`), which proves the grader is
#      wired to the measurement instead of being a rubber stamp.
#
# One direction worth naming, because it changes the fault-sweep table: under
# `fault-forward-build` it is the **lazy baseline** that moves — it falls to ~999 us/key, below
# `LAZY_FLOOR_NS_PER_KEY` — so that arm now reddens *this runner* on the floor instead of collecting
# a timing casualty inside `cargo test`. That is the same claim, graded in the place that can hold a
# ceiling; the sweep row it used to produce was load-dependent and is published as superseded.
#
#   tools/g36-run.sh # 3 reps, load-gated, pinned
#   MAX_LOAD1=8 REP=5 tools/g36-run.sh # stricter gate, more reps
#   US_PER_KEY_CEILING_NS=1 tools/g36-run.sh # ceiling-liveness red demonstration
#   CONTROL=fault-forward-build tools/g36-run.sh # the other named control (red on the floor)
set -uo pipefail
cd "$(dirname "$0")/.."
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/measure-lib.sh"
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$HOME/.cache/jtl0-target}

# The published bar, unchanged by the move (the in-tree assert said `eager.us_per_key <= 1.0`).
US_PER_KEY_CEILING_NS=${US_PER_KEY_CEILING_NS:-1000}
# The red-baseline floor (the in-tree assert said `lazy.us_per_key > 1_500.0`; section 9 is 2 511).
LAZY_FLOOR_NS_PER_KEY=${LAZY_FLOOR_NS_PER_KEY:-1500000}
# The two ratios that file used: first touch may not exceed 10x this arm's own steady decide, and it
# must sit at least two orders below the lazy arm's first touch.
STEADY_FACTOR=${STEADY_FACTOR:-10}
DIVERGENCE_FACTOR=${DIVERGENCE_FACTOR:-100}
# The named control: a declared fault arm in Cargo.toml that must leave the gate red.
CONTROL=${CONTROL:-fault-key-collision}

if [ -z "${G36_LOCKED:-}" ]; then
    export G36_LOCKED=1
    exec timeout 1800 flock "$LOCK" bash "$0" "$@"
fi

LOG=${LOG:-/tmp/jtl0-g36-run}; mkdir -p "$LOG"
load_gate g36 || { echo "G36 NOT RUN (measurement refused: not a green and not a red)"; exit 3; }

# One pinned run. Retries happen only when the run produced **no test result at all** (a timeout, a
# build hiccup): a red test is an observation, so it is never retried away. Every retry is printed.
run_pinned_once() { # $1 = feature (may be empty), $2 = log prefix, $3 = rep number
    local feats=() attempt rc
    [ -n "${1:-}" ] && feats=(--features "$1")
    attempt=1
    while [ "$attempt" -le $((REP + 2)) ]; do
        run_pinned cargo test --release --offline --test g36_eager_first_touch \
            ${feats[@]+"${feats[@]}"} -- --nocapture > "$2.$3.log" 2>&1
        rc=$?
        if grep -q '^test result:' "$2.$3.log"; then
            RUN_RC=$rc
            return 0
        fi
        if grep -q 'MEASURE REFUSED' "$2.$3.log"; then
            echo "G36 NOT RUN: the in-test publish gate refused ($(grep -m1 'MEASURE REFUSED' "$2.$3.log"))"
            return 3
        fi
        echo "G36 retry rep=$3 attempt=$attempt (no test result produced; rc=$rc) $(cut -d' ' -f1-3 /proc/loadavg)"
        attempt=$((attempt + 1))
    done
    echo "G36 RED: no test result after $((REP + 2)) pinned attempts (last rc=$rc)"
    return 1
}

rep=1
while [ "$rep" -le "$REP" ]; do
    run_pinned_once "" "$LOG/green" "$rep" || exit $?
    grep -h '^G36 tag=first_touch' "$LOG/green.$rep.log" > "$LOG/green.$rep.kv"
    if ! grep -q 'arm=eager' "$LOG/green.$rep.kv"; then
        echo "G36 RED: rep $rep ran but printed no first_touch measurement line — nothing to grade"
        exit 1
    fi
    rep=$((rep + 1))
done
cat "$LOG"/green.*.kv > "$LOG/green.kv"
grep 'arm=eager' "$LOG/green.kv" > "$LOG/eager.kv"
grep 'arm=lazy' "$LOG/green.kv" > "$LOG/lazy.kv"

# The control, in the same run under the same load gate: it must leave the test red.
run_pinned_once "$CONTROL" "$LOG/control" 1 || exit $?
CONTROL_RC=$RUN_RC
grep -h '^G36 tag=first_touch' "$LOG"/control.*.log > "$LOG/control-lazy.kv" || true

num() { grep -oE "(^| )$1=[0-9]+" "$2" | awk -F= '{print $2}'; }
med() { num "$1" "$2" | sort -n | awk -v k="$1" '{v[NR]=$1} END { if (NR==0) {print "NA"; exit} m=(NR%2)?v[(NR+1)/2]:(v[NR/2]+v[NR/2+1])/2; printf "%d (n=%d, %d..%d)\n", m, NR, v[1], v[NR] }'; }

eager=$(med ns_per_key "$LOG/eager.kv" | awk '{print $1}')
steady=$(med steady_ns_per_key "$LOG/eager.kv" | awk '{print $1}')
commit=$(med commit_ns_per_event "$LOG/eager.kv" | awk '{print $1}')
lazy=$(med ns_per_key "$LOG/lazy.kv" | awk '{print $1}')
ctrl_lazy=$(med ns_per_key "$LOG/control-lazy.kv" | awk '{print $1}')

awk -v e="$eager" -v l="$lazy" -v c="$ctrl_lazy" -v s="$steady" -v cm="$commit" -v ct="$CONTROL" \
    -v rc="${CONTROL_RC:-NA}" 'BEGIN {
    cl = (c=="NA") ? "no number (that run is red before it measures)" : sprintf("%.0f us/key", c/1000)
    printf "G36 pinned medians over reps: eager first touch=%d ns/key = %.3f us/key | steady=%d ns/key | commit=%d ns/event | lazy first touch=%d ns/key = %.0f us/key | control %s (test rc=%s) lazy first touch=%s\n",
        e, e/1000, s, cm, l, l/1000, ct, rc, cl
}'
echo "G36 vs bars: eager $eager ns/key (ceiling $US_PER_KEY_CEILING_NS); steady ratio ceiling ${STEADY_FACTOR}x; lazy floor $LAZY_FLOOR_NS_PER_KEY ns/key; divergence floor ${DIVERGENCE_FACTOR}x; control $CONTROL must leave the test red"
load_stamp after

fails=0
chk() { # $1 label, $2 got, $3 limit, $4 mode (le|ge)
    awk -v g="$2" -v l="$3" -v m="$4" -v lbl="$1" 'BEGIN{ if (g=="NA"||g=="") {print "G36 RED: no sample for " lbl; exit 1}
        if (m=="le" && g+0>l+0) {printf "G36 RED: %s = %s over %s\n", lbl, g, l; exit 1}
        if (m=="ge" && g+0<l+0) {printf "G36 RED: %s = %s below floor %s\n", lbl, g, l; exit 1}
        printf "G36 ok: %s = %s (%s %s)\n", lbl, g, (m=="le"?"<=":">="), l }' || fails=$((fails+1))
}
chk eager_first_touch_ns_per_key "$eager" "$US_PER_KEY_CEILING_NS" le
chk lazy_first_touch_ns_per_key "$lazy" "$LAZY_FLOOR_NS_PER_KEY" ge
chk steady_ratio "$eager" "$(awk -v s="$steady" -v f="$STEADY_FACTOR" 'BEGIN{printf "%d", s*f}')" le
chk divergence_factor "$(awk -v l="$lazy" -v e="$eager" 'BEGIN{ if (e+0==0) {print 999999999; exit} printf "%d", l/e }')" "$DIVERGENCE_FACTOR" ge

if [ "${CONTROL_RC:-0}" -eq 0 ]; then
    echo "G36 RED: the control $CONTROL left g36_eager_first_touch GREEN — this gate stopped discriminating (fix the arm or the gate, never the ceiling)"
    fails=$((fails+1))
else
    echo "G36 ok: control $CONTROL is red in this same runner (test rc=$CONTROL_RC): $(grep -m1 -A1 'panicked at' "$LOG"/control.*.log | tr '\n' ' ' | cut -c1-220)"
fi

if [ "$fails" -eq 0 ]; then
    echo "G36 GREEN (wall-clock arm; counters/caps/reserve arm: cargo test --test g36_eager_first_touch)"
    exit 0
fi
echo "G36 RED: $fails ceiling(s) breached"; exit 1
