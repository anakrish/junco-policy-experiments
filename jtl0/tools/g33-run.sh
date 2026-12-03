#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# GATE G33 — the span-bounded first touch, as a **wall-clock** arm.
#
# The ceiling lives in `tests/g33_span_bound.rs`, but it is asserted only under
# `JTL0_NS_ARMS=1` — and for a while **nothing set that variable for g33**, so the 505 us/key bar was
# asserted in code no gate run executed. That is the phantom-coverage shape: a bar nobody runs is
# not a gate. This script is the pinned runner
# that exercises it: `load_gate` (exit 3 = NOT RUN), `run_pinned` (flock + systemd-run scope +
# `taskset -c 8-15`), >= 3 reps, the printed us/key re-graded here so the grader is provably wired,
# and the load stamped on every published number. The ceiling value is unchanged (**505 us/key**,
# the 25 % in-tree slack retired at ); unpinned this arm reads ~554 us/key at loadavg(1) 14,
# which is exactly why it is not asserted in a shared-process run.
#
# Red-first, both ways, in this script:
#   1. `CONTROL` (default `fault-forward-build`, the labelled control): every rule is admitted
#      FullForward, so `bounded_builds` goes to 0 and the arm goes RED on its unit floors.
#   2. ceiling liveness: `FIRST_TOUCH_CEILING_US=1 tools/g33-run.sh` -> `G33 RED:
#      first_touch_us_per_key =... over 1`.
#
#   tools/g33-run.sh
#   MAX_LOAD1=8 REP=5 tools/g33-run.sh
#   FIRST_TOUCH_CEILING_US=1 tools/g33-run.sh # ceiling-liveness red demonstration
set -uo pipefail
cd "$(dirname "$0")/.."
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/measure-lib.sh"
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$HOME/.cache/jtl0-target}

FIRST_TOUCH_CEILING_US=${FIRST_TOUCH_CEILING_US:-505}
CONTROL=${CONTROL:-fault-forward-build}

if [ -z "${G33_LOCKED:-}" ]; then
    export G33_LOCKED=1
    exec timeout 1200 flock "$LOCK" bash "$0" "$@"
fi

LOG=${LOG:-/tmp/jtl0-g33-run}; mkdir -p "$LOG"
load_gate g33 || { echo "G33 NOT RUN (measurement refused: not a green and not a red)"; exit 3; }

run_pinned_once() { # $1 = feature (may be empty), $2 = log prefix, $3 = rep number
    local feats=() attempt rc
    [ -n "${1:-}" ] && feats=(--features "$1")
    attempt=1
    while [ "$attempt" -le $((REP + 2)) ]; do
        JTL0_NS_ARMS=1 run_pinned cargo test --release --offline --test g33_span_bound \
            ${feats[@]+"${feats[@]}"} -- --nocapture --test-threads=1 > "$2.$3.log" 2>&1
        rc=$?
        if grep -q '^test result:' "$2.$3.log"; then
            RUN_RC=$rc
            return 0
        fi
        if grep -q 'MEASURE REFUSED' "$2.$3.log"; then
            echo "G33 NOT RUN: the in-test publish gate refused ($(grep -m1 'MEASURE REFUSED' "$2.$3.log"))"
            return 3
        fi
        echo "G33 retry rep=$3 attempt=$attempt (no test result produced; rc=$rc) $(cut -d' ' -f1-3 /proc/loadavg)"
        attempt=$((attempt + 1))
    done
    echo "G33 RED: no test result after $((REP + 2)) pinned attempts (last rc=$rc)"
    return 1
}

rep=1
while [ "$rep" -le "$REP" ]; do
    run_pinned_once "" "$LOG/green" "$rep" || exit $?
    grep -h '^G33 tag=first_touch' "$LOG/green.$rep.log" > "$LOG/green.$rep.kv"
    if [ ! -s "$LOG/green.$rep.kv" ]; then
        echo "G33 RED: rep $rep ran but printed no first_touch measurement line — nothing to grade"
        exit 1
    fi
    rep=$((rep + 1))
done
cat "$LOG"/green.*.kv > "$LOG/green.kv"

run_pinned_once "$CONTROL" "$LOG/control" 1 || exit $?
CONTROL_RC=$RUN_RC

med() { grep -oE "(^| )$1=[0-9.]+" "$2" | awk -F= '{print $2}' | sort -n | awk -v k="$1" '{v[NR]=$1} END { if (NR==0) {print "NA"; exit} m=(NR%2)?v[(NR+1)/2]:(v[NR/2]+v[NR/2+1])/2; printf "%.1f (n=%d, %.1f..%.1f)\n", m, NR, v[1], v[NR] }'; }
us=$(med us_per_key "$LOG/green.kv" | awk '{print $1}')
folds=$(med folds "$LOG/green.kv" | awk '{print $1}')
probes=$(med probes "$LOG/green.kv" | awk '{print $1}')

echo "G33 pinned medians over reps: first touch=$us us/key | folds=$folds probes=$probes | control $CONTROL test rc=${CONTROL_RC:-NA}"
echo "G33 vs bar: first touch $us us/key (ceiling $FIRST_TOUCH_CEILING_US us/key, no in-tree slack)"
load_stamp after

fails=0
chk() {
    awk -v g="$2" -v l="$3" -v m="$4" -v lbl="$1" 'BEGIN{ if (g=="NA"||g=="") {print "G33 RED: no sample for " lbl; exit 1}
        if (m=="le" && g+0>l+0) {printf "G33 RED: %s = %s over %s\n", lbl, g, l; exit 1}
        printf "G33 ok: %s = %s (%s %s)\n", lbl, g, (m=="le"?"<=":">="), l }' || fails=$((fails+1))
}
chk first_touch_us_per_key "$us" "$FIRST_TOUCH_CEILING_US" le

if [ "${CONTROL_RC:-0}" -eq 0 ]; then
    echo "G33 RED: the control $CONTROL left g33_span_bound GREEN — the span bound stopped discriminating (fix the arm or the gate, never the ceiling)"
    fails=$((fails+1))
else
    echo "G33 ok: control $CONTROL is red in this same runner (test rc=$CONTROL_RC): $(grep -m1 -A1 'panicked at' "$LOG"/control.*.log | tr '\n' ' ' | cut -c1-220)"
fi

if [ "$fails" -eq 0 ]; then
    echo "G33 GREEN (wall-clock arm pinned; counts/bytes arm: cargo test --test g33_span_bound)"
    exit 0
fi
echo "G33 RED: $fails ceiling(s) breached"; exit 1
