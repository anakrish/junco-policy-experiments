#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# GATE G42 — the eager commit pass, as a **wall-clock** arm.
#
# Why it moved out of `cargo test`: at that build G42 went red un-pinned at `loadavg` ~15
# (`full_ns = 52`, guard share 23 against a 20 ns ceiling) while the same binaries read 44 / 15
# pinned and contained. A ceiling that depends on what else the box is doing is not a ceiling,
# so the nanoseconds now live here (the G17/G23 precedent) and `tests/g42_commit_bound.rs`
# keeps the deterministic arms: counters, byte identities, and the verdict/witness differential.
#
# Red-first discipline is executable, not a promise: the ceiling may only be tightened while the
# permanent red arm (`--features fault-tuple-routing`, the earlier tuple + binary-search shape)
# is observed **above** it in the same run. If the fault arm ever came under the ceiling, this
# script goes red — the ceiling stopped discriminating.
#
#   tools/g42-run.sh # 3 reps, load-gated, pinned
#   REP=5 EAGER_COMMIT_CEILING_NS=40 tools/g42-run.sh
set -uo pipefail
cd "$(dirname "$0")/.."
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/measure-lib.sh"
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$HOME/.cache/jtl0-target}

# Ceilings. 40 replaced 52 at : measured 34 (34..35) with the fault arm at 63–64, so the
# tightened ceiling still has a 2x red arm above it. The 20 ns guard-share ceiling is **not**
# tightened at (measured 9): no arm has been observed red between 9 and 20, so a tighter
# number would be a guess.
EAGER_COMMIT_CEILING_NS=${EAGER_COMMIT_CEILING_NS:-40}
EAGER_COMMIT_BAR_NS=${EAGER_COMMIT_BAR_NS:-34}
ROUTE_FLOOR_CEILING_NS=${ROUTE_FLOOR_CEILING_NS:-8}
GUARD_SHARE_CEILING_NS=${GUARD_SHARE_CEILING_NS:-20}
INDEX_LOOKUP_CEILING_NS=${INDEX_LOOKUP_CEILING_NS:-14}
TUPLE_LOOKUP_FLOOR_NS=${TUPLE_LOOKUP_FLOOR_NS:-9}
FAULT_FLOOR_NS=${FAULT_FLOOR_NS:-52}

if [ -z "${G42_LOCKED:-}" ]; then
    export G42_LOCKED=1
    exec timeout 3600 flock "$LOCK" bash "$0" "$@"
fi

LOG=${LOG:-/tmp/jtl0-g42-run}; mkdir -p "$LOG"
load_gate g42 || { echo "G42 NOT RUN (measurement refused)"; exit 3; }

run_arm() { # $1 = feature list (may be empty), $2 = log prefix
    local feats=() out=$2
    [ -n "${1:-}" ] && feats=(--features "$1")
    local attempt=1 rc=0
    while [ "$attempt" -le $((REP + 2)) ]; do
        JTL0_NS_ARMS=1 run_pinned cargo test --release --offline --test g42_commit_bound \
            ${feats[@]+"${feats[@]}"} -- --nocapture > "$out.$attempt.log" 2>&1
        rc=$?
        if grep -q '^G42 tag=commit ' "$out.$attempt.log"; then break; fi
        if grep -q 'MEASURE REFUSED' "$out.$attempt.log"; then
            echo "G42 NOT RUN: the in-test publish gate refused ($(grep -m1 'MEASURE REFUSED' "$out.$attempt.log"))"
            return 3
        fi
        echo "G42 retry attempt=$attempt (no measurement produced; test rc=$rc) $(cut -d' ' -f1-3 /proc/loadavg)"
        attempt=$((attempt + 1))
    done
    [ "$attempt" -gt "$((REP + 2))" ] && { echo "G42 RED: no measurement after $((REP + 2)) attempts"; return 1; }
    return 0
}

run_arm "" "$LOG/green" || exit $?
grep -h '^G42 tag=commit ' "$LOG"/green.*.log > "$LOG/green.kv"
grep -h '^G42 tag=component_control ' "$LOG"/green.*.log > "$LOG/control.kv"

# The red arm, in the same run and under the same load gate.
run_arm "fault-tuple-routing" "$LOG/fault" || exit $?
grep -h '^G42 tag=commit ' "$LOG"/fault.*.log > "$LOG/fault.kv"

num() { grep -oE "(^| )$1=[0-9]+" "$2" | awk -F= '{print $2}'; }
med() { num "$1" "$2" | sort -n | awk -v k="$1" '{v[NR]=$1} END { if (NR==0) {print "NA"; exit} m=(NR%2)?v[(NR+1)/2]:(v[NR/2]+v[NR/2+1])/2; printf "%d (n=%d, %d..%d)\n", m, NR, v[1], v[NR] }'; }

full=$(med full_ns "$LOG/green.kv" | awk '{print $1}')
lazy=$(med lazy_ns "$LOG/green.kv" | awk '{print $1}')
gs=$(med guard_share_ns "$LOG/green.kv" | awk '{print $1}')
fold=$(med fold_carrier_ns "$LOG/green.kv" | awk '{print $1}')
idx=$(med index_lookup_ns "$LOG/control.kv" | awk '{print $1}')
tup=$(med tuple_lookup_ns "$LOG/control.kv" | awk '{print $1}')
ffull=$(med full_ns "$LOG/fault.kv" | awk '{print $1}')

echo "G42 medians over reps: routing+credit=$lazy guard_program=$gs fold=$fold full=$full | component control index=$idx tuple=$tup | fault-tuple-routing full=$ffull"
echo "G42 vs bars: eager commit $full (ceiling $EAGER_COMMIT_CEILING_NS, the published target $EAGER_COMMIT_BAR_NS); routing+credit $lazy (ceiling $ROUTE_FLOOR_CEILING_NS); guard share $gs (ceiling $GUARD_SHARE_CEILING_NS)"
load_stamp after

fails=0
chk() { # $1 label, $2 got, $3 limit, $4 mode (le|ge)
    awk -v g="$2" -v l="$3" -v m="$4" -v lbl="$1" 'BEGIN{ if (g=="NA") {print "G42 RED: no sample for " lbl; exit 1}
        if (m=="le" && g+0>l+0) {printf "G42 RED: %s = %s over %s\n", lbl, g, l; exit 1}
        if (m=="ge" && g+0<l+0) {printf "G42 RED: %s = %s below floor %s\n", lbl, g, l; exit 1}
        printf "G42 ok: %s = %s (%s %s)\n", lbl, g, (m=="le"?"<=":">="), l }' || fails=$((fails+1))
}
chk "eager_commit_ns" "$full" "$EAGER_COMMIT_CEILING_NS" le
chk "routing_credit_ns" "$lazy" "$ROUTE_FLOOR_CEILING_NS" le
chk "guard_share_ns" "$gs" "$GUARD_SHARE_CEILING_NS" le
chk "index_lookup_ns" "$idx" "$INDEX_LOOKUP_CEILING_NS" le
chk "tuple_lookup_ns" "$tup" "$TUPLE_LOOKUP_FLOOR_NS" ge
chk "fault_arm_stays_red_ns" "$ffull" "$FAULT_FLOOR_NS" ge

if [ "$fails" -eq 0 ]; then echo "G42 GREEN (wall-clock arm; counts/bytes arm: cargo test --test g42_commit_bound)"; exit 0; fi
echo "G42 RED: $fails ceiling(s) breached"; exit 1
