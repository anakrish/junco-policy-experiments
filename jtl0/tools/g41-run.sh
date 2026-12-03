#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# GATE G41 — the ingest path, as a **wall-clock** arm.
#
# Same reason G42 moved: un-pinned at `loadavg` ~15 this gate measured 64 ns/event against a 60
# ns ceiling while its own control arm read 166 ns (normally 79–84). The ceilings and the
# red/green pair now live here, behind a load gate and a pinned CPU set;
# `tests/g41_ingest_bound.rs` keeps the load-independent arms — the allocation tallies
# (1.000/event shipping, 2.000 control), the store reservation identities, the kind-index
# refusal, and the verdict/witness invariance.
#
#   tools/g41-run.sh # 3 reps, load-gated, pinned
#   MAX_LOAD1=8 tools/g41-run.sh # refuse on a busier box
set -uo pipefail
cd "$(dirname "$0")/.."
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/measure-lib.sh"
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$HOME/.cache/jtl0-target}

#  red-first: the ceiling is written at the **post-arena** value before the arena exists, so
# the shipping shape is observed red at it (41 ns/event @ 1.000 allocs/event under the old
# `build_event_id` + `append_owned` path, measured in this same runner at that build). The
# number is not loosened later; it is met by landing the store-owned field pool.
INGEST_CEILING_NS=${INGEST_CEILING_NS:-20}
INGEST_BAR_NS=${INGEST_BAR_NS:-40}
# The external bar this claim is graded against: the same ingest shape measured on the
# reference external engine is 0.030 us/event. Printed with every median, never used to pass an arm.
EXTERNAL_BAR_NS=${EXTERNAL_BAR_NS:-30}
# the pool is declared, so ingest must charge **zero** allocations per event. The old
# accepted exception (the event's own `Vec<Value>`, 1.000/event) is contested, not accepted.
INGEST_ALLOCS_CEILING=${INGEST_ALLOCS_CEILING:-0.000}
CONTROL_FLOOR_NS=${CONTROL_FLOOR_NS:-65}
SLOPE_CEILING_NS=${SLOPE_CEILING_NS:-6}
CLIFF_CEILING_NS=${CLIFF_CEILING_NS:-4}

if [ -z "${G41_LOCKED:-}" ]; then
    export G41_LOCKED=1
    exec timeout 3600 flock "$LOCK" bash "$0" "$@"
fi

LOG=${LOG:-/tmp/jtl0-g41-run}; mkdir -p "$LOG"
load_gate g41 || { echo "G41 NOT RUN (measurement refused)"; exit 3; }

attempt=1
while [ "$attempt" -le $((REP + 2)) ]; do
    JTL0_NS_ARMS=1 run_pinned cargo test --release --offline --test g41_ingest_bound -- \
        --nocapture > "$LOG/run.$attempt.log" 2>&1
    rc=$?
    if grep -q '^G41 tag=ingest_pool_path ' "$LOG/run.$attempt.log"; then break; fi
    if grep -q 'MEASURE REFUSED' "$LOG/run.$attempt.log"; then
        echo "G41 NOT RUN: in-test publish gate refused ($(grep -m1 'MEASURE REFUSED' "$LOG/run.$attempt.log"))"
        exit 3
    fi
    echo "G41 retry attempt=$attempt (no measurement; rc=$rc) $(cut -d' ' -f1-3 /proc/loadavg)"
    attempt=$((attempt + 1))
done
[ "$attempt" -gt "$((REP + 2))" ] && { echo "G41 RED: no measurement after $((REP + 2)) attempts"; exit 1; }

grep -h '^G41 tag=ingest_pool_path ' "$LOG"/run.*.log > "$LOG/ship.kv"
grep -h '^G41 tag=ingest_clone_path ' "$LOG"/run.*.log > "$LOG/ctrl.kv"
grep -h '^G41 tag=ingest_owned_path ' "$LOG"/run.*.log > "$LOG/owned.kv"
grep -h '^G41 tag=slope ' "$LOG"/run.*.log > "$LOG/slope.kv"

med() { grep -oE "(^| )$1=[0-9.]+" "$2" | awk -F= '{print $2}' | sort -n | awk -v k="$1" \
    '{v[NR]=$1} END { if (NR==0) {print "NA"; exit} m=(NR%2)?v[(NR+1)/2]:(v[NR/2]+v[NR/2+1])/2; printf "%d (n=%d, %d..%d)\n", m, NR, v[1], v[NR] }'; }
ship=$(med ns_per_event "$LOG/ship.kv" | awk '{print $1}')
shipallocs=$(med allocs_per_event "$LOG/ship.kv" | awk '{print $1}')
owned=$(med ns_per_event "$LOG/owned.kv" | awk '{print $1}')
ctrl=$(med ns_per_event "$LOG/ctrl.kv" | awk '{print $1}')
slope=$(grep -oE 'slope=-?[0-9]+' "$LOG/slope.kv" | cut -d= -f2 | sort -n | head -1)
cliff=$(grep -oE 'cliff=-?[0-9]+' "$LOG/slope.kv" | cut -d= -f2 | sort -n | head -1)
echo "G41 medians over reps: ingest=$ship ns/event @ $shipallocs allocs/event (bar $INGEST_BAR_NS ns, ceiling $INGEST_CEILING_NS ns / $INGEST_ALLOCS_CEILING allocs; external reference bar $EXTERNAL_BAR_NS ns) | ingest_owned_append (the shape the pool replaced)=$owned ns/event | ingest_pre-arena control=$ctrl (floor $CONTROL_FLOOR_NS) | kind slope=$slope (ceiling $SLOPE_CEILING_NS) cliff=$cliff (ceiling $CLIFF_CEILING_NS)"
load_stamp after

fails=0
chk() { awk -v g="$2" -v l="$3" -v m="$4" -v lbl="$1" 'BEGIN{ if (g=="NA"||g=="") {print "G41 RED: no sample for " lbl; exit 1}
    if (m=="le" && g+0>l+0) {printf "G41 RED: %s = %s over %s\n", lbl, g, l; exit 1}
    if (m=="ge" && g+0<l+0) {printf "G41 RED: %s = %s below floor %s\n", lbl, g, l; exit 1}
    printf "G41 ok: %s = %s (%s %s)\n", lbl, g, (m=="le"?"<=":">="), l }' || fails=$((fails+1)); }
chk ingest_ns "$ship" "$INGEST_CEILING_NS" le
chk ingest_allocs_per_event "$shipallocs" "$INGEST_ALLOCS_CEILING" le
chk control_floor_ns "$ctrl" "$CONTROL_FLOOR_NS" ge
chk kind_slope_ns "$slope" "$SLOPE_CEILING_NS" le
chk kind_cliff_ns "$cliff" "$CLIFF_CEILING_NS" le

if [ "$fails" -eq 0 ]; then
    echo "G41 GREEN (wall-clock arm; alloc/byte arm: cargo test --test g41_ingest_bound)"
    if [ "$ship" -le "$INGEST_BAR_NS" ]; then
        echo "G41: ingest $ship ns/event @ $shipallocs allocs/event, within the $INGEST_BAR_NS ns bar (external reference $EXTERNAL_BAR_NS ns: factor $(awk -v j="$EXTERNAL_BAR_NS" -v s="$ship" 'BEGIN{printf "%.2f", j/s}')x)"
    else
        echo "G41 NOT CLOSED: ingest $ship ns/event, residual $((ship - INGEST_BAR_NS)) ns over the bar (named: the event's field vector + store type-check-and-push)"
    fi
    exit 0
fi
echo "G41 RED: $fails ceiling(s) breached"; exit 1
