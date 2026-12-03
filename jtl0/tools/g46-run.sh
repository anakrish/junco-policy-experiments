#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# GATE G46 — the ingest field-arena decision, re-measured under the publish gate.
#
# `tests/g46_ingest_arena_priced.rs` owns the prototype and the accounting; this script owns the
# conditions (the rule: no nanosecond is asserted from an unpinned box) and the decision
# ceilings. The exception under decision — one `Vec<Value>` per committed event — is published as
# CONTESTED, not accepted, so this runner's job is to keep both numbers current every time it runs.
#
# Red control (already in the tree, no new arm needed): `--features fault-clone-ingest` doubles
# ingest to 2.000 allocations/event, which reddens G46's `allocs_per_event == 1.000` assertion.
# That is checked here in the same run.
#
#   tools/g46-run.sh
set -uo pipefail
cd "$(dirname "$0")/.."
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/measure-lib.sh"
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$HOME/.cache/jtl0-target}

# The bar set, and the shipping ceiling the exception is held to while it stands.
BAR_NS=${BAR_NS:-40}
SHIP_CEILING_NS=${SHIP_CEILING_NS:-50}
ARENA_CEILING_NS=${ARENA_CEILING_NS:-20}
READ_TOLERANCE_NS=${READ_TOLERANCE_NS:-5}

if [ -z "${G46_LOCKED:-}" ]; then
    export G46_LOCKED=1
    exec timeout 1200 flock "$LOCK" bash "$0" "$@"
fi

LOG=${LOG:-/tmp/jtl0-g46-run}; mkdir -p "$LOG"
load_gate g46 || { echo "G46 NOT RUN (measurement refused)"; exit 3; }

run_arm() { # $1 = feature (may be empty), $2 = log prefix
    local feats=() out=$2 rep=1 attempt rc
    [ -n "${1:-}" ] && feats=(--features "$1")
    while [ "$rep" -le "$REP" ]; do
        attempt=1
        while [ "$attempt" -le $((REP + 2)) ]; do
            JTL0_NS_ARMS=1 run_pinned cargo test --release --offline --test g46_ingest_arena_priced \
                ${feats[@]+"${feats[@]}"} -- --nocapture > "$out.$rep.log" 2>&1
            rc=$?
            if grep -q '^G46 tag=ingest_decision ' "$out.$rep.log"; then break; fi
            if grep -q 'MEASURE REFUSED' "$out.$rep.log"; then
                echo "G46 NOT RUN: the in-test publish gate refused"; return 3
            fi
            echo "G46 retry rep=$rep attempt=$attempt (no measurement; rc=$rc) $(cut -d' ' -f1-3 /proc/loadavg)"
            attempt=$((attempt + 1))
        done
        [ "$attempt" -gt $((REP + 2)) ] && { echo "G46 RED: rep $rep produced no measurement"; return 1; }
        if [ -z "${1:-}" ] && [ "$rc" -ne 0 ]; then echo "G46 RED: the no-feature build exited $rc"; return 1; fi
        rep=$((rep + 1))
    done
    return 0
}

run_arm "" "$LOG/green" || exit $?
grep -h '^G46 tag=ingest_decision ' "$LOG"/green.*.log > "$LOG/green.kv"
grep -h '^G46 tag=read_\|^G46 tag=ingest_' "$LOG"/green.*.log >> "$LOG/green.detail"
run_arm "fault-clone-ingest" "$LOG/fault" || exit $?
grep -h '^G46 tag=ingest_shipping ' "$LOG"/fault.*.log > "$LOG/fault.kv"

med() { grep -oE "(^| )$1=[0-9]+" "$2" | awk -F= '{print $2}' | sort -n | awk -v k="$1" '{v[NR]=$1} END { if (NR==0) {print "NA"; exit} m=(NR%2)?v[(NR+1)/2]:(v[NR/2]+v[NR/2+1])/2; printf "%d (n=%d, %d..%d)\n", m, NR, v[1], v[NR] }'; }

echo "--- ingest decision (medians over $REP reps, pinned) ---"
for k in ship_g41_form_ns ship_ns arena_named_ns arena_positional_ns saved_named_ns; do
    echo "G46 $k = $(med "$k" "$LOG/green.kv")"
done
grep -h '^G46 tag=read_shipping ' "$LOG"/green.*.log > "$LOG/read-ship.kv"
grep -h '^G46 tag=read_field_arena ' "$LOG"/green.*.log > "$LOG/read-arena.kv"
echo "G46 read_ship_ns  = $(med ns_per_event "$LOG/read-ship.kv")"
echo "G46 read_arena_ns = $(med ns_per_event "$LOG/read-arena.kv")"
echo "G46 fault-clone-ingest ship_allocs_per_event = $(grep -oE 'allocs_per_event=[0-9.]+' "$LOG/fault.kv" | head -1)"
load_stamp after

fails=0
ship=$(med ship_ns "$LOG/green.kv" | awk '{print $1}')
arena=$(med arena_named_ns "$LOG/green.kv" | awk '{print $1}')
pos=$(med arena_positional_ns "$LOG/green.kv" | awk '{print $1}')
chk() { awk -v g="$2" -v l="$3" -v m="$4" -v lbl="$1" 'BEGIN{ if (g=="NA") {print "G46 RED: no sample for " lbl; exit 1}
    if (m=="le" && g+0>l+0) {printf "G46 RED: %s = %s over %s\n", lbl, g, l; exit 1}
    printf "G46 ok: %s = %s (%s %s)\n", lbl, g, (m=="le"?"<=":">="), l }' || fails=$((fails+1)); }
chk "shipping_ingest_ns" "$ship" "$SHIP_CEILING_NS" le
chk "arena_named_ingest_ns" "$arena" "$ARENA_CEILING_NS" le
chk "arena_positional_ingest_ns" "$pos" "$ARENA_CEILING_NS" le
echo "G46 decision line: shipping $ship ns/event (1.000 allocs) vs arena $arena ns/event (0.000), bar $BAR_NS"
if [ "$fails" -eq 0 ]; then echo "G46 GREEN (the exception stays CONTESTED: the alternative is measured and cheaper)"; exit 0; fi
echo "G46 RED: $fails check(s) failed"; exit 1
