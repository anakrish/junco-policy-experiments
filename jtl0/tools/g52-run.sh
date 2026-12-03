#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# GATE G52 — the new-key ingest path must not be quadratic in the key count.
#
# The wall-clock half of `tests/g52_bind_nonquadratic.rs`, graded here for the same reason G41/G42
# moved their ns ceilings out of `cargo test`: an un-pinned nanosecond ceiling follows the
# box, not the fault. `load_gate` (exit 3 = NOT RUN), `run_pinned` (flock + systemd-run scope +
# `taskset -c 8-15` + timeout), REP reps, medians, load stamped.
#
# The claim, from the external scaling table: eager ingest costs
# **1 987 -> 139 691 ns/event** across 1 025 -> 65 536 keys (9.17 s to commit 65 616 events) while
# the identical walk with an already-resident key costs **6-8 ns/event**. The quadratic is
# `bind_at`: the linear `slot_of` existence probe, a sorted insert into `routes`, and the full
# route-index rebuild (`ensure_route_index`) that follows every bind.
#
#   INGEST_CEILING_NS = 60 new-key ingest, every rung
#   STEADY_FLOOR_NS = 2 the resident-key control must see real work (so the ceiling is a
#                                measurement, not a run that committed nothing)
#   STEADY_CEILING_NS = 60 steady routing must not regress either
#
# Controls: every rung must publish keys_materialized_eagerly = events, key_commits = 2 x events
# (one new-key pass plus one steady pass per cell), keys_over_cap = 0, route_copy_refused = 0 (the
# counters below are graded from the same KV lines), and `INGEST_CEILING_NS=1 tools/g52-run.sh`
# must go RED on the number itself.
#
#   tools/g52-run.sh # REP=3 reps, load-gated, pinned
#   MAX_LOAD1=8 REP=3 tools/g52-run.sh # this change's gate
#   INGEST_CEILING_NS=1 tools/g52-run.sh # ceiling-liveness red demonstration
set -uo pipefail
cd "$(dirname "$0")/.."
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/measure-lib.sh"
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$HOME/.cache/jtl0-target}

INGEST_CEILING_NS=${INGEST_CEILING_NS:-60}
STEADY_FLOOR_NS=${STEADY_FLOOR_NS:-2}
STEADY_CEILING_NS=${STEADY_CEILING_NS:-60}
MAX_LOAD1=${MAX_LOAD1:-8}
KEYS=${KEYS:-"1025 16385 65536"}

if [ -z "${G52_LOCKED:-}" ]; then
    export G52_LOCKED=1
    exec timeout 3600 flock "$LOCK" bash "$0" "$@"
fi

LOG=${LOG:-/tmp/jtl0-g52-run}; mkdir -p "$LOG"
load_gate g52 || { echo "G52 NOT RUN (measurement refused: not a green and not a red)"; exit 3; }

RUN_RC=0
run_pinned_once() { # $1 = rep number
    local attempt rc
    attempt=1
    while [ "$attempt" -le $((REP + 2)) ]; do
        JTL0_NS_ARMS=1 run_pinned cargo test --release --offline --test g52_bind_nonquadratic -- \
            --nocapture > "$LOG/run.$1.$attempt.log" 2>&1
        rc=$?
        if grep -q '^test result:' "$LOG/run.$1.$attempt.log"; then
            RUN_RC=$rc
            return 0
        fi
        if grep -q 'MEASURE REFUSED' "$LOG/run.$1.$attempt.log"; then
            echo "G52 NOT RUN: the in-test publish gate refused ($(grep -m1 'MEASURE REFUSED' "$LOG/run.$1.$attempt.log"))"
            return 3
        fi
        echo "G52 retry rep=$1 attempt=$attempt (no test result produced; rc=$rc) $(cut -d' ' -f1-3 /proc/loadavg)"
        attempt=$((attempt + 1))
    done
    echo "G52 RED: no test result after $((REP + 2)) pinned attempts (last rc=$rc)"
    return 1
}

rep=1
while [ "$rep" -le "$REP" ]; do
    run_pinned_once "$rep" || exit $?
    cat "$LOG"/run.$rep.*.log > "$LOG/rep.$rep.all"
    grep -hE '^G52 tag=(ingest_new_keys|ingest_steady_routing)' "$LOG/rep.$rep.all" > "$LOG/rep.$rep.kv" || true
    if [ ! -s "$LOG/rep.$rep.kv" ]; then
        echo "G52 RED: rep $rep produced no ingest line — nothing to grade"
        exit 1
    fi
    rep=$((rep + 1))
done
cat "$LOG"/rep.*.kv > "$LOG/green.kv"

num() { grep -oE "(^| )$1=[0-9]+" "$2" | awk -F= '{print $2}'; }
med() { num "$1" "$2" | sort -n | awk -v k="$1" '{v[NR]=$1} END { if (NR==0) {print "NA"; exit} m=(NR%2)?v[(NR+1)/2]:(v[NR/2]+v[NR/2+1])/2; printf "%d (n=%d, %d..%d)\n", m, NR, v[1], v[NR] }'; }

echo "--- G52 ingest: ns/event, medians over $REP pinned reps (new-key vs resident-key control) ---"
for k in $KEYS; do
    grep -E "^G52 tag=ingest_new_keys events=$k " "$LOG/green.kv" > "$LOG/new$k.kv" || true
    grep -E "^G52 tag=ingest_steady_routing events=$k " "$LOG/green.kv" > "$LOG/st$k.kv" || true
    if [ ! -s "$LOG/new$k.kv" ]; then
        echo "G52 keys=$k NO SAMPLE (the run is red before that rung, or the rung was not run)"
        continue
    fi
    echo "G52 keys=$k new_key_ns_per_event=$(med ingest_ns_per_event "$LOG/new$k.kv") steady_ns_per_event=$(med ingest_ns_per_event "$LOG/st$k.kv") keys_materialized_eagerly=$(med keys_materialized_eagerly "$LOG/new$k.kv") key_commits=$(med key_commits "$LOG/st$k.kv") route_copy_refused=$(med route_copy_refused "$LOG/new$k.kv") key_table_bytes=$(med key_table_bytes "$LOG/new$k.kv")"
done
load_stamp after

fails=0
for k in $KEYS; do
    [ -s "$LOG/new$k.kv" ] || continue
    n=$(med ingest_ns_per_event "$LOG/new$k.kv" | awk '{print $1}')
    s=$(med ingest_ns_per_event "$LOG/st$k.kv" | awk '{print $1}')
    awk -v n="$n" -v c="$INGEST_CEILING_NS" -v k="$k" 'BEGIN{ if (n+0>c+0) {printf "G52 RED: keys=%s new-key ingest = %s ns/event over the %s ns/event ceiling (red baseline: 139 691 at 65 536 keys)\n", k, n, c; exit 1} printf "G52 ok: keys=%s new-key ingest %s ns/event <= %s\n", k, n, c }' || fails=$((fails+1))
    awk -v s="$s" -v f="$STEADY_FLOOR_NS" -v k="$k" 'BEGIN{ if (s+0<f+0) {printf "G52 RED: keys=%s steady-routing control = %s ns/event below the %s ns floor — the measurement is vacuous\n", k, s, f; exit 1} printf "G52 ok: keys=%s steady control %s ns/event >= %s\n", k, s, f }' || fails=$((fails+1))
    awk -v s="$s" -v c="$STEADY_CEILING_NS" -v k="$k" 'BEGIN{ if (s+0>c+0) {printf "G52 RED: keys=%s steady routing = %s ns/event over %s (6-8) — regression on the resident path\n", k, s, c; exit 1} printf "G52 ok: keys=%s steady control %s ns/event <= %s\n", k, s, c }' || fails=$((fails+1))
    ev=$(num events "$LOG/new$k.kv" | head -1)
    for pair in "keys_materialized_eagerly:1" "key_commits:2" "keys_over_cap:0" "route_copy_refused:0"; do
        f=${pair%%:*}; mult=${pair##*:}
        want=$(awk -v e="$ev" -v m="$mult" 'BEGIN{print e*m}')
        src="$LOG/new$k.kv"; [ "$f" = "key_commits" ] && src="$LOG/st$k.kv"
        got=$(num "$f" "$src" | head -1)
        awk -v g="$got" -v w="$want" -v f="$f" -v k="$k" 'BEGIN{ if (g+0!=w+0) {printf "G52 RED: keys=%s %s = %s, expected %s\n", k, f, g, w; exit 1}}' || fails=$((fails+1))
    done
done

if [ "$fails" -eq 0 ]; then
    echo "G52 GREEN (wall-clock arm, new-key ingest <= $INGEST_CEILING_NS ns/event with the steady control in band; counts/bytes arm: cargo test --test g52_bind_nonquadratic)"
    exit 0
fi
echo "G52 RED: $fails check(s) failed"; exit 1
