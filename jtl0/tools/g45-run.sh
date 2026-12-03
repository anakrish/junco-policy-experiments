#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# GATE G45 — the independent heap-footprint probe, published with its load stamp.
#
# `tests/g45_heap_footprint.rs` owns the measurement: a **live-bytes global allocator** drives
# real keyed tables (keys {1,8,16} x rules {1,4,17} x windows {64,1 024,65 536} x {Aggregate,
# Ring}) and the process's held bytes are compared against the published ledger
# (`state_bytes_predicted` + `Monitor::key_table_bytes` + the store's own published byte APIs).
# No `bytes()` method informs the comparison — that is the whole point: the carrier was admitted
# triples are self-consistency identities, so this is the arm that is not one.
#
# What this script owns is the **conditions**: the same publish gate and containment the ns arms
# use (`tools/measure-lib.sh` — load/PSI refusal, `flock /tmp/bench.lock`, `systemd-run --user
# --scope -p MemoryMax=6G -p CPUQuota=300%`, `taskset -c 8-15`, `timeout`), because a footprint
# number is a claim about the engine only if the box was quiet enough to attribute it.
#
# Red-first discipline, executable in the same run (the G42 pattern): the permanent fault arm
# `--features fault-unaccounted-carrier` gives every aggregate count carrier a 256 B buffer that
# no sizing formula charges. Under it every `predicted == measured == held` ratio in the tree
# stays exactly 1.000, and **this probe must see it**: its per-key drift must rise above the
# declared budget. If the fault arm ever reads within budget, the probe stopped looking at the
# heap and this script says so.
#
#   tools/g45-run.sh # REP=3 reps, load-gated, pinned
#   REP=5 MAX_LOAD1=20 tools/g45-run.sh # the run: loadavg 16.2, PSI cpu 0.2 %
set -uo pipefail
cd "$(dirname "$0")/.."
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/measure-lib.sh"
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$HOME/.cache/jtl0-target}

# The budget the test declares (mirrored here so the runner can grade the fault arm against the
# same number; if the two disagree, the in-test assertion fires first).
PER_KEY_DRIFT_BUDGET=${PER_KEY_DRIFT_BUDGET:-224}
FAULT_DRIFT_FLOOR=${FAULT_DRIFT_FLOOR:-$((PER_KEY_DRIFT_BUDGET + 1))}
# The cell whose per-key numbers get published as the headline. Must be a cell the fault build
# reaches before its assertion reddens (arm order: w=64 Aggregate is the first).
HEADLINE=${HEADLINE:-w=64 repr=Aggregate}

if [ -z "${G45_LOCKED:-}" ]; then
    export G45_LOCKED=1
    exec timeout 1800 flock "$LOCK" bash "$0" "$@"
fi

LOG=${LOG:-/tmp/jtl0-g45-run}; mkdir -p "$LOG"
load_gate g45 || { echo "G45 NOT RUN (measurement refused)"; exit 3; }

green_rc=0

run_arm() { # $1 = feature (may be empty), $2 = log prefix
    local feats=() out=$2 rep attempt rc ok
    [ -n "${1:-}" ] && feats=(--features "$1")
    rep=1
    while [ "$rep" -le "$REP" ]; do
        attempt=1
        while [ "$attempt" -le $((REP + 2)) ]; do
            run_pinned cargo test --release --offline --test g45_heap_footprint \
                ${feats[@]+"${feats[@]}"} -- --nocapture > "$out.$rep.log" 2>&1
            rc=$?
            ok=0
            if grep -q "^G45 tag=per_key $HEADLINE " "$out.$rep.log"; then
                if [ -n "${1:-}" ] || grep -q '^G45 tag=per_rule_ordinary ' "$out.$rep.log"; then
                    ok=1
                fi
            fi
            if [ "$ok" = 1 ]; then break; fi
            echo "G45 retry rep=$rep attempt=$attempt (no footprint line produced; test rc=$rc) $(cut -d' ' -f1-3 /proc/loadavg)"
            attempt=$((attempt + 1))
        done
        if [ "$attempt" -gt $((REP + 2)) ]; then
            echo "G45 RED: rep $rep produced no footprint measurement after $((REP + 2)) attempts"
            return 1
        fi
        if [ -z "${1:-}" ] && [ "$rc" -ne 0 ]; then green_rc=$rc; fi
        rep=$((rep + 1))
    done
    return 0
}

run_arm "" "$LOG/green" || exit $?
if [ "$green_rc" -ne 0 ]; then
    echo "G45 RED: the default (no-feature) probe exited $green_rc — unaccounted bytes in the grid"
    exit 1
fi
grep -h "^G45 tag=per_key $HEADLINE " "$LOG"/green.*.log > "$LOG/green.kv"
grep -h '^G45 tag=per_rule' "$LOG"/green.*.log >> "$LOG/green.kv"

run_arm "fault-unaccounted-carrier" "$LOG/fault" || exit $?
grep -h "^G45 tag=per_key $HEADLINE " "$LOG"/fault.*.log > "$LOG/fault.kv"

num() { grep -oE "(^| )$1=[0-9]+" "$2" | awk -F= '{print $2}'; }
med() { num "$1" "$2" | sort -n | awk -v k="$1" '{v[NR]=$1} END { if (NR==0) {print "NA"; exit} m=(NR%2)?v[(NR+1)/2]:(v[NR/2]+v[NR/2+1])/2; printf "%d (n=%d, %d..%d)\n", m, NR, v[1], v[NR] }'; }

echo "--- published footprint: $HEADLINE, medians over $REP reps, pinned ---"
for k in per_key_live per_key_published_carrier per_key_published_table per_key_unaccounted; do
    echo "G45 $k = $(med "$k" "$LOG/green.kv")"
done
echo "--- per-rule footprint (all swept windows/representations) ---"
for k in per_rule_live per_rule_unaccounted per_rule_ordinary_live; do
    echo "G45 $k = $(med "$k" "$LOG/green.kv")"
done
echo "--- fault arm: per-key unaccounted drift, same cell, same conditions ---"
echo "G45 per_key_unaccounted (fault-unaccounted-carrier) = $(med per_key_unaccounted "$LOG/fault.kv")"
load_stamp after

fails=0
gdrift=$(med per_key_unaccounted "$LOG/green.kv" | awk '{print $1}')
fdrift=$(med per_key_unaccounted "$LOG/fault.kv" | awk '{print $1}')
awk -v g="$gdrift" -v b="$PER_KEY_DRIFT_BUDGET" 'BEGIN { if (g=="NA") {print "G45 RED: no green-drift sample"; exit 1}
    if (g+0 > b+0) {printf "G45 RED: default-build per-key drift %s B > declared budget %s B\n", g, b; exit 1}
    printf "G45 ok: default per-key drift %s B within the declared budget %s B\n", g, b }' || fails=$((fails+1))
awk -v f="$fdrift" -v fl="$FAULT_DRIFT_FLOOR" -v g="$gdrift" 'BEGIN { if (f=="NA") {print "G45 RED: the fault arm produced no footprint sample"; exit 1}
    if (f+0 < fl+0) {printf "G45 RED: fault-unaccounted-carrier per-key drift %s B is under the red floor %s B — the probe stopped seeing uncharged per-carrier bytes\n", f, fl; exit 1}
    printf "G45 ok: fault arm reddens, per-key drift %s B vs %s B default (floor %s)\n", f, g, fl }' || fails=$((fails+1))

if [ "$fails" -eq 0 ]; then echo "G45 GREEN (footprint arm + observed red control)"; exit 0; fi
echo "G45 RED: $fails check(s) failed"; exit 1
