#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# The intern cap measured, under the same containment as G17/G23.
# (`flock` one-at-a-time, `systemd-run --user --scope -p MemoryMax -p CPUQuota`,
#  `taskset -c 8-15`, `timeout` per block, PSI + load printed around every repetition).
#
#   tools/intern-growth-churn-run.sh # churn (capped) + churn (fault-intern-uncapped) + cost
#   REP=1 TMO=300 tools/intern-growth-churn-run.sh cost
set -uo pipefail
cd "$(dirname "$0")/.."

CPUS=${CPUS:-8-15}
LOCK=${LOCK:-/tmp/bench.lock}
REP=${REP:-3}
MEMMAX=${MEMMAX:-6G}
CPUQUOTA=${CPUQUOTA:-300%}
TMO=${TMO:-300}
OUT=${OUT:-/tmp/intern-growth-churn-run}
N=${N:-50000}
WIDTH=${WIDTH:-256}
mkdir -p "$OUT"

export CPUS LOCK REP MEMMAX CPUQUOTA TMO OUT N WIDTH
if [ -z "${INTERN_LOCKED:-}" ]; then
    export INTERN_LOCKED=1
    exec timeout "${INTERN_TMO:-1800}" flock "$LOCK" bash "$0" "$@"
fi

psi() {
    for f in cpu memory io; do
        printf 'PSI_%s[%s]=%s\n' "$f" "$1" "$(tr '\n' ' ' < /proc/pressure/$f)"
    done
    printf 'LOAD[%s]=%s\n' "$1" "$(cut -d' ' -f1-3 /proc/loadavg)"
}

export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$PWD/target}
BIN="${CARGO_TARGET_DIR}/release/examples/intern_growth_churn"
build() { # features ("" or "fault-intern-uncapped")
    echo "=== INTERN build (release, features=${1:-none}) ==="
    if [ -z "${1:-}" ]; then
        timeout 300 cargo build --release --example intern_growth_churn || { echo "INTERN RED: build failed"; exit 1; }
    else
        timeout 300 cargo build --release --features "$1" --example intern_growth_churn || { echo "INTERN RED: fault build failed"; exit 1; }
    fi
}

run() { # label, command...
    local label="$1"; shift
    for r in $(seq 1 "$REP"); do
        psi "$label"
        echo "--- rep $r: $label ---"
        timeout "$TMO" taskset -c "$CPUS" systemd-run --user --scope -p "MemoryMax=$MEMMAX" \
            -p "CPUQuota=$CPUQUOTA" "$@" 2>&1 | tee -a "$OUT/${label}.log"
    done
}

ARMS=("$@")
if [ ${#ARMS[@]} -eq 0 ]; then ARMS=(chuncapped churnuncapped cost); fi
for a in "${ARMS[@]}"; do
    case "$a" in
        chuncapped)    build "" && run churn_capped "$BIN" churn "$N" "$WIDTH" ;;
        churnuncapped) build fault-intern-uncapped && run churn_uncapped "$BIN" churn "$N" "$WIDTH" ;;
        cost)          build "" && run cost_intern "$BIN" cost 20000 ;;
        *) echo "unknown arm $a (chuncapped | churnuncapped | cost)"; exit 2 ;;
    esac
done

echo "=== medians across reps ==="
for f in "$OUT"/*.log; do
    [ -f "$f" ] || continue
    awk '/KV /{for(i=1;i<=NF;i++){if($i ~ /^(rss_growth_kib|intern_entries|intern_bytes|intern_bypasses|ns_per_decision|allocs_per_decision|rss_after_drop_kib)=/){split($i,a,"="); k=a[1]; v[k]=v[k]" "a[2]}}} END{for(k in v) print FILENAME, k, v[k]}' "$f"
done
