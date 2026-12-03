#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# GATE G17 — commit cost per committed event must be independent of store length.
#
# The claim under test: one
# derivative step per rule per committed event, resumed from the rule's own
# endpoint-free slot. The earlier measurement saw a ~124x slope over H in {1k,10k,100k}, i.e. the commit
# loop rescanned the store. This script is the contained, repeatable measurement arm of
# the gate; the machine-independent arm is `tests/g17_scaling.rs`.
#
# Containment mirrors the external scaling harness (that harness is
# frozen, so the gate carries its own copy): flock one-at-a-time, systemd-run --user
# --scope with MemoryMax/CPUQuota, taskset to a pinned CPU set, `timeout` per block, and
# PSI + load average printed around every repetition.
#
#   tools/g17-run.sh # 3 reps, H = 1000 10000 100000, exit 0 green
#   REP=1 HS="1000 10000" tools/g17-run.sh
set -uo pipefail
cd "$(dirname "$0")/.."

CPUS=${CPUS:-8-15}
LOCK=${LOCK:-/tmp/bench.lock}
REP=${REP:-3}
HS=${HS:-"1000 10000 100000"}
MEMMAX=${MEMMAX:-6G}
CPUQUOTA=${CPUQUOTA:-300%}
TMO=${TMO:-240}
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$HOME/.cache/jtl0-target}
BIN="$CARGO_TARGET_DIR/release/examples/g17_scaling"
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT

# One benchmark at a time: take the shared bench lock unless we already inherited it.
if [ -z "${G17_LOCKED:-}" ]; then
    export G17_LOCKED=1
    exec timeout "${G17_TMO:-300}" flock "$LOCK" bash "$0" "$@"
fi

psi() {
    for f in cpu memory io; do
        printf 'PSI_%s[%s]=%s\n' "$f" "$1" "$(tr '\n' ' ' < /proc/pressure/$f)"
    done
    printf 'LOAD[%s]=%s\n' "$1" "$(cut -d' ' -f1-3 /proc/loadavg)"
}

echo "=== G17 build (release, example) ==="
timeout 240 cargo build --release --example g17_scaling || { echo "G17 RED: build failed"; exit 1; }

for r in $(seq 1 "$REP"); do
    echo "===== REP $r/$REP H=[$HS] cpus=$CPUS wall=$(date -Is) ====="
    psi before
    timeout "$TMO" systemd-run --user --scope -p "MemoryMax=$MEMMAX" -p "CPUQuota=$CPUQUOTA" \
        taskset -c "$CPUS" "$BIN" $HS 2>&1 | tee "$WORK/rep$r.log"
    psi after
done

# Median across repetitions of the per-H median, then the H ratio.
grep -h '^KV tag=g17_H' "$WORK"/rep*.log > "$WORK/kv.txt" || true
if [ ! -s "$WORK/kv.txt" ]; then
    echo "G17 RED: no KV samples produced"
    exit 1
fi

awk -v limit=1.5 '
{
    for (i = 1; i <= NF; i++) {
        if ($i ~ /^H=/)        { h = substr($i, 3) + 0 }
        if ($i ~ /^median_ns=/){ m = substr($i, 11) + 0 }
        if ($i ~ /^commit_steps=/) { s = substr($i, 14) + 0 }
        if ($i ~ /^commit_store_scans=/) { sc = substr($i, 20) + 0 }
    }
    n[h]++
    v[h][n[h]] = m
    st[h] = s
    scan[h] = sc
}
END {
    PROCINFO["sorted_in"] = "@ind_num_asc";
    first = -1; last = -1;
    for (h in n) {
        cnt = n[h];
        for (i = 1; i <= cnt; i++) a[i] = v[h][i];
        for (i = 1; i <= cnt; i++) for (j = i + 1; j <= cnt; j++)
            if (a[j] < a[i]) { t = a[i]; a[i] = a[j]; a[j] = t }
        med = (cnt % 2 == 1) ? a[(cnt + 1) / 2] : (a[cnt / 2] + a[cnt / 2 + 1]) / 2;
        medof[h] = med;
        printf "G17 aggregate H=%d reps=%d median_of_medians_ns=%d commit_steps=%d commit_store_scans=%d\n", h, cnt, med, st[h], scan[h];
        if (first < 0) first = h;
        last = h;
    }
    if (last == first) { print "G17 RED: need at least two H values"; exit 1 }
    ratio = medof[last] / (medof[first] > 0 ? medof[first] : 1);
    printf "G17 aggregate ratio(H=%d / H=%d) = %.3f (limit %.2f)\n", last, first, ratio, limit;
    if (ratio > limit) { print "G17 RED: commit cost scales with store length"; exit 1 }
    print "G17 GREEN (wall-clock arm)"
}' "$WORK/kv.txt"
