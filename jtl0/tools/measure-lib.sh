#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# The shared measurement harness for the wall-clock gates (G41, G42; G17 predates it and
# keeps its own copy). Source it; do not run it.
#
# What it enforces, and why: at that build G41/G42 went red **un-pinned** at `loadavg` ~15
# (64 ns against a 60 ns ceiling, with the gate's own control arm inflated to 166 ns). The
# ceilings were not loosened; instead the ns arms moved here, where a number cannot be produced
# unless the box is fit to produce one. `tests/common/mod.rs` is the in-test twin: the same
# thresholds, checked from inside the process as well.
#
#   load_gate # refuses (exit 3) if loadavg(1) or PSI cpu is over threshold
#   run_pinned BIN ... # flock + systemd-run scope + taskset + timeout, one rep
#   aggregate_kv FILE KEY # median of medians over reps for `KEY=<int>` fields in KV lines
set -uo pipefail

MAX_LOAD1=${MAX_LOAD1:-16.0}
MAX_PSI_CPU=${MAX_PSI_CPU:-10.0}
CPUS=${CPUS:-8-15}
LOCK=${LOCK:-/tmp/bench.lock}
MEMMAX=${MEMMAX:-6G}
CPUQUOTA=${CPUQUOTA:-300%}
TMO=${TMO:-600}
REP=${REP:-3}

load_stamp() {
    printf 'LOAD[%s]=%s\n' "$1" "$(cut -d' ' -f1-3 /proc/loadavg)"
    for f in cpu memory io; do printf 'PSI_%s[%s]=%s\n' "$f" "$1" "$(tr '\n' ' ' < /proc/pressure/$f)"; done
}

# (a) refuse to publish unless load/PSI are below the stated threshold. A refusal exits 3, which
# a caller must not read as a green or as a red of the claim under test.
load_gate() {
    local tag=${1:-gate}
    local l1 psi_some
    l1=$(cut -d' ' -f1 /proc/loadavg)
    psi_some=$(awk '/^some /{for(i=1;i<=NF;i++) if ($i ~ /^avg10=/) { sub("avg10=","",$i); print $i; exit } }' /proc/pressure/cpu)
    load_stamp before
    awk -v l1="$l1" -v p="$psi_some" -v ml="$MAX_LOAD1" -v mp="$MAX_PSI_CPU" -v tag="$tag" '
        BEGIN {
            bad=0
            if (l1+0 > ml+0) { printf "REFUSED[%s]: loadavg(1)=%s > %s\n", tag, l1, ml; bad=1 }
            if (p+0  > mp+0) { printf "REFUSED[%s]: PSI cpu some avg10=%s%% > %s%%\n", tag, p, mp; bad=1 }
            exit bad
        }' || { echo "MEASURE REFUSED ($tag): not a green and not a red — re-run when the box is quieter (MAX_LOAD1=$MAX_LOAD1 MAX_PSI_CPU=$MAX_PSI_CPU)"; return 3; }
    echo "LOAD GATE PASS [$tag] loadavg(1)=$l1 psi_cpu_some_avg10=$psi_some cpus=$CPUS"
}

# (c) pin the CPU set, inside the usual containment, with a timeout per rep. The caller owns
# the bench lock (see g17-run.sh's re-exec idiom); this function never takes it itself.
run_pinned() {
    local RUN=()
    if command -v systemd-run >/dev/null; then
        RUN=(systemd-run --user --scope -p "MemoryMax=$MEMMAX" -p "CPUQuota=$CPUQUOTA")
    fi
    "${RUN[@]}" taskset -c "$CPUS" timeout "$TMO" "$@"
}

# (b) medians across reps. `KEY` is the KV field to aggregate; prints
# `AGG key=... reps=n median=... min=... max=...`.
aggregate_kv() {
    local file="$1" key="$2"
    grep -oE "(^| )${key}=[0-9]+" "$file" | awk -F= '{print $2}' | sort -n | awk -v key="$key" '
        { v[NR]=$1 }
        END {
            if (NR==0) { printf "AGG key=%s reps=0 median=NA\n", key; exit 1 }
            med = (NR%2) ? v[(NR+1)/2] : (v[NR/2]+v[NR/2+1])/2
            printf "AGG key=%s reps=%d median=%d min=%d max=%d\n", key, NR, med, v[1], v[NR]
        }'
}
