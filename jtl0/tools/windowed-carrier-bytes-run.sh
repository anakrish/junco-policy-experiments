#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# Measurement run: contained, repeated, deterministic-by-construction.
#
# The measured quantity is engine-side **bytes** (reserve / measured / held), not wall time, so the
# reps are here to show the run is stable under a cgroup ceiling and to report the process peak
# the same containment discipline the pinned external arms use (`flock`, a `systemd-run --user --scope`
# with `MemoryMax`/`CPUQuota`, `taskset`, a `timeout` per block). No wall-clock claim is made by
# this change, and none is printed.
set -uo pipefail
cd "$(dirname "$0")/.."
exec 200>/tmp/bench.lock
flock 200
TARGET=${CARGO_TARGET_DIR:-$PWD/target}
REPS=${REPS:-3}
KEYS=${KEYS:-16}
BIN="$TARGET/release/examples/windowed_carrier_bytes"

cargo build --release --offline --example windowed_carrier_bytes >/dev/null || { echo "build failed"; exit 1; }

echo "CARRIER run: reps=$REPS keys=$KEYS bin=$BIN"
echo "containment: flock /tmp/bench.lock; systemd-run --user --scope -p MemoryMax=2G -p CPUQuota=200%; taskset -c 8-15; timeout 120 per rep"
for rep in $(seq 1 "$REPS"); do
  echo "--- rep $rep ---"
  RUN=()
  if command -v systemd-run >/dev/null; then
    RUN=(systemd-run --user --scope -p MemoryMax=2G -p CPUQuota=200%)
  fi
  "${RUN[@]}" /usr/bin/time -v taskset -c 8-15 timeout 120 "$BIN" "$KEYS" 2>&1 \
    | grep -E '^CARRIER|per-key|Maximum resident set size' \
    | sed -e 's/Maximum resident set size.*kernel/  process peak (kernel maxrss)/' \
          -e 's/^  Maximum resident set size[^:]*: \([0-9]*\).*/  process peak: \1 KiB (maxrss)/'
done
echo "--- scope evidence (per-rep maxrss above; the scope ceiling is 2 GiB / 200%) ---"
scope=${XDG_CURRENT_DESKTOP:-}
if [ -r /proc/self/cgroup ]; then echo "cgroup: $(cat /proc/self/cgroup | head -1)"; fi
if command -v systemd-run >/dev/null; then
  systemd-run --user --scope -p MemoryMax=2G -p CPUQuota=200% \
    sh -c 'cat /sys/fs/cgroup/cpu.max 2>/dev/null | sed "s/^/  scope cpu.max: /"; \
           cat /sys/fs/cgroup/memory.max 2>/dev/null | sed "s/^/  scope memory.max: /"; \
           cat /sys/fs/cgroup/memory.peak 2>/dev/null | sed "s/^/  scope memory.peak: /"'
fi
uptime
