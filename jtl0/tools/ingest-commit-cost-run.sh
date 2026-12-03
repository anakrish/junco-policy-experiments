#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# Measurement run — the ingest path and the eager commit decomposition, contained.
#
# Same containment as tools/windowed-carrier-bytes-run.sh and the pinned external arms: one benchmark at a time
# (`flock /tmp/bench.lock`), a `systemd-run --user --scope` with MemoryMax/CPUQuota, `taskset`
# to the bench core set, a `timeout` per block, and the process peak printed per rep. Wall time
# is the subject here, so the reps matter: the artifact publishes medians and the min..max
# spread across reps, never a single number.
#
#   tools/ingest-commit-cost-run.sh # 3 reps
#   REPS=5 tools/ingest-commit-cost-run.sh
set -uo pipefail
cd "$(dirname "$0")/.."
exec 200>/tmp/bench.lock
flock 200
TARGET=${CARGO_TARGET_DIR:-$PWD/target}
REPS=${REPS:-3}
CPUS=${CPUS:-8-15}
MEMMAX=${MEMMAX:-6G}
CPUQUOTA=${CPUQUOTA:-300%}
TMO=${TMO:-240}
BIN="$TARGET/release/examples/ingest_commit_cost"

cargo build --release --offline --example ingest_commit_cost >/dev/null || { echo "build failed"; exit 1; }

echo "COST run: reps=$REPS bin=$BIN"
echo "containment: flock /tmp/bench.lock; systemd-run --user --scope -p MemoryMax=$MEMMAX -p CPUQuota=$CPUQUOTA; taskset -c $CPUS; timeout $TMO per rep"
for f in cpu memory io; do printf 'PSI_%s[before]=%s\n' "$f" "$(tr '\n' ' ' < /proc/pressure/$f)"; done
echo "LOAD[before]=$(cut -d' ' -f1-3 /proc/loadavg)"
for rep in $(seq 1 "$REPS"); do
  echo "--- rep $rep ---"
  RUN=()
  if command -v systemd-run >/dev/null; then
    RUN=(systemd-run --user --scope -p "MemoryMax=$MEMMAX" -p "CPUQuota=$CPUQUOTA")
  fi
  "${RUN[@]}" /usr/bin/time -v taskset -c "$CPUS" timeout "$TMO" "$BIN" 2>&1 \
    | grep -E '^COST|Maximum resident set size' \
    | sed -e 's/Maximum resident set size.*kernel/  process_peak_kib/'
  echo "rep=$rep exit=$?"
done
for f in cpu memory io; do printf 'PSI_%s[after]=%s\n' "$f" "$(tr '\n' ' ' < /proc/pressure/$f)"; done
echo "LOAD[after]=$(cut -d' ' -f1-3 /proc/loadavg)"
