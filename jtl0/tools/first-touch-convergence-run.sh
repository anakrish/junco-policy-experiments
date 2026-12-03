#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# GATE / measurement arm — first-touch convergence at 2^16, contained.
#
# Wall time never lives inside `cargo test`, and the same containment as G17/G23 applies: a
# lock, a cgroup scope with a memory and CPU ceiling, and a fixed core set. Numbers come only
# from a run of this script.
#
#   tools/first-touch-convergence-run.sh # 2^16, budgets 200 / 4096 / 100000
#   tools/first-touch-convergence-run.sh 65536 200,4096 # explicit history and budgets
set -u
cd "$(dirname "$0")/.."
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/jtl0-target}"
HIST="${1:-65536}"
BUDGETS="${2:-200,4096,100000}"
cargo build --offline --example first_touch_convergence 2>&1 | tail -3
flock /tmp/bench.lock systemd-run --user --scope -p MemoryMax=6G -p CPUQuota=300% \
  taskset -c 8-15 "$CARGO_TARGET_DIR/debug/examples/first_touch_convergence" "$HIST" "$BUDGETS"
