#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

cargo fetch --locked
cargo build --locked --release --bins
cargo build --locked --release --features counters --bin count --target-dir target/counters
