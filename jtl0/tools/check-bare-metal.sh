#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# GATE G8 — the bare-metal build is the no_std *proof*; G9 (grep) is only the early signal.
#
# Why this script exists: `cargo test` links `std`, so a missing `alloc` import in a new
# file (`String`, `vec!`) is invisible to the whole test suite AND invisible to
# tools/check-no-std.sh, which looks for `std::` paths, not for un-imported prelude types.
# Gate G8 (build with default features off, then build for a target with no std at all) is
# the only gate that sees it. shipped with three such sites and a green test suite.
#
#   tools/check-bare-metal.sh # green: both builds compile
#   echo $? # 0 green, 1 red (the failing build is shown)
set -u
cd "$(dirname "$0")/.."
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/jtl0-target}"

# was `if ! cargo build ... | tail -25; then fail=1; fi`, and that is a
# green gate that could not go red: the status of a pipeline is the status of its LAST command,
# so the value of `!` here was `tail`'s (always 0) and every cargo failure printed its error text
# and then reported G8 green. The build status is captured on its own line now, and the proof is
# the throwaway mutant in the precommit header: a `String` reached without an `alloc` import (or
# any std-only macro) reddens G8b.
run_build() {
  local label=$1 rc
  shift
  echo "$label"
  cargo "$@" 2>&1 | tail -25
  rc=${PIPESTATUS[0]}
  if [ "$rc" -ne 0 ]; then
    echo "G8: $label FAILED (cargo exit $rc)"
    return 1
  fi
  return 0
}
fail=0
run_build "G8a: cargo build --no-default-features" build --offline --no-default-features || fail=1
run_build "G8b: cargo build --no-default-features --target x86_64-unknown-none" build --offline --no-default-features --target x86_64-unknown-none || fail=1
if [ "$fail" = 1 ]; then
  echo "G8 RED: a no_std build failed (see above). A green test suite does NOT mean G8 is green."
  exit 1
fi
echo "G8 green: no-default-features and x86_64-unknown-none both build"
