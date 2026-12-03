#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# check-lib-warnings.sh — the library must build with ZERO warnings, without a build cache.
#
# Why this exists: an earlier commit asserted "the only warning in the crate" and that was
# false. A clean build emitted three: an unused `rule` in `admit::rate_for` (whose comment
# claimed the rate was per-rule when the language has no per-rule rate), a dead
# `state::count_saturated`, and `store::assert_kind_packing` — a packing assertion that was
# declared `const fn` and never called, so it checked nothing.
#
# Two reasons none of that was visible:
#   1. cargo only emits warnings for a crate it actually recompiles. With `RUSTC_WRAPPER=sccache`
#      in play, a cached compile replays the object and **re-emits nothing**, so every build
#      after the first looked clean. Any gate that runs through the wrapper is blind to warnings.
#   2. no gate looked at build output at all: `cargo test` compiles the lib once and reports
#      test results, so a crate can carry warnings forever while the suite stays green.
#
# So the gate pins both sides: `RUSTC_WRAPPER=` (no wrapper, no replayed cache) and
# `RUSTFLAGS="-D warnings"` (a warning is a build failure). The lib only — `tests/` and
# `examples/` are compiled by the suite with their own lint budget.
#
# RED PROOF (this check must be able to fail, and has been shown to): put
# `let unused_warning_probe = 1u8;` inside any lib function, run this script, and it reports the
# build failure; delete the line and it goes green again. The `const _: () =
# assert_kind_packing();` call added alongside this gate is a second, independent red path:
# change the record size and the build stops.
set -uo pipefail
cd "$(dirname "$0")/.."

out=$(mktemp)
trap 'rm -f "$out"' EXIT

RUSTC_WRAPPER= RUSTFLAGS="-D warnings" CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-2}" \
  cargo build --release --lib >"$out" 2>&1
rc=$?

warn=$(grep -c "^warning" "$out" || true)
if [ "$rc" -ne 0 ]; then
  echo "check-lib-warnings: RED - the lib does not build clean under -D warnings (rc=$rc)"
  grep -E "^(warning|error)" -A3 "$out" | head -40
  exit 1
fi
if [ "$warn" -ne 0 ]; then
  echo "check-lib-warnings: RED - build succeeded but emitted $warn warning line(s)"
  grep -E "^warning" -A3 "$out" | head -40
  exit 1
fi
echo "check-lib-warnings: green - the lib builds with RUSTC_WRAPPER= and RUSTFLAGS='-D warnings', 0 warnings"
