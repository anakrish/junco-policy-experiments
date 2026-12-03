#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# arm-count-check.sh - the suite's arm count is a gate, not a claim.
#
# What it protects: the number of arms this tree publishes. The check lists what the build
# actually contains and compares it to ARMS below, so the published suite size cannot
# silently drift from what the repo states - an arm added, dropped, renamed out of a target
# or left unbuilt reddens this instead of quietly changing the count a report quotes.
#
#   tools/arm-count-check.sh                                  # the full suite
#   CARGO_TARGET_DIR=/somewhere/fresh tools/arm-count-check.sh # same check, other target dir
#
# When the suite really did change, edit ARMS in this file in the same commit that changed it.
set -uo pipefail
cd "$(dirname "$0")/.."

# The published arm count: test names listed by every test target in this package.
ARMS=495

CARGO=${CARGO:-cargo}
# CARGO_TARGET_DIR is taken from the environment and never hardcoded here: a fresh target dir
# is a legitimate way to run the suite, and a pinned path would make this check report on a
# tree other than the one being committed.
LIST=$("$CARGO" test --release --offline -- --list 2>/dev/null)
rc=$?
if [ "$rc" -ne 0 ]; then
  echo "arm-count-check: NOT RUN - 'cargo test --release --offline -- --list' failed (rc=$rc); not a green and not a red." >&2
  exit 3
fi

found=$(printf '%s\n' "$LIST" | grep -cE ': test$')
if [ "$found" -ne "$ARMS" ]; then
  echo "arm-count-check: RED - the build lists $found arms, this tree states $ARMS." >&2
  echo "arm-count-check: if the suite genuinely changed, set ARMS=$found here in the same commit; if it did not, an arm is missing (dropped from a target, renamed away, or not built)." >&2
  exit 1
fi
echo "arm-count-check: ok - $found arms listed, matching the published count"
