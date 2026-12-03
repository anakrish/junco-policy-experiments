#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# GATE G9 — no-std discipline.
#
# Fails if any file under src/ names `std::` outside a `#[cfg(test)]` region. Comments
# do not count (they cannot introduce a dependency). This is the cheap early signal;
# gate G8 (`cargo build --no-default-features`) is the proof, because a *prelude* type
# (`String`, `Vec`) reached through `std` is caught by the build, not by grep.
#
#   tools/check-no-std.sh # green: no std:: in src/
#   echo $? # 0 green, 1 red (offenders listed)
set -u
cd "$(dirname "$0")/.."
out=$(awk '
  {
    raw = $0
    line = $0
    sub(/\/\/.*/, "", line)                       # strip comments
    if (test == 0 && line ~ /#\[[^]]*cfg\(test\)/) { test = 1; depth = 0; opened = 0 }
    if (!test && line ~ /(^|[^[:alnum:]_])std::/) printf "%s:%d: %s\n", FILENAME, FNR, raw
    if (test) {
      depth += gsub(/{/, "{", line) - gsub(/}/, "}", line)
      if (depth > 0) opened = 1
      if (opened && depth <= 0) test = 0
    }
  }
' src/*.rs)
if [ -n "$out" ]; then
  echo "G9 RED: std:: outside cfg(test) in src/:"
  printf '%s\n' "$out"
  exit 1
fi
echo "G9 green: no std:: path in src/ outside a cfg(test) region ($(ls src/*.rs | wc -l) files)"
