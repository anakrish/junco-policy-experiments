#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# GATE G16 — panic discipline: no `unwrap(`/`expect(`/`panic!`/`unreachable!` on a
# user-input path in `src/`, unless the line carries a written exemption.
#
# The front end takes *attacker-controlled* text, and the design rule
# (the design note
# `panic!` on that path is a denial of service in any host that embeds this kernel, and it
# is invisible to the type system. So the rule is checked, not promised.
#
# Every exemption is a `// panic-ok: <reason>` on the offending line, and the reason must
# be non-empty: it says which invariant is being asserted and why it is not user input.
# Grepping is the tripwire (a call split across lines can hide from it); G12 is the proof
# for the input path, because every hostile input there must come back as an `Err`.
#
#   tools/check-panic-discipline.sh # green: exit 0
#   echo $? # 1 = offenders listed below
set -u
cd "$(dirname "$0")/.."

offenders=$(
  grep -nE '(^|[^[:alnum:]_])(unwrap|expect)\(|(^|[^[:alnum:]_])(panic|unreachable)!' src/*.rs \
  | grep -v 'panic-ok:' || true
)

# An exemption with no reason is not an exemption.
lazy=$(
  grep -nE 'panic-ok:\s*$' src/*.rs || true
)

if [ -n "$offenders" ]; then
  echo "G16 RED: unwrap/expect/panic/unreachable in src/ without a 'panic-ok:' exemption:"
  printf '%s\n' "$offenders"
  exit 1
fi
if [ -n "$lazy" ]; then
  echo "G16 RED: 'panic-ok:' with no reason (an unnamed exemption is a hole, not a boundary):"
  printf '%s\n' "$lazy"
  exit 1
fi

total=$(grep -cE '(^|[^[:alnum:]_])(unwrap|expect)\(|(^|[^[:alnum:]_])(panic|unreachable)!' src/*.rs | awk -F: '{s+=$2} END {print s+0}')
files=$(ls src/*.rs | wc -l)
echo "G16 green: 0 unexempted panic sites in src/ ($files files; $total sites, each carrying a written 'panic-ok:' reason)"
