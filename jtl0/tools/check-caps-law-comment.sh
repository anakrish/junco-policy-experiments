#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# CAPS-LAW — a `usize::MAX` written into a `Caps` literal in `tests/` must say which law it is
# stepping outside of, and which gate owns that law.
#
# Why this exists: `Caps` is the published contract — every field is a ceiling the engine promises
# an operator it will enforce. A test that sets one of those fields to `usize::MAX` is no longer
# testing that ceiling; it is declaring "this fixture has no opinion about this law" so that the
# fixture can test a different one. Done silently that is how a fixture starts grading the wrong
# refusal: the reader of a green test cannot tell whether the arm pinned the ceiling it names or a
# different ceiling that happened to be open. Three fixtures already carry the discipline by hand
# (`tests/fault_cold_build_span.rs`, `tests/fault_key_content_uncapped.rs`,
# `tests/g50_eager_capacity_honesty.rs`); this check makes the pattern a rule instead of a habit.
#
# THE MARKER (taken from those three fixtures, so the check enforces what the suite already does):
# a line that assigns `usize::MAX` to a field of a `Caps { .. }` literal must be preceded — as
# comment lines directly above it, or a trailing comment on the same line — by a block that names
#   1. the field it lifts, written as a path: `Caps::<field>` (e.g. `Caps::max_commit_steps_per_event`), and
#   2. the gate that owns that law, written as `tests/<gate>` (e.g. `tests/fault_feed_fanout`),
#      and that gate file must exist - a pointer to a gate that is not in the suite is not a law.
#
# Out of scope on purpose: `usize::MAX` that is not a `Caps` field value — a call argument
# (`run(&["a"], 1, CAP, usize::MAX)` in `tests/fault_feed_fanout.rs`), a half-open ladder value
# (`caps(rules, kinds, usize::MAX / 2)` in `tests/fault_kind_plan_uncounted.rs`), a step budget
# (`Steps::new(usize::MAX)` in `tests/state_commit_paths.rs`), or a `usize::MAX` used as a "no
# measurement yet" sentinel (`tests/g57_window_posture.rs`). Those are not a published ceiling being
# opened, and a grep that flags them trains people to ignore the check. This is a line-based
# tripwire: it reads the shape of the literal, not the type. A `Caps` literal written entirely on
# one line whose law comment sits further than 60 lines above its opener can hide from it — the
# comment must be adjacent, which is the same limitation every grep gate here has.
#
#   tools/check-caps-law-comment.sh          # green: exit 0, lifts listed
#   echo $?                                  # 1 = violations listed
#
# RED PROOF (a throwaway fixture staged in tests/, run, reverted):
#   tests/caps_law_red_probe.rs with
#       fn caps() -> Caps { Caps { max_keys_per_rule: usize::MAX, ..Caps::default() } }
#   -> "CAPS-LAW RED: 1 lifted Caps literal(s) in tests/ with no law comment", rc=1.
#   Adding `// ... Caps::max_keys_per_rule ... gate tests/fault_feed_fanout` above the field turns
#   it green; pointing the gate at `tests/no_such_gate` reddens it again ("names no existing gate").
set -u
cd "$(dirname "$0")/.."

out=$(
  awk '
    # Record the comment block immediately above the current line, and catch a field lift on the
    # current line (a trailing same-line comment counts as part of the block).
    function flush_block() { blk = ""; nblk = 0 }

    function law_ok(field, block,   capsref, gateref, g, f, rc) {
        capsref = "Caps::" field
        if (index(block, capsref) == 0) return 0
        gateref = "tests/"
        g = ""
        if (match(block, /tests\/[a-z0-9_]+/)) {
            g = substr(block, RSTART + 6, RLENGTH - 6)
        }
        if (g == "") return 0
        # The named gate must exist: a law comment pointing at a gate that is not in the suite is
        # a pointer to nothing.
        f = "tests/" g ".rs"
        rc = (getline < f)
        close(f)
        if (rc <= 0) { missing_gate = g; return 2 }
        return 1
    }

    FNR == 1 { flush_block(); opener = ""; opener_line = 0 }

    # A Caps literal opener, remembered until the literal closes or another opener supersedes it.
    /(^|[^[:alnum:]_])Caps[[:space:]]*\{/ { opener = "Caps"; opener_line = FNR }
    /^[[:space:]]*\}[[:space:]]*(,[[:space:]]*)?[);]?[[:space:]]*(\/\/.*)?$/ { opener = "" }

    {
        line = $0
        code = line
        sub(/\/\/.*/, "", code)               # the code half, for the lift test
        cmt = ""
        if (match(line, /\/\/.*/)) cmt = substr(line, RSTART)

        if (opener == "Caps" && FNR - opener_line <= 60 &&
            match(code, /(^|[^[:alnum:]_])[a-z_][a-z0-9_]*:[[:space:]]*usize::MAX[[:space:]]*,?[[:space:]]*$/)) {
            whole = substr(code, RSTART, RLENGTH)
            f = whole
            sub(/:.*/, "", f); sub(/^[^a-z_]/, "", f)
            block = blk
            if (cmt != "") block = block "\n" cmt
            verdict = law_ok(f, block)
            lifts++
            if (verdict != 1) {
                bad++
                why = (verdict == 2) ? "names no existing gate (" missing_gate ")" \
                     : "no comment naming Caps::" f " and tests/<owning gate>"
                printf "RED %s:%d  %s: usize::MAX  ->  %s\n", FILENAME, FNR, f, why
            } else {
                printf "OK %s:%d  %s: usize::MAX  ->  Caps::%s, law owned by tests/%s\n", \
                    FILENAME, FNR, f, f, gate_of(block)
            }
        }

        if (line ~ /^[[:space:]]*\/\//) { blk = blk (nblk++ ? "\n" : "") line }
        else if (line !~ /^[[:space:]]*$/) { flush_block() }
    }

    function gate_of(block,   g) {
        if (match(block, /tests\/[a-z0-9_]+/)) g = substr(block, RSTART + 6, RLENGTH - 6)
        return g
    }

    END { printf "COUNTS %d %d\n", lifts, bad }
  ' tests/*.rs
)

printf '%s\n' "$out" | grep -v '^COUNTS ' || true
counts=$(printf '%s\n' "$out" | grep '^COUNTS ' | head -1)
lifts=${counts#COUNTS }
lifts=${lifts%% *}
bad=${counts##* }

total=$(grep -c 'usize::MAX' tests/*.rs 2>/dev/null | awk -F: '{ s += $2 } END { print s + 0 }')

if [ "${bad:-0}" != 0 ]; then
  echo "CAPS-LAW RED: $bad lifted Caps literal(s) in tests/ with no law comment (of $lifts total)."
  echo "CAPS-LAW: a lifted ceiling must name the field (\`Caps::<field>\`) and the gate that owns"
  echo "          the law (\`tests/<gate>\`, and that gate must exist). See the three fixtures this"
  echo "          check copies: tests/fault_cold_build_span.rs, tests/fault_key_content_uncapped.rs,"
  echo "          tests/g50_eager_capacity_honesty.rs."
  exit 1
fi

echo "CAPS-LAW GREEN: $lifts lifted Caps literal(s) in tests/, each naming the field it lifts and"
echo "                the gate that owns the lifted law; $total \`usize::MAX\` mention(s) in tests/ checked."
exit 0
