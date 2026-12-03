#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# precommit.sh - test EXACTLY the tree that is about to be committed.
#
# Why this exists: three commits quoted suite results
# that were not true of the committed tree, because the working tree had unstaged edits in it
# while the message described the staged content. The check is mechanical now: stash everything
# that is NOT staged, run the suite against the index, restore.
#
#   tools/precommit.sh # full suite on the staged tree
#   tools/precommit.sh g46 g57 # only those test binaries (the gates a commit touches)
#   tools/precommit.sh --skip-checks g46 # skip the standalone gates (see STANDALONE GATES)
#
# STANDALONE GATES (added : a selected `cargo test` run cannot see them, and
# skipping them is what once let two unexempted `unwrap()`s ship with a green suite):
#   check-panic-discipline.sh (G16, grep), check-no-std.sh (G9, grep),
#   check-bare-metal.sh (G8, the two no_std builds),
#   check-default-surface.sh (the reference-surface gate: a scratch consumer crate built with
#     this package's DEFAULT features must FAIL to name `oracle` / `gen` / `rng`, and the same
#     crate with `features = ["reference"]` must build).
#   check-caps-law-comment.sh (CAPS-LAW, a grep of tests/: a `usize::MAX` written into a `Caps`
#     literal must carry a comment naming the field it lifts (`Caps::<field>`) and the gate that
#     owns that law (`tests/<gate>`, and that gate must exist). No test target can see this: a
#     fixture that silently opens a published ceiling still answers correctly, so the suite stays
#     green while the arm quietly stops grading the ceiling it names.)
#   check-lib-warnings.sh (WARNINGS): `RUSTC_WRAPPER= RUSTFLAGS='-D warnings' cargo build
#     --release --lib` must succeed. A warning is only ever printed by a crate that is actually
#     recompiled, so a build-cache wrapper replays the object and hides the warning from every
#     later build; and no test target reports build warnings at all. The wrapper is therefore
#     disabled by the gate itself, not inherited.
# They run after arm-count-check, inside the stash window, so they see the SAME tree the tests
# saw. `cargo test` links `std` and never greps `src/`, so none of the three is implied by any
# test target: a commit that adds a prelude type without an `alloc` import, or an unexempted
# `unwrap()` on an input path, is invisible to every gate in tests/. The fourth is implied by no
# test target for the opposite reason: every test in this package is built WITH the `reference`
# feature (the package's self dev-dependency), so the suite sees `oracle` / `gen` / `rng` resolve
# no matter what the default surface exposes. Only a consumer build can decide, and only this
# script runs one on the tree being committed.
# `--skip-checks` (or PRECOMMIT_SKIP_CHECKS=1) is the deliberate escape for a single-gate run;
# it prints what was skipped, so a commit message cannot claim "precommit green" for a run that
# skipped the three checks that would have caught it.
# RED PROOF (each wired check shown able to redden this script, throwaway mutant staged, run,
# reverted; the mutant text is here so the next reader can re-run it rather than trust the claim):
#   G16  `fn throwaway_g16(&self) -> usize { self.entries.last().unwrap().arity() }` in src/store.rs
#        -> "G16 RED: unwrap/expect/panic/unreachable in src/ without a 'panic-ok:' exemption",
#           G9 green, G8 green, precommit rc=1.
#   G9   `#[cfg(feature = "std")] fn throwaway_g9() -> u8 { std::hint::black_box(0u8) }`
#        -> "G9 RED: std:: outside cfg(test) in src/", G16 green, G8 green (the cfg keeps the no_std
#           build clean, which is exactly the hole grep is for), precommit rc=1.
#   G8   `fn throwaway_g8() { if false { eprintln!("throwaway"); } }` - a std-only macro, no `std::`
#        path, so grep cannot see it
#        -> "G8 RED: a no_std build failed", G16 green, G9 green, precommit rc=1.
#   SURFACE  delete the `#[cfg(any(test, feature = "reference")))]` above `pub mod oracle;` in
#        src/lib.rs
#        -> "SURFACE RED: a default-feature consumer build resolved the reference surface",
#           G16 / G9 / G8 green and the whole test suite green, precommit rc=1.
#   CAPS-LAW a throwaway `tests/caps_law_red_probe.rs` with `max_keys_per_rule: usize::MAX,` in a
#        `Caps { .. }` literal and no comment above it, plus a second lift whose comment names
#        `tests/no_such_gate`
#        -> "CAPS-LAW RED: 2 lifted Caps literal(s) in tests/ with no law comment" (the second
#           named "names no existing gate (no_such_gate)"), G16 / G9 / G8 / SURFACE green and the
#           suite green, precommit rc=1; naming `Caps::max_keys_per_rule` and an existing gate
#           turns that lift green, and deleting the probe returns the check to green.
# G8 needed a fix to be able to do that: `if ! cargo build ... | tail -25` tests the status of
# `tail`, not of cargo, so G8 has been printing green since it was written and the throwaway_g8
# mutant passed it. tools/check-bare-metal.sh now captures ${PIPESTATUS[0]}; without that, wiring
# G8 into this script would have wired a gate that cannot fail.
#
# Safe by construction: the stash is popped on success, failure, and Ctrl-C. Refuses to run
# with nothing staged (that would test the shipped build and mislead the next commit message).
set -uo pipefail
cd "$(dirname "$0")/.."

SKIP_CHECKS=${PRECOMMIT_SKIP_CHECKS:-0}
SEL=()
for a in "$@"; do
  case "$a" in
    --skip-checks|-s) SKIP_CHECKS=1 ;;
    *) SEL+=("$a") ;;
  esac
done
if git diff --cached --quiet; then
  echo "precommit: nothing is staged - stage the change first (otherwise this tests HEAD, not the commit)." >&2
  exit 2
fi

# Only pop a stash THIS run created. An earlier version matched `git stash list -1 | grep precommit`,
# which happily popped a stale `precommit` stash left behind by a failed run - i.e. it injected someone
# else's work into the tree being tested. `refs/stash` is compared before and after the push instead.
STASH_BEFORE=$(git rev-parse -q --verify refs/stash || true)
STASHED=0
restore() {
  if [ "$STASHED" = 1 ]; then
    if ! git stash pop >/dev/null 2>&1; then
      echo "precommit: STASH POP CONFLICTED - your unstaged work is still in the stash (top of 'git stash list')." >&2
      echo "precommit: resolve with 'git stash pop' after fixing the conflict; the tree was left as the tests saw it." >&2
      STASHED=0
      exit 3
    fi
    STASHED=0
  fi
}
trap restore EXIT INT TERM

if ! git stash push --keep-index -u -m precommit >/dev/null 2>&1; then
  echo "precommit: could not stash unstaged work; refusing to run." >&2
  exit 3
fi
STASH_AFTER=$(git rev-parse -q --verify refs/stash || true)
if [ -n "$STASH_AFTER" ] && [ "$STASH_AFTER" != "$STASH_BEFORE" ]; then
  STASHED=1
fi

ARGS=(--release --no-fail-fast -q)
if [ ${#SEL[@]} -gt 0 ]; then
  for t in "${SEL[@]}"; do
    # Accept the short gate name (g46) and resolve it to the test target (g46_*).
    if [ -f "tests/$t.rs" ]; then
      ARGS+=(--test "$t")
    else
      matches=($(ls tests/ 2>/dev/null | sed 's/\.rs$//' | grep "^${t}_" || true))
      if [ ${#matches[@]} -eq 0 ]; then
        echo "precommit: no test target matches '$t' (looked for tests/$t.rs and tests/${t}_*.rs)." >&2
        exit 2
      fi
      for m in "${matches[@]}"; do ARGS+=(--test "$m"); done
    fi
  done
fi

systemd-run --user --scope -p MemoryMax=6G -p CPUQuota=300% taskset -c 8-15 nice -n 19 \
  timeout 1500 cargo test "${ARGS[@]}"
rc=$?

# The published arm count is a gate, not a claim. It runs against the same staged tree, and it
# always lists the WHOLE suite (so a `precommit g46` run still builds every test target once) -
# otherwise a selected run would compare a partial list against the published number.
./tools/arm-count-check.sh
arm_rc=$?
if [ "$arm_rc" -ne 0 ] && [ "$rc" -eq 0 ]; then rc=$arm_rc; fi

# The three standalone gates, against the same staged tree (still inside the stash window).
# Each is wrapped in `timeout` because G8 runs two cargo builds and a hung build must not turn
# "precommit green" into a wait: a timed-out check is a red check (exit 124 is reported as such).
# CARGO_TARGET_DIR is honoured (inherited) so the no_std builds land where the caller pointed
# the build, not in a surprise directory.
run_check() {
  # $1 = the gate name to print, rest = the command. Output is shown, not swallowed: a red
  # standalone check must name its offenders in the same place the suite results are printed.
  local name=$1 rc
  shift
  "$@"
  rc=$?
  if [ "$rc" -eq 0 ]; then
    echo "precommit: $name GREEN"
  elif [ "$rc" -eq 124 ]; then
    echo "precommit: $name RED - timed out"
    if [ "$rc_check" -eq 0 ]; then rc_check=$rc; fi
  else
    echo "precommit: $name RED (exit $rc)"
    if [ "$rc_check" -eq 0 ]; then rc_check=$rc; fi
  fi
}
rc_check=0
if [ "$SKIP_CHECKS" = 1 ]; then
  echo "precommit: CHECKS SKIPPED (--skip-checks): G16 panic-discipline, G9 no-std grep, G8 bare-metal builds, the default-surface consumer builds, CAPS-LAW."
  echo "precommit: a run with checks skipped does NOT show the staged tree to be panic-clean or no_std-clean."
else
  run_check "G16 check-panic-discipline" timeout 60 ./tools/check-panic-discipline.sh
  run_check "G9  check-no-std" timeout 60 ./tools/check-no-std.sh
  # G8 is two cargo builds; CARGO_TARGET_DIR is inherited, so it lands where the caller pointed
  # the rest of the run (check-bare-metal.sh honours an exported value).
  run_check "G8  check-bare-metal" timeout 900 ./tools/check-bare-metal.sh
  # The reference-surface gate builds two scratch consumer crates against this package; like the
  # other cargo-running checks it honours an exported CARGO_TARGET_DIR.
  run_check "SURFACE check-default-surface" timeout 900 ./tools/check-default-surface.sh
  # The Caps-literal law-comment grep: cheap, and invisible to every test target for the same
  # reason the greps are - a fixture that opens a published ceiling without saying so still
  # answers correctly, so the suite cannot tell a pinned ceiling from an opened one.
  run_check "CAPSLAW check-caps-law-comment" timeout 60 ./tools/check-caps-law-comment.sh
  # The lib must compile with zero warnings, with the build cache disabled. A commit once claimed
  # "the only warning in the crate" while a clean build carried three: cargo replays a cached
  # compile without re-emitting its warnings, so every wrapper-served build looked clean, and no
  # gate looked at build output at all.
  run_check "WARNINGS check-lib-warnings" timeout 900 ./tools/check-lib-warnings.sh
fi
if [ "$rc_check" -ne 0 ] && [ "$rc" -eq 0 ]; then rc=$rc_check; fi
restore

# Count what actually ran, so the commit message can quote numbers that came from this tree.
echo "precommit: rc=$rc against the staged tree at $(git rev-parse --short HEAD) (+ index)"
exit $rc
