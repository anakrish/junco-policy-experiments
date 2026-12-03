#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# GATE — the default public surface carries no reference evaluator, no corpus generator, no PRNG.
#
# Why this script exists: `oracle`, `gen` and `rng` are test tooling. `oracle::lang` enumerates
# every `Seq` split and every `Star` factorization of the whole retained store with no meter, no
# budget and no depth cap — a nested-`Star` policy the engine answers in about a microsecond costs
# the oracle seconds per ask — and `gen` fabricates policies and stores from a seed. A host that
# loads untrusted policy text must not be able to reach either by name, so the modules sit behind
# `cfg(any(test, feature = "reference"))` in src/lib.rs.
#
# No test target can prove that: every test in this package is built with the feature on (the
# package's self dev-dependency requests it), so from inside the suite all three names always
# resolve. What proves it is a **consumer** build with the default feature set, which is what this
# script builds: a scratch crate that path-depends on this package and names all three.
#
#   tools/check-default-surface.sh
#   echo $?   # 0 green, 1 red, 2/3 could not run
#
# GREEN means both halves hold:
#   * the default-feature consumer build FAILS, and the failure names at least one of the three;
#   * the same consumer with `features = ["reference"]` BUILDS, so the first half cannot be
#     green because the scratch crate is broken, the path dep is wrong, or the source does not
#     name the modules at all.
#
# RED PROOF (throwaway mutant, run, reverted — re-runnable by anyone):
#   drop the `#[cfg(any(test, feature = "reference"))]` above `pub mod oracle;` in src/lib.rs
#     -> "SURFACE RED: a default-feature consumer build resolved the reference surface",
#        exit 1, while every test target and both no_std builds stay green.
#   drop the `features = ["reference"]` from the self dev-dependency in Cargo.toml
#     -> the positive half fails instead: "SURFACE RED - the `reference` build did not compile".
set -u
cd "$(dirname "$0")/.."
REPO=$(pwd -P)
CARGO=${CARGO:-cargo}
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/jtl0-target}"

WORK=$(mktemp -d) || { echo "SURFACE: NOT RUN - mktemp failed"; exit 3; }
trap 'rm -rf "$WORK"' EXIT

# One consumer source, two manifests: the same code with and without the feature. Naming all
# three modules in one file means one `cargo build` decides the whole gate.
CONSUMER='
fn main() {
    let cases = jtl0::gen::corpus(0x2026_1125_5EED, 4);
    let mut rng = jtl0::rng::Rng::new(0x2026_1125_5EED);
    let case = &cases[0];
    let rule = &case.policy.rules[case.rule_idx];
    let v = jtl0::oracle::decide(&case.policy, rule, &case.history, &case.candidate);
    println!("{v:?} {}", rng.below(case.history.len()));
}
'

mk_consumer() {                      # $1 = directory, $2 = feature list ("" for the default set)
  local dir=$1 feats=$2
  mkdir -p "$dir/src" || return 3
  printf '%s' "$CONSUMER" > "$dir/src/main.rs" || return 3
  {
    printf '[package]\nname = "surface_probe"\nversion = "0.0.0"\nedition = "2021"\npublish = false\n\n'
    printf '[dependencies]\njtl0 = { path = "%s"' "$REPO"
    if [ -n "$feats" ]; then printf ', features = [%s]' "$feats"; fi
    printf ' }\n\n[workspace]\n'
  } > "$dir/Cargo.toml" || return 3
}

build() {                            # $1 = directory; logs cargo, returns cargo status
  local dir=$1 log=$2 rc
  ( cd "$dir" && "$CARGO" build --offline --quiet ) > "$log" 2>&1
  rc=$?
  tail -30 "$log"
  return $rc
}

mk_consumer "$WORK/default" "" || { echo "SURFACE: NOT RUN - could not write the default-feature consumer"; exit 3; }
mk_consumer "$WORK/reference" '"reference"' || { echo "SURFACE: NOT RUN - could not write the reference consumer"; exit 3; }

echo "check-default-surface: consumer build, default features (must FAIL)"
build "$WORK/default" "$WORK/default.log"; default_rc=$?

echo "check-default-surface: consumer build, features = \"reference\" (must BUILD)"
if ! build "$WORK/reference" "$WORK/reference.log" > /dev/null; then
  tail -30 "$WORK/reference.log"
  echo "SURFACE RED - the SAME consumer with features = [\"reference\"] did not compile, so the"
  echo "SURFACE RED 1/2 result above proves nothing about the surface: the probe itself is broken."
  exit 1
fi
echo "  reference build: ok (the three names do resolve when the feature is asked for)"

if [ "$default_rc" -eq 0 ]; then
  echo "SURFACE RED: a default-feature consumer build resolved the reference surface."
  echo "SURFACE RED: oracle / gen / rng are reachable from the default public API - the cfg in"
  echo "SURFACE RED: src/lib.rs (or the feature declaration in Cargo.toml) came off."
  exit 1
fi
# The failure has to be ABOUT each of the three names: a build that fails for an unrelated reason
# would look like a closed surface, and a build that fails on two of the three would hide the one
# that came loose. So each name is counted separately in the error list.
if [ "$default_rc" -eq 0 ]; then
  echo "SURFACE RED: a default-feature consumer build resolved the reference surface."
  echo "SURFACE RED: oracle / gen / rng are reachable from the default public API - the cfg in"
  echo "SURFACE RED: src/lib.rs (or the feature declaration in Cargo.toml) came off."
  exit 1
fi
named=0
for name in gen rng oracle; do
  hits=$(grep -E 'error\[E04' "$WORK/default.log" | grep -cE "\b${name}\b")
  if [ "$hits" -eq 0 ]; then
    echo "SURFACE RED: the default-feature build never failed on '$name' - either it is reachable"
    echo "SURFACE RED: from the default API, or the probe stopped naming it (both are a red)."
  else
    echo "  default build: '$name' unresolved in $hits diagnostic(s)"
    named=$((named+1))
  fi
done
if [ "$named" -ne 3 ]; then
  exit 1
fi
echo "check-default-surface: green - the default surface exposes no oracle, no gen, no rng (all three unresolved in the consumer build; the feature-on build compiles)"
