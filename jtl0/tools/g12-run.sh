#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# GATE G12 — the hostile-input corpus, wall-clock arms.
#
# Why a runner for a parse gate at all. G12's two **time** bars (`MAX_PARSE_MS` = 900 ms per case,
# `MAX_CORPUS_MS` = 4 000 ms for the corpus) were `assert!`s inside `cargo test`, i.e. the same
# load-sensitive shape that removed from G41/G42, from G41's kind probe and from
# G36's µs/key bar: under a whole-suite run 45 test binaries share the box, so a bar that is met in
# an empty process and missed in a busy one is a red that follows the box, not the fault. Gate G48
# (`g48_no_wall_clock_ceiling_lives_outside_the_pinned_runner`) now forbids that shape in the test
# corpus, so the two bars are asserted only under `JTL0_NS_ARMS=1`, which this script sets behind
# `load_gate` + `run_pinned` (`tools/measure-lib.sh`; exit 3 = NOT RUN, never a green and never a
# red). The ceiling values are **carried unchanged**, and this script re-grades the printed
# milliseconds itself so the grader is provably wired to the measurement.
#
# What stays in `cargo test`, asserted in every mode: the **allocation** ceilings
# (`MAX_ALLOC_PER_PARSE` = 20 000 allocs, `MAX_ALLOC_BYTES_PER_PARSE` = 32 MiB per parse), which are
# load-independent, now read against **per-thread** windows (`common::measure`) with
# `foreign_allocs` published next to them; the refusal payload shape (span addresses the offending
# token, line/col, `expected` names the cap, non-empty `note`); and the cap-binding table.
#
# How this arm is still seen red — two ways, neither by loosening a bar:
#
#   1. **the named control** (`CONTROL`, default `fault-span`): a broken span computation reddens
#      `g12_every_hostile_input_is_refused_within_the_caps` on the *content* of the reported span
#      deterministic, and required to be red here.
#   2. **ceiling liveness**: `MAX_CORPUS_MS=0 tools/g12-run.sh` goes RED on the printed number
#      (`G12 RED: corpus_ms = ... over 0`).
#
#   tools/g12-run.sh
#   MAX_LOAD1=8 REP=5 tools/g12-run.sh
#   MAX_CORPUS_MS=0 tools/g12-run.sh # ceiling-liveness red demonstration
set -uo pipefail
cd "$(dirname "$0")/.."
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/measure-lib.sh"
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$HOME/.cache/jtl0-target}

# The published bars, unchanged by the move (mirroring the consts in tests/g12_hostile.rs).
MAX_PARSE_MS=${MAX_PARSE_MS:-900}
MAX_CORPUS_MS=${MAX_CORPUS_MS:-4000}
# The allocation ceiling, also unchanged: it is load-independent, so it is asserted in `cargo test`
# too. Re-checked here against the per-thread tally so a published allocation number always has a
# grader behind it in both modes.
MAX_ALLOC_PER_PARSE=${MAX_ALLOC_PER_PARSE:-20000}
CONTROL=${CONTROL:-fault-span}

if [ -z "${G12_LOCKED:-}" ]; then
    export G12_LOCKED=1
    exec timeout 1200 flock "$LOCK" bash "$0" "$@"
fi

LOG=${LOG:-/tmp/jtl0-g12-run}; mkdir -p "$LOG"
load_gate g12 || { echo "G12 NOT RUN (measurement refused: not a green and not a red)"; exit 3; }

run_pinned_once() { # $1 = feature (may be empty), $2 = log prefix, $3 = rep number
    local feats=() attempt rc
    [ -n "${1:-}" ] && feats=(--features "$1")
    attempt=1
    while [ "$attempt" -le $((REP + 2)) ]; do
        JTL0_NS_ARMS=1 run_pinned cargo test --release --offline --test g12_hostile \
            ${feats[@]+"${feats[@]}"} -- --nocapture --test-threads=1 > "$2.$3.log" 2>&1
        rc=$?
        if grep -q '^test result:' "$2.$3.log"; then
            RUN_RC=$rc
            return 0
        fi
        if grep -q 'MEASURE REFUSED' "$2.$3.log"; then
            echo "G12 NOT RUN: the in-test publish gate refused ($(grep -m1 'MEASURE REFUSED' "$2.$3.log"))"
            return 3
        fi
        echo "G12 retry rep=$3 attempt=$attempt (no test result produced; rc=$rc) $(cut -d' ' -f1-3 /proc/loadavg)"
        attempt=$((attempt + 1))
    done
    echo "G12 RED: no test result after $((REP + 2)) pinned attempts (last rc=$rc)"
    return 1
}

rep=1
while [ "$rep" -le "$REP" ]; do
    run_pinned_once "" "$LOG/green" "$rep" || exit $?
    grep -h '^G12 tag=windows' "$LOG/green.$rep.log" > "$LOG/green.$rep.kv"
    if [ ! -s "$LOG/green.$rep.kv" ]; then
        echo "G12 RED: rep $rep ran but printed no window line — nothing to grade"
        exit 1
    fi
    rep=$((rep + 1))
done
cat "$LOG"/green.*.kv > "$LOG/green.kv"

run_pinned_once "$CONTROL" "$LOG/control" 1 || exit $?
CONTROL_RC=$RUN_RC

med() { grep -oE "(^| )$1=[0-9]+" "$2" | awk -F= '{print $2}' | sort -n | awk -v k="$1" '{v[NR]=$1} END { if (NR==0) {print "NA"; exit} m=(NR%2)?v[(NR+1)/2]:(v[NR/2]+v[NR/2+1])/2; printf "%d (n=%d, %d..%d)\n", m, NR, v[1], v[NR] }'; }
worst_allocs=$(med worst_allocs "$LOG/green.kv" | awk '{print $1}')
worst_ms=$(med worst_ms "$LOG/green.kv" | awk '{print $1}')
corpus_ms=$(med corpus_ms "$LOG/green.kv" | awk '{print $1}')
foreign=$(med foreign_allocs_total "$LOG/green.kv" | awk '{print $1}')
worst_live=$(med worst_live "$LOG/green.kv" | awk '{print $1}')

echo "G12 pinned medians over reps: worst parse=${worst_ms} ms, corpus=${corpus_ms} ms | worst_allocs=$worst_allocs per parse (per-thread window), worst_live=${worst_live} B, foreign_allocs_total=$foreign"
echo "G12 vs bars: worst parse $worst_ms ms (ceiling $MAX_PARSE_MS), corpus $corpus_ms ms (ceiling $MAX_CORPUS_MS), allocs per parse $worst_allocs (ceiling $MAX_ALLOC_PER_PARSE)"
load_stamp after

fails=0
chk() { # $1 label, $2 got, $3 limit, $4 mode (le|ge)
    awk -v g="$2" -v l="$3" -v m="$4" -v lbl="$1" 'BEGIN{ if (g=="NA"||g=="") {print "G12 RED: no sample for " lbl; exit 1}
        if (m=="le" && g+0>l+0) {printf "G12 RED: %s = %s over %s\n", lbl, g, l; exit 1}
        printf "G12 ok: %s = %s (%s %s)\n", lbl, g, (m=="le"?"<=":">="), l }' || fails=$((fails+1))
}
chk worst_parse_ms "$worst_ms" "$MAX_PARSE_MS" le
chk corpus_ms "$corpus_ms" "$MAX_CORPUS_MS" le
chk allocs_per_parse "$worst_allocs" "$MAX_ALLOC_PER_PARSE" le

if [ "${CONTROL_RC:-0}" -eq 0 ]; then
    echo "G12 RED: the control $CONTROL left g12_hostile GREEN — the span check stopped discriminating (fix the arm or the gate, never the ceiling)"
    fails=$((fails+1))
else
    echo "G12 ok: control $CONTROL is red in this same runner (test rc=$CONTROL_RC): $(grep -m1 -A1 'panicked at' "$LOG"/control.*.log | tr '\n' ' ' | cut -c1-220)"
fi

if [ "$fails" -eq 0 ]; then
    echo "G12 GREEN (wall-clock arms pinned; refusal-shape and allocation arm: cargo test --test g12_hostile)"
    exit 0
fi
echo "G12 RED: $fails ceiling(s) breached"; exit 1
