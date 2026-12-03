#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# GATES G57 / G63 — the keyed **hot-ask wall clock**, as a pinned measurement arm.
#
# Why these two legs live here. `tests/g57_window_posture.rs`
# (`a_hot_resident_key_is_not_rebuilt_every_decide`) and `tests/g63_hot_ask_constant_work.rs`
# (`a_hot_keyed_ask_pays_the_same_work_after_every_retention`) each asserted a nanosecond ceiling
# inside `cargo test`. A wall-clock ceiling in a shared, unpinned process measures the box: the same
# ladder reads ~310 ns p50 quiet and 400+ ns under load, and a fault arm that only moves verdicts can
# collect a red there that is not its own. So the ceilings moved here, behind the load gate and a
# pinned CPU set, exactly the way G33/G41/G42 already work
#
#   * the **ceilings and their constants are unchanged** — G57: the median ask may not exceed the
#     count-posture median by more than `x 2.0 + 150 ns`; G63: the slowest cell's median may not
#     exceed `3 000 ns`, nor the fastest cell's by more than `x 2.0`. They are named constants in the
#     two test files (`HOT_RESIDENT_P50_FACTOR` / `_SLACK_NS`, `HOT_ASK_P50_CEILING_NS` /
#     `HOT_ASK_SPREAD_FACTOR`) and re-graded here from the printed numbers, so the grader is
#     provably wired rather than assumed;
#   * the in-tree assertion runs only under `JTL0_NS_ARMS=1`, which **only this script sets**; the
#     publish gate in `tests/common/mod.rs` refuses (loudly, exit-path 3) if a caller sets the
#     variable without pinning the CPU set or while the box is loaded;
#   * what stays in `cargo test` is every load-independent leg — charged steps per decide,
#     `rebuild_events == 0`, positions examined per ask, the carrier carry across retention,
#     `keys_live == 1`, answer kinds — plus the ns **observation**, printed with a line that says the
#     leg did not run.
#
# Distribution, not a mean: each arm reports **p50 / p99 / p999** of the individual ask
# (G57 times each of its 400 steady-state asks, G63 each of its 640 ladder asks), and this runner
# publishes the median of those percentiles over `REP` reps. At 400/640 samples the p999 slot is the
# highest sample rather than an interpolated tail estimate, and both the arms and this file say so.
#
#   tools/keyed-ask-ns-run.sh                             # 5 reps (the floor), load-gated, pinned
#   MAX_LOAD1=8 REP=9 tools/keyed-ask-ns-run.sh           # refuse on a busier box, more reps
#   HOT_ASK_P50_CEILING_NS=1 tools/keyed-ask-ns-run.sh    # grader liveness: must print G63 RED
#   HOT_RESIDENT_P50_FACTOR=0.1 tools/keyed-ask-ns-run.sh # grader liveness: must print G57 RED
#
# A refusal is not a green. If the load gate, the PSI reading or the in-process publish gate refuses,
# this prints `NS LEGS DID NOT RUN` and exits 3: the suite arms still printed their ns as
# observations, and nothing about the ceiling was decided either way.
#
# **Run this file directly.** It takes `flock /tmp/bench.lock` itself (the g17/g33/g41 idiom), so
# wrapping it in an outer `flock` on the same path is a self-deadlock against its own lock; an
# `sccache` daemon that inherited the lock fd from an earlier build does the same. `SCCACHE_DISABLE=1`
# keeps the compiler out of the contained run as well.
set -uo pipefail
cd "$(dirname "$0")/.."
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/measure-lib.sh"
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$HOME/.cache/jtl0-target}

# The ceilings, mirrored from the two test files by name so a reader can diff them against the
# constants the in-tree leg asserts (`grep -n HOT_RESIDENT_P50 tests/g57_window_posture.rs`).
HOT_RESIDENT_P50_FACTOR=${HOT_RESIDENT_P50_FACTOR:-2.0}
HOT_RESIDENT_P50_SLACK_NS=${HOT_RESIDENT_P50_SLACK_NS:-150}
HOT_ASK_P50_CEILING_NS=${HOT_ASK_P50_CEILING_NS:-3000}
HOT_ASK_SPREAD_FACTOR=${HOT_ASK_SPREAD_FACTOR:-2.0}

G57_BIN=g57_window_posture
G57_ARM=a_hot_resident_key_is_not_rebuilt_every_decide
G63_BIN=g63_hot_ask_constant_work
G63_ARM=a_hot_keyed_ask_pays_the_same_work_after_every_retention
WS="32 128 512 1024"

REP=${REP:-5}
if [ "$REP" -lt 5 ]; then
    echo "REP=$REP raised to 5: p99 over fewer than 5 reps of 400/640 asks is not a distribution"
    REP=5
fi

# The isolated core set. If the kernel declares one, pin to it and name it; on a box that declares
# none, say so and fall back to the bench set every other pinned runner uses — never pretend the
# isolation exists. Set after the lock re-exec below so the line is printed once, by the process that
# is actually pinned.
ISO=$(tr -d '\n' < /sys/devices/system/cpu/isolated 2>/dev/null || true)
if [ -n "$ISO" ]; then
    CPUS="$ISO"
fi

if [ -z "${KEYED_NS_LOCKED:-}" ]; then
    export KEYED_NS_LOCKED=1
    exec timeout 1800 flock "$LOCK" bash "$0" "$@"
fi
if [ -n "$ISO" ]; then
    echo "isolated core set: $ISO (from /sys/devices/system/cpu/isolated)"
else
    echo "isolated core set: none declared (/sys/devices/system/cpu/isolated empty) — pinning the bench set $CPUS"
fi

LOG=${LOG:-/tmp/jtl0-keyed-ask-ns-run}
mkdir -p "$LOG"
load_gate keyed-ask-ns || {
    echo "KEYED-ASK NS LEGS DID NOT RUN (measurement refused: not a green and not a red) — the G57/G63 suite arms printed their p50/p99/p999 as observations only this run"
    exit 3
}

refused() { # $1 = log
    if grep -q 'MEASURE REFUSED' "$1"; then
        echo "KEYED-ASK NS LEGS DID NOT RUN: the in-process publish gate refused — $(grep -m1 'MEASURE REFUSED' "$1")"
        exit 3
    fi
}

# Reps and retries. A published measurement is counted whether or not its own assertion passed; a
# rep that publishes nothing is retried. A rep whose in-tree ceiling assertion fires is **printed
# with its numbers and counted**, and the run goes RED if that happens more than `RETRY_BUDGET` times
# — the same bounded, logged retry discipline `tools/measure-lib.sh` and `common::arm` use, and the
# reason a single descheduled rep (measured: one ladder cell at 620 ns against 310 ns everywhere else,
# at loadavg 16 on a 32-CPU box) cannot flap the gate while a systematic breach cannot hide.
RETRY_BUDGET=${RETRY_BUDGET:-2}
attempt=1
got57=0
got63=0
red57=0
red63=0
while [ "$attempt" -le $((REP + RETRY_BUDGET)) ]; do
    if [ "$got57" -lt "$REP" ]; then
        JTL0_NS_ARMS=1 run_pinned cargo test --release --offline --test "$G57_BIN" -- \
            --nocapture --test-threads 1 --exact "$G57_ARM" > "$LOG/g57.$attempt.log" 2>&1
        rc=$?
        refused "$LOG/g57.$attempt.log"
        if grep -q 'NS LEG ASSERTED' "$LOG/g57.$attempt.log"; then
            got57=$((got57 + 1))
            if [ "$rc" -ne 0 ]; then
                red57=$((red57 + 1))
                echo "G57 attempt=$attempt CEILING FAILED rc=$rc $(grep -m1 -oE 'cell_p50=[0-9]+ cell_p99=[0-9]+ cell_p999=[0-9]+ base_p50=[0-9]+ ceiling_p50=[0-9]+' "$LOG/g57.$attempt.log") $(cut -d' ' -f1-3 /proc/loadavg) log=$LOG/g57.$attempt.log"
            fi
        else
            echo "G57 retry attempt=$attempt (no published measurement, rc=$rc) $(cut -d' ' -f1-3 /proc/loadavg)"
        fi
    fi
    if [ "$got63" -lt "$REP" ]; then
        JTL0_NS_ARMS=1 run_pinned cargo test --release --offline --test "$G63_BIN" -- \
            --nocapture --test-threads 1 --exact "$G63_ARM" > "$LOG/g63.$attempt.log" 2>&1
        rc=$?
        refused "$LOG/g63.$attempt.log"
        if grep -q 'G63 hot-ask ns over the whole ladder' "$LOG/g63.$attempt.log"; then
            got63=$((got63 + 1))
            if [ "$rc" -ne 0 ]; then
                red63=$((red63 + 1))
                echo "G63 attempt=$attempt CEILING FAILED rc=$rc $(grep -m1 -oE 'p50fast=[0-9]+ p50slow=[0-9]+ ratio=[0-9.]+ p99max_slow=[0-9]+ p999max_slow=[0-9]+' "$LOG/g63.$attempt.log") $(cut -d' ' -f1-3 /proc/loadavg) log=$LOG/g63.$attempt.log"
            fi
        else
            echo "G63 retry attempt=$attempt (no published measurement, rc=$rc) $(cut -d' ' -f1-3 /proc/loadavg)"
        fi
    fi
    [ "$got57" -ge "$REP" ] && [ "$got63" -ge "$REP" ] && break
    attempt=$((attempt + 1))
done
if [ "$got57" -lt "$REP" ] || [ "$got63" -lt "$REP" ]; then
    echo "KEYED-ASK NS LEGS DID NOT RUN: no published measurement after $((REP + RETRY_BUDGET)) attempts (G57 got=$got57 G63 got=$got63) — not a green"
    exit 3
fi

# Publish the KV fields the reps agree on.
grep -h 'NS LEG ASSERTED' "$LOG"/g57.*.log > "$LOG/g57.asserted.kv"
for w in $WS; do
    grep -E "W=$w: NS LEG ASSERTED" "$LOG/g57.asserted.kv" \
        | grep -oE '(cell_p50|cell_p99|cell_p999|base_p50)=[0-9]+' > "$LOG/g57.w$w.kv"
done
grep -h 'G63 hot-ask ns over the whole ladder' "$LOG"/g63.*.log \
    | grep -oE '(p50fast|p50slow|p99max_slow|p999max_slow|samples_per_cell)=[0-9]+' > "$LOG/g63.ladder.kv"

med() { # $1 = key, $2 = file; integer median (median of the reps' percentiles)
    grep -oE "(^| )$1=[0-9]+" "$2" | awk -F= '{print $2}' | sort -n | awk -v k="$1" \
        '{v[NR]=$1} END { if (NR==0) {print "NA"; exit} m=(NR%2)?v[(NR+1)/2]:(v[NR/2]+v[NR/2+1])/2; printf "%d (n=%d, %d..%d)\n", m, NR, v[1], v[NR] }'
}

echo "== G57 hot resident key: percentiles of one ask, median over $got57 reps =="
fails=0
for w in $WS; do
    c50=$(med cell_p50 "$LOG/g57.w$w.kv" | awk '{print $1}')
    c99=$(med cell_p99 "$LOG/g57.w$w.kv" | awk '{print $1}')
    c999=$(med cell_p999 "$LOG/g57.w$w.kv" | awk '{print $1}')
    b50=$(med base_p50 "$LOG/g57.w$w.kv" | awk '{print $1}')
    echo "G57 W=$w: p50=$c50 p99=$c99 p999=$c999 ns | count-posture baseline p50=$b50 (ceiling p50 x $HOT_RESIDENT_P50_FACTOR + $HOT_RESIDENT_P50_SLACK_NS ns)"
    fails=$((fails + $(awk -v c="$c50" -v b="$b50" -v f="$HOT_RESIDENT_P50_FACTOR" -v s="$HOT_RESIDENT_P50_SLACK_NS" \
        'BEGIN { if (c=="NA"||b=="NA"||c+0 > b*f+s) print 1; else print 0 }')))
done
echo "G57 W=0 control row (the baseline itself): p50=$(med base_p50 "$LOG/g57.w32.kv" | awk '{print $1}') ns"

echo "== G63 hot keyed ask across the ladder: percentiles of one ask, median over $got63 reps =="
f50=$(med p50fast "$LOG/g63.ladder.kv" | awk '{print $1}')
s50=$(med p50slow "$LOG/g63.ladder.kv" | awk '{print $1}')
s99=$(med p99max_slow "$LOG/g63.ladder.kv" | awk '{print $1}')
s999=$(med p999max_slow "$LOG/g63.ladder.kv" | awk '{print $1}')
n=$(med samples_per_cell "$LOG/g63.ladder.kv" | awk '{print $1}')
echo "G63 ladder: p50 $f50 .. $s50 ns p99max=$s99 p999max=$s999 ($n asks per cell; below 1 000 samples p999 is the highest sample)"
fails=$((fails + $(awk -v s="$s50" -v c="$HOT_ASK_P50_CEILING_NS" 'BEGIN { if (s=="NA"||s+0>c) print 1; else print 0 }')))
fails=$((fails + $(awk -v s="$s50" -v f="$f50" -v m="$HOT_ASK_SPREAD_FACTOR" \
    'BEGIN { if (s=="NA"||f=="NA"||s+0 > f*m) print 1; else print 0 }')))

# A descheduled rep is allowed to be retried; a systematic breach is not allowed to hide behind the
# retry budget.
echo "retries: G57 ceiling-failed attempts=$red57/$got57, G63 ceiling-failed attempts=$red63/$got63 (bounded retry budget $RETRY_BUDGET each; every failed attempt is printed above with its numbers)"
fails=$((fails + $(awk -v r="$red57" -v b="$RETRY_BUDGET" 'BEGIN { print (r+0 > b+0) ? 1 : 0 }')))
fails=$((fails + $(awk -v r="$red63" -v b="$RETRY_BUDGET" 'BEGIN { print (r+0 > b+0) ? 1 : 0 }')))
load_stamp after

if [ "$fails" -eq 0 ]; then
    echo "KEYED-ASK NS GREEN (G57 hot-resident + G63 ladder, $got57/$got63 reps, retries G57=$red57 G63=$red63): the ns legs are asserted; the charged-step, rebuild-event, examined-position, carry and answer-kind legs stay in cargo test --test $G57_BIN --test $G63_BIN"
    exit 0
fi
echo "KEYED-ASK NS RED: $fails ceiling(s) breached (aggregate medians and/or the retry budget: G57 failed attempts=$red57 G63 failed attempts=$red63 over budget $RETRY_BUDGET)"
exit 1
