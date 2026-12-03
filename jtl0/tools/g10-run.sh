#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# GATE G10 (the G31 leg) — the denial-vs-allow **wall-clock** arm.
#
# Why this script exists. `tests/g10_alloc_accounting.rs` carried its `+250 ns` denial-vs-allow
# ceiling as an `assert!` inside `cargo test`. That is the exact failure mode removed from
# G41/G42: at `loadavg(1)` 16 the arm measured **380 ns against 90 ns (+380 over the ceiling)**
# and the same binary passed alone at +170 ns. A ceiling that moves with the load is not a
# ceiling, and the fix is **not** to raise it to 400 to accommodate a busy box. The nanoseconds
# moved here, where `tools/measure-lib.sh` refuses to publish unless the box is fit to produce a
# number (`load_gate` → exit 3 = NOT RUN, never a green and never a red), pins the CPU set inside
# the usual containment, takes >= 3 reps, prints the median with its spread, and stamps the load
# every published number was taken under.
#
# What stayed in `cargo test` (load-independent, so it belongs there): **0 allocations on the
# denial and 0 on the allow** over the timed calls, the payload counters that prove that zero is
# not vacuous (`payload_reuses > 0`), the published allocation table, and byte-identical witnesses
# across 21 denials. The allocation windows in that arm now close **before** the harness pushes
# into its own timing vector; the old order charged the timed window for the harness's `Vec`
# growth (5 allocations each), which is why the arm could only ever assert `deny <= allow`
# instead of the `== 0` identity the earlier text claimed.
#
# How this arm still goes red — two ways, both run by this script, neither by loosening a ceiling:
#
#   1. **the named in-tree fault control** (`CONTROL`, default `fault-unbounded-arena`): the arm
#      re-runs the same binary under it and **requires a red build**. `fault-unbounded-arena`
#      restores one tuple per probed replay event, which reddens G32 in the same binary
#      (`arena_reuses = 0`, `arena_bytes` past the cap). If the control ever reads green, the
#      runner says so and exits 1: an arm that cannot be reddened is not a gate.
#   2. **ceiling liveness**: `DENIAL_DELTA_CEILING_NS=1 tools/g10-run.sh` must go RED on the
#      number itself, which proves the ns grader is wired to the measurement and is not a
#      rubber stamp. (Observed at that build: `G10 RED: denial_delta_ns = 170 over 1`.)
#
# No fault arm in the tree moves the *denial-vs-allow* delta itself — the delta is a payload-path
# cost, and the closest arms (`fault-per-event-fields`, `fault-silent-truncate`) leave this binary
# green. That is stated rather than papered over; the delta's real red is the load-driven one
# above, which is why the arm is here.
#
#   tools/g10-run.sh
#   MAX_LOAD1=8 REP=5 tools/g10-run.sh # stricter gate, more reps
#   DENIAL_DELTA_CEILING_NS=1 tools/g10-run.sh # ceiling-liveness red demonstration
#   CONTROL=fault-tuple-routing tools/g10-run.sh # a different named control
set -uo pipefail
cd "$(dirname "$0")/.."
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/measure-lib.sh"
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$HOME/.cache/jtl0-target}

# The published ceiling, **unchanged by the move** (+250 ns; the +590 ns red baseline was a payload
# rebuilt whole every decision). Mirrored by DENIAL_DELTA_CEILING_NS in the test file.
DENIAL_DELTA_CEILING_NS=${DENIAL_DELTA_CEILING_NS:-250}
# Sanity floors, so a broken timer (or a denial that stopped building a justification at all)
# cannot pass by measuring ~0 ns. Measured at this pin: deny ~240 ns, allow ~70 ns.
DENY_MED_FLOOR_NS=${DENY_MED_FLOOR_NS:-60}
ALLOW_MED_FLOOR_NS=${ALLOW_MED_FLOOR_NS:-20}
# The named red control (a declared fault arm in Cargo.toml).
CONTROL=${CONTROL:-fault-unbounded-arena}

if [ -z "${G10_LOCKED:-}" ]; then
    export G10_LOCKED=1
    exec timeout 1800 flock "$LOCK" bash "$0" "$@"
fi

LOG=${LOG:-/tmp/jtl0-g10-run}; mkdir -p "$LOG"
load_gate g10 || { echo "G10 NOT RUN (measurement refused)"; exit 3; }

# ---- the graded arm: REP reps, pinned, ns arms on ----
rep=1
while [ "$rep" -le "$REP" ]; do
    attempt=1
    while [ "$attempt" -le $((REP + 2)) ]; do
        JTL0_NS_ARMS=1 run_pinned cargo test --release --offline --test g10_alloc_accounting \
            -- --nocapture > "$LOG/run.$rep.log" 2>&1
        rc=$?
        if grep -q '^G10 tag=denial_payload ' "$LOG/run.$rep.log"; then break; fi
        if grep -q 'MEASURE REFUSED' "$LOG/run.$rep.log"; then
            echo "G10 NOT RUN: the in-test publish gate refused ($(grep -m1 'MEASURE REFUSED' "$LOG/run.$rep.log"))"
            exit 3
        fi
        echo "G10 retry rep=$rep attempt=$attempt (no measurement; rc=$rc) $(cut -d' ' -f1-3 /proc/loadavg)"
        attempt=$((attempt + 1))
    done
    if [ "$attempt" -gt "$((REP + 2))" ]; then
        echo "G10 RED: rep $rep produced no measurement after $((REP + 2)) attempts"
        exit 1
    fi
    if [ "$rc" -ne 0 ]; then
        echo "G10 RED: the arm's own binary failed (rc=$rc) — a failed assertion in the allocation table"
        tail -20 "$LOG/run.$rep.log"
        exit 1
    fi
    rep=$((rep + 1))
done
grep -h '^G10 tag=denial_payload ' "$LOG"/run.*.log > "$LOG/arm.kv"

stat_of() { # $1 = kv key, $2 = med|mx|mn
    grep -oE "(^| )$1=[0-9]+" "$LOG/arm.kv" | awk -F= '{print $2}' | sort -n | awk -v k="$1" -v m="$2" '
        { v[NR]=$1 }
        END {
            if (NR==0) { printf "NA\n"; exit }
            if (m=="med") out=(NR%2)?v[(NR+1)/2]:(v[NR/2]+v[NR/2+1])/2
            else if (m=="mx") out=v[NR]
            else out=v[1]
            printf "%d (n=%d, %d..%d)\n", out, NR, v[1], v[NR]
        }'
}
delta=$(stat_of delta_ns med | awk '{print $1}')
dmed=$(stat_of deny_med_ns med | awk '{print $1}')
amed=$(stat_of allow_med_ns med | awk '{print $1}')
dallocs=$(stat_of deny_allocs mx | awk '{print $1}')
allocs=$(stat_of allow_allocs mx | awk '{print $1}')
reuses=$(stat_of payload_reuses mn | awk '{print $1}')
echo "G10 medians over reps: denial-minus-allow=$delta ns (ceiling $DENIAL_DELTA_CEILING_NS) | deny=$dmed ns allow=$amed ns | deny_allocs=$dallocs allow_allocs=$allocs (ceiling 0) | payload_reuses=$reuses (must be > 0)"
load_stamp after

fails=0
chk() { awk -v g="$2" -v l="$3" -v m="$4" -v lbl="$1" 'BEGIN{ if (g=="NA"||g=="") {print "G10 RED: no sample for " lbl; exit 1}
    if (m=="le" && g+0>l+0) {printf "G10 RED: %s = %s over %s\n", lbl, g, l; exit 1}
    if (m=="ge" && g+0<l+0) {printf "G10 RED: %s = %s below floor %s\n", lbl, g, l; exit 1}
    printf "G10 ok: %s = %s (%s %s)\n", lbl, g, (m=="le"?"<=":">="), l }' || fails=$((fails+1)); }
chk denial_delta_ns "$delta" "$DENIAL_DELTA_CEILING_NS" le
chk deny_med_ns_floor "$dmed" "$DENY_MED_FLOOR_NS" ge
chk allow_med_ns_floor "$amed" "$ALLOW_MED_FLOOR_NS" ge
chk deny_allocs "$dallocs" 0 le
chk allow_allocs "$allocs" 0 le
chk payload_reuses "$reuses" 1 ge

# ---- the named red control: the same binary under a declared fault arm must NOT read green ----
echo "--- red control: --features $CONTROL over the same binary (must redden) ---"
run_pinned cargo test --release --offline --no-fail-fast --features "$CONTROL" \
    --test g10_alloc_accounting -- --nocapture > "$LOG/control.log" 2>&1
crc=$?
cred=$(grep -cE '^test .* FAILED$' "$LOG/control.log")
if [ "$crc" -eq 0 ]; then
    echo "G10 RED: the named control $CONTROL reddened nothing (rc=$crc) — this arm stopped discriminating"
    fails=$((fails+1))
else
    echo "G10 control ok: $CONTROL reddens the binary this arm runs in (failing_tests=$cred rc=$crc)"
fi

if [ "$fails" -eq 0 ]; then
    echo "G10 GREEN (wall-clock arm; allocation table + counters: cargo test --test g10_alloc_accounting)"
    echo "G10 G31: a denial costs +$delta ns over an allow and allocates 0 against 0 (red baseline +590 ns / +21 allocs)"
    exit 0
fi
echo "G10 RED: $fails check(s) failed"; exit 1
