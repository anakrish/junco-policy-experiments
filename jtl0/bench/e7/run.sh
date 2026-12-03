#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
#
# E7: build both engines, generate the shared fixture once, then run REP interleaved repetitions
# (alternating engine order), one process per (engine, posture) so RSS is
# attributable. Writes logs, median tables and the verdict join under $OUT.
#
#   ./run.sh                 # REP=5, current CPU affinity, OUT=results/latest
#   REP=5 CPUS=2-3 ./run.sh  # pin to other cores / more repetitions
#
# Each run is wrapped in `systemd-run --user --scope` (memory cap) and `taskset` when they exist;
# load average and /proc/pressure are recorded around every repetition, because timings on a busy
# box are not comparable to timings on a quiet one.
set -euo pipefail
cd "$(dirname "$0")"
REP=${REP:-5}
CPUS=${CPUS:-$(awk '/Cpus_allowed_list/ {print $2}' /proc/self/status)}
OUT=${OUT:-results/latest}
SCENARIOS=${SCENARIOS:-windowed append-all append7 append1 snapshot}
[[ "$REP" =~ ^[1-9][0-9]*$ ]] || { echo "REP must be a positive integer" >&2; exit 2; }
mkdir -p "$OUT"
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$PWD/target}
mkdir -p "$CARGO_TARGET_DIR"
exec 9>"$CARGO_TARGET_DIR/e7.lock"
flock -n 9 || { echo "another E7 run holds $CARGO_TARGET_DIR/e7.lock" >&2; exit 2; }

wrap=()
if command -v systemd-run >/dev/null 2>&1; then wrap+=(systemd-run --user --scope -q -p MemoryMax=6G); fi
if command -v taskset >/dev/null 2>&1; then wrap+=(taskset -c "$CPUS"); fi
wrap+=(nice -n 19)

pressure() {
    for f in cpu memory io; do
        [ -r /proc/pressure/$f ] && printf 'PSI_%s[%s]=%s\n' "$f" "$1" "$(tr '\n' ' ' < /proc/pressure/$f)"
    done
    printf 'LOAD[%s]=%s\n' "$1" "$(cut -d' ' -f1-3 /proc/loadavg)"
}

cargo test --release --locked --bins
python3 -I -m unittest discover -s . -p 'test_*.py'
cargo build --release --locked --bin e7_gen --bin jtl0_e7 --bin junco_e7
BIN=$CARGO_TARGET_DIR/release
JTL0_REV=$(git -C ../.. rev-parse --short HEAD 2>/dev/null || echo unknown)
{
    date -Is
    rustc --version
    cargo --version
    uname -srmo
    lscpu
    printf 'repetitions=%s cpus=%s scenarios=%s\n' "$REP" "$CPUS" "$SCENARIOS"
    printf 'wrapper='; printf '%q ' "${wrap[@]}"; echo
    echo "jtl0_parent=$JTL0_REV junco=56a1a7b1e7ad81c7f283bb3a8cc0b8dcdbf4a794"
    echo "source hashes identify the measured tree even before its commit is amended"
    pressure start
} > "$OUT/metadata.txt"
{
    find ../../src src -type f -name '*.rs' -print0 | sort -z | xargs -0 sha256sum
    sha256sum Cargo.toml Cargo.lock run.sh e7_*.py test_reports.py
} > "$OUT/source.sha256"
sha256sum "$BIN/e7_gen" "$BIN/jtl0_e7" "$BIN/junco_e7" > "$OUT/binaries.sha256"
for scenario in $SCENARIOS; do
    DIR=$OUT/$scenario
    TRACE=$DIR/fixture
    mkdir -p "$DIR"
    "$BIN/e7_gen" "$TRACE" "$scenario" > "$DIR/fixture.txt"
    sha256sum "$TRACE/trace.jsonl" "$TRACE/candidates.json" > "$DIR/fixture.sha256"
    J=$DIR/e7-junco.log; T=$DIR/e7-jtl0.log; : > "$J"; : > "$T"
    for r in $(seq 1 "$REP"); do
        if (( r % 2 )); then ENGINES="junco jtl0"; else ENGINES="jtl0 junco"; fi
        for eng in $ENGINES; do
            if [ "$eng" = junco ]; then
                L=$J; ARMS="B"
                if [ "$scenario" = windowed ]; then ARMS="A128 A512 B"; fi
            else
                L=$T; ARMS="default"
                if [ "$scenario" = windowed ]; then ARMS="W128 W512 D128 default T128"; fi
            fi
            {
                echo "===== REP $r/$REP engine=$eng scenario=$scenario wall=$(date -Is) cpus=$CPUS ====="
                pressure before
                for a in $ARMS; do
                    "${wrap[@]}" "$BIN/${eng}_e7" "$TRACE" "$a"
                    echo "exit=$? arm=$a rep=$r"
                done
                pressure after
            } >> "$L" 2>&1
        done
        echo "$scenario rep $r/$REP done"
    done
    python3 -I e7_table.py "$J" > "$DIR/tables-junco.txt"
    python3 -I e7_table.py "$T" > "$DIR/tables-jtl0.txt"
    grep -E '^===== REP|^LOAD|^PSI_|^exit=' "$J" "$T" > "$DIR/conditions.txt"
    PAIRS=()
    if [ "$scenario" != windowed ]; then PAIRS=(--pair default:B); fi
    python3 -I e7_join.py "$T" "$J" --fixture "$TRACE" --reps "$REP" "${PAIRS[@]}" > "$DIR/join-summary.txt"
    grep '^PAIR' "$DIR/join-summary.txt"
done
