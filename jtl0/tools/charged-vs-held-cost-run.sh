#!/usr/bin/env bash
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
# Contained runner for examples/charged_vs_held_cost.rs — the charged-vs-held cost arms.
#
# Each arm runs inside a systemd-run user scope (MemoryMax + CPUQuota), pinned, with a
# timeout, so an arm that hangs or balloons reports as a timeout/OOM instead of taking the
# box. Numbers are ratios against the kernel's OWN published counters, so they do not need
# the nanosecond load gate (the gaps measured here are 100x-1000x, not 20%).
#
#   tools/charged-vs-held-cost-run.sh             # the full table
#   MEMMAX=8G tools/charged-vs-held-cost-run.sh   # bigger arms
#
# CARGO_TARGET_DIR is honoured (never hardcoded), so the table can be built in a fresh tree
# without touching the checked-in one. The arm list with intent is this file: one line per
# arm, probe shape first, its control shape right after where a control exists.
set -uo pipefail
cd "$(dirname "$0")/.."

MEMMAX=${MEMMAX:-4G}
CPUS=${CPUS:-8}
TMO=${TMO:-240}
OUT=${CARGO_TARGET_DIR:-target}
BIN=$OUT/release/examples/charged_vs_held_cost

run() { # run <label> <timeout-s> <args...>
    local label=$1 tmo=$2; shift 2
    printf '\n=== %s ===\n' "$label"
    if ! systemd-run --user --scope -p "MemoryMax=$MEMMAX" -p CPUQuota=200% \
        timeout "$tmo" taskset -c "$CPUS" "$BIN" "$@" 2>&1 | grep -vE '^Running as unit'; then
        echo "ARM_RESULT=did-not-complete (timeout=$tmo or scope-killed)"
    fi
}

run_env() { # run_env <label> <timeout-s> <NAME=VALUE> <args...>
    local label=$1 tmo=$2 setenv=$3; shift 3
    printf '\n=== %s ===\n' "$label"
    if ! systemd-run --user --scope -p "MemoryMax=$MEMMAX" -p CPUQuota=200% --setenv="$setenv" \
        timeout "$tmo" taskset -c "$CPUS" "$BIN" "$@" 2>&1 | grep -vE '^Running as unit'; then
        echo "ARM_RESULT=did-not-complete (timeout=$tmo or scope-killed)"
    fi
}

cargo build --release --offline --example charged_vs_held_cost 2>&1 | grep -E '^error' && exit 1

printf 'BOX load1=%s free=%sMiB\n' "$(cut -d' ' -f1 /proc/loadavg)" "$(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo)"

run "text-payload-through-the-store-pool-cap" 120   text-store 512 65536
run "value-content-ceiling(hostile width, declared ceiling)" 120 value-ceiling 512 65536 8192
run "value-content-ceiling(same width, ceiling raised to it)" 120 value-ceiling 512 65536 65600
run "value-content-ceiling(default ceiling, in-budget width)" 120 value-ceiling 512 4096 8192
run "text-keys-retained-by-the-partition-table (lazy)" 180 text-keys 1024 32768 0
run "text-keys-retained-by-the-partition-table (eager posture)" 180 text-keys 1024 32768 1
run "per-rule-tuple-caps-x-rule-count" 180          key-total 64 4096
run "feed-subset-fanout-curve" 240                fanout 1024 2048
run "feed-subset-fanout-across-rules" 240         fanout-rules 16 1024 2048
run "key-churn-vs-key-reuse (sparse keys)" 240    churn 4096 64 16384 churn
run "key-churn-vs-key-reuse (same key)" 120       churn 4096 64 16384 same
run "over-cap-refusal-embeds-key-text" 180        refusal 2000 16 65536
run "unknown-rule-id-decide" 120                  idmiss 20000 128
run "intern-bypass-retention" 180                 bypass 3000 2048
run_env "oracle-nested-star (nest=3, word=16)" 120    JTL0_WORD=16 oracle 3
run_env "oracle-nested-star (nest=3, word=22, 60s cap)" 60 JTL0_WORD=22 oracle 3
run_env "same-policy-admitted-and-engine-answers" 60  JTL0_WORD=16 star-admit 3
run "crafted-int-keys-cluster-both-hash-indexes" 300   hashcluster 8192 4096
run "distinct-feed-values-at-commit(eager churn)" 300  routechurn 16384
run "kind-names-cluster-the-kind-index" 180            hashkinds 1024
run "per-event-retention-cut-cost(4k retained)" 240      retain 8000 4096
run "per-event-retention-cut-cost(16k retained)" 900     retain 18384 16384
run "per-event-retention-cut-cost(64k retained)" 1800    retain 67536 65536
run "front-cut-alone(4k retained)" 120                 cutcost 4096
run "front-cut-alone(16k retained)" 120                cutcost 16384
run "front-cut-alone(64k retained)" 180                cutcost 65536
run "rule-x-kind-plan-tables-at-load(no ceiling)" 240  kindplan 128 1024
run "refused-load-cost(linear, control)" 120           refuseload 128 1024 512
run "wide-window-denial-payload(uncapped content)" 180 widenial 65536 300

# ---- retention shapes: the policy that trims on every event ----
run "retention-tick-engaged(all rules windowed, control)" 600  retentiondefeat 200000 64 0
run "retention-tick-skipped(one rule with no extent pins the store)" 600 retentiondefeat 200000 64 1
run "retention-tick-engaged(one unpartitioned within(T) rule)" 600 retentiondefeat 200000 64 2
run "tick-cost(128 rules x 1 key)" 600   tickcost 128 1024 2048 0 1
run "tick-cost(128 rules x 512 keys)" 600 tickcost 128 1024 2048 0 512
run "tick-cost(128 rules x 4096 keys)" 600 tickcost 128 1024 2048 0 4096
run "tick-cost(1 rule x 4096 keys)" 600   tickcost 1 1024 2048 0 4096
run "no-tick(control, same shape)" 300     tickcost 128 1024 2048 1 4096

# ---- shapes the table did not cover when it was first written ----
run "one-stamped-jump-drops-the-whole-store" 300  timejump 128 1024 2048 1000000
run "one-wide-kind-attempted-the-widest-arena(wide, refused at load)" 180 arenablackout 8 2048 512
run "one-wide-kind-attempted-the-widest-arena(narrow, control)" 180 arenablackout 4 2048 512
run "caller-budget-vs-cold-key-probe-walk(dense keys)" 240 budgetless 4096 1 64 0 64
run "caller-budget-vs-cold-key-probe-walk(sparse keys)" 240 budgetless 4096 1 64 0 4096

# ---- published counters: the halves that were only visible from outside the kernel ----
# Each pair is a probe that must move a published counter and a control that must leave it flat.
# The same pairs are asserted in tests/published_cost_counters.rs; here they are numbers.
run "content-bytes-vs-charged-bytes(uncapped field text)" 240    content-bytes 512 4096
run "content-bytes(flat control)" 120                            content-bytes 512 1
run "key-table-past-a-declared-ceiling(text keys)" 240           key-table-ceiling 256 4096 0
run "key-table-under-a-declared-ceiling(int keys, control)" 240  key-table-ceiling 256 4096 1
run "index-probe-length(clustered keys)" 240                     probe-length 8192 4096 1
run "index-probe-length(spread keys, control)" 240               probe-length 8192 4096 0
run "kind-name-probe-length(clustered names)" 180                kind-probe-length 1024 1
run "kind-name-probe-length(spread names, control)" 180          kind-probe-length 1024 0
run "carrier-repair(tag-exact carry)" 240                        carrier-repair 4 64 256 0 64
run "carrier-repair(over-cap latch)" 240                         carrier-repair 4 64 256 1 64
run "carrier-repair(untagged carrier, reset)" 240                carrier-repair 4 64 256 2 64
run "carrier-repair(no retention tick, control)" 240             carrier-repair 4 64 256 3 64
run "denial-payload-bytes(wide window)" 240                      denial-bytes 65536 300
run "denial-payload-bytes(narrow window, control)" 120           denial-bytes 64 300
run "retained-capacity-after-trimming(oversized store)" 240      trim-capacity 2000 64 0
run "retained-capacity-after-trimming(store sized to traffic, control)" 120 trim-capacity 64 64 1
