# Matched Junco / Regorus RVM benchmarks

Both engines consume **one generated, verdict-annotated trace suite**. These
are borrowed workloads, not independently invented lookalikes. The comparison
uses the existing policy-agnostic Rego harness without adding policy-specific
state management to it.

From the repository root:

```sh
# Check all traces and exercise all Criterion cases once.
python3 vanilla-rego/compare/run.py --test

# Measure both engines sequentially, then print matched per-operation results.
python3 vanilla-rego/compare/run.py -- --noplot

# Short exploratory run; not a publication-quality measurement.
python3 vanilla-rego/compare/run.py -- \
  'snapshot_query/e7/snapshot' \
  --sample-size 10 --warm-up-time 0.1 --measurement-time 0.2 --noplot

# Reverse engine order to investigate ordering effects.
python3 vanilla-rego/compare/run.py --order rego-first -- --noplot
```

Requires Python 3 and Rust 1.98.1. Criterion 0.5.1 defaults match Junco's
progress benchmark: 30 samples, 500 ms warmup, and 2 s measurement.
The driver defaults Cargo and Rayon to two workers unless already configured.
Run on an otherwise idle machine and repeat in both orders before drawing
performance conclusions.

The RVM executable uses Regorus's tracking mimalloc allocator. Each evaluation
has a **64 KiB additional-live-byte budget, 10,000-instruction limit, and 5 ms
wall-clock limit**, checked every 16 timer work units. These checks are included
in the timed execution. Junco retains its system allocator and existing engine
defaults; this is not an allocator-controlled comparison. See the parent
[resource-limit description](../README.md#rvm-resource-limits) for accounting
scope and cooperative-enforcement limitations.

All current Rego policies use native identifiers/array keys, without JSON
marshaling for state lookups. The generic Runner accepts those native keys in
both `put` and `delete`; the comparison reports `"state_keys": "native-rego"`
in new RVM configurations. Except for the explicitly labeled native-key
measurements and reruns, the archived results below predate this optimization
and used JSON-encoded string keys. Those older results are historical evidence,
not performance results for the current policies.

## Workloads and provenance

| Family | Borrowed workload | Measured cases |
| --- | --- | ---: |
| Junco progress | Prior matching edit; approval since latest resource edit. Original event positions, histories of 16, 4096, 8192, 16384. | 8 |
| Local cache audit: growing | Allowed edits, 1 or 20 actor keys, 500 or 8000 events. | 4 |
| Local cache audit: frozen | 8000 observations, then 40 queries per key, 1 or 20 keys. | 2 |
| Local cache audit: witness | 8000 observations, 1 or 17 query keys, recent versus distant taint witnesses, 40 queries per key. | 4 |
| Local E7 | Original unwindowed `append-all`, `append7`, `append1`, `snapshot` traces and candidate order. | 4 |

This gives **22 replay cases, 172,524 logical operations**, and **15
frozen-state query cases**. Ten additional untimed semantic preflights cover
Junco's eight approval branches, multiple independent approvers, and the complete
key / newest-four boundary.

Sources:

- Junco's [`benches/progress.rs`](https://github.com/junco-org/junco-policy/blob/726f1c7ed62ace3c3cf062807bb253d93d7dc05e/benches/progress.rs):
  seed positions and policy shapes are adapted directly.
- This repository's [`cache_ab.rs`](../../../09-latest-audit/src/bin/cache_ab.rs):
  growing, frozen, and witness-distance streams. These exercise hot-cache and
  cache-pressure/history-scan regimes; workload names do not promise a particular
  engine will be fast on every version or machine.
- This repository's [E7 fixture writer](../../../jtl0/bench/e7/src/fixture.rs):
  extracted from the original `e7_gen` binary and called by both generators.
  The driver checks every compared raw trace and candidate-grid SHA-256 against
  the [archived fixtures](../../../jtl0/bench/e7/results/corrected-20261203/).
  Each E7 trace has 8185 feeds; ask counts are respectively 10640, 1960, 280,
  and 2240. The predicate denies when any of the newest four events for the
  complete `(actor, resource)` key has `n == 1`.

The audit seeds preserve logical event order and key cardinality, with the
cursor cache enabled. This does not reproduce the audit's modified cache-off
engine, nor its entire size sweep. Progress cases measure the approved branch;
the other seven source branches are correctness preflights. Junco's
rollback/reappend `tagged_replay` measurement and E7's caller-managed retention /
windowed A128/A512 arms are not included. Deep regex stress is also excluded.

## What is timed

The same [`bench.rs`](src/bench.rs) is compiled into both engine executables.
Every timed decision is checked against an independent literal-history oracle's
stored verdict.

| Group | Timed | Outside timing |
| --- | --- | --- |
| `full_replay` | Every seed and trace operation, engine-specific input construction, decision, accepted-history/state maintenance, result handling, and verdict checks | File loading, JSON decoding, oracle validation, compilation, empty-state reset |
| `snapshot_query` | Queries against unchanged, already-warmed state, result handling, and verdict checks | Entire trace replay, query preparation, warmup, compilation |

Both adapters retain compiled policies. Rego retains the RVM; Junco rolls its
history back to an empty checkpoint between replay iterations. Query candidates
are prepared once only in `snapshot_query`. No JSON serialization/parsing is
performed inside either measured path.

`full_replay` throughput counts **all logical operations**, including external
feed observations and queries, not just authorization checks. Snapshot throughput
counts queries only. Criterion's iteration time can cover multiple operations;
the driver divides by the matched operation count to report time per operation.
These are averages, not individual-event tail latencies.

The engines intentionally use their natural APIs and representations: Junco
maintains history and its caches; Rego maintains explicit summaries and returns
the generic `{deny, put, delete}` protocol. Junco's boolean `permits` or diagnostic
`decide` is not instruction-equivalent to evaluating and validating that protocol.
Preparation is excluded from *both* snapshot paths, not the full-replay paths.

`Commit` authorizes and records only accepted events; `Observe` represents an
external fact; `Query` never records its candidate. The Junco lock adapter
ingests observation seeds through `Validator::check` and asserts they grant.
All these borrowed seeds satisfy that condition; this is not a general
unconditional-observation adapter. E7 feeds append directly without authorization.
The Rego adapter verifies queries emit no state mutations.

## Reproducibility and outputs

Pinned revisions:

- Junco: `726f1c7ed62ace3c3cf062807bb253d93d7dc05e`
- Regorus: `159f9143dde28a3856dd18f12765a0c75e06d355`

Three isolated Cargo workspaces and lockfiles are deliberate: these engine
revisions require incompatible exact `vstd` versions. Neither dependency is
patched to force a combined executable. The archived E7 measurements used an
older Junco revision; reusing their exact fixture bytes does not reproduce their
engine version or timing boundary.

Generated files stay under ignored `target/` directories:

- `target/shared-traces.json`: canonical trace suite, annotated by a raw-history
  reference implementation, with pinned revision metadata.
- `target/e7-raw/`: original E7 JSONL and candidate grids.
- `{junco,rego}/target/criterion/`: native Criterion estimates and reports.
- `target/comparison.json`: matched results, confidence intervals, operation
  counts, engine order, revisions, actual allocator/budget configuration,
  timestamp, Criterion arguments, and the suite SHA-256.

The driver checks the suite hash before and after each engine run. It joins only
fresh measurements with **identical benchmark IDs and operation counts**;
missing, stale, or mismatched results fail rather than silently comparing an
intersection. Each engine must also produce fresh measurements for every ID in
its filtered Criterion `--list` inventory, so matching omissions cannot silently
drop a workload. A filtered run replaces `comparison.json` with that run's subset;
a smoke run does not write measurements.

## Full native-key measurements

The complete current suite was measured on 2026-12-04 with no JSON key marshaling
in any production policy: all 37 paired cases, then all 15 standalone compilation
and 19 standalone replay cases, sequentially at the normal 30-sample / 500 ms
warmup / 2 s target measurement settings. RVM used tracking mimalloc with the
64 KiB / 10,000-instruction / 5 ms limits above. No limit failures occurred.

| Group / workload | Junco us/op | RVM Rego us/op | Faster |
| --- | ---: | ---: | --- |
| Snapshot: prior edit, 16384-event history | 0.097 | 3.438 | 35.28x faster Junco |
| Snapshot: E7 repeated absent key | 0.082 | 3.954 | 48.31x faster Junco |
| Full replay: growing history, 20 keys, 8000 events | 45.809 | 3.369 | 13.60x faster Rego |
| Snapshot: 17 keys, recent witnesses, 8000-event history | 89.247 | 3.356 | 26.60x faster Rego |
| Full replay: E7 append-all | 27.177 | 5.453 | 4.98x faster Rego |

The [complete 37-row table](results/native-keys-table.md) includes every measured
case. Paired estimates, confidence intervals, revision pins and actual
configuration are in
[`native-keys-budgeted.json`](results/native-keys-budgeted.json).
Standalone compilation ranged from 50.11 to 226.81 us/policy; fixture replay
averages ranged from 3.00 to 15.19 us/event. Those 34 results are saved in
[`native-keys-standalone.json`](results/native-keys-standalone.json).
All measured verdicts and fresh benchmark inventories were verified.
These shared-machine averages are not individual-event tail latencies or a
controlled before/after estimate of the native-key optimization.

## Historical serialized-key budgeted measurements

All 37 pairs completed on 2026-12-04 on a shared AMD Ryzen 9 8945HX machine
(16 logical CPUs), Junco first, with tracking mimalloc and the limits above.
The run used the full defaults: 30 samples, 500 ms warmup, and 2 s target
measurement per case. Shared-machine results are not controlled measurements:

```sh
python3 -B vanilla-rego/compare/run.py -- --noplot
```

| Group / workload | Junco us/op | RVM Rego us/op | Faster |
| --- | ---: | ---: | --- |
| Snapshot: prior edit, 16384-event history | 0.096 | 3.525 | 36.73x faster Junco |
| Snapshot: E7 repeated absent key | 0.080 | 4.025 | 50.27x faster Junco |
| Full replay: growing history, 20 keys, 8000 events | 47.068 | 3.605 | 13.06x faster Rego |
| Snapshot: 17 keys, recent witnesses, 8000-event history | 91.082 | 3.366 | 27.06x faster Rego |
| Full replay: E7 append-all | 26.782 | 5.426 | 4.94x faster Rego |

This selection includes both cache-friendly and cache-pressure/history-scan
cases. Full-replay rows include feeds and state maintenance; snapshot rows are
query-only. They must not be interpreted as the same measurement boundary or a
single engine-wide speed ratio. The shared suite SHA-256 was
`612125a3765ad9318e237c127bbe738a7d40b39b57bb3739e73c32e8a55bc3f6`.

The standalone suite also completed all 15 compilation and 19 fixture-replay
cases at full defaults. Compilation ranged from 54.22 to 221.74 us/policy;
whole-transition replay averages ranged from 3.08 to 14.66 us/event.
These fixture averages are not individual-event latency distributions.

All paired estimates and configurations are saved in
[`results/mimalloc-budgeted.json`](results/mimalloc-budgeted.json), with the
standalone estimates in
[`results/standalone-budgeted.json`](results/standalone-budgeted.json).
Allocator choice and budget checks changed together; this run does not isolate
the performance effect of either change.

## Latency and retained-memory investigation

The initial 1 ms-budget failure was step 4178 of
`audit/witness/keys-1/gap-0/8000`: an allowed filler edit by actor 999 on resource
1. The first state-writing read is step 7999, so no policy keys had accumulated.
The completed full runs used the explicitly approved 5 ms wall limit, without
relaxing the memory or instruction budgets.

Bounded follow-up checks measured tracked live requested bytes, policy-state
cardinality, and Linux RSS:

| Check | Policy keys | Tracked live bytes |
| --- | ---: | ---: |
| 3,000,000 identical filler events | 0 throughout | 19,839 throughout |
| 500,000 overwrites of the same key | 1 throughout | 20,951 throughout |
| 200 complete 8040-operation traces with reset | 1 at trace end, 0 after reset | 20,687 at trace end, 19,087 after reset |
| Control: 5000 distinct state-writing actors | 5000, then 0 after reset | 570,887, then 19,087 after reset |

Empty-state RSS remained approximately 6 MiB, and a 1.049 ms whole-transition
outlier occurred with zero keys and exactly 19,839 live bytes both before and
after. These checks show no accumulating-key or retained-live-allocation leak in
the tested path. The distinct-key control intentionally grows unwindowed taint
state; reset releases it. RSS can stay higher after freeing because allocator
pages need not immediately return to the OS.

A separate 3,000,000-call VM-only probe, using the original 1 ms limit, measured
a 2.7 us median, 6.7 us p99, and three timer failures. Both kinds of outlier
occurred: 1.036 ms wall with a 29 us thread-CPU envelope, and 1.813 ms wall with
a 1.816 ms CPU envelope. CPU-clock instrumentation overhead for the latter was
3.226 us. The envelope brackets the VM call and includes clock-reading overhead;
it is not a policy-only instruction measurement. Thus descheduling can explain
some pauses, but not all CPU charged during these VM calls. The original
failure cannot be retrospectively attributed to either mechanism.

The precise slow path remains unidentified. Host policy blocks `perf`
(`perf_event_paranoid=4`); no host profiling/security settings were changed.
Raw evidence is in [`memory-check.csv`](results/memory-check.csv) and
[`latency-check.txt`](results/latency-check.txt). These diagnostics are separate
from Criterion and are never run concurrently with the benchmark suites.
Reproduce on Linux x86_64:

```sh
python3 -B vanilla-rego/compare/diagnostics/run.py memory \
  > vanilla-rego/compare/target/memory-check.csv
python3 -B vanilla-rego/compare/diagnostics/run.py latency \
  > vanilla-rego/compare/target/latency-check.txt
```

The memory driver builds against the exact release-library paths emitted by
Cargo, without relying on guessed artifact hashes. The latency probe has its
own locked Cargo workspace so allocator features can be compiled out without
changing the production Runner. A second latency run had no 1 ms
failures, illustrating why these rare outliers should not be attributed from
average throughput or a single successful run.

### Disabling resource limits

The same probe can disable the memory and timer budgets and set the instruction
ceiling to `usize::MAX`, while retaining the same tracking mimalloc allocator:

```sh
python3 -B vanilla-rego/compare/diagnostics/run.py latency --unlimited \
  > vanilla-rego/compare/target/latency-unlimited.txt
```

In one sequential pair of 3,000,000-call runs, unlimited first:

| Configuration | Median wall | p99 wall | Maximum wall | Calls over 1 ms |
| --- | ---: | ---: | ---: | ---: |
| No memory/timer budget, maximum instruction ceiling | 2.6 us | 7.1 us | 1.987 ms | 1 |
| 64 KiB / 10,000 instructions / 1 ms timer | 2.8 us | 7.2 us | 0.239 ms | 0 |

The unlimited outlier had a 1.988 ms thread-CPU envelope and 1.613 us clock
instrumentation overhead. This demonstrates that active resource budgets are
not necessary for the symptom; it does not eliminate allocator tracking or
other VM/runtime/kernel paths. One pair is insufficient to compare rare-event
rates. Raw outputs:
[`latency-unlimited.txt`](results/latency-unlimited.txt) and
[`latency-limited-paired.txt`](results/latency-limited-paired.txt).

### Compiling mimalloc out

The latency probe also supports the system allocator, with both mimalloc and
its allocation tracking compiled out. This mode requires disabled VM budgets:

```sh
python3 -B vanilla-rego/compare/diagnostics/run.py latency \
  --unlimited --system-allocator \
  > vanilla-rego/compare/target/latency-system.txt
```

The isolated workspace pins the same Regorus revision and uses one lockfile and
release profile for both allocator variants. Cargo's resolved system-build graph
was checked to exclude `regorus-mimalloc`, `regorus-mimalloc-sys`, and
`allocator-memory-limits`; it is not merely turning tracking off at runtime.
The normal Runner and matched benchmark defaults are unchanged.

A sequential system-first, tracked-mimalloc-second pair, with 3,000,000 identical
VM calls per process and no VM limits:

| Allocator | Median wall | p99 wall | Maximum wall | Calls over 1 ms |
| --- | ---: | ---: | ---: | ---: |
| System, no mimalloc/tracking code | 2.3 us | 6.4 us | 1.730 ms | 2 |
| Tracking mimalloc | 2.7 us | 6.3 us | 1.089 ms | 2 |

The largest system-allocator sample had a 1.731 ms thread-CPU envelope and
2.284 us clock instrumentation overhead. Therefore neither active VM budgets
nor mimalloc is necessary for these rare stalls. This does not exclude
allocation generally, kernel work, or other VM/runtime paths, and does not
establish comparable rare-event rates or an allocator-wide speed ratio.
Outputs: [`latency-system.txt`](results/latency-system.txt) and
[`latency-tracked-control.txt`](results/latency-tracked-control.txt).

## Native-key latency rerun

After removing `json.marshal` from all policies on 2026-12-04, the same
3,000,000-call probes ran sequentially against the current taint policy
(`key := event.actor`), with unchanged input and empty temporal state:

| Configuration | Median wall | p99 wall | Maximum wall | Calls over 1 ms |
| --- | ---: | ---: | ---: | ---: |
| System allocator, unlimited | 2.2 us | 4.2 us | 388 us | 0 |
| Tracking mimalloc, unlimited | 2.5 us | 5.7 us | 251 us | 0 |
| Tracking mimalloc, original 1 ms budget | 2.8 us | 6.6 us | 327 us | 0 |

No timer failures occurred in these 9,000,000 calls. This run did not reproduce
the millisecond spike; it does not establish that removing key serialization
fixed it, since earlier runs of the serialized-key policy also sometimes had no
failures. Residual hundreds-of-microseconds outliers remain. One-minute host load
was 2.61 before and 3.12 after the run. Raw outputs:
[`native-keys-system.txt`](results/native-keys-system.txt),
[`native-keys-tracked.txt`](results/native-keys-tracked.txt), and
[`native-keys-budgeted.txt`](results/native-keys-budgeted.txt).

Three additional rounds rotated the configuration order and ran each probe in
a fresh process, sequentially, for another 27,000,000 calls:

| Configuration | Round 1 maximum | Round 2 maximum | Round 3 maximum |
| --- | ---: | ---: | ---: |
| System allocator, unlimited | 407 us | 343 us | 372 us |
| Tracking mimalloc, unlimited | 430 us | 272 us | 246 us |
| Tracking mimalloc, 1 ms budget | 210 us | 224 us | 753 us |

All nine runs had zero calls over 1 ms and zero VM timer failures. Including
the initial native-key rerun, that is 36,000,000 calls without reproducing the
millisecond symptom. This is stronger negative evidence, not proof of cause or
elimination. Per-run raw outputs are `results/native-keys-repeat-{1,2,3}-*.txt`;
[`native-keys-repeats.json`](results/native-keys-repeats.json) records their order,
timestamps, and host load before and after each run.

### Restoring serialization as a diagnostic variant

The latency probe accepts `--serialized-keys` to compile the same taint source
with only `key := event.actor` replaced by
`key := json.marshal(event.actor)`. It asserts the expected source rule exists
exactly once; shipped policies and normal benchmark behavior remain native-keyed.
For example:

```sh
python3 -B vanilla-rego/compare/diagnostics/run.py latency \
  --unlimited --serialized-keys \
  > vanilla-rego/compare/target/latency-serialized.txt
```

Three serialized-key rounds used the same rotating configuration order and
3,000,000 calls per configuration, for 27,000,000 additional calls:

| Configuration | Round 1 maximum | Round 2 maximum | Round 3 maximum | Total calls over 1 ms |
| --- | ---: | ---: | ---: | ---: |
| System allocator, unlimited | 607 us | 439 us | 404 us | 0 |
| Tracking mimalloc, unlimited | 1.881 ms | 1.898 ms | 566 us | 2 |
| Tracking mimalloc, 1 ms budget | 384 us | 532 us | 526 us | 0 |

Both millisecond outliers had similar thread-CPU envelopes (1.882 and 1.900 ms)
and clock instrumentation overhead below 3 us. There were no VM timer failures;
the two spikes were in unlimited runs. The symptom returned after restoring
serialization, whereas the preceding 36,000,000 native-key calls had none.
This strengthens suspicion of work induced by key serialization, but does not
isolate a causal slow path: native and serialized rounds were separate batches,
host conditions vary, and the events remain rare.

Raw per-run outputs are `results/serialized-keys-repeat-{1,2,3}-*.txt`;
[`serialized-keys-repeats.json`](results/serialized-keys-repeats.json) records
their configuration, order, timestamps, and load.

## Validation

### Post-reboot latency rerun

On 2026-12-04, the same three latency configurations were rerun sequentially
about two minutes after a host reboot, without changing probe source, sample
counts, or affinity. Each process evaluated 3,000,000 identical events:

| Configuration | Median wall | p99 wall | Maximum wall | Calls over 1 ms |
| --- | ---: | ---: | ---: | ---: |
| System allocator, unlimited | 2.4 us | 4.9 us | 0.522 ms | 0 |
| Tracking mimalloc, unlimited | 2.7 us | 5.8 us | 0.516 ms | 0 |
| Tracking mimalloc, original 1 ms budget | 2.9 us | 7.5 us | 7.320 ms | 1 |

The budgeted outlier had a 7.322 ms thread-CPU envelope and 2.244 us clock
instrumentation overhead; the VM reported one timer failure. A cooperative
deadline does not preempt work between checks. Rebooting therefore did not
eliminate the symptom. The host was not idle: its one-minute load average
increased from 4.91 to 5.92 during the run, soon after boot. This does not
identify the cause or establish that limits cause the outlier.

Raw outputs: [`post-reboot-system.txt`](results/post-reboot-system.txt),
[`post-reboot-tracked.txt`](results/post-reboot-tracked.txt), and
[`post-reboot-budgeted.txt`](results/post-reboot-budgeted.txt).

Support checks:

```sh
cargo +1.98.1 test --locked --manifest-path vanilla-rego/compare/Cargo.toml
python3 -B -m unittest discover -s vanilla-rego/compare -p test_run.py
```
