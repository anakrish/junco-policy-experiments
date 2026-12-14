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

## Multi-user playback capacity

Summary results and reproduction: [PREDICTABILITY.md](PREDICTABILITY.md).

`playback.py` is a single-process, single-thread load test for both isolated
engine executables, with optional TLDR and Dogwood backends. Its workload is
assumed and reproducible. It does not reproduce the external Junco report of
6000 users / 5534 judged calls/s, whose workload and failure criterion are
unavailable. That report's "playback agents" are logical sessions here, not
threads, LLMs or network clients.

Playback uses prepared native event inputs (`input_mode`:
`prepared-native-events-v1`). Before warmup, each engine prepares one four-step
cycle per user: Rego/TLDR `Value` objects, Junco named `Record` events or
Dogwood native events. The pool is reused across cycles, so the timed loop
neither constructs events nor decodes JSON. Older exploratory playback results
constructed each event inside timing. The logical dataset and its SHA-256 are
unchanged. The Criterion `full_replay` suite below still times event
construction.

The workload is the matched release-approval-since-latest-edit policy, not the
refund example. Each user owns a resource and has a distinct reviewer. Its
repeating script is:

1. Owner edits the resource: allowed; invalidates earlier approvals.
2. Owner requests release: denied.
3. Reviewer approves (`remove` in the borrowed policy's vocabulary): allowed.
4. Owner requests release: allowed.

Complete cycles are 75% allow / 25% deny; every step is a judged call. Junco,
RVM and TLDR commit only allowed events. Dogwood's authorizer records every
decision, including denials; the policy reads only edits and approvals, which
are always allowed here, so verdicts match. All users share one engine and
state, with distinct resource keys. Rego retains native-key summaries; Junco
retains accepted history and caches. TLDR incrementally maintains generic regex
summaries without event history, using the same temporal regex as Junco.

No history is truncated or expired. RVM state is bounded by resource count in
this workload; Junco history grows with accepted calls. Each engine uses its
natural API, so retained-memory representations differ. Policy compilation and
correctness replays are untimed. Playback uses the dependency pins below. The
Junco adapter calls `TracePolicy::decide` and appends accepted events with
`History::push`, without the `RulePolicy` or `Validator` wrappers of the older
typed-event adapter. `Store::new` uses upstream defaults (`mlimit: None`,
`rlimit: None`), recorded in engine metadata.

Before any paced measurement, every selected engine replays the
configuration's entire offered dataset, including warmup and calls that may
later go unfinished. Each decision is compared with an independent literal
accepted-history oracle, not only with the script's expected verdict. For
release approval the oracle keeps all accepted events in per-resource
histories. A mismatch or evaluation error aborts verification and reports the
event ordinal and input. All engines must report identical event counts and
SHA-256 digests of the canonical input/schedule, per-event outcomes and
accepted-event stream; each outcome digest must match the reference. This
checks the dataset, not equivalence on all inputs or internal state.

Verification runs in separate processes without pacing or deadlines. Timed runs
use new processes and fresh engines, so verification's history, VM caches and
allocator high-water memory do not affect them. The same verified generator
prepares the event cycle for both; the timed path skips hashing and the oracle
but still checks each verdict against the expected one. Source fingerprints are
compared between verification and measurement. Repeated measurements of an
identical configuration reuse one proof.

```sh
# Short validation: enough calls per agent to exercise repeated cycles.
python3 vanilla-rego/compare/playback.py \
  --users 3 32 --per-user-rate 100 --warmup 0.05 --seconds 0.15 \
  --drain 0.1 --repeats 1 --mode both

# Representative paced sweep on an allowed, idle CPU.
# Defaults: 0.93 judged calls/user/s, 30 s warmup, 120 s measurement,
# 1 s maximum drain, 5 repetitions. Timing takes about 3.8 hours, plus
# correctness replays.
python3 vanilla-rego/compare/playback.py --cpu 2

# Quick exploratory sweep through twice the original 8000-user maximum.
python3 vanilla-rego/compare/playback.py \
  --users 4000 6000 8000 10000 12000 16000 \
  --warmup 1 --seconds 8.6 --drain 0.25 --repeats 1 --cpu 2

# Include TLDR in the correctness gate and timed sweep.
python3 vanilla-rego/compare/playback.py --engines junco rego tldr \
  --users 4000 6000 8000 10000 12000 16000 \
  --warmup 1 --seconds 8.6 --drain 0.25 --repeats 1 --cpu 2

# Dogwood with all users interleaved (group size >= users).
python3 vanilla-rego/compare/playback.py --engines dogwood \
  --users 1000 4000 8000 --group-size 4294967295 \
  --warmup 8.6 --seconds 8.6 --repeats 1 --cpu 2

# One engine beyond another's limit: the oracle check still applies, but
# there is no cross-engine agreement at these counts.
python3 vanilla-rego/compare/playback.py --engines tldr \
  --users 64000 128000 256000 --warmup 1 --seconds 8.6 --repeats 1 --cpu 2

# Unpaced maximum-throughput diagnostic; not a sustainable-users claim.
python3 vanilla-rego/compare/playback.py \
  --users 1 100 1000 6000 --mode capacity \
  --warmup 2 --seconds 10 --repeats 3 --cpu 2

# Unit tests for schedule, accounting, failure criteria, and result validation.
cargo +1.98.1 test --locked --manifest-path vanilla-rego/compare/Cargo.toml --lib
python3 -m unittest discover -s vanilla-rego/compare -p 'test_*.py'
cargo +1.98.1 test --locked --manifest-path vanilla-rego/compare/tldr/Cargo.toml
cargo +1.98.1 test --locked --manifest-path vanilla-rego/compare/dogwood/Cargo.toml
```

### Pinned dependencies

Junco, Regorus and `dogwood-language` are Cargo git dependencies pinned to
exact commits in the adapters' lockfiles. The optional TLDR and Dogwood
backends build against checkouts that `fetch_deps.sh` fetches by commit into
the git-ignored `vanilla-rego/compare/.deps/`. Each pin set has its own
directory (`.deps/tldr-aff2a8cb728d/{tldr,regorus-optional-vstd}`,
`.deps/dogwood-263d9f1fedaa/dogwood-local-engine`), so different pins never
share checkouts. Concurrent fetches of one set are serialized.

| Checkout | Origin | Commit |
|---|---|---|
| `tldr` | `https://github.com/anakrish/tldr.git` | `aff2a8cb728d27f624b3087543a8d6e6d499a63b` |
| `regorus-optional-vstd` (TLDR's `../regorus-optional-vstd` dependency) | `https://github.com/anakrish/regorus.git` | `a952f1ddd0a24a7729867cd2bcbc927a4873c833` |
| `dogwood-local-engine` | `https://github.com/dogwood-policy/dogwood-local-engine.git` | `263d9f1fedaa99261d19a07aece1d5d267863d99` |

```sh
vanilla-rego/compare/fetch_deps.sh            # both; or: fetch_deps.sh tldr | dogwood
```

A checkout in a pin's directory at another commit, with another origin or with
local modifications is reset to the pin; its ignored `target/` is kept. To
change a pin, update `fetch_deps.sh`, `PINS` in `playback.py` and the adapter's
`Cargo.toml` path together. `playback.py` refuses to build or run against a
mismatched checkout, records each checkout's revision, origin, status and
source hashes, and aborts a sweep if one changes. Junco- and RVM-only runs need
neither checkout.

### Reproducing one throughput check

`check_throughput.sh ENGINE USERS GROUP_SIZE` checks whether an engine sustains
a user count with a given event ordering. It fetches pinned dependencies, runs
the full oracle replay, then a fresh 25 s warmup + 125 s paced measurement at
0.96 judged calls/user/s on CPU 2. It prints `PASS` (at least 99% of offered
measurement calls completed inside the window), `FAIL` or `ERROR`, with
achieved/offered calls/s, peak RSS and engine-state RSS (peak minus the pre-run
baseline, which includes the prepared input pool). At 0.96/s, 25 s and 125 s
hold exactly 6 and 30 four-event cycles per user, so every group size offers
the same event multiset in warmup and in measurement; only the order differs.
These are now the `playback_cases.py` defaults; earlier results used 0.93/s and
30 s + 120 s.

```sh
cd vanilla-rego/compare
./check_throughput.sh junco   500000 1     # each user's four events consecutive
./check_throughput.sh junco   5000   all   # every user interleaved per phase
./check_throughput.sh dogwood 7500   1
./check_throughput.sh tldr    400000 all
./check_throughput.sh rego    128000 1
# Extra playback_cases.py flags pass through, e.g. a shorter probe:
./check_throughput.sh dogwood 7500 all --warmup 5 --seconds 10
```

`GROUP_SIZE` `N` phases users in groups of `N`; `all` means 4294967295. The
timed engine process runs in its own transient systemd user scope with
`MemoryMax=2G` and no swap. The full replay, which also holds the oracle's
history (about 4 KB per user), runs in a separate scope capped at 8G. Each
scope's `memory.events` is saved with the results. An `oom_kill` is reported as
`ERROR (timed-run memory cap)` or `ERROR (verification memory cap)`, not as a
throughput result. `MEMORY_MAX`, `VERIFY_MEMORY_MAX`, `CPU` and `OUTPUT`
override the defaults; `playback.py --memory-max/--verify-memory-max` set the
same caps. Concurrent checks on the same CPU run one after another.

RVM's per-evaluation wall-time limit is raised from the library's 5 ms to 50 ms
so rare scheduler or allocator stalls do not abort a run. Memory and
instruction limits are unchanged; every report records the limits. RVM is the
only engine with per-evaluation guards.

Allocators: RVM, TLDR and Dogwood use Regorus's vendored `regorus-mimalloc` at
the same pinned commit. RVM enables allocation tracking, which its memory limit
requires; TLDR and Dogwood use it untracked. Junco uses the system allocator,
for which it is tuned, and bump-allocates internally. Each report records its
allocator.

### Dogwood

Dogwood's release rule is `(!edit since approval-by-another-actor) && formerly
edit`, with `formerly` outside the `since` anchor. Nesting it inside is
equivalent here but re-evaluates `formerly` at each past approval, making each
release quadratic in per-resource history. Full replay checks the rule against
the oracle. Earlier results used the nested form and are not comparable.

Dogwood runs its `LocalTemporalEngine`, not the language reference
interpreter, through `Authorizer::is_authorized` with `partition_temporal()`,
as in its upstream CPU-only benchmark. Its event schema pins by resource, so
actors on one resource share a partition. Actor principals and resource
entities are prepared outside timing. Decisions run on one thread; the engine
also starts a shard-dropper thread for expired shards. The engine is in-memory
and non-durable: no log, disk write or fsync. It uses default leaf slicing and
aggregate memoization; setting `DOGWOOD_DISABLE_SLICING` or
`DOGWOOD_DISABLE_AGG_MEMO` disables them. All events have logical timestamp
zero, so the policy's 24-hour windows and shards never expire. This
approximates the other engines' unbounded history, not real elapsed time.

### TLDR

The optional TLDR backend uses the pinned `tldr` and `regorus-optional-vstd`
checkouts above, with the published `junco-oracle` benchmark caps (65,536
states, 1,024 count/depth, 4,096 leaves/rules). Keys are raised from 1,048,576
to 16,777,216 and the accounting budget from 1 GiB to 2 GiB, because with two
keys per user the published key cap would end every run at 524,288 users; the
2 GiB process cap now binds first. These caps are not preallocated memory or an
RSS limit. They exceed TLDR's library defaults and are recorded in every timed
report. Limit refusals and `Uncertified` verdicts are errors, not policy
denials.

### Event ordering

The workload is `release-approval-grouped-playback-v4`. Users are partitioned
into groups of `--group-size` (default 17); the last group holds the remainder.
All users in a group edit, then attempt a denied release, then receive another
actor's approval, then perform an allowed release. The next group follows, and
after the last group the cycle repeats. Group size is recorded in every
configuration and correctness proof.

Earlier workloads have separate results: `release-approval-group17-playback-v3`
(same ordering, fixed group size 17), `release-approval-user-local-playback-v2`
(all four events for one user before the next) and
`release-approval-playback-v1` (all users once per action phase). Old sources
and results are backed up in
`target/backups/phased-playback-20261210T185741Z.tar.gz` (verified by a
`BACKUP-SHA256.json` manifest); the one-user-local scheduler and its search
results are in `target/backups/user-local-v2-before-group17.tar.gz`. Existing
`target/playback/` results are unchanged and identified by their workload name.

In paced mode, aggregate arrival `i` is scheduled at
`floor(i * 10^12 / (users * per_user_millihz))` nanoseconds, so arrivals are
evenly spaced. Within a group, arrivals cycle through users once per phase,
then move to the next phase. Each user thus gets four events in its group's
turn every `4 / per_user_rate` seconds; users are not paced independently. The
930 millihertz `playback.py` default approximates the external chart; it is not
recovered source configuration. Arrivals are open-loop: a slow evaluator does
not delay later arrivals. The pending queue is implicit in ordinal/timestamp
arithmetic, so overload allocates no queue. There are no dropped requests or
tool-execution delays. Sleep/wakeup and bookkeeping overhead count toward wall
throughput, so the generator can be a bottleneck. Only in-process policy
handling is measured, not agentgateway's SQL parsing, transport, logging,
external tools or async tasks.

Compilation persists across a run; state starts empty in each process, and
warmup events stay in history during measurement. End-to-end latency starts at
scheduled arrival and includes queueing. Service latency covers binding the
prepared event to current state, evaluation, result handling and state/history
updates. RVM builds a small input envelope holding the prepared event and the
current temporal state. Reusing an event may need a reference-counted clone.
Junco passes the prepared record to `TracePolicy::decide` and clones accepted
records into `History::push`. TLDR wraps the record with a fresh monotonic
timestamp/sequence. These costs are timed. Event preparation is untimed; its
memory is part of baseline RSS.

Only measurement-scheduled calls completed before the measurement deadline
count toward achieved throughput; calls finished during the bounded drain are
reported separately. A running synchronous evaluation cannot be interrupted at
the drain deadline; a process timeout bounds the run. Engine errors and wrong
verdicts stop the run, keep the first error, make the command exit nonzero and
are excluded from throughput medians. Policy denials are normal judgments.

A paced step passes only with at least 99% in-window completion, p99 latency of
at most 100 ms, end backlog at most start backlog plus one call, and no engine
or verdict errors. The backlog condition checks endpoint growth only.
Completion and latency thresholds are configurable. Latency histograms use
fixed memory and conservative percentile upper bounds (at most 3.125% bucket
error); means and maxima are exact. Histograms include all completed
measurement-scheduled calls, including drain; unfinished calls count as
backlog.

Capacity mode removes pacing and runs the same deterministic script prefix as
fast as possible. Latency is dispatch to completion; there is no offered rate
or sustainable-user verdict. Faster engines process longer prefixes and build
more history in the same time, so treat it as a diagnostic, not an equal-work
speedup. After all capacity runs, every engine verifies the prefix up to the
largest processed-event count (including warmup); results enter the comparison
only if this passes. Verification runs afterwards because an unpaced run's
event count is not known in advance. Full replays have no time limit by
default; `--verification-timeout SECONDS` sets one.

Each configuration/repetition rotates the first engine and starts fresh
processes. Outputs go to a new `target/playback/<timestamp>/` (or `--output`)
directory: raw configurations and engine reports, `comparison.json` and
`paced.svg` / `capacity.svg` log-log plots. The JSON includes matched
conformance reports under `conformance/`, per-run `conformance_id` links,
revision pins, source SHA-256s, engine configuration, process CPU affinity,
child CPU seconds (including timed-process setup/preflight, excluding full
verification), latency, completion and queue counters, RSS before/after and
Linux high-water RSS. Plot points are median valid throughput, bars are repeat
min/max (not confidence intervals) and crosses mark failed steps. Raw reports
keep partial progress if a later run fails. SVGs are written after the sweep.

To plot achieved/offered throughput and p99 latency from a saved report:

```sh
python3 vanilla-rego/compare/plot_playback.py PATH/TO/comparison.json
```

This writes `throughput.svg` and `capacity-and-latency.svg` beside the report.
`--by-engine` also writes per-engine versions. Points are medians across
repetitions with min/max bars; p99 is the median of per-run percentiles, not a
pooled percentile. Threshold lines come from the saved configuration.
Backlog-based verdicts stay in the JSON and do not set markers. Engine errors
and preflight refusals are marked below the axes, not plotted as zero. The
plotter rejects mixed revisions, input modes, engine configurations, rates,
durations or thresholds, and duplicate engine/count/repetition records.
Error-only reports can be plotted; empty reports fail.

For one PNG with throughput, diagnostics and a pass/fail table:

```sh
python3 vanilla-rego/compare/contrast_png.py PATH/TO/comparison.json
```

It writes `contrast.png` beside the report, or to `--output FILE.png`.

To isolate interleaving, fix users and rate and vary only group size:

```sh
python3 vanilla-rego/compare/playback_cases.py --cases junco:1024000 \
  --group-size 8 --warmup 4.3 --seconds 4.3 --cpu 2 \
  --output vanilla-rego/compare/target/playback/fixed-users-group8
```

Use a separate output directory per group size. These short probes cover the
first 8.6 s of history growth, not long-run capacity.

To run only specific engine/count pairs, without a cross-product or five
repetitions:

```sh
python3 vanilla-rego/compare/playback_cases.py \
  --cases junco:5000 junco:6000 rego:128000 rego:192000 tldr:524000 tldr:528000 \
  --cpu 2 --output vanilla-rego/compare/target/playback/selected-pairs
```

These are brackets tested on a shared local host, not universal limits. Each
pair runs one 25 s warmup + 125 s measurement after a full oracle replay in a
separate process; verification time is extra. For quick probes use `--warmup
8.6 --seconds 8.6`; `--per-user-rate` sets the rate. If CPU 2 is unavailable,
choose another allowed CPU or omit `--cpu`. Check quick estimates against the
long window: Junco's quick 3,000/3,500 bracket moved to 5,000/6,000 in long
trials. Intermediate trials are kept separately, not mixed into the final
two-count charts.

The selected-case report classifies a throughput boundary by at least 99%
in-window completion without engine errors. Latency and backlog are reported
separately; raw `sustained` flags keep the combined definition. A cap refusal
or execution timeout is an operational error, not zero throughput or a
plateau. Failed cases keep their logs and markers and do not stop the remaining
cases; the command exits nonzero if any case errored. Source/configuration
mismatches abort.

The batch saves `comparison.json` and both SVGs after each case, including
failure-only batches. `--reuse PATH/TO/comparison.json [...]` accepts saved
results only on exact source, configuration, host and CPU match, and takes the
first matching repetition, not the best. Commands, reused paths, original
strict flags, pins, source hashes and full-replay proof links are recorded.

The runner starts no worker threads. `--cpu` pins each engine process with
`taskset`; without it, execution can migrate between CPUs. Compare engines on
the same quiet host, CPU/NUMA placement, build and workload. Results from a
shared host or the short validation command are not production capacity
claims.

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
external fact; `Query` never records its candidate. The Junco adapter decides
through `TracePolicy`, appends only granted commits and unconditionally appends
observations. The old typed-event adapter ingested lock observations through
`Validator::check`; all borrowed seeds were grants under that older restriction.
The Rego adapter verifies queries emit no state mutations.

## Reproducibility and outputs

Pinned revisions:

- Junco: `ec25661c235d6237586aac408101c04dc17d7157` (upstream default-branch
  tip on December 10, 2026)
- Regorus: `159f9143dde28a3856dd18f12765a0c75e06d355`

Three isolated Cargo workspaces and lockfiles are deliberate: these engine
revisions require incompatible exact `vstd` versions. Neither dependency is
patched to force a combined executable. The archived E7 measurements used an
older Junco revision; reusing their exact fixture bytes does not reproduce their
engine version or timing boundary.

The stopped `target/playback/long-cliffs-20261210/` campaign and earlier
playback reports used Junco `726f1c7ed62ace3c3cf062807bb253d93d7dc05e`
(November 19), not the current pin. The policy provenance link above keeps the
original borrowed revision.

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
