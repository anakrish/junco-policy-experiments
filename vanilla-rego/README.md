# Temporal policies in vanilla Rego

Ordinary Rego runs on a retained **Regorus RVM**, not the interpreter. Policies
read `input.event` and `input.temporal_state` and return
`{"deny": deny, "put": put, "delete": delete}`; a generic harness applies the
mutations. Policies own the temporal summaries and expiry.
In the measured cases below, Junco was **1.11x-115.50x faster than RVM** where
it won; RVM was **2.20x-26.60x faster than Junco** where it won.

| Highest case-average time |            RVM |          Junco |
| ------------------------- | -------------: | -------------: |
| Snapshot query            | 4.650 us/query | 89.247 us/query |
| Full replay               |    6.322 us/op |   45.809 us/op |

Junco's highest query average was 19.2x higher. These maxima are across different
cases, not worst individual evaluation times.

Junco usually delivers sub-microsecond queries but shows workload-dependent
performance cliffs; RVM's query averages remain within a few microseconds across
this suite.

`deny` is a set of reasons; `put` is an object of whole-entry replacements;
`delete` is a set of keys. Empty collections contribute nothing. Keys are native
IDs or arrays, without JSON encoding. Put/delete conflicts and evaluation errors
leave state unchanged. Denied events apply mutations only in `observed` mode,
not `accepted` mode.

## Examples

### 1. Remember one fact per actor

After an actor reads resource zero, forbid their edits.
[Source](compare/policies/taint.rego).

```rego
package policy
import rego.v1

event := input.event
key := event.actor

deny contains "actor previously read resource zero" if {
    event.kind == "edit"
    input.temporal_state[key]
}

put[key] := true if {
    event.kind == "read"
    event.resource == 0
}

delete := set()
result := {"deny": deny, "put": put, "delete": delete}
```

### 2. Correlate by actor and resource

A release requires an earlier edit by that actor on that resource.
[Source](policies/junco_ever_edited.rego).

```rego
package policy
import rego.v1

event := input.event
key_for(e) := [e.actor, e.resource]

deny contains "release requires an earlier matching edit" if {
    event.kind == "release"
    not input.temporal_state[key_for(event)]
}

put[key] := true if {
    event.kind == "edit"
    key := key_for(event)
}

delete := set()
result := {"deny": deny, "put": put, "delete": delete}
```

### 3. Add a time window and delete expired evidence

Access requires a login for the same partition/user within 3600 seconds,
inclusive. Expired entries are deleted unless refreshed by this event.
Assumes ordered integer-second timestamps. [Source](policies/recent_login.rego).

```rego
package policy
import rego.v1

event := input.event
key_for(e) := [e.partition, e.user]

fresh(ts) if {
    age := event.ts - ts
    age >= 0
    age <= 3600
}

has_login if {
    entry := input.temporal_state[key_for(event)]
    fresh(entry.ts)
}

deny contains "a successful login within the last hour is required" if {
    event.kind == "access_request"
    not has_login
}

put[key] := {"partition": event.partition, "user": event.user, "ts": event.ts} if {
    event.kind == "login_response"
    event.success == true
    key := key_for(event)
}

delete contains key if {
    some key, entry in input.temporal_state
    not fresh(entry.ts)
    not put[key]
}

result := {"deny": deny, "put": put, "delete": delete}
```

More examples cover [approval/refund sequences](policies/request_approval_refund.rego),
[rolling sums](policies/rolling_sum.rego), [distinct users](policies/distinct_users.rego),
and [key-local newest-four checks](policies/keyed_last_four.rego).
State starts empty and lives in memory. Unwindowed policies need lifecycle
deletion to bound key growth; the harness has no automatic TTL.

## Reproduce

Requires Rust **1.98.1**, Python 3, and a native C build toolchain for mimalloc.
From `vanilla-rego/`:

```sh
# Tests
cargo +1.98.1 test --locked

# Verified example replay
cargo +1.98.1 run --locked --release -- run \
  policies/recent_login.rego fixtures/recent_login.json

# Comparison smoke test
python3 compare/run.py --test

# Full matched benchmarks, engines run sequentially
python3 compare/run.py -- --noplot

# Standalone compilation and fixture replay
CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2 \
  cargo +1.98.1 bench --locked --bench temporal -- --noplot
```

Criterion uses **30 samples, 500 ms warmup, and 2 s target measurement** per case.
Both engines consume the same verified traces. Results:
`compare/target/comparison.json`. [Methodology and provenance](compare/README.md).

Single-thread multi-user load test:
[matched playback sweep](compare/README.md#multi-user-playback-capacity). It
measures offered/achieved judgments, queueing latency, errors and memory under
an assumed workload, not the external Junco stress-test script.

### RVM resource limits

RVM uses tracking mimalloc with **64 KiB additional live allocation,
10,000 instructions, and 5 ms wall time per evaluation**, checking the timer
every 16 work units. These cooperative limits exclude retained state and host
input/mutation work. Junco uses its system allocator and existing engine defaults.

## Results

Measured **2026-12-04** on a shared AMD Ryzen 9 8945HX machine, 16 logical CPUs,
with native keys and the limits above. All **37 matched cases** completed without
limit failures.

Workloads: Junco progress seeds, local cache-audit streams, and E7 fixtures.
[Estimates, confidence intervals, configuration and revision pins](compare/results/native-keys-budgeted.json).
Times are shared-machine averages, **not tail latencies**.

### Full replay: microseconds per logical operation

Includes input construction, seeds/feeds/queries, decisions, state updates, and
verdict checks. Excludes compilation, file loading/JSON decoding, and reset.

| Scenario | Junco us/op | Rego RVM us/op | Faster |
| --- | ---: | ---: | --- |
| Growing, 1 key, 500 events | 0.175 | 3.356 | 19.14x faster Junco |
| Growing, 1 key, 8000 events | 0.177 | 3.405 | 19.24x faster Junco |
| Growing, 20 keys, 500 events | 3.076 | 3.407 | 1.11x faster Junco |
| Growing, 20 keys, 8000 events | 45.809 | 3.369 | **13.60x faster Rego** |
| Frozen, 1 key, 8000 events | 0.123 | 3.696 | 30.12x faster Junco |
| Frozen, 20 keys, 8000 events | 0.142 | 3.718 | 26.24x faster Junco |
| Witness, 1 key, gap 0, history 8000 | 0.193 | 3.351 | 17.33x faster Junco |
| Witness, 1 key, gap 7999, history 8000 | 0.181 | 3.330 | 18.44x faster Junco |
| Witness, 17 keys, gap 0, history 8000 | 7.306 | 3.328 | **2.20x faster Rego** |
| Witness, 17 keys, gap 7983, history 8000 | 0.209 | 3.474 | 16.63x faster Junco |
| E7 append-all | 27.177 | 5.453 | **4.98x faster Rego** |
| E7 append7 | 0.129 | 6.070 | 47.10x faster Junco |
| E7 append1 | 0.055 | 6.322 | 115.50x faster Junco |
| E7 snapshot trace | 0.058 | 6.025 | 103.19x faster Junco |
| Prior edit, history 16 | 0.136 | 2.973 | 21.81x faster Junco |
| Prior edit, history 4096 | 0.130 | 2.832 | 21.85x faster Junco |
| Prior edit, history 8192 | 0.130 | 2.904 | 22.40x faster Junco |
| Prior edit, history 16384 | 0.129 | 2.812 | 21.80x faster Junco |
| Approval, history 16 | 0.144 | 3.494 | 24.26x faster Junco |
| Approval, history 4096 | 0.137 | 3.125 | 22.74x faster Junco |
| Approval, history 8192 | 0.136 | 3.166 | 23.27x faster Junco |
| Approval, history 16384 | 0.137 | 3.171 | 23.22x faster Junco |

### Snapshot queries: microseconds per query

Warmed, unchanged state; includes evaluation, result handling, and verdict checks.
Excludes seeding and candidate preparation. Audit histories contain 8000 events.

| Scenario | Junco us/query | Rego RVM us/query | Faster |
| --- | ---: | ---: | --- |
| Frozen, 1 key | 0.098 | 3.331 | 34.01x faster Junco |
| Frozen, 20 keys | 0.291 | 3.382 | 11.60x faster Junco |
| Witness, 1 key, gap 0 | 0.101 | 3.264 | 32.29x faster Junco |
| Witness, 1 key, gap 7999 | 0.102 | 3.255 | 31.93x faster Junco |
| Witness, 17 keys, gap 0 | 89.247 | 3.356 | **26.60x faster Rego** |
| Witness, 17 keys, gap 7983 | 0.268 | 3.346 | 12.50x faster Junco |
| E7 repeated absent key | 0.082 | 3.954 | 48.31x faster Junco |
| Prior edit, history 16 | 0.098 | 3.426 | 34.96x faster Junco |
| Prior edit, history 4096 | 0.097 | 3.425 | 35.16x faster Junco |
| Prior edit, history 8192 | 0.098 | 3.440 | 35.16x faster Junco |
| Prior edit, history 16384 | 0.097 | 3.438 | 35.28x faster Junco |
| Approval, history 16 | 0.098 | 4.625 | 47.17x faster Junco |
| Approval, history 4096 | 0.099 | 4.605 | 46.69x faster Junco |
| Approval, history 8192 | 0.098 | 4.650 | 47.28x faster Junco |
| Approval, history 16384 | 0.099 | 4.630 | 46.74x faster Junco |

Standalone: 15 compilation cases at **50.11-226.81 us/policy**; 19 fixture replays
at **3.00-15.19 us/event**. [Results](compare/results/native-keys-standalone.json).

## Inference

**Junco is fast when its caches work well:** roughly 0.1 us/query, winning 33 of
37 cases. RVM evaluation and mutation handling cost several microseconds.

**Junco's cost can grow sharply with history and binding diversity.** With 20
keys, growing replay rises from 3.08 us/op at 500 events to 45.81 us/op at 8000;
one-key replay stays near 0.18 us/op. Recent-witness queries with 17 keys reach
89.25 us/query.

**Policy-specific summaries beat Junco in four cases**, suggesting opportunities
for better incremental summaries, indexing, or caching in Junco. The comparison
does not identify the exact engine change needed.

These selected workloads are not an overall win-rate estimate. Different APIs,
representations, and allocators also contribute; replay and query-only timings
must remain separate.
