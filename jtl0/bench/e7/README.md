# E7: jtl0 vs Junco

Separate benchmark workspace, keeping the kernel dependency-free. Junco core/history crates are
pinned to [`56a1a7b1e7ad81c7f283bb3a8cc0b8dcdbf4a794`](https://github.com/junco-org/junco-policy/commit/56a1a7b1e7ad81c7f283bb3a8cc0b8dcdbf4a794).

```sh
RUSTUP_TOOLCHAIN=1.98.1 REP=5 CPUS=8-9 ./run.sh
SCENARIOS="append1 snapshot" REP=1 ./run.sh  # focused control
```

Requires Rust 1.98.1 or later, Python 3, Linux tools (`taskset`, `flock`, `nice`), and
network access for the first dependency fetch. Uses a 6 GiB systemd scope when available.
Defaults to five repetitions and the current CPU affinity; engine order alternates each repetition.
Output is under ignored `results/latest/`; `OUT` overrides that path. The runner tests the
adapters/reporters, builds locked dependencies, serializes against another E7 runner sharing its
target directory, and fails on verdict/reference validation errors.

## Semantics and scenarios

Both adapters use integer fields `(who, where, n)`. The candidate binds the **pair**
`(who, where)`: deny if any of the newest four own-key events inside the selected window has
`n == 1`. Other keys neither match nor age those four own-key events. Junco's regex is
`All ; Test(own AND n=1) ; Union(k=0..3, N* (O N*)^k)`, where `O` matches both key
coordinates and `N` is their Boolean complement. A focused adapter test checks both coordinates
and the three/four-successor boundary.

| scenario | rounds | retention | candidates | asks |
|---|---|---|---|---|
| `windowed` | 300 | drop 16 positions every 10 rounds | 38 | 11,400 |
| `append-all` | 280 | none | 38 | 10,640 |
| `append7` | 280 | none | 7 | 1,960 |
| `append1` | 280 | none | 1 absent key | 280 |
| `snapshot` | 280 | none | 1 absent key, eight asks per snapshot | 2,240 |

All scenarios share the feed pattern: hot keys, an aged hot-once key, 24 unqueried filler keys,
eight briefly fed extra keys, and cross-resource traffic for principal 102. The windowed fixture
has 8,765 events and 29 cuts. Labels `hot`, `never_seen`, `fed_extra`, and `other_resource`
describe the generator, **not engine residency**. Warm/cold classification means queried
before/not queried before for the complete key; warm does not imply a cached unchanged snapshot.
Each ask is identified by `(round, candidate, sample)`.

| jtl0 | meaning | Junco |
|---|---|---|
| `T128` | builder `within(128)`, default armed time directory | `A128` |
| `W128` / `W512` | position window, armed directory | `A128` / `A512` |
| `D128` | position window 128, directory disarmed | `A128` |
| `default` | no external window, directory disarmed | `B` |

The windowed scenario runs every posture; controls run only `default`/`B`.
Every posture still uses `Past(1,4)`, not `Pattern::Count`.
Event timestamps are their stream positions; candidates use the next position, so the closed
time interval `[candidate.time-128, candidate.time]` selects the same events as the 128-position
reference window. Junco `A` reconstructs a fresh window history once per round, changing identity;
`B` keeps all events and ignores source retention cuts. jtl0 applies cuts to retained evidence.
Agreement therefore is not a same-information retention proof.

## Measurement and correctness

Candidate construction is excluded from decision time on both sides. Event construction,
append/push, commit, retention/window refresh, and ingestion including/excluding event
construction are reported separately. jtl0 transfers owned events rather than cloning in its
append timer. Different internal record layouts and retention strategies remain; ingestion
totals are not equivalent work or a universal engine speed ratio. RSS includes harness state.
The benchmark uses default Junco limits unless explicit budget arguments are supplied.

`e7_table.py` reports the median of per-repetition medians, their range, and within-run extrema.
Raw logs also contain correctly computed p99/p99.9 samples, but this shared, non-isolated host
does not support reliable tail-latency claims. Small cold samples are not robust rankings.
`TracePolicy` uses Junco's per-rule 16-binding cursor cache. Snapshot reuse and append
continuation are distinct: continuation depends on a residual-state reuse condition, not just
cache residency. `append1` versus `snapshot` isolates that distinction for an absent match.

`e7_join.py` requires every fixture ask in every declared repetition. It rejects duplicates,
missing asks/repetitions, nondeterministic outcomes, engine errors, and opposite allow/deny
answers; jtl0 `Uncertified` is an explicit refusal, not an error. An independent literal fixture
reference selects the window, filters by both key coordinates, and inspects the last four
own events. Every certified answer must match it, even when both adapters agree with each other.
Joins report unique asks per repetition, not asks multiplied by repetition count.

## Recorded evidence

[`results/corrected-20261203/`](results/corrected-20261203/) contains five-repetition tables,
joins, fixture counts/hashes, source/binary hashes, environment metadata and load/pressure
observations. Raw logs and generated fixtures remain under `results/latest/corrected/` locally.
Source hashes identify the measured pre-amend tree; documentation updates do not alter timed code.
The archived hash list covers benchmark sources and the kernel. Fixture bytes are reproducible
with the pinned generator; paths in captured metadata refer to the original run directory.

All five posture pairs and all four controls pass, with no flips or oracle errors.
Windowed agreement is 100% (`W128`, `D128`, `T128`), 98.95% (`W512`), and 31.75%
(`default`). Differences are jtl0 refusals after losing evidence.

**`run1-low-load/` and `run2-final-tree/` are superseded historical artifacts, not valid current
comparisons.** Their adapter bound only the principal, represented fields differently, charged
candidate construction to ingestion, computed p99.9 incorrectly, and never joined `T128`.
The new cross-resource case catches the binding error. Adding `T128` validation exposed 49
false denials in the time-directory overflow path: expired postings were filtered only for
position windows. The kernel now applies the common time-or-position window predicate; an
existing candidate-only expiry test also exercises nonresident directory lookup.

One keyed rule shape and a synthetic feed, single-threaded; no Dogwood head-to-head, general
policy workload, concurrent throughput, or formal correctness claim.
