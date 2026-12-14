# Predictability under event order

How sustainable load changes when only the interleaving of users' events
changes; policy, events and rate are fixed.

| Engine | Sustained users | Mean decision time | p99 decision time | Effect of interleaving |
|---|---:|---:|---:|---|
| TLDR | ≥400K → ≥400K | 0.8 → 0.8 µs | 3.5 → 3.5 µs | none observed |
| Regorus RVM | ≥128K → ≥128K | 5.9 → 5.5 µs | 16 → 16 µs | none observed |
| Dogwood Local Engine | 20K → 18K | 48 → 52 µs | 115 → 121 µs | −10% users; 1.1× mean, 1.1× p99 |
| Junco | 48K ¹ → 5K ² | 1.3 → 184 µs | 6.1 → 639 µs | **−90% users; 140× mean, 105× p99** |

Each cell reads *user by user → all users interleaved*.

Sustained users is the highest tested count at which at least 99% of calls
offered in the measurement window completed inside it. **≥** means passed and
not searched further, so "none observed" means no change at the tested load.
Decision time is per-call engine time at the sustained count, excluding
queueing. Exact counts: Junco 48,250 and 5,000; Dogwood 20,000 and 18,000.

¹ Memory-limited: 48,250 passed 3 of 3 runs at 100%; 50,000 exceeded the 2 GiB
cap in 3 of 3 runs. Junco retains every allowed event.
² Passed 3 of 3 runs at 99.46–99.47%; 5,500 failed 3 of 3 runs (87.9–89.6%),
and completion collapses beyond it (6,250: 62.6%, 7,500: 39.7%, 10,000: 13.3%).

Workload: release requires another actor's approval since the resource's
latest edit. Each user repeats edit → denied release → reviewer approval →
allowed release on its own resource; all users share one engine. *User by user*
plays each user's four events consecutively; *all users interleaved* plays
every user's edit, then every denied release, and so on. 0.96 calls/user/s,
open loop, 25 s warmup + 125 s measurement (same event multiset for both
orderings), one thread pinned to one CPU, 2 GiB cap per timed process. Each run
first replays its full dataset against an independent literal-history oracle.
Dogwood runs the in-memory `LocalTemporalEngine` (via `Authorizer`, temporal
partitioning on), not `DurableTemporalEngine`; no engine persists anything.
Host: 10 CPUs, 16 GiB, Ubuntu 24.04.5, Linux 7.0.0-44, shared desktop session;
single runs unless noted. Revisions, settings and caveats:
[README.md](README.md#pinned-dependencies).

## Reproduce

Requires Rust 1.98.1 (`rustup toolchain install 1.98.1`), Python 3, git,
network access and a systemd user session with cgroup v2 (for memory caps).

```sh
cd vanilla-rego/compare
# ./check_throughput.sh ENGINE USERS ORDERING   (ORDERING: 1 = user by user, all = interleaved)
./check_throughput.sh tldr    400000 1
./check_throughput.sh tldr    400000 all
./check_throughput.sh rego    128000 1
./check_throughput.sh rego    128000 all
./check_throughput.sh junco   48250  1     # 50000 1  -> ERROR (timed-run memory cap)
./check_throughput.sh junco   5000   all   # 5500 all -> FAIL
./check_throughput.sh dogwood 20000  1     # 20500 1  -> FAIL
./check_throughput.sh dogwood 18000  all   # 18750 all -> FAIL
```

Each command fetches pinned sources, verifies the full dataset against the
oracle, runs the timed measurement (3–5 minutes) and prints `PASS`,
`FAIL` or `ERROR` with achieved/offered calls per second and peak memory.
Results are written under `target/playback/`. `CPU`, `MEMORY_MAX` (2G) and
`VERIFY_MEMORY_MAX` (8G) override the defaults.
