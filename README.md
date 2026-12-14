# [junco-policy](https://github.com/junco-org/junco-policy) experiments

## Predictability under event order

[Results and reproduction](vanilla-rego/compare/PREDICTABILITY.md).

## Vanilla Rego temporal policies

[`vanilla-rego/`](vanilla-rego/) uses a retained Regorus RVM instance and a
policy-agnostic state harness. Ordinary Rego rules return denials, keyed state
replacements, and deletions. Its Criterion end-to-end replay benchmarks include
input preparation, RVM evaluation, and state maintenance.
The [matched comparison suite](vanilla-rego/compare/) runs Junco and RVM over
shared traces borrowed from Junco's progress benchmarks and the local cache
audit/E7 scenarios.

Across 37 matched cases, Junco won 33 (1.11x-115.50x faster) and RVM won four
(2.20x-26.60x faster). Junco usually delivers sub-microsecond queries but shows
workload-dependent performance cliffs; RVM's query averages remain within a few
microseconds across this suite. The highest case-average snapshot query times
were 89.247 us for Junco and 4.650 us for RVM, on different cases, not worst
individual calls.

See the [Rego examples, reproduction commands, and full results](vanilla-rego/README.md).

## Independent temporal engine: jtl0

[`jtl0/`](jtl0/) contains the bounded, dependency-free temporal policy engine, its tests,
and the corrected five-repetition [Junco comparison](jtl0/bench/e7/README.md).
It is an independent implementation, not part of Junco. Build and test from `jtl0/`;
the benchmark is a separate workspace under `jtl0/bench/e7/`.

## Junco [`56a1a7b`](https://github.com/junco-org/junco-policy/commit/56a1a7b1e7ad81c7f283bb3a8cc0b8dcdbf4a794) (2026-12-01)

Latest upstream revision checked on 2026-12-02. The new
[`09-latest-audit`](09-latest-audit/) package contains eight audit binaries plus a
`validation` binary that separates compilation, evaluation, source cloning, and
documented behavior. **All 21 original audit IDs are presented individually
below**, even where they share a binary, fixture, or underlying mechanism.

**Confirmed** means the scoped behavior reproduced, not that it is an independent
defect. **Corrected** means the original attribution or magnitude needed revision.
**Documented behavior** means it reproduced but matches the API contract.
Commands in the table are binary names and arguments; full invocations and
captured output appear in each finding's section.

| Finding | Status | Takeaway at this revision | Repro |
| --- | --- | --- | --- |
| [F1: Cursor-cache speedup](#f1-cursor-cache-speedup) | Confirmed | **At 32k events, cache ON/OFF differs by ~517x.** | `cache_ab ab` |
| [F2: Binding working-set cliff](#f2-binding-working-set-cliff) | Confirmed | **Cycling through 20 binding tuples makes cache ON approximately as expensive as OFF.** | `cache_ab ab` |
| [F3: Scanned-event attribution](#f3-scanned-event-attribution) | Confirmed | **17 cyclic keys scan 3,499.5 events/decision late in a 4,000-event stream.** | `count 4000` (instrumented) |
| [F3b: Witness distance](#f3b-witness-distance) | Confirmed | **With 17 keys, moving the witness from the endpoint to ~32k events back changes ~485 ns to ~404 us.** | `cache_ab witness 32000` |
| [F4: Wrapper recompilation](#f4-wrapper-recompilation) | Confirmed | **The actual wrapper takes ~54 ms where a retained policy takes ~180 ns.** | `validation timings` |
| [F5: Rule-width decision cost](#f5-rule-width-decision-cost) | Corrected | **The wide fixture takes ~55 ms to compile, not a millisecond per decision.** Its first decision takes ~10 us. | `validation timings` |
| [F6: Per-rule reservation](#f6-per-rule-reservation) | Confirmed | **Each compiled rule reserves 600 KiB of graph space.** 1,024 trivial Validator rules retain ~39 MB RSS. | `mem rules` |
| [F7: Default and configured limits](#f7-default-and-configured-limits) | Confirmed | **Limits are unset by default; 8 MiB `mlimit` accepts six rules before rejecting the seventh.** | `mem rules` |
| [T1: Rules times history](#t1-rules-times-history) | Confirmed | **64 rules over 20k events take ~16.3 ms per absence decision.** | `trace fanout` |
| [T2: Compile-time amplification](#t2-compile-time-amplification) | Corrected | **Width 44 takes ~34 ms to compile versus ~0.16 ms at width 8.** Constructor metering exists; `Not` is not charged zero bytes. | `validation limits` |
| [T3: Accepted but unusable](#t3-accepted-but-unusable) | Confirmed | **Width 48 compiles, then fails evaluation with one committed event.** | `validation limits` |
| [T4: TracePolicy memory floor](#t4-tracepolicy-memory-floor) | Confirmed | **1,024 trivial rules in one TracePolicy retain ~47 MB RSS.** | `trace rules 1024 0` |
| [T5: Candidate retention](#t5-candidate-retention) | Confirmed | **20k distinct short candidate names retain ~3.52 MB without appends.** | `trace intern` |
| [T6: Deep-rule crash attribution](#t6-deep-rule-crash-attribution) | Corrected | **Source cloning overflows the stack; directly compiling 80,000-deep owned trees succeeds.** | `validation deep not 80000`; `validation clone not 80000` (aborts) |
| [T7: Memory amplification](#t7-memory-amplification) | Corrected | **A wide rule retains ~835 kB RSS: ~1.36x the 600 KiB reservation**, not 8x the bytes charged. | `shapes rss star-union 1536 16` |
| [T8: Candidate payload cost](#t8-candidate-payload-cost) | Confirmed | **An unused 64 KiB field costs ~56 us per decision, versus ~1 us for 1 KiB.** | `validation payload` |
| [T9: Domain-arena exhaustion](#t9-domain-arena-exhaustion) | Confirmed | **New values can fail persistently after arena exhaustion.** Recreating a same-arity store does not recover it. | `more poison 32 50000`; `more coord 4096 40000`; `more ints 300000`; `validation sharing` |
| [T9b: One-branch failure boundary](#t9b-one-branch-failure-boundary) | Confirmed | **Width 44 works; width 45 fails at history length 1.** This is a boundary case of T3, not another mechanism. | `more band 44 3000`; `more band 45 3000` |
| [C1: Missing candidate fields](#c1-missing-candidate-fields) | Documented behavior | **A missing head field does not select the rule.** A different same-type value also grants; a wrong-type value errors. | `validation presence` |
| [C5: Audit-mode history failures](#c5-audit-mode-history-failures) | Documented behavior | **Audit mode returns history failures**, even though policy denials are non-enforcing. | `oracle auditx 4096 800`; `oracle auditx 8 6000` |
| [S2: First-violation diagnostics](#s2-first-violation-diagnostics) | Documented behavior | **Multiple violations return the first diagnostic.** Evaluation short-circuits rather than evaluating every later rule. | `oracle multi` |

### Environment and exact dependency fetch

Linux 7.0.0-44-generic, x86_64; AMD Ryzen 9 8945HX, 16 logical CPUs,
approximately 15.6 GiB RAM. Rust/Cargo 1.98.1; timed runs pinned to cores 2-5.
Measurements are observations on a shared host, not latency guarantees or a
cross-version performance comparison.

All five Junco dependencies use the exact Git revision
**`56a1a7b1e7ad81c7f283bb3a8cc0b8dcdbf4a794`**, not a branch or local path.
`build.sh` runs `cargo fetch --locked` before building. The committed
[`Cargo.lock`](09-latest-audit/Cargo.lock) also locks transitive dependencies;
no separate Junco checkout is required for these new repros.

From the experiments repository root:

```sh
(cd 09-latest-audit && ./build.sh)
(cd 09-latest-audit && python3 run.py --cpus 2-5)
```

Omit `--cpus` to run without `taskset`. Linux and Python 3 are required.
The runner checks expected outcomes and deterministic counters, rather than
machine-specific timing thresholds. It uses separate processes for probe
commands and a separate `target/counters` build for instrumented work counts.
The intentional clone crash is excluded from the default runner.

Selected output below is copied from the full
[`repro.log`](09-latest-audit/repro.log); the expected clone abort has its own
[`clone.log`](09-latest-audit/clone.log). Both were captured on 2026-12-02.
The complete default run passed all pinned outcome checks.

### F1: Cursor-cache speedup

**Confirmed.** One binding key on a growing history is fast with retained cursor
progress and becomes much more expensive when that cache is disabled.

```sh
(cd 09-latest-audit && ./target/release/cache_ab ab)
```

```text
-- working set = 1 binding key (fits the 16-slot cache) --
  n=   500 cache_on=     531.6ns cache_off=      4082.0ns ratio=      7.7x denials=0/0
  n= 32000 cache_on=     498.2ns cache_off=    257655.1ns ratio=    517.2x denials=0/0
```

The rule, event stream, and verdicts are unchanged. This establishes dependence
on cached progress for this workload, not that every rule has the same cost.

### F2: Binding working-set cliff

**Confirmed for cyclic working sets.** Twenty distinct binding tuples exceed
the 16-entry cursor cache and make ON approximately as expensive as OFF.

```sh
(cd 09-latest-audit && ./target/release/cache_ab ab)
```

```text
-- working set = 1 binding key (fits the 16-slot cache) --
  n= 32000 cache_on=     498.2ns cache_off=    257655.1ns ratio=    517.2x denials=0/0
-- working set = 20 binding keys (exceeds the 16-slot cache) --
  n= 32000 cache_on=  203937.8ns cache_off=    201010.7ns ratio=      1.0x denials=0/0
```

Candidate diversity, not the rule or verdict, changes. More than 16 keys alone
is not sufficient for an expensive decision: reuse pattern and witness distance
matter too (F3b). F1 and F2 intentionally share one paired A/B repro.

### F3: Scanned-event attribution

**Confirmed, scoped to this append-on-grant stream.** Instrumented counters
attribute the slowdown to rescanning, rather than relying on timing ratios.

```sh
(cd 09-latest-audit && ./target/counters/release/count 4000)
```

```text
  fits cache (1 binding key)         events_scanned/decision: early=     1.0 late=      1.0 history_len=4000
  fits cache (15 binding keys)       events_scanned/decision: early=    14.9 late=     15.0 history_len=4000
  thrashes cache (17 binding keys)   events_scanned/decision: early=   499.5 late=   3499.5 history_len=4000
  cursor cache disabled              events_scanned/decision: early=   499.5 late=   3499.5 history_len=4000
```

The 15-key arm appends on every decision: it measures catching up on intervening
appends, not a universal 15-event floor on frozen histories. The instrumented
binary is built separately and is not used for wall-clock measurements.

### F3b: Witness distance

**Confirmed.** A cold backward fold can settle near the endpoint instead of
scanning the whole history. With the same 17-key working set, distance changes
the cost from roughly 485 ns to 404 us.

```sh
(cd 09-latest-audit && ./target/release/cache_ab witness 32000)
```

```text
  keys=  1 gap_from_end=     0      480.9 ns/decision denials=40
  keys= 17 gap_from_end=     0      484.5 ns/decision denials=680
  keys= 17 gap_from_end= 31982   404355.8 ns/decision denials=680
```

All these candidates deny. A far witness makes rebuilding expensive; absence
can require scanning the whole history because there is no witness to stop at.

### T1: Rules times history

**Confirmed.** Absence scans grow with both rule count and history length.

```sh
(cd 09-latest-audit && ./target/release/trace fanout)
```

```text
  rules=   1 len=  20000 keys= 20 compile=     0.1ms     257672.1 ns/decision denials=0/400
  rules=  16 len=  20000 keys= 20 compile=     0.4ms    4000082.5 ns/decision denials=0/400
  rules=  64 len=  20000 keys= 20 compile=     1.8ms   16303112.9 ns/decision denials=0/400
  rules=  16 len=   2000 keys= 20 compile=     0.3ms     410059.1 ns/decision denials=0/400
  rules=  16 len=  80000 keys= 20 compile=     0.5ms   16312993.7 ns/decision denials=0/400
  rules=  16 len=  20000 keys=  1 compile=     0.2ms     247606.1 ns/decision denials=0/20
```

Every decision grants because the required read never occurred. The 1-key
control includes its first cold decision, amortized over only 20 calls.

### F4: Wrapper recompilation

**Confirmed through the actual RulePolicy API.** The wrapper recompiles for each
candidate; a retained TracePolicy amortizes that construction.

```sh
(cd 09-latest-audit && ./target/release/validation timings)
```

```text
width=64 len=4000 compile_us=463.9 first_decide_us=4.7 warm_ns=174.1 actual_wrapper_us=502.5 graph_charge=614429
width=256 len=4000 compile_us=6201.1 first_decide_us=1.6 warm_ns=180.0 actual_wrapper_us=6201.9 graph_charge=614400
width=768 len=4000 compile_us=55116.3 first_decide_us=10.2 warm_ns=184.4 actual_wrapper_us=54260.2 graph_charge=614400
width=768 len=20000 compile_us=55237.3 first_decide_us=8.9 warm_ns=193.7 actual_wrapper_us=54087.5 graph_charge=614400
```

The actual wrapper is measured, not just a simulated rebuild. The first-decision
timer excludes compilation; the warm loop reuses the same policy and candidate.

### F5: Rule-width decision cost

**Corrected: the millisecond-per-decision claim did not reproduce for this
fixture.** The wide-union "cold" arm in `cliffs successor` includes compilation.
Separating the phases places the large cost in construction, overlapping F4.

```sh
(cd 09-latest-audit && ./target/release/validation timings)
```

```text
width=64 len=4000 compile_us=463.9 first_decide_us=4.7 warm_ns=174.1 actual_wrapper_us=502.5 graph_charge=614429
width=768 len=4000 compile_us=55116.3 first_decide_us=10.2 warm_ns=184.4 actual_wrapper_us=54260.2 graph_charge=614400
```

Width 768 takes about 55 ms to compile, 10 us for the first decision, and 184 ns
for a warm decision. This correction does not claim that every wide-rule shape
is cheap to evaluate.

### T2: Compile-time amplification

**Compile amplification confirmed; attribution corrected.** Increasing the
intersection-of-complements width from 8 to 44 increases construction from
about 0.16 ms to 34 ms.

```sh
(cd 09-latest-audit && ./target/release/validation limits)
```

```text
intersect-not width=8 rlimit=None compile_ms=0.16 decide=Ok(Deny { failed_precondition: "hit", allowed_fixes: [] })
intersect-not width=44 rlimit=None compile_ms=33.96 decide=Ok(Deny { failed_precondition: "hit", allowed_fixes: [] })
intersect-not width=44 rlimit=Some(128) compile_ms=33.73 decide=Ok(Deny { failed_precondition: "hit", allowed_fixes: [] })
```

Constructor metering exists in this revision, but it is not an elapsed-time
limit. `Not` pays for a node: the zero in its weight calculation means no extra
variable-length child array, not zero graph bytes.

### T3: Accepted but unusable

**Confirmed.** Width 48 passes construction, then fails its first evaluation
with a non-empty history, including when `rlimit` is configured.

```sh
(cd 09-latest-audit && ./target/release/validation limits)
```

```text
intersect-not width=44 rlimit=None compile_ms=33.96 decide=Ok(Deny { failed_precondition: "hit", allowed_fixes: [] })
intersect-not width=48 rlimit=None compile_ms=18.08 decide=Err(GraphBudget { limit: 102400 })
intersect-not width=48 rlimit=Some(128) compile_ms=17.84 decide=Err(GraphBudget { limit: 102400 })
```

The probe appends one event after successful compilation and before deciding.
Compilation success does not guarantee that derivatives fit the graph budget.
T9b independently locates this mechanism's one-branch failure boundary.

### T9b: One-branch failure boundary

**Confirmed; overlaps T3.** One additional branch separates a working policy
from one that fails at history length 1.

```sh
(cd 09-latest-audit && ./target/release/more band 44 3000)
(cd 09-latest-audit && ./target/release/more band 45 3000)
```

```text
  k= 44 no failure in 3000 events
  k= 45 decides fine for 1 events, then fails: GraphBudget { limit: 102400 }
```

The band probe queries before appending, so its successful first iteration is
the empty history; failure begins at length 1. This is not a second independent
defect in addition to T3.

### F6: Per-rule reservation

**Confirmed.** Each compiled rule reserves six 100 KiB graph arenas, regardless
of occupancy. The trivial-rule arm retains about 39 MB RSS for 1,024 rules.

```sh
(cd 09-latest-audit && ./target/release/mem rules)
```

```text
  n=  1024 width=    0 mlimit=    unset accepted=  1024 after_add=   39325696 peak=   39329792 held=   39329792 (38408 B/rule) vsz=   656986112 None
```

The 600 KiB reservation is distinct from resident memory: not every reserved
page is touched. This arm uses Validator rules; T4 measures the floor inside
one TracePolicy.

### F7: Default and configured limits

**Confirmed, with corrected sizing guidance.** `Store::new` leaves limits unset.
An 8 MiB `mlimit` accepts six rules, then rejects the seventh reservation.

```sh
(cd 09-latest-audit && ./target/release/mem rules)
```

```text
  n=  1024 width=    0 mlimit=    unset accepted=  1024 after_add=   39325696 peak=   39329792 held=   39329792 (38408 B/rule) vsz=   656986112 None
  n=  1024 width=    0 mlimit=  8388608 accepted=     6 after_add=      12288 peak=      12288 held=      12288 (2048 B/rule) vsz=   656154624 Some("Runtime(Limit(MemoryLimitExceeded { usage: 4300800, limit: 4194304 }))")
```

Graph receives half of `mlimit`. A 100-rule pack alone reserves 61.44 MB graph,
requiring at least **122.88 MB total `mlimit`**, plus other charged data, not
roughly 60 MB total.

### T4: TracePolicy memory floor

**Confirmed for the per-rule floor.** One TracePolicy with 1,024 trivial rules
retains about 47 MB RSS, or 46 kB/rule in this run.

```sh
(cd 09-latest-audit && ./target/release/trace rules 1024 0)
```

```text
  rules=  1024 k=   0 compile=      38.7ms d_rss=    47116288 (   46012 B/rule) vsz=   657227776
```

Each invocation is a fresh process. This demonstrates retained rule memory,
not transient compiler allocations. T7 separately measures width amplification.

### T7: Memory amplification

**RSS growth confirmed; the budget comparison is corrected.** A width-1,536
star-union rule retains about 835 kB/rule in this arm.

```sh
(cd 09-latest-audit && ./target/release/shapes rss star-union 1536 16)
```

```text
  star-union     k=  1536 rules=   16 compile=    1694.8ms d_rss=    13365248 (    835328 B/rule) vsz=    26705920
```

The 100 KiB `MAX_GRAPH_BYTES` cap accounts for graph payload, not the actual
600 KiB reservation charged to `mlimit`. The observed RSS is about 8.16x that
payload cap but **1.36x the reservation**, not 8x the bytes the budget charges.
`mlimit` is not documented as a process RSS limit.

### T5: Candidate retention

**Confirmed, bounded by T9's exhaustion.** Distinct candidate names retain
memory even though this probe never appends candidates to history.

```sh
(cd 09-latest-audit && ./target/release/trace intern)
```

```text
  rounds=   2000 fresh=false pad=   0 compile=    0.1ms d_rss=       86016 (    43.0 B/round) denials=0 errors=0
  rounds=   2000 fresh= true pad=   0 compile=    0.0ms d_rss=      286720 (   143.4 B/round) denials=0 errors=0
  rounds=  20000 fresh= true pad=   0 compile=    0.0ms d_rss=     3518464 (   175.9 B/round) denials=0 errors=0
```

RSS deltas are allocator-sensitive and these rows share a process; this is not
a precise per-value allocation model. The longer padded-name arm in the full
log reaches exhaustion and explicitly counts its errors. Retention belongs to
the process-wide shared interner, not only the lifetime of an individual Store.

### T9: Domain-arena exhaustion

**Confirmed, including failed recovery after store recreation.** A fixed 1 MiB
arena per shared arity/coordinate eventually rejects new distinct values.
Both ingest and candidate encoding encounter it, including numeric values.

```sh
(cd 09-latest-audit && ./target/release/more poison 32 50000)
(cd 09-latest-audit && ./target/release/more coord 4096 40000)
(cd 09-latest-audit && ./target/release/more ints 300000)
(cd 09-latest-audit && ./target/release/validation sharing)
```

```text
  big=     32 rounds= 50000 phaseA_errs= 23508/50000 firstA@round= 26492 after   1059720 bytes: ArenaExhausted   | phaseB(already-interned, tiny) ok= 500 err=   0 | phaseC(NEW distinct tiny) err=100000/100000 firstC@0
  big=  4096 rounds= 40000 history-push errs= 39745/40000 first=#255 ArenaExhausted | candidate errs= 39745/40000 first=#255 ArenaExhausted
  distinct_ints=   300000 errs= 366984 first=#116508 ArenaExhausted d_rss=89423872 (298.1 B/value)

original store first_error=Some((255, ArenaExhausted))
fresh same-arity store new_value=Err(ArenaExhausted)
fresh same-arity store existing_value=Ok(())
```

The sharing probe drops the original Store and History before creating a new
same-arity Store. Recreating it does not reset the arena. Already-interned
values can still work while new values fail; this is not failure of every
request, nor a claim of indefinitely unbounded interner growth.

### T8: Candidate payload cost

**Confirmed as an integration cost, not by itself a semantic bug.** Candidate
encoding processes payload in fields the rule does not reference.

```sh
(cd 09-latest-audit && ./target/release/validation payload)
```

```text
prebuilt_candidate unused_bytes=1024 engine_only_ns=1052.3
prebuilt_candidate unused_bytes=65536 engine_only_ns=56106.9
```

The candidate is built once, outside the measured loop, and every decision
grants. All fields are encoded and validated, including the unused field.
Linear work in input size is an integration cost, not by itself a semantic bug.

### T6: Deep-rule crash attribution

**Corrected: the abort is in source cloning, not direct owned compilation.**
The original deep-rule probe cloned its source after printing "stage compile",
before it actually called the compiler. These repros separate those operations.

```sh
(cd 09-latest-audit && ./target/release/validation deep not 80000)
(cd 09-latest-audit && ./target/release/validation deep not 80000 128)
# Intentionally aborts this child process. Do not run without the subshell:
(cd 09-latest-audit && ulimit -c 0 && ./target/release/validation clone not 80000)
```

```text
kind=not depth=80000 rlimit=None compile_ms=9.058 result=ACCEPTED
kind=not depth=80000 rlimit=Some(128) compile_ms=0.484 result=Runtime(Limit(ResourceLimitExceeded { used: 128, limit: 128 }))
```

The default run also accepts depth 80,000 for star, union, concat, and intersect.
The separate clone-only run aborts before compiler entry:

```text
stage source clone BEFORE compiler entry

thread 'main' (2063056) has overflowed its stack
fatal runtime error: stack overflow, aborting
returncode=-6 (expected SIGABRT)
```

The last line is the capture harness's checked subprocess return code.
`RulePolicy` clones sources too, so this is not a claim that every public path
is safe for arbitrarily deep source trees.

### C1: Missing candidate fields

**Reproduced, documented behavior.** A constant head selects matching values,
not records missing that field. A different same-type value also does not select
it; a wrong-type value instead returns an encoding error.

```sh
(cd 09-latest-audit && ./target/release/validation presence)
```

```text
matching: trace=Ok(Deny { failed_precondition: "hit", allowed_fixes: [] }) wrapper=Some(RuleDenial { event: Record([("action", Str("edit")), ("resource", Int(0))]), failed_precondition: "hit", allowed_fixes: [] })
different_same_type: trace=Ok(Grant) wrapper=None
absent: trace=Ok(Grant) wrapper=None
wrong_type: trace=Err(FieldType { field: "resource", expected: Int, found: Str }) wrapper=Some(RuleDenial { event: Record([("action", Str("edit")), ("resource", Str("wrong"))]), failed_precondition: "policy failed: field resource holds int values, got string", allowed_fixes: [] })
```

The original "wrong value denied, absent granted" contrast confounded wrong
types with value mismatches. Missing-field behavior agrees with the sparse-head
contract; required input schema must be validated separately.

### C5: Audit-mode history failures

**Reproduced, documented behavior.** Policy denials are non-enforcing in audit
mode, but a failed history append is still returned as an error.

```sh
(cd 09-latest-audit && ./target/release/oracle auditx 4096 800)
(cd 09-latest-audit && ./target/release/oracle auditx 8 6000)
```

```text
  big= 4096 rounds=   800 audit_reported_denials=   545 enforced_denials_returned=   545 first="policy failed: history arena exhausted"
  big=    8 rounds=  6000 audit_reported_denials=     0 enforced_denials_returned=     0 first=""
```

The rule denies nothing here. Large distinct values cause T9's exhaustion;
small values are the control. This can disrupt a shadow rollout, but is not an
undocumented conversion of report-only policy denials into enforcement.

### S2: First-violation diagnostics

**Reproduced, documented behavior.** Multiple applicable violations produce the
first diagnostic, not an aggregate of all failures.

```sh
(cd 09-latest-audit && ./target/release/oracle multi)
```

```text
  only the LATER rule matches the history
    rules=2 DENY msg="B" (expect: B must deny)
  only the EARLIER rule matches
    rules=2 DENY msg="A" (expect: A must deny)
  BOTH match; only the first diagnostic is reported
    rules=2 DENY msg="A" (expect: at least one denial)
  deny counts across 8 rules, all matching
    rules=8 DENY msg="F" (expect: deny)
```

The later-only case rules out masking a denial behind an earlier passing rule.
It does not prove every rule runs after a denial: evaluation short-circuits on
the first violation. The original audit's "every rule is evaluated" claim is
incorrect.

### Semantic controls

These are negative controls, not additional findings or replacements for any
of the 21 audit IDs above.

```sh
(cd 09-latest-audit && ./target/release/oracle exh 1 5)
(cd 09-latest-audit && ./target/release/oracle exh 1 6 long)
(cd 09-latest-audit && ./target/release/oracle exh 1 6 wrap)
```

```text
differential: checked=88704 mismatches=0 wrapper_divergences=0 skipped(fixture/limits)=28800
differential: checked=44352 mismatches=0 wrapper_divergences=0 skipped(fixture/limits)=14400
differential: checked=88704 mismatches=0 wrapper_divergences=0 skipped(fixture/limits)=28800
```

The differential sampled **221,760 cases**, not the original audit's entire
105-million-case corpus.

### Reading these findings

Every original ID has its own row, status, command, and evidence section.
Some findings intentionally share repros: F1/F2/F3 explain related cache effects,
F4/F5 separate wrapper and decision cost, F6/T4/T7 describe different memory
measurements, and T3/T9b describe the same failure mechanism and its boundary.
These are 21 traceable audit entries, not a claim of 21 independent defects.

## Junco [`11d73da`](https://github.com/junco-org/junco-policy/commit/11d73dab3153db09785becb1a830e81d57f1a7f6) (2026-11-19)

Historical measurements below are preserved from the earlier API and revision.
Their commands require that earlier local checkout; they are not results for
`56a1a7b`.

| Folder | Takeaway |
| --- | --- |
| [01-batch-hog](01-batch-hog/) | **Distinct batch events recompile the same rules, reaching ~415 MiB RSS.** |
| [02-intern-decide-hog](02-intern-decide-hog/) | **Denied candidates drive RSS to ~39 MiB without any history appends.** |
| [03-cursor-thrash](03-cursor-thrash/) | **One extra resource ID makes decisions ~4,000x slower.** |
| [04-match-hog](04-match-hog/) | **A rule compiles, then takes ~31 ms per decision to return an error.** |
| [05-compile-hog](05-compile-hog/) | **A single policy takes ~6 seconds to compile**, despite per-rule graph budgets. |
| [06-successor-hog](06-successor-hog/) | **257 event classes make the same policy ~5x slower than 256.** |
| [07-slow-policy](07-slow-policy/) | **One extra caller makes 32 rules ~2,070x slower.** |
| [08-state-cache-hog](08-state-cache-hog/) | **Redundant rule syntax drives process RSS to ~115 MiB despite graph budgets.** |

### Historical dev environment

Linux 7.0.0-43-generic, x86_64; AMD Ryzen 9 8945HX, 16 logical CPUs, 23 GiB RAM.<br>
Rust/Cargo 1.98.1; local `junco-policy/` checkout at `11d73da` (clean).

Run the command blocks from the repository root, with rustup installed and the
local `junco-policy/` checkout present.

### 01-batch-hog

Audit mode denies and appends all events. RSS is sampled inside the final
observer while the compiled judges are still alive.

```sh
(cd 01-batch-hog && cargo run --release)
```

```text
batch_len=1000; audit mode, all decisions denied and appended
rules    distinct   check_ms  RSS before KiB  RSS during KiB
    1           1       0.35            2536            2872
    1        1000      21.78            2776           39248
    4           1       0.37           38900           39164
    4        1000      76.67           25776          159488
    8           1       0.30          159364          159444
    8        1000     148.17          159444          424560
```

Captured with an 8 GiB virtual-memory ceiling and a 60 CPU-second limit.
A 2 GiB virtual ceiling caused allocation errors despite much lower RSS.

### 02-intern-decide-hog

Principal and resource IDs are each 256 bytes; every row runs in a fresh process.
The final RSS sample is taken after dropping the policy and history, with the
store still alive.

```sh
(cd 02-intern-decide-hog && cargo run --release)
```

```text
empty history; 256-byte principal and resource IDs; fresh process per row
decisions rules verdict unique    loop_ms before_MiB  after_MiB store_live_MiB
    50000     1   grant  false      27.26       2.40       2.47           2.47
    50000     1   grant   true      78.91       2.35      39.41          39.41
    50000     1    deny  false      27.64       2.39       2.46           2.47
    50000     1    deny   true      83.46       2.34      39.40          39.40
    50000    32   grant  false     809.09       3.42       3.49           2.67
    50000    32   grant   true     917.57       3.38      40.48          40.48
    50000    32    deny  false      27.74       3.40       3.47           2.65
    50000    32    deny   true      80.77       3.37      40.48          40.48
```

### 03-cursor-thrash

**16 resource IDs: cached. 17: full-history scans.** The rule doesn't depend on
the candidate's resource ID, yet changing it defeats cached progress.

```sh
(cd 03-cursor-thrash && cargo run --release)
```

```text
cursor cache: 16 entries keyed by (history, candidate bindings), evicts its last entry
per-decision cost: 16 candidate values fit the cache, 17 do not
per arm: 272 unmeasured warmup decisions, 1088 measured decisions
all timings are ns/decision medians; halves contain complete candidate cycles

L = 1000 initial events, equivalent fresh append-only histories, one rule
  values    median ns   first half    last half  role
       1          111          111          111  baseline
      16          331          331          331  fits
      17        23083        19767        26189  thrash
  thrash / fits           70x
  thrash / baseline      208x

L = 5000 initial events, equivalent fresh append-only histories, one rule
  values    median ns   first half    last half  role
       1          120          111          120  baseline
      16          321          321          321  fits
      17        74279        70632        76683  thrash
  thrash / fits          231x
  thrash / baseline      619x

L = 20000 initial events, equivalent fresh append-only histories, one rule
  values    median ns   first half    last half  role
       1          111          111          111  baseline
      16          340          341          331  fits
      17       273441       265977       278480  thrash
  thrash / fits          804x
  thrash / baseline     2463x

L = 100000 initial events, equivalent fresh append-only histories, one rule
  values    median ns   first half    last half  role
       1          111          110          111  baseline
      16          340          341          331  fits
      17      1324615      1312703      1331949  thrash
  thrash / fits         3896x
  thrash / baseline    11933x
```

Headline case only: `cargo run --release -- 100000` from `03-cursor-thrash/`.
At that length, **340 ns becomes ~1.32 ms per decision**: ~4,000x versus
16 IDs, or ~12,000x versus the single-ID baseline.

### 04-match-hog

**The tail accepts only empty history.** The simple epsilon
form grants; the wide form compiles but repeatedly fails with a graph-budget error.

```sh
(cd 04-match-hog && cargo run --release)
```

```text
rule: Forbid p,Edit,r   tail = INTERSECT_{i<k} STAR(resource == res_i)
all tested tails are equivalent to epsilon (empty history only)
history: 5000 events   decisions: 10, same matching candidate each time
expected verdict: Grant; first/repeat timings exclude outcome checks

  tail/k compile ms   grants   errors    first us   repeat us
 epsilon       0.03       10        0        1.60        0.13
     256       1.56       10        0        5.10        0.12
     512       4.91        0       10     5024.96     4683.98
         first error: GraphBudget { limit: 102400 }
    1024      31.22        0       10    31237.62    31202.70
         first error: GraphBudget { limit: 102400 }
```

### 05-compile-hog

```sh
(cd 05-compile-hog && cargo run --release)
```

```text
rule: Forbid p,Edit,r   tail = INTERSECT_{i<k} STAR(resource == res_i)

     k   compile outcome
    32       0ms Ok
    64       0ms Ok
   128       0ms Ok
   256       1ms Ok
   384       2ms Ok
   512       4ms Ok
   640      12ms Ok
   768      17ms Ok
   896      23ms Ok
  1024      31ms Ok
  1152      38ms Ok
  1280         - Runtime(GraphBudget

largest swept k that compiles: 1152

 rules    compile   ms/rule  RSS before  RSS after
     1      38ms      38.0         3 MiB        3 MiB
    20     786ms      39.3         3 MiB       19 MiB
    60    2369ms      39.5        19 MiB       58 MiB
   150    5941ms      39.6        58 MiB      144 MiB
```

### 06-successor-hog

The union width stays fixed at 512 tests. Fresh decision timings exclude
construction; warm timings reuse a cursor.

```sh
(cd 06-successor-hog && cargo run --release)
```

```text
history_len=10000 decisions=3 successor_capacity=256
rules     k classes missing compile_ms   warm_ns     fresh_us  fresh/warm
    1   512     128   false      18.38       201     17136.68       85257x
    1   512     256   false      18.32       230     17975.81       78156x
    1   512     257   false      18.30       210     89008.94      423852x
    1   512     512   false      18.14       200     89139.54      445698x
    4   512     512    true      98.58       391    391118.07     1000302x
```

### 07-slow-policy

Only caller identity varies; the tails use constants and history stays fixed.
Each arm uses a fresh policy with 272 excluded warmup decisions.

```sh
(cd 07-slow-policy && cargo run --release)
```

```text
history_len=20000
callers: 1 / 16 / 17; warmup=272, measured=272 per arm
rules   hits_us   fits_us   thrash_us   thrash/fits  ns per rule-event
    1       0.1       0.1       231.6        1768x             11.58
    4       0.4       0.5       949.1        2059x             11.86
    8       0.7       1.0      1888.2        1943x             11.80
   16       1.5       1.9      3738.8        1995x             11.68
   32       2.9       3.6      7528.9        2070x             11.76
thrash/fits = 2070x at 32 rules over 20000 events   (wall 8.1 s)
```

### 08-state-cache-hog

Repeated identical stars accept the same language as one star. Input and compiled
RSS are process endpoints, not isolated cache allocations. The graph budget
covers charged payload, not process RSS.

```sh
(cd 08-state-cache-hog && cargo run --release)
```

```text
atoms=2; repeated stars are equivalent to one star
 rules  repeats   build_ms compile_ms before_MiB  input_MiB compiled_MiB
     1        1       0.00       0.05       2.30       2.38         2.43
     1    20000       2.14      25.20       2.43       6.66        13.55
    16    20000      34.82     336.65       9.89      70.76       115.11
```

Previously captured output from this environment; timings and memory usage vary
between runs.
