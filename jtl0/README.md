# jtl0

A **bounded, time-windowed policy engine**: it decides a proposed action against a committed
history, and it refuses instead of guessing when the retained history cannot prove the answer.

`no_std`-capable kernel, **zero external dependencies**, 495 test arms, every retained structure
priced in bytes before it is allocated.

```
cargo build --release                 # std (default feature, so the test harness works)
cargo build --release --no-default-features   # validate the no_std build
cargo test --release                          # 495 arms: 493 pass, 2 #[ignore]d by design
cargo run --release --example driver          # parse -> load -> append -> decide
```

## Why "jtl0"?

It's short for **Junco Temporal Logic, slice 0**.

**Junco**, because it's the same problem junco tackles: something wants to happen, there's a
history of what already happened, and you need a yes or no. This isn't part of the junco project.
It's a separate take on the same idea, and it makes some different calls (more on those below).

**Temporal Logic**, because instead of matching a regex against the whole history, rules are
written with a handful of "looking back" operators:

```text
prev[k] g            the event k steps back matches g
past[lo..hi] g       at least lo matches in the last hi events
g since[lo..hi] a    an a happened recently, and everything since matches g
#(g) since a >= n    n or more g's since the last a
```

That turns out to cover most of what access rules actually say: "approved and not revoked
since", "three failed logins since the last good one", "no writes in the last 16 events". And
each one boils down to a tiny bit of state per key that gets updated as events arrive. So
answering a request is usually a lookup, not a re-scan.

**slice 0**, because this is the first, intentionally small cut of the language, and the thing we
cut for is **boundedness**. If the loader accepts a rule, we know up front how far back it can
look, how much memory it needs per key, and the most work a decision can take. If we can't put a
number on something, it doesn't get in:

- a negation in the middle of a sequence;
- intersections;
- sliding-window counts;
- multi-step chains.

The loader says no, tells you why, and the other rules load fine.

Keeping it this small is what buys everything else:

- memory budgets you can read as plain arithmetic;
- refusals that tell you which limit you hit;
- `Uncertified` instead of a guess when old history has been trimmed away;
- a core that runs without `std`.

Future slices can grow the language, but only with things we can bound and price the same way.

---

## What it is for, and where it came from

jtl0 solves the same problem **junco** solves: a request arrives, the history is already
committed, and the question is whether the request is permitted *given what has already
happened*. Rules are temporal — a prior edit is required, a stale write is forbidden, a decision
is bound to the principal and resource in the request.

jtl0 is best read as **an independent implementation of that idea with different design
decisions**, not as a competitor to it. Junco's compiled-rule core has contracts verified in
[Verus](https://github.com/verus-lang/verus), within its documented trusted native boundaries.
This is not a proof of every facade or integration path; the root policy facade is unverified.
jtl0 has **no machine-checked proof**: its evidence is a differential reference oracle, 495 test
arms, deliberate mutation controls, and byte budgets published as arithmetic. These tests are
not substitutes for Junco's proofs. The design comparison below states the tradeoffs.

**Dogwood** (`dogwood-language`) covers the same authorization-over-history space with a different
centre of gravity again: a familiar `permit` / `forbid` surface, temporal predicates over a
timestamped event stream (`formerly`, `since`, aggregations), and **information providers** —
computed values produced on demand by a sandboxed script. jtl0 deliberately gives up that open
world: its guards are closed per-event Boolean expressions over declared fields, and nothing in
the kernel reads a clock or runs a script. That is a design decision (§Design decisions), and it
is what makes jtl0's budgets checkable at load time.

## Motivation

1. **A refusal should be a first-class verdict.** A windowed engine is always answering about
   *retained* history. jtl0's answer type is
   `Allow | Deny(citation) | Uncertified(why)`, where `why ∈ {Truncated, HorizonExceeded,
   BudgetExhausted, RuleNotLoaded, KeyCapExceeded, ValueNotInterned, ReplayArenaFull,
   TextTableIdentity, StoreIdentity}`. When the engine cannot show that an absence is provable
   from what it still holds, it says so and names the bound. That single choice is where most of
   the design below comes from: it forces the engine to *know* what it retained, and it makes
   benchmark agreement interesting rather than merely numeric (see Benchmarks: certified
   answers are checked against an independent fixture reference, not just against junco).
2. **Unbounded work is a bug, not a performance concern.** Every structure that survives a load
   is priced before it is allocated: `Caps` carries ~35 ceilings (`max_rules`,
   `max_pattern_nodes`, `max_depth`, `max_state_bytes_per_rule`, `max_key_state_bytes_per_rule`,
   `max_key_table_bytes`, `max_denial_payload_bytes`, `max_replay_arena_bytes`,
   `max_commit_steps_per_event`, `max_value_bytes`, `max_intern_entries`, …). A policy whose
   derived state would exceed a ceiling is **refused at load**, with the number that binds. Two
   repo-wide gates enforce that the published ceiling is the enforced one, and that the printed
   byte arithmetic equals what an independent heap measurement finds.
3. **The kernel must fit somewhere small.** `src/` is `alloc` + `core` only; `std` is a default
   feature purely so `cargo test` works. No clock read, no thread, no `Instant`, no `Rc`, no
   `Mutex`, no `std::error::Error`. A refusal payload is a `String`, and even those are capped.
   Shared ownership (a denial payload handed out with a verdict) is `alloc::sync::Arc`, so the
   engine types are thread-portable without `std`: `Monitor`, `Store`, `LoadedPolicy`, `Verdict`
   are `Send`, and `Store`, `LoadedPolicy`, `Verdict` are `Sync` — asserted at compile time in
   `src/lib.rs`.
4. **Warm and cold routes are one law, not two implementations.** A monitor that has ingested the
   history and a monitor created fresh over the same store must not disagree on a certified
   verdict. That is asserted across 82 keyed arms, and where a route *cannot* attest — a monitor
   minted after a retention cut has never seen the positions below the floor — the refusal names
   the missing attestation rather than quietly answering.
5. **A denial is evidence, not a string.** A denial carries position witnesses into the store (or, on the keyed scan route, an explicit statement that it cannot cite one — never a position that is not evidence).
   Identifiers are treated as hostile input: control bytes, zero-width codepoints and
   right-to-left overrides survive every normalization on the way in, and citations render with
   visible delimiters (U+241F) and escapes, so a deny reason cannot be forged or made to lie by
   the content it is quoting.
6. **One shared history, one state per evaluator.** The concurrency model is a single event
   history (`Store`) shared across threads — behind a reader-writer lock, or any scheme that gives
   appends exclusive access — and any number of policy evaluators, each owning its own `Monitor`
   (its carriers, key tables and directory). An evaluator commits the shared history into its own
   state and decides with `Monitor::decide(&mut self, …)`; no evaluator state is shared, so evaluator
   state needs no lock and no atomics; only the history is locked. Sharing the history changes no verdict (gate G67:
   four evaluator threads agree with one sequential monitor on every ask). What sharing *does*
   open is the decide-then-append race — two evaluators allow against the same revision, and both
   append — so an evaluator takes a `Ticket` with its decision (`Store::ticket`: store id + revision), and
   `Store::append_checked` refuses an append whose ticket no longer names the current history
   (`StoreError::StaleDecision`, store untouched). The caller re-decides and appends again.

## The language

A policy declares event kinds, per-event guards, named pattern macros, and rules.

```
policy     := item*
item       := eventdecl | guarddecl | def | rule

eventdecl  := "event" IDENT "(" field ("," field)* ")"
field      := IDENT ":" ("entity" | "text" | "decimal" | "int" | "bool")
guarddecl  := "guard" IDENT "{" cond "}"
def        := "def" IDENT "(" ("?" IDENT ("," "?" IDENT)*)? ")" "{" pattern "}"
rule       := ("require" | "forbid") IDENT ("on" IDENT)?
              ("partition" "by" NAME ("," NAME)* ("fed" "by" NAME ("," NAME)*)?)?
              ("horizon" n)? pattern ";"
```

A rule body is a **word over the event trace** — regular expressions whose alphabet is the guards:

| level | glyph | node | reading |
|---|---|---|---|
| 1 | `\|` | `Union` | alternation, loosest |
| 2 | `&` | `Intersect` | parses; **refused at load** in this slice (the position product is not implemented) |
| 3 | `;` | `Seq` | bare-word factorization, oldest → newest |
| 4 | `~` | `Not` | whole-language complement; admitted only at the tail root, eliminated into the rule mode |
| 5 | `*` | `Star` | Kleene closure, binds tighter than `~` |
| 6 | primaries | `Test(g)`, `all`, `eps`, `none`, `past[lo..hi] g`, `prev[k] g`, `g since[lo..hi] g'`, `#(g) cmp n` | temporal carriers: their operands are **guards, never patterns** |

Temporal surface, always read-point anchored and **position-based**. The read point is the newest
**committed** event (the candidate being decided is not part of the history), so `prev[0]` is that
event and `past[1..4]` covers it and the three before it:

* `past[lo..hi] g` — at least `lo` events satisfying `g` within the last `hi` positions (`hi`
  omitted = whole retained history; `lo == 1` is the plain "formerly within W" reading).
* `prev[k] g` — the event exactly `k` positions before the read point satisfies `g`.
* `g_body since[lo..hi] g_anchor` — some position at distance in `[lo, hi]` from the read point
  satisfies the anchor, and every position strictly after it satisfies the body; `g since g'` is
  sugar for `since[0..]`.
* `#(g) (==|<=|>=) n` — a count over the whole history, or anchored: `#(g) since g' cmp n`.

Guards are a separate, per-event Boolean ladder (`||`/`or`, `&&`/`and`, `!`/`not`, comparisons
against `int` / `decimal` / `"text"` / `@entity` / `true` / `false`), because per-event negation is
sound there while `~` over words is a different and much more expensive thing. `key.field` inside a
guard is the rule's **own key coordinate**, which is what makes keyed rules self-contained.

The parser is a hand-written lexer plus a **depth-capped recursive descent** parser that emits the
same AST the Rust builders produce, so every guarantee below the parser is inherited (a
differential gate proves the two front ends agree, and `parse(render(ast)) == ast` is a gate too).
The out-of-scope surface is *stated* by the parser rather than silently mis-parsed: `if/then/else`,
Cedar-style `in`, `guard { … where … }` value filters and `$x` heads each get a refusal naming the
construct and why it is outside this certified core.

**Where time enters.** The textual grammar is position-based. Rust builders additionally support
`within(T)` and a schema time unit; callers supply integer timestamps with `Event::at`.
The engine never reads a clock, but it does enforce timestamped windows:
`within(T)` reads the closed interval `[candidate.time - T, candidate.time]`, and
`Store::retain_window` trims relative to the newest committed timestamp. Timed appends must be
strictly increasing: equal timestamps are refused, so multiple events cannot share one timestamp
at the declared resolution. The declared rate and `Caps::max_time_window` bound storage through
`rate × T`, capped by the store horizon, and price the per-key directory.
`Caps::require_time_extent` can require this declaration. Neither timestamp nor time-window
builder syntax is part of the textual grammar.

## Example policies

A small policy, in the shape the driver example (`examples/driver/`) uses:

```
event login(u: text, ok: bool, n: int)
guard ok_guard { ok == true }
guard sign_out { ok == false }
guard heavy { n >= 5 }
require r_fast on login prev[1] ok_guard ;
forbid r_wide on login past[1..4] sign_out ;
forbid r_storm on login past[2..] sign_out ;
```

Rules are judged against the **committed** history; the candidate is what is being decided, not
part of the word. The read point is the newest committed event, so `prev[0]` is that event and
`prev[1]` the one before it. `r_fast` requires the second-newest event to be a successful login;
`r_wide` forbids when at least one of the last 4 events is a sign-out; `r_storm` forbids when at
least 2 sign-outs appear anywhere in the retained history (`past[lo..hi] g` = at least `lo`
events satisfying `g` within the last `hi`; an open `hi` means all of it).

A keyed policy — the shape the engine is built for. There are no comments in this surface;
`partition by` decides what gets its own state, and each rule below reads only the asked key's own
events:

```
event api(principal: text, resource: text, action: text, amount: decimal, ok: bool)
guard write_op { action == "write" }
guard read_op { action == "read" }
guard approval { action == "approve" }
guard not_revoked { !(action == "revoke") }
guard failed { ok == false }
guard succeeded { ok == true }
guard large { amount >= 1000.0 }
require change_needs_approval on api partition by principal, resource fed by principal, resource horizon 4096 not_revoked since [0..64] approval ;
forbid read_after_recent_write on api partition by principal, resource fed by principal, resource horizon 4096 read_op since [0..16] write_op ;
forbid write_burst on api partition by principal horizon 4096 past[3..64] write_op ;
forbid lockout on api partition by principal #(failed) since succeeded >= 3 ;
forbid cooldown_after_large on api partition by principal horizon 4096 prev[0] large ;
```

What each rule decides, per key (pinned by `tests/readme_examples_decide.rs`, warm and cold):

| rule | allows | denies |
|---|---|---|
| `change_needs_approval` | an `approve` for this (principal, resource) within its last 64 events, with no `revoke` since | no approval; an approval followed by a revoke; an approval more than 64 events back; another principal's approval |
| `read_after_recent_write` | no write in the key's last 16 events, or a non-read event after the latest write | a write within the last 16 events followed only by reads (another principal's reads do not count) |
| `write_burst` | at most 2 writes in the principal's last 64 events | 3 or more (another principal's writes do not count) |
| `lockout` | fewer than 3 failures since the principal's last success | 3 or more failures since the last success, or with no success yet |
| `cooldown_after_large` | the principal's newest event is not a large amount | the principal's newest event is ≥ 1000.0 |

**A trap worth knowing before writing rules.** A bare sequence with no `prev` / `past` / `since` /
`#` — `write_op ; read_op` — is a claim about the key's **whole** history, not about its recent
events: under a keyed rule it matches only when the key's entire retained history is exactly a write
then a read. As a `forbid` it will almost never fire; as a `require` it will almost always deny.
What a bare word *should* mean under a keyed rule is an open language decision (§Honest limits);
until it is settled, anchor every keyed rule with a temporal operator, as above.

`require` says the word must hold of the history; `forbid` says it must not. Both can answer
`Uncertified` instead. Each keyed rule holds per-key state sized by its operator's bound, not by
trace length — and that state is what `Caps` prices, so the same policy loads or refuses depending
on the budgets it is given. At the shipped defaults (`max_keys_per_rule = 16`,
`max_state_bytes_per_rule = 4_096 B`) it loads; a deployment that wants more keys names the budget:

```rust
let caps = Caps {
    max_rules: 16,
    max_keys_per_rule: 64,
    max_state_bytes_per_rule: 32_768,
    max_key_state_bytes_per_rule: 16_384,
    max_state_bytes_total: 262_144,
    ..Caps::default()
};
let outcome = jtl0::admit::load(&policy, &caps, 4_096); // 4_096 = store horizon, in events
assert!(outcome.refusals.is_empty());
```

Tighten a budget below what a rule needs and that rule is **refused at load**, with the arithmetic
and a rewrite that would fit. With `max_state_bytes_per_rule = 1_024`, three of the five rules are
refused; the first reads:

```text
[TooManyKeys] rule `change_needs_approval`: measured keys=16 x per-key state 65 B = 1040 B | cap
MAX_STATE_BYTES_PER_RULE = 1024 B at MAX_KEYS_PER_RULE = 16 (eager key-table charge 0 B) | reserve
is computed from the declared window/prev/star parameters and the key cap
(`state::reserve_state_bytes` x keys); refusing is the whole point, because a partitioned rule
must not discover its memory cost at run time | rewrites: MAX_KEYS_PER_RULE = 15 for this rule
(65 B per key carrier)
```

The engine will not accept a policy whose cost it has not been told to allow, and it does not
degrade the other rules when one is refused — "the rule is refused, the others are not".

Every fenced policy block above is parsed **and loaded** by a gate (`tests/readme_examples_parse.rs`),
and the keyed block's verdicts are pinned by `tests/readme_examples_decide.rs` — README examples are
not allowed to rot into pseudo-code, or into code that means something else. That gate also proves the next point:
the parser accepts shapes the loader then refuses, and the refusal explains itself. This is the
driver example's third rule, `forbid r_slow on login ok_guard ; ~sign_out ; ok_guard ;`:

```text
rule `r_slow`: `~` only at the tail root; mid-stream complement needs the span-bounded
determinized table, which a later tier would own. complement at `tail;1;2` is below the tail
root and its operand is not a single event test, so no law in this slice eliminates it:
`~(P;Q)` is not `(~P);(~Q)` (falsifier w=[A,B] with P=Test(A), Q=Test(B), split at the empty
prefix). No verdict-preserving rewrite exists for this shape in this slice.
```

A mid-stream complement is not a style problem: `~(P;Q)` genuinely is not `(~P);(~Q)`, and the
loader refuses rather than quietly evaluating a different language.

## Decisions

`Monitor::decide` selects **one rule ID**, not a whole policy. `on KIND` checks the candidate's
event kind, not its action-valued fields. Names such as `read_after_recent_write` do not restrict
the candidate to reads: the host must dispatch by action or use separate event kinds.
Junco instead supports candidate head patterns and ordered, first-violation policy evaluation.

```rust
pub enum Verdict {
    Allow,
    Deny(Denial),                // rule id + position witnesses into the store
    Uncertified(Uncertification),// why: bounded cause + the number that binds
}
```

A `Deny` names the rule and the positions that made it true — except a keyed denial on the scan route, which cannot yet name a store position for its match: it carries no citation and says so (`witness citation refused …`) rather than citing the read point. An `Uncertified` names the cause and
the bound that failed — `Truncated` (retention took positions the claim ranges over),
`KeyCapExceeded` (this rule's key directory is full), `BudgetExhausted` (the step budget ran out
mid-scan, and no partial state was left behind to be trusted later), and so on. Denial payload size
is itself capped, and the cap is disclosed rather than silently truncating a reason into
meaninglessness.

## Budgets, and why they are published

The rule the crate holds itself to: **a ceiling that nothing publishes is a lie, and a published
figure that nothing enforces is a bug.** Two repo-wide gates check the two halves — that the
comment above every ceiling matches the enforcement, and that the byte arithmetic printed by the
engine equals what an independent heap measurement finds (`predicted == measured == held`, ratio
1.000 on the pricing grid). A handful of representative figures, all measured in the gate suite:

These are engine allocation budgets, not a whole-process RSS limit or a guarantee that the
allocator can satisfy every permitted allocation.

| what | figure |
|---|---|
| per-key coverage carrier, position-tag ring | crossover bound `20 × lo + 152` B at `past(1,4)`; `8 × lo + 56` B/key with posture on |
| per-key state directory | `min(rate × T, horizon)` entries, priced at load; disarmed at 0 |
| denial payload | `max_denial_payload_bytes`, with elision disclosed in the witness |
| a cloned text pool | mints a **fresh** table identity; exhausting the pool refuses at the source |

## Benchmarks

**Corrected five-repetition run, 2026-12-03.** Junco is pinned to
`56a1a7b1e7ad81c7f283bb3a8cc0b8dcdbf4a794`; source and binary hashes identify the measured
jtl0 tree. Runs alternated engine order, pinned to CPUs 8–9 with a 6 GiB process-group cap
and `nice 19` on a shared Ryzen 9 8945HX VM. Cores were not isolated; only medians are
quoted, not reliable tail-latency guarantees. Full tables, per-repetition median ranges,
load/pressure observations and provenance are in
[`results/corrected-20261203/`](bench/e7/results/corrected-20261203/).

Both adapters use integer `(who, where, n)` values and the **complete two-coordinate key**.
The rule denies if any of the newest four own-key events inside the selected window has
`n == 1`. Candidate construction is outside the decision timer; event construction is
reported separately from append/push and total ingestion.

The windowed fixture has **8,765 events, 29 cuts, 38 candidates and 11,400 asks**.
`T128` uses caller timestamps and `within(128)`; `W128`/`W512` use position windows and
an armed directory; `D128` disarms the directory. Junco `A128`/`A512` reconstruct a
window history each round; `B` retains the full stream. jtl0 `default` has no external
window and no directory. All postures still evaluate `past[1..4]`, **not a `Count` rule**.

### Decisions, ns per decision

Each cell is the median of five per-run medians. **Warm means previously queried key**,
not unchanged-snapshot cache hit or proof of residency. `hot` is a workload label:
actual residency depends on the posture. Cold rows have few observations; see the full tables.

| windowed shape (n per repetition) | jtl0 `T128` | jtl0 `W128` | junco `A128` | jtl0 `W512` | junco `A512` |
|---|---|---|---|---|---|
| hot, warm (1,495) | 701 | 681 | 4,909 | 691 | 4,869 |
| never seen in history, warm (7,176) | 260 | 250 | 7,294 | 251 | 28,003 |
| same principal, other resource, warm (299) | 732 | 721 | 2,235 | 721 | 2,494 |

**There is no universal ranking without the directory.** On this windowed fixture,
`D128` hot/absent medians are 4,378/7,203 ns versus Junco `A128` 4,909/7,294 ns.
On the append-only seven-candidate control, jtl0 `default` hot/absent medians are
531/180 ns versus Junco `B` 4,549/236,091 ns. Residency, retained evidence, cache working
set and rule residuals matter more than a blanket "directory off" claim.

The single-absent-candidate append control gives jtl0/Junco medians of **151/237,945 ns**.
Repeating eight asks per unchanged round snapshot gives **160/261 ns**. Junco's
16-binding per-rule cursor cache is used by `TracePolicy`; append continuation additionally
depends on the residual-state reuse condition. It is not a general O(new events) guarantee.
These controls separate snapshot reuse from merely revisiting a key.

### Ingest, retention and memory

The archived tables separate event/candidate construction, append/push, commit, retention,
window refresh, construction-inclusive ingestion and RSS. They do **not** establish a universal
ingest ratio or equal-memory comparison: Junco's window adapter recreates a short history each
round, changing history identity, while jtl0 maintains keyed state over a larger backing store.
Junco's own optional memory-driven front retention is a different configuration, not this adapter.
The process cap is not either engine's internal memory budget.

### Verdict checks

Counts below are unique asks per repetition, reproduced identically in all five repetitions.
An independent fixture reference checks certified answers against the complete source stream
and the selected logical window. Missing asks/repetitions, duplicate samples, nondeterminism,
engine errors and opposite allow/deny answers fail the runner.

| pair | asks | agree | jtl0 `Uncertified` disagreements | allow/deny flips |
|---|---|---|---|---|
| `W128` / `A128` | 11,400 | 11,400 (100%) | 0 | 0 |
| `W512` / `A512` | 11,400 | 11,280 (98.95%) | 120 | 0 |
| `default` / `B` | 11,400 | 3,620 (31.75%) | 7,780 | 0 |
| `D128` / `A128` | 11,400 | 11,400 (100%) | 0 | 0 |
| `T128` / `A128` | 11,400 | 11,400 (100%) | 0 | 0 |

All four append-only controls have 100% agreement and no oracle errors. In the retained-history
`default` comparison jtl0 has discarded evidence that Junco `B` still holds: the 68.25% refusal
rate is not a same-information comparison or a general safety proof.

**Earlier `run1`/`run2` numbers are superseded.** Their Junco adapter bound only the principal,
used a different value encoding, charged candidate construction to ingestion, computed p99.9
incorrectly, and omitted `T128` from the verdict join. Adding the missing join exposed 49
false `T128` denials: the overflow directory filtered position windows but not time windows.
This tree fixes that shared window predicate and extends the candidate-only expiry regression
to the nonresident directory path. The corrected run has zero oracle errors.

### Scope and reproduction

One keyed rule shape, one synthetic feed distribution with five ask/retention scenarios,
single-threaded. This does not benchmark `since`, `prev`, anchored counts, general policy
dispatch, concurrent evaluator throughput, or Dogwood. Source-level tests cover more shapes
than these timings; neither benchmark agreement nor the test suite proves all policies correct.

```sh
cd bench/e7
RUSTUP_TOOLCHAIN=1.98.1 REP=5 CPUS=8-9 ./run.sh
```

See the [harness README](bench/e7/README.md) for precise semantics, scenarios and provenance.

## Design decisions, side by side

Stated as trades. Nothing in this table says one route is wrong; several rows say what jtl0 gave
up.

| axis | junco | Dogwood | jtl0 |
|---|---|---|---|
| assurance route | compiled-rule core **verified in Verus**; agreement with the source trace language is proved | parser + type-checking validator + interpreter, tested | differential reference oracle, 495 test arms, mutation controls, parse/render round-trip; **no machine-checked proof** |
| time | history abstraction; this benchmark's adapter rematerializes windows; optional memory-driven front retention also exists | real timestamps per event, `within(24 h)` style windows, `formerly`, `since`, aggregations | positions plus caller-supplied integer timestamps and builder-only `within(T)`; strict append ordering; no clock reads |
| what a "no" means | policy decision over supplied history, or construction/evaluation error; limits can refuse work | decision over the event stream as given | three-valued: `Allow` / `Deny(witness)` / `Uncertified(bound)`, with retention facts asserted |
| growth control | configurable `StoreLimits`: `mlimit` splits graph/history budgets, `rlimit` meters construction and per-event matcher work; neither is a whole-process/whole-decision limit | policy schema + validator; information providers run sandboxed scripts | ~35 load-time `Caps`, byte arithmetic published and gate-checked against an independent heap measurement |
| environment | core/runtime support `no_std`; root `junco-policy` facade enables `std`; shared `Arc` histories | `std`, stateful per-request authorizer | `alloc` + `core`, no dependencies, `Arc` without `std`; engine types `Send` (store, policy, verdict also `Sync`); shared history + one `Monitor` per evaluator; appends checked by `Ticket` against the decide-then-append race |
| rule surface | temporal combinators over named records | `permit` / `forbid`, temporal predicates, information providers | word algebra over guards: `;` `\|` `*` `~`, `past[]`, `prev[]`, `since[]`, `#()` |
| computed values | supplied by the caller as fields | first-class (sandboxed scripts) | **not supported** — guards are closed over declared fields |
| intersection / complement | supported (`RegexExpr::intersect`, `RegexExpr::complement`; junco's shipped approval rule is built on complement) | not checked | intersection and nested complement refused; root complement admitted by flipping rule polarity |
| candidate dispatch | candidate head patterns, bindings into history predicates, ordered first-violation policy evaluation | `permit` / `forbid` applicability | caller chooses one rule ID; `on KIND` checks kind only, not action-valued fields |
| per-request state | store-organized histories | authorizer state | keyed partitions (`partition by` / `fed by`) with per-key residency tables and per-key ceilings |
| denial evidence | decision + policy identity | decision | position witnesses, hostile-identifier-safe rendering, capped payload with disclosed elision |

jtl0 can disagree by refusing when its retained evidence is insufficient, as in the 98.95% and
31.75% rows above; Junco can separately return metering or history errors. Closed guards and
explicit inputs make jtl0's engine budgets checkable at load time; they do not prove arbitrary
host integration correct.

## Honest limits

* **Performance is posture- and workload-dependent.** Directory-off scans can be expensive,
  but resident carriers can still be fast without the directory. Junco snapshot cache hits
  differ sharply from append-after-ask behavior (§Benchmarks); no universal ranking follows.
* **It answers less often over a trimmed history.** In the no-external-window posture jtl0
  declines 68.25% of asks in this fixture where Junco retains the complete stream.
* **Whole-history claims on a trimmed store stay `Uncertified` on the cold route, by design.**
  After a retention cut, the carried route certifies 4 of 66 keyed whole-history claims, a monitor
  minted after the cut 3 of 63, and a store with no drop history 66 of 66. On the cold route that is
  final: the positions are gone, and a monitor that never observed them cannot attest to them. On
  the carried route it is not yet final: 12 further arms, whose key the cut never touched, are
  refused by the store-level lookback law before the per-key attestation is consulted. Lifting that means *recording* a bounded per-key
  routing history — a priced decision, not a free optimization.
* **Bare-word semantics under keyed rules are unsettled.** A bare word — a guard, sequence or star with
  no `prev` / `past` / `since` / `#` — under a keyed rule ranges over the key's whole history, and
  whether that is the right meaning is a language question; 19 of 66 corpus arms carry one; on those the keyed
  and unkeyed readings of the rule disagree (a semantics question, not a wrong answer — the engine
  has **0** disagreements with its keyed reference, asserted), and a cut that reaches the word
  refuses. Treat it as load-lint-and-refusal until the semantics are decided.
* **Test coverage has known blind spots.** The shared corpus cannot see four classes that were
  found and fixed by hand: text-valued comparisons, count-shaped keyed cuts, identifiers with
  hostile bytes, and count-posture keyed whole-history claims. Those classes are covered by
  hand-written gates, not by the benchmark.
* **`Intersect` and nested `Not` are load refusals** in this slice, and `require_time_extent`
  defaults off pending a decision on its effect on existing policies.

## Tests, and how they are meant to be read

`cargo test --release` → **493 pass / 0 fail / 2 ignored** over 86 targets, **495 arms** (arm count
is checked against a manifest constant in the same commit, so a silent arm deletion fails the
build). The suite is organized as named guarantees rather than as unit tests: pricing laws (the
engine's printed bytes vs an independent heap measurement), warm/cold parity, hostile-identifier
round trips, load-refusal prose, capacity release, retention posture, and fault-injection
**mutation controls** — features in `Cargo.toml` that deliberately break one decision path so a
named arm must go red. An arm that cannot go red is deleted as a fake control; a ceiling that
nothing publishes fails a gate.

Two arms are `#[ignore]`d on purpose (a known-worst-case scan cost arm, and an absent-witness
quota-overflow print). The wall-clock legs of `g57` and `g63` run in a separate bench runner
(`tools/keyed-ask-ns-run.sh`) with a load precondition; `g41` and `g42` still assert ns ceilings
in-suite and can go red under heavy parallel load — which is why the suite is run contained.

## Layout

```
src/
  store.rs      the append-only event store: positions, pool, retention, window posture
  pattern.rs    the certified pattern algebra (Word, Past, Prev, Since, Count)
  admit.rs      load-time admission: Caps, pricing, load refusals
  guard.rs      per-event Boolean guards (closed world)
  parse.rs      lexer + depth-capped recursive descent -> the same AST as the builders
  render.rs     AST -> text, precedence table shared with parse (round-trip is a gate)
  value.rs      interning, field pool, text-table identity
  partition.rs  keyed partitions: residency tables, directory, per-key attestation
  state.rs      coverage carriers: rings and aggregates, priced
  eval.rs       decide: warm monitor, cold replay, Verdict, Uncertified causes
  report.rs     citations and reason rendering (hostile-identifier safe)
  gen.rs oracle.rs rng.rs   test/reference tooling — absent from the default public API
tests/          the guarantees, one file per named law
tools/          precommit, arm-count check, no-std check, default-surface check,
                lib-warning gate, caps-law comment check, fault sweep
examples/       driver, and the cost/scaling illustrations
bench/e7/       the jtl0-vs-junco head-to-head (own crate; junco pinned by git rev)
```

## Status

Single-commit snapshot of a working kernel: the pattern algebra, load-time admission with published
budgets, keyed per-key state, warm and cold decision routes, retention laws, citations, and the
gate suite that pins them. Not published to a registry (`publish = false`), no stable API promise
yet, and the open decisions in §Honest limits are open in the code too.
