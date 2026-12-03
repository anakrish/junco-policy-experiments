// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Tier 1.5 — partitioned / per-key state. Design source
//! the capability gap that forced it:
//! row **G7** (a 7-rule lock policy needed **84 rules × 48 event kinds** monomorphised,
//! which tripped `MAX_RULES=128` at `rules=147` and cost 0.102 µs / event to ingest).
//!
//! A rule may declare a **key** over event fields (`partition by agent, path`). Such
//! rule is not one claim but a family of claims, one per assignment of those fields. Two
//! selections exist and this module supports both, declared per rule rather than guessed
//!
//! * **decision-time, candidate-pinned** — the candidate carries the key, so the request
//!   selects the instance (the candidate-pinned shape);
//! * **audit-time, key-enumerating** — no candidate, so the table holds state per key
//!   a sweep enumerates it ([`PartitionTable::sweep_distinct`]).
//!
//! # What is per key, and what is not
//!
//! Per key is the **same carrier machinery as `state.rs`** — one `NodeState` per key,
//! built by `state::build_state_keyed` from the rule's own tail. Never a trace per key
//! bounded by the declared key cap, never an unbounded per-key trace. The number
//! that matters is therefore arithmetic at load
//!
//! `state_bytes(key_cap) = key_cap × Σ_constructs state_size(construct)`
//!
//! computed in `admit` as `per_key_reserve × key_cap`, refused there if it exceeds
//! `Caps::max_state_bytes_per_rule`, and **allocated up front** by `Monitor::new`
//! (gate G25: `state_bytes_predicted == state_bytes_measured == state_bytes_held` with
//! the key factor in it, ratio 1.000, exactly as G3 pins for unpartitioned rules).
//!
//! # Routing: key coordinates vs feed coordinates
//!
//! A key is a coordinate tuple; so is the tuple an event is *routed* on. They are
//! same when every key coordinate is an event coordinate (`partition by ip`), and they
//! differ for the shape that motivated this change: the lock policy's claim is keyed
//! by `(agent, path)` while the events that justify it are scoped by `path` alone — an
//! edit by *another* agent must advance the claim about `(me, path)`. So a rule declares
//! `partition by agent, path fed by path`
//!
//! * **key coordinates** (`agent, path`) identify the claim. At decide time the candidate
//!   supplies them; in a guard they are written `key.agent`, `key.path` and resolve at
//!   load to a coordinate slot (the L4 resolvability side condition still applies:
//!   field must be declared on every kind the guard can be read against).
//! * **feed coordinates** (`path`) select which keys an event updates. Default: all key
//!   coordinates, i.e. exact routing and exactly one key per event per rule
//!    case).
//!
//! The fan-out of a non-exact feed is published (`Report::route_probes`,
//! `Report::key_commits`), never hidden: an event updates `keys_matching(feed)` carriers,
//! which is 3 for the lock policy (agents 0.2) against 84 rule copies monomorphised.
//!
//! # The cap, and why there is no eviction
//!
//! `key_cap ≤ Caps::max_keys_per_rule` per rule. A key that cannot become resident sets
//! `over_cap` (sticky) and counts `keys_over_cap`; any decision about a key that is not
//! resident while the table is over cap is `Uncertified(KeyCapExceeded)` with measured
//! vs cap (`eval`). **Nothing is evicted to make room**, so no decision is ever taken
//! against a carrier that lost events — the `fault-key-truncate` control (evict on
//! overflow, keep answering) is what gate G24 uses to prove the suite notices. LRU is
//! deliberately absent: the design doc's eviction story needs `partition_rebuilds` to be
//! bounded by the *step* meter, and until that meter covers rebuilds, refusing is
//! honest behaviour
//! MAX_KEYS ⇒ coverage-limited report, not a silent subset").
//!
//! Binding a key that has never been resident **replays the retained history for that
//! key's feed tuple** (counted: `partition_rebuilds`, `rebuild_events`), because events
//! older than the binding still belong to that key's claim. No allocation happens at
//! decide: the carrier for the key already exists.
//!
//! # Key identity, not key ordering
//!
//! Keys are interned typed tuples ([`Key`]), never a concatenated `String` — concatenating
//! the coordinates into one string collides on separator-bearing
//! values, and gate G22 pins a colliding pair here. [`key_cmp`] is a **table-ordering**
//! total order (sort rank first, then value); it is not a policy-level ordering,
//! guard comparisons still require `Sort::orderable` (`value::Sort::orderable` is
//! untouched).
//!
//! # Threshold-bounded distinct counting
//!
//! [`Distinct`] answers "how many distinct values did I see?" with memory `O(threshold)`
//! it keeps at most `threshold` values and saturates its count at `threshold + 1`, so
//! sweep over 5 000 keys costs the same as one over 5. An unbounded distinct count is
//! refused at load: there is no threshold, hence no
//! bounded answer, hence no counter.

use crate::pattern::Pattern;
use crate::state::{self, Carrier, NodeState};
use crate::value::Value;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;

/// Sentinel in `KindPlan::coord_of_field`: this field is not a key coordinate.
pub const NO_COORD: u8 = u8::MAX;

/// A partition key: an interned typed coordinate tuple, in the rule's declared order.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Key {
    pub coords: Vec<Value>,
}

/// Table ordering over two coordinate tuples: lexicographic by coordinate, each coordinate
/// ordered by sort rank then by value. Identity / ordering for the map only — see the module
/// comment on why this is not a policy-level ordering.
pub fn key_cmp(a: &[Value], b: &[Value]) -> Ordering {
    fn rank(v: &Value) -> u8 {
        match v {
            Value::Bool(_) => 0,
            Value::Int(_) => 1,
            Value::Decimal(_) => 2,
            Value::Text(_) => 3,
            // Same rank as `Text`: one sort, two representations. A bypassed value is never
            // *bound* as a coordinate (`eval.rs` refuses it, ruling rule 3), so this arm
            // only keeps the map's ordering total if one ever reaches here.
            Value::UninternedText(_) => 3,
            Value::Entity(_) => 4,
        }
    }
    fn one(a: &Value, b: &Value) -> Ordering {
        match (a, b) {
            (Value::Bool(x), Value::Bool(y)) => x.cmp(y),
            (Value::Int(x), Value::Int(y)) => x.cmp(y),
            (Value::Decimal(x), Value::Decimal(y)) => x.cmp(y),
            // Text identity is **(id, table)**: two pools mint the same ids for different spellings,
            // so an id alone cannot equate or order text across tables. Within one table
            // this is exactly the old ordering by id — every fixture, and the E7 corpus, is single-
            // table, so no key ordering, no carrier and no verdict moves there.
            #[cfg(feature = "fault-symbol-table-ignored")]
            (Value::Text(x), Value::Text(y)) => x.id().cmp(&y.id()),
            #[cfg(not(feature = "fault-symbol-table-ignored"))]
            (Value::Text(x), Value::Text(y)) => {
                x.id().cmp(&y.id()).then_with(|| x.table().cmp(&y.table()))
            }
            (Value::UninternedText(x), Value::UninternedText(y)) => x.text().cmp(y.text()),
            // Same sort, different representation: ordered by representation, which is all
            // this map needs (a total order). `eval.rs` refuses to bind a bypassed
            // coordinate as a key at all (ruling, rule 3), so no policy-level ordering
            // is being claimed here.
            (Value::Text(_), Value::UninternedText(_)) => Ordering::Less,
            (Value::UninternedText(_), Value::Text(_)) => Ordering::Greater,
            (Value::Entity(x), Value::Entity(y)) => x.cmp(y),
            // Cross-sort: rank order. A key tuple's sorts are fixed by the schema, so this
            // arm only ever runs for a malformed table, where it just needs to be total.
            _ => rank(a).cmp(&rank(b)),
        }
    }
    let n = a.len().min(b.len());
    for i in 0..n {
        let c = one(&a[i], &b[i]);
        if c != Ordering::Equal {
            return c;
        }
    }
    a.len().cmp(&b.len())
}

/// Bytes held by a value inside the key table (report only; `value::Value` has no
/// `bytes()` because the kernel's cap is on *state*, not on keys).
fn value_bytes(v: &Value) -> usize {
    match v {
        Value::Entity(s) => s.len() + 8,
        Value::UninternedText(t) => t.bytes(),
        Value::Text(_) | Value::Int(_) | Value::Decimal(_) | Value::Bool(_) => 16,
    }
}

/// What one key's coordinate tuple costs the key table, in the unit
/// [`PartitionTable::key_table_bytes`] charges: the values' retained content (a `Text` symbol
/// carries 16 B because its bytes live in the intern pool, which has its own ceiling; an `Entity` or
/// `UninternedText` carries its string) plus the 16 B header of the `Key` that owns them. The bind
/// funnel, the per-key ceiling, and the over-cap refusal text all call this, so the number a refusal
/// names is the number the ceiling was compared against — one unit, not two.
pub fn coordinate_charge_bytes(coords: &[Value]) -> usize {
    coord_term_bytes(coords)
}

/// (gate `fault_key_content_uncapped`): the mutation control that restores
/// the earlier shape — the two key-content ceilings are read, published, and never enforced, so a
/// key's text is priced as one slot and `max_key_table_bytes` is observation again. Nothing else
/// moves, which is what makes the gate's red a measurement of the mechanism rather than of a verdict.
#[cfg(feature = "fault-uncapped-key-content")]
const FAULT_KEY_CONTENT_UNCAPPED: bool = true;
#[cfg(not(feature = "fault-uncapped-key-content"))]
const FAULT_KEY_CONTENT_UNCAPPED: bool = false;
/// The carrier repair walks the **declared key cap** again. Every
/// per-slot array is swept — carriers rebuilt, index cleared whole, `eager_slot` / `bind_scan` /
/// level memos cleared, free list reallocated — on every retention tick, per keyed rule, whether or
/// not a slot held a key. `tests/fault_tick_carrier_reset_cost` goes red on both the count (slots
/// repaired must equal the bound keys) and the tick cost.
#[cfg(feature = "fault-reset-walks-the-cap")]
const FAULT_RESET_WALKS_THE_CAP: bool = true;
#[cfg(not(feature = "fault-reset-walks-the-cap"))]
const FAULT_RESET_WALKS_THE_CAP: bool = false;
/// The reset keeps its lazy scope and **drops the index update**. The
/// key-slot index keeps naming slots that no longer carry the key that was looked up by that
/// coordinate tuple, so the next bind of that key resolves to a retired slot instead of a fresh one.
/// This is the "new aggregate maintained at the mutation site" rule's mutant: the index is not
/// rebuilt whole any more, so the one removal path is what keeps it true.
#[cfg(feature = "fault-reset-skips-index-removal")]
const FAULT_RESET_SKIPS_INDEX_REMOVAL: bool = true;
#[cfg(not(feature = "fault-reset-skips-index-removal"))]
const FAULT_RESET_SKIPS_INDEX_REMOVAL: bool = false;
///  (gate G64, K2 closure): the retention tick stops carrying resident carriers across a cut.
/// `retention_may_keep_resident()` answers false whatever the carrier's tags say, so every keyed rule
/// takes the shipped `reset`: the binding, the route block and the carrier are dropped, and the next
/// ask for that key re-derives it by walking the retained range (`replay_into`, metered). This is the
/// state the store was in before the tag-exact carry landed, and it is the cause G64 pins against:
/// the ask's examined positions, not a counter, is what must move.
#[cfg(feature = "fault-resident-carry-off")]
const FAULT_RESIDENT_CARRY_OFF: bool = true;
#[cfg(not(feature = "fault-resident-carry-off"))]
const FAULT_RESIDENT_CARRY_OFF: bool = false;
/// **The probe keys stop being keyed.** Every hash site uses the public
/// [`crate::value::DEFAULT_HASH_SEED`] whatever `Caps::hash_seed` declared, so the load report still
/// publishes a seed the tables never used: a collision corpus crafted against the public constant
/// lands exactly, and the operator's entropy buys nothing. `tests/fault_hash_chain_unbounded` is the
/// gate; the arm that measures a crafted corpus under a supplied seed goes red under this control.
#[cfg(feature = "fault-unkeyed-probe-hash")]
const FAULT_UNKEYED_PROBE_HASH: bool = true;
#[cfg(not(feature = "fault-unkeyed-probe-hash"))]
const FAULT_UNKEYED_PROBE_HASH: bool = false;
/// **The maintained chain level stops being maintained.** Inserts stop folding
/// their probe length into `probe_chain_max`, so the published level understates the chain that
/// actually exists in the index while the lookups keep paying it. The differential arm in
/// `tests/fault_hash_chain_unbounded` compares the level against an independent walk and goes red.
#[cfg(feature = "fault-probe-chain-unmaintained")]
const FAULT_PROBE_CHAIN_UNMAINTAINED: bool = true;
#[cfg(not(feature = "fault-probe-chain-unmaintained"))]
const FAULT_PROBE_CHAIN_UNMAINTAINED: bool = false;
/// **The chain ceiling stops being enforced at the bind funnel.** The level is
/// still published, so the report still says how deep the chain got — it just never refuses, and a
/// caller who can choose hash inputs can deepen it at will. The hash-chain gate's refusal arm goes red.
#[cfg(feature = "fault-probe-chain-unbound")]
const FAULT_PROBE_CHAIN_UNBOUND: bool = true;
#[cfg(not(feature = "fault-probe-chain-unbound"))]
const FAULT_PROBE_CHAIN_UNBOUND: bool = false;

/// What a compiled `key.<field>` atom reads at commit time: the key this carrier belongs
/// to, and where the current event kind's fields map onto that key's coordinates. Built
/// per (rule, kind, key) from load-frozen data — never a decide-time insertion path.
#[derive(Clone, Copy, Debug)]
pub struct KeyCtx<'a> {
    /// field index (in the current kind) -> coordinate slot, or [`NO_COORD`].
    pub coord_of_field: &'a [u8],
    /// the key's coordinate values, in the rule's declared order
    pub values: &'a [Value],
}

/// Per-kind routing plan: how this event kind's fields map onto the rule's key space.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct KindPlan {
    /// Field indices (in this kind) whose values form the feed tuple.
    pub feed: Vec<u8>,
    /// For each feed field (in `feed` order), the coordinate slot in `Key::coords` that
    /// supplies the same value: what turns a key into the route tuple it is reachable.
    pub route_slots: Vec<u8>,
    /// Field index -> coordinate slot in `Key::coords`, or [`NO_COORD`]. This is what
    /// compiled `key.<field>` atom reads: the coordinate of the key currently being
    /// committed into.
    pub coord_of_field: Vec<u8>,
    ///  load-time fact:** can a value in this kind's feed tuple ever be an
    /// un-interned text? `Store::append_owned` type-checks every committed value against
    /// field's **declared sort** (`Schema::check_event`, the second half of
    /// anti-silent-false defence), and `Value::UninternedText` has `Sort::Text`. So a kind
    /// whose feed fields are all declared non-Text can never carry one, and the commit pass
    /// may skip the per-event feed-text probe. ruling rule 3 still applies in full to
    /// kind that *can* feed text — that half is measured, not assumed
    /// `Report::feed_text_probes` counts the scans that were actually required, and gate G42
    /// asserts both halves (0 scans on an int-fed rule, scans and a sticky table on
    /// text-fed one).
    pub feed_can_be_uninterned: bool,
}

/// What a keyed decide's window resolved to. Non-spans are fail-closed answers, never a smaller
/// window: reading a window whose basis is unknown, or whose evidence is known-incomplete, is what
/// turns a deny rule into a false allow.
#[derive(Clone, Copy, Debug)]
pub enum WindowAnswer {
    Span(super::eval::RequiredSpan),
    /// No time basis in the store, so no floor could be computed (load refuses `within(T)` against an
    /// untimed schema; this is the runtime backstop).
    UntimedStore,
    /// A capacity refusal falls inside the window: its evidence is known-incomplete.
    RefusedEvidence,
    /// The candidate itself declares no timestamp, so "now" does not exist and the window cannot be
    /// placed. Answering "empty" here would be an allow built on the absence of a clock.
    CandidateUntimed,
    /// ** (fail-open fix):** the candidate is stamped before the newest evidence the store has
    /// seen - committed *or refused* - so its window is measured against a mark that already moved past
    /// it, and an earlier capacity refusal inside that window would be invisible. Refused, not answered.
    CandidateBeforeEvidence,
}

/// The load-frozen partition plan of one rule.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PartitionPlan {
    /// Author names, in declaration order (payloads and the renderer).
    pub keys: Vec<String>,
    pub feeds: Vec<String>,
    /// Field indices **in the candidate's kind**, in coordinate order: the decide path
    /// extracts the pinned key from the candidate with these.
    pub cand_coords: Vec<u8>,
    /// Indexed by kind id. `None` = this kind can never feed the rule (it does not
    /// declare the feed fields), so committing it touches nothing.
    pub per_kind: Vec<Option<KindPlan>>,
    pub key_cap: usize,
    /// this rule's keys become resident at **commit** (`Caps:key_materialization =
    /// OnCommit`, frozen at load). Only ever true when `feed_determines_key` is true — `admit`
    /// refuses the combination otherwise (`RefusalKind::MaterializeScope`).
    pub materialize_on_commit: bool,
    /// load-time fact — every kind that can feed this rule routes on the **whole key tuple,
    /// in declared order**, so an event's feed tuple names the key it belongs to. That is what
    /// makes commit-time binding, and the coverage credit that comes with it
    /// ([`PartitionTable::bind_eager`]), sound; with a `fed by` subset the event cannot name its
    /// key, and the mode is refused at load.
    pub feed_determines_key: bool,
    /// Reserve for one key's carrier tree; `key_cap × per_key_reserve` is the rule's
    /// state reserve.
    pub per_key_reserve: usize,
    ///  (gate G54): the per-key state directory this rule was admitted with.** `dir_entries`
    /// is the declared bound on distinct routes the directory can hold
    /// `min(store_horizon, caps.max_horizon)`, because a key that feeds the rule at all has a feed
    /// event inside the retained store — and `dir_depth` is the rule's own fold quota
    /// (`CompiledRule::build_depth`), the per-key minimum a suffix-local construct needs. Both are 0
    /// unless the rule's carriers are bounded by their own declaration, its routing is exact
    /// (`feed_determines_key`), and the posture is `Lazy` (under `OnCommit` the commit pass binds
    /// every route it sees up to the cap, so the residency table *is* the directory). `dir_arity` is
    /// the widest route tuple the plan can name, which is what the reused probe buffer holds.
    /// `admit::key_state_charge_of` prices them; `Monitor::new` allocates exactly that.
    pub dir_entries: usize,
    pub dir_depth: usize,
    pub dir_arity: usize,
    /// The keyed-window posture: 0 = count-window, the shipped default every existing
    /// gate is written in; non-zero = the window is the last `W` **store positions**. It bounds
    /// the reverse walk and its fold, it is what the coverage proof is about, and it takes
    /// resident carrier out of the answer path (the carrier has no per-feed position, so reading
    /// it would mix the two semantics inside one rule).
    pub key_window: usize,
    /// 3′ (G60): `within(T)`**, in the schema's declared time unit. When set, the decide floor
    /// comes from the store's time axis (`Store::time_window(now = candidate stamp, T)`), never from
    /// position count. `None` = the posture the tree had before.
    pub key_time_window: Option<i64>,
    ///  (gate G54): the disclosure pair for a directory the byte cap would not arm.**
    /// `dir_charge_refused` is the reserve this rule's directory *would* have needed
    /// (`admit::key_state_charge_of`) when it exceeded `Caps::max_key_state_bytes_per_rule`
    /// (`dir_cap_bytes`) — so the rule runs unarmed, holds `key_state_bytes == 0`, and answers
    /// about an over-cap key exactly as it did before the change. It is 0 when the rule was armed or was
    /// never eligible (the four predicate clauses above), which is what keeps
    /// `Report::key_state_disarmed_rules` a count of *cap* disarms only. `decide_keyed` appends
    /// two numbers to the `UncertifiedWhy::KeyCapExceeded` note, so an operator who hits
    /// refusal reads the number that would have armed it. It is plan-side load data: an unarmed
    /// rule allocates no directory bytes for carrying it.
    pub dir_charge_refused: usize,
    /// The **binding** number for the disarm: `Caps::max_key_state_bytes_per_rule` when this rule's
    /// own charge was too wide, or the projected policy total when
    /// `Caps::max_key_state_bytes_total` was the binding ceiling.
    pub dir_cap_bytes: usize,
    /// ** non-zero only when the disarm was caused by the **policy-wide** ceiling; it carries
    /// `Caps::max_key_state_bytes_total`, so `decide_keyed` can name the total that bound this rule
    /// instead of naming a per-rule cap that this rule did not exceed.
    pub dir_total_cap_bytes: usize,
    ///  (tier F, gate G55): the exact-scan fallback.** `scan_armed` is 1 when the loader armed
    /// one scan carrier for this rule and 0 when a byte cap left it unarmed — in the unarmed case
    /// `UncertifiedWhy::KeyCapExceeded` refusal stays the designed answer, exactly as before the change.
    /// The tier is posture-independent: it answers any key by probing the retained store right
    /// left until the key's own fold quota is met (or the store is exhausted) and folding ascending
    /// from that boundary, so it covers the postures the directory cannot (`build_depth = None`,
    /// `fed by` subset, an `Nfa` carrier) at a cost of O(retained) rather than O(1).
    /// `scan_charge` is what that carrier costs (`scan_charge_of`), `scan_charge_refused` is
    /// charge a cap would not pay, and `scan_cap_bytes`/`scan_total_cap_bytes` are the binding
    /// numbers, so the refusal names the one to raise.
    pub scan_armed: usize,
    pub scan_charge: usize,
    pub scan_charge_refused: usize,
    pub scan_cap_bytes: usize,
    pub scan_total_cap_bytes: usize,
    /// The load-declared worst case of one scan, in steps: `2 × store_horizon` (probe + fold), or
    /// `Caps::max_fallback_scan_steps_per_rule` when that is smaller. Published at load, never
    /// discovered at decide.
    pub scan_steps_bound: usize,
}

impl PartitionPlan {
    /// The feed tuple of an event, **written into a caller-owned buffer that is reused
    /// across commits and replays** (: `slots_for_route().to_vec()` and a per-event
    /// `route_of` were the two allocations the cost ledger priced at ~2 allocs per replayed
    /// store entry). `scratch` keeps its capacity
    /// between calls, so the steady-state cost is `arity` clones, not an allocation.
    /// Returns `None` when the kind cannot feed this rule (it declares no feed field).
    pub fn route_into<'a>(
        &self,
        kind: u32,
        fields: &[Value],
        scratch: &'a mut Vec<Value>,
    ) -> Option<&'a [Value]> {
        let plan = self.per_kind.get(kind as usize)?.as_ref()?;
        scratch.clear();
        for f in plan.feed.iter() {
            scratch.push(fields[*f as usize].clone());
        }
        // The same coordinate fault that `PartitionTable::bind` applies, so a collapsed
        // key is still reachable by the events that should have fed it (G22's red arm).
        collapse_in_place(scratch);
        Some(&scratch[..])
    }

    pub fn kind_plan(&self, kind: u32) -> Option<&KindPlan> {
        self.per_kind.get(kind as usize)?.as_ref()
    }

    /// As `route_into`, for the route tuple a **key** is reachable by (`route_slots` applied
    /// to the key's coordinates). Same reused-buffer discipline.
    pub fn key_route_into<'a>(
        plan: &KindPlan,
        coords: &[Value],
        scratch: &'a mut Vec<Value>,
    ) -> &'a [Value] {
        scratch.clear();
        for s in plan.route_slots.iter() {
            scratch.push(coords[*s as usize].clone());
        }
        collapse_in_place(scratch);
        &scratch[..]
    }

    /// Largest feed-tuple arity over every kind this rule can read — a **load-time** number,
    /// and the reason the reused route buffer has a declared size instead of a growing one.
    /// `0` = no kind feeds this rule.
    pub fn max_route_arity(&self) -> usize {
        self.per_kind
            .iter()
            .filter_map(|k| k.as_ref())
            .map(|k| k.feed.len())
            .max()
            .unwrap_or(0)
    }

    /// **((rule, kind) plans, priced): bytes this rule's routing table asks the allocator
    /// for, read off the live vectors.**
    ///
    /// `per_kind` is indexed by **kind id**, so the array is `Schema::kinds().len()` entries wide
    /// whether or not a kind can feed this rule, and a kind that cannot still occupies a slot —
    /// the entry is `None`, the slot is not. The adversarial shape (128 keyed rules × the 1 024-kind
    /// ceiling) is 131 072 of those slots plus up to three small vectors per routed kind, measured
    /// at **23.7 MB of RSS at load** with nothing in `Caps`, `Report` or any gate naming it, while
    /// the intern pool, the replay arena, the route copies, the guard programs and the kind index
    /// each had a declared number, a reserve, a counter and a refusal. So the number is published
    /// here and capped by `Caps::max_kind_plan_bytes`. It is **load-frozen**, so there is no runtime
    /// growth path to watch and no per-rule field to carry it: `admit` computes it once from the
    /// plan it just built, and the plan is the structure it lives in — which matters, because
    /// `PartitionPlan` sits inline in `CompiledRule` and a per-rule counter there moves **G45** by
    /// 8 B per rule against a 168 B margin at its worst cell.
    ///
    /// The unit is the **bytes requested from the allocator** — the unit G45's live-byte probe and
    /// the G10 / G41 / G43 counting allocators measure, and the unit G45's own budget already uses
    /// for this table (`BUDGET_PER_RULE_PLAN_METADATA = 80`, one slot array entry per rule for its
    /// one-kind fixture). What the allocator then *takes* is larger, because three 1-to-8-byte
    /// vectors per plan is where its header and granularity bite: the ratio is **2.15x** at the
    /// adversarial shape (23.7 MB of RSS against 11 010 048 B priced) and the gate's last arm measures
    /// it on this box rather than leaving it to be discovered. So the ceiling is proportional to the
    /// heap the policy really occupies, and the proportion is a published measurement, not a guess:
    /// the `kindplan 128 1024` probe row measures 23 793 664 B of RSS at load against
    /// 11 010 048 B priced, a factor of **2.16**.
    pub fn kind_plan_bytes(&self) -> usize {
        self.per_kind.capacity() * KIND_PLAN_SLOT_BYTES
            + self
                .per_kind
                .iter()
                .flatten()
                .map(|k| k.feed.capacity() + k.route_slots.capacity() + k.coord_of_field.capacity())
                .sum::<usize>()
    }

    /// How many of this rule's declared kinds actually route (`Some` entries). The pair with
    /// `Schema::n_kinds()` is what makes the array's cost legible: a kind that cannot feed the
    /// rule costs a slot and no body.
    pub fn kind_plan_count(&self) -> usize {
        self.per_kind.iter().flatten().count()
    }
}

/// Bytes one slot of [`PartitionPlan::per_kind`] costs: the entry is `Option<KindPlan>`, and the
/// option fits in `KindPlan`'s own bool niche, so a kind that cannot feed the rule is the same
/// 80 B slot as one that can. `tests/fault_kind_plan_uncounted` prints this and refuses a change
/// to it without a re-derivation.
pub const KIND_PLAN_SLOT_BYTES: usize = core::mem::size_of::<Option<KindPlan>>();

/// Bytes one (rule, kind) plan body costs, in the same requested-bytes unit as
/// [`PartitionPlan::kind_plan_bytes`]: `feed` and `route_slots` are both
/// `with_capacity(feeds.len())` and never grown, and `coord_of_field` is one byte per field the
/// **kind** declares — which is where a wide kind, not only a wide key, is charged.
pub fn kind_plan_body_bytes(feed_arity: usize, declared_fields: usize) -> usize {
    2 * feed_arity + declared_fields
}

/// Steps one fold may charge, per node of the rule's own compiled tail. The bound is structural,
/// not measured: [`crate::state::NodeState::commit_keyed`] walks the carrier tree, a leaf bills
/// "1-2 steps inside its own commit" (its comment), and an `Any` parent bills nothing of its own —
/// so `2 x pattern::node_count` is a ceiling a rule can never exceed, whatever the events say.
/// The measured half is `Report::commit_fold_charge_max`, and `tests/fault_feed_fanout` prints the
/// looseness instead of pretending the bound is tight.
pub const COMMIT_FOLD_STEP_BOUND_PER_NODE: usize = 2;

/// Steps one committed event may charge in one rule **apart from the folds**: the plan probe, the
/// feed-tuple route lookup, the directory post, and the watermark/coverage bookkeeping around the
/// fold loop. Measured at the shipped build: 1.03 steps/event for a keyed rule that folds nothing
/// (`commit_lazy_probe_only`), 1.0 steps/event plus folds in the fan-out fixture — so 4 is a
/// ceiling with room, and the gate prints the measurement beside it.
pub const COMMIT_EVENT_STEP_BOUND: usize = 4;

/// Bytes one slot of [`PartitionTable`]'s flat route index holds (`u32` route-entry id,
/// [`NO_ROUTE`] = empty).
const ROUTE_INDEX_SLOT_BYTES: usize = core::mem::size_of::<u32>();

/// Sentinel in [`PartitionTable`]'s route index: this probe slot holds no route entry.
const NO_ROUTE: u32 = u32::MAX;

/// the shape of a commit-time route lookup.** `Some(i)` is the `routes` entry the feed
/// tuple resolves to; `None` means no bound key takes this event. The caller must have checked
/// [`PartitionTable::route_index_usable`] first — when the index is unusable (a mutation
/// control that restores the earlier shape, or a table whose index could not be sized)
/// caller takes the tuple path instead, counted by `Report::route_index_fallbacks`.

/// The probe key of one coordinate. FNV-1a over the value's identity — the same
/// discipline as `value::kind_name_hash`: **a probe key, never a semantic value**. Two values
/// that [`key_cmp`] calls equal always hash equal (that is what makes the index sound), and
/// collision is settled by comparing the stored coordinates, so no verdict, key identity or
/// ordering can ever depend on it.
pub fn value_probe_hash(v: &Value, seed: u64) -> u64 {
    let (tag, a): (u64, u64) = match v {
        Value::Bool(x) => (0, *x as u64),
        Value::Int(x) => (1, *x as u64),
        Value::Decimal(x) => (2, *x as u64),
        // Interned identity *is* the identity here (`key_cmp` compares (id, table)), but the probe
        // key stays the **id alone**, on purpose: soundness only needs values `key_cmp` calls equal
        // to hash equal, and a cross-table pair is never equal, so sharing a bucket is harmless and
        // is settled by comparing the stored coordinate. Folding the table in would renumber every
        // text-keyed bucket — a measurement change with no correctness content behind it.
        Value::Text(s) => (3, s.id() as u64),
        Value::UninternedText(t) => (4, crate::value::kind_name_hash_with(t.text(), seed)),
        Value::Entity(s) => (5, crate::value::kind_name_hash_with(s, seed)),
    };
    // The seed enters the initial state and the tail mixer makes the result non-linear in it (see
    // `value::kind_name_hash_with` for why the mixer is load-bearing). What does not change: two
    // coordinates `key_cmp` calls equal hash equal for any fixed seed, which is the only soundness
    // property an open-addressed index needs, and a collision is still settled by comparing the
    // stored coordinate.
    crate::value::mix64(
        (crate::value::FNV_OFFSET ^ seed ^ tag).wrapping_mul(crate::value::FNV_PRIME) ^ a,
    )
}

/// The seed a table's probe keys actually use. Under the mutation control the declared seed is
/// ignored and the public default is used instead — which is precisely the defect: the report would
/// keep publishing the caller's seed while the indexes hashed without it.
fn probe_seed(declared: u64) -> u64 {
    if FAULT_UNKEYED_PROBE_HASH {
        crate::value::DEFAULT_HASH_SEED
    } else {
        declared
    }
}

/// The probe key of a whole coordinate tuple. Positional, and the length is folded in so
/// one-coordinate tuple cannot pose as a two-coordinate one.
pub fn route_tuple_hash(coords: &[Value], seed: u64) -> u64 {
    let mut h: u64 = crate::value::FNV_OFFSET ^ seed ^ (coords.len() as u64);
    for c in coords {
        h = (h ^ value_probe_hash(c, seed)).wrapping_mul(crate::value::FNV_PRIME);
        h ^= h >> 31;
    }
    crate::value::mix64(h)
}

/// The probe key of an event's feed tuple, taken **in place** out of the event's own field
/// vector — the point is that the commit pass never builds a tuple to ask this
/// question.
pub fn feed_tuple_hash(fields: &[Value], feed: &[u8], seed: u64) -> u64 {
    let mut h: u64 = crate::value::FNV_OFFSET ^ seed ^ (feed.len() as u64);
    for f in feed {
        h = (h ^ value_probe_hash(&fields[*f as usize], seed)).wrapping_mul(crate::value::FNV_PRIME);
        h ^= h >> 31;
    }
    crate::value::mix64(h)
}

/// Slots a flat route index needs for `key_cap` entries: a power of two at least `2 x`
/// entry count (the index can never hold more entries than there are bound keys,
/// `key_cap` bounds those), floor 16. Exact, so the load-time reserve predicts what the index
/// costs before any event is seen.
pub fn route_index_slots(key_cap: usize) -> usize {
    let mut slots = 16usize;
    while slots < 2 * key_cap {
        slots *= 2;
    }
    slots
}

/// Bytes the flat route index holds for a table with this `key_cap`: the `u32` slot array plus
/// one cached probe key per possible entry. Bounded by the **already declared**
/// `Caps::max_keys_per_rule` — the G26 rule for any table a fix adds: a declared cap,
/// published counter (`Report::route_index_bytes`, and the same term inside
/// `key_table_bytes`), and a counted fallback (`Report::route_index_fallbacks`) instead
/// silent growth.
pub fn route_index_bytes(key_cap: usize) -> usize {
    route_index_slots(key_cap) * ROUTE_INDEX_SLOT_BYTES + key_cap * 8
}

/// Sentinel in [`PartitionTable`]'s key-slot index: this probe slot holds no key slot.
const NO_SLOT: u32 = u32::MAX;

///  (O2, gate G51): the size of the key-slot index.** The same shape as
/// [`route_index_slots`] — a power of two at least `2 x` the entry count, floor 16 — and for
/// same reason the entry count is bounded: an entry exists only for a **bound** slot, there are at
/// most `key_cap` bound slots, and `key_cap` is the **declared** `Caps::max_keys_per_rule` as
/// narrowed by the earlier effective ceiling (`admit::key_capacity` refuses a declaration whose tables
/// the caps could not hold, so the declared cap the table is sized from is never above
/// effective one). The index is therefore **never sized from demand**: it cannot grow, and a table
/// that could not size it at load answers from the audit scan instead, counted
/// (`Report::slot_index_fallbacks`).
pub fn slot_index_slots(key_cap: usize) -> usize {
    route_index_slots(key_cap)
}

/// Bytes the key-slot index holds for a table with this `key_cap`: the `u32` probe array plus one
/// cached probe key per possible entry (`slot_hashes`, parallel to `bound`). Charged
/// [`crate::state::reserve_eager_key_table_bytes`], measured back from live capacities by
/// [`PartitionTable::slot_index_held_bytes`] (and inside [`PartitionTable::key_table_bytes`]),
/// published as `Report::slot_index_bytes` so a gate can assert predicted == measured == held.
pub fn slot_index_bytes(key_cap: usize) -> usize {
    slot_index_slots(key_cap) * ROUTE_INDEX_SLOT_BYTES + key_cap * 8
}

/// The three answers a directory probe can give.
enum DirProbe {
    /// An entry whose confirmed route is the route probed.
    Found(usize),
    /// An empty probe slot at this index: the route has no entry (insert here).
    Empty(usize),
    /// The probe chain ran past the array: absence is no longer provable.
    Full,
}

///  (tier F, gate G55): why the exact-scan fallback could not answer.** Every reason maps
/// one honest `UncertifiedWhy` class at the call site; none of them may become a verdict.
#[derive(Clone, Copy, Debug)]
pub enum ScanWhy {
    /// A byte cap left the tier unarmed, so the `KeyCapExceeded` refusal is the designed answer
    /// (the posture gate G24 keeps).
    Disarmed,
    /// The step meter ran out mid-scan. The caller prints `BudgetExhausted` with the declared bound
    /// (`scan_steps_bound`), never a verdict from a partial scan (the G28 law).
    Budget,
    /// A retained event on this key's route carries an un-interned text, so the routing evidence is
    /// missing and folding past it would be an under-deny.
    NotInterned(u64),
    /// The copy cap would not hold a route tuple. Skipping the position is the under-deny class, so
    /// the scan stops instead (the asymmetry the cold arm still has, closed here).
    Copy,
    /// **G56.** The walk reached the store's oldest retained position without collecting the rule's
    /// own declared count of this key's feeders, and the store has dropped positions. The dropped
    /// ones may be exactly the feeders this window needs, so the walk cannot license a verdict
    /// the store's floor says nothing about where *this key's* history begins.
    Truncated,
    /// The scan ran, but the carrier it built does not cover the required span.
    Short,
}

/// **How one key's own history stands against the store's retention cut** — the per-key fact a
/// whole-history keyed claim has to be able to name
/// ([`PartitionTable::attest_key_history`]). Every variant carries its own numbers, so a refusal that
/// rests on one quotes the condition that failed instead of pointing at retention generically (the
/// [`crate::eval::why_not_exempt`] discipline).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeyHistory {
    /// The carrier's coverage interval is empty, or the slot is not bound: there is no observation
    /// here to attest from.
    Unobserved { highest_discarded: i64 },
    /// The carrier has a **hole** behind its watermark (`covered_through < bind_scan`, the case
    /// `lv_holed` counts): the commit credit does not reach across it, so part of this key's history
    /// is neither folded nor proved not to feed it.
    Holed { covered_from: i64, covered_through: i64, bind_scan: i64, highest_discarded: i64 },
    /// The carrier's considered interval does not span the store's whole history: it runs
    /// `[considered_from, considered_through]` while the store discarded positions up to
    /// `highest_discarded`, so a feed of this key may sit in a range this carrier never saw. This is
    /// the state of a monitor minted **after** the cut: it holds no observation below the store's
    /// floor to attest from.
    Unattested { considered_from: i64, considered_through: i64, highest_discarded: i64 },
    /// Every position the store ever held lies inside this key's considered interval, so every feed
    /// of this key — the positions retention removed from the store included — is inside the carrier:
    /// a whole-history claim over this key ranges over a word the state can show is complete.
    Intact { considered_from: i64, considered_through: i64, highest_discarded: i64 },
}

/// An un-interned text anywhere in a tuple: it names no canonical identity, so it routes to no key.
fn has_uninterned(coords: &[Value]) -> Option<&Value> {
    coords.iter().find(|v| matches!(v, Value::UninternedText(_)))
}

///  (gate G54): bytes of one rule's per-key state directory**, predicted from the numbers
/// loader declares (`admit::key_state_charge_of`) and measured back from live capacities by
/// [`PartitionTable::key_state_bytes`] — the `store.rs` `predicted == measured == held` idiom, applied
/// to the structure that answers a key the residency table could not hold. `entries` is the declared
/// bound (`min(store_horizon, caps.max_horizon)`: a key that feeds the rule at all has a feed event
/// inside the retained store, so distinct routes cannot exceed retained entries), `depth` is
/// rule's own fold quota (`CompiledRule::build_depth`) — the per-key minimum for a suffix-local
/// construct is its feed count plus its newest `depth` feed positions — and `arity` is the widest
/// route tuple the rule's plan can name.
pub fn key_state_dir_bytes(entries: usize, depth: usize, arity: usize) -> usize {
    entries * 4 // dir_count: this route's own-stream feed count
        + entries * depth.max(1) * 4 // dir_ring: newest `depth` store positions, fixed stride
        + entries * 8 // dir_hash: one cached probe key per entry
        + route_index_slots(entries) * ROUTE_INDEX_SLOT_BYTES // dir_index: the open-addressed probe array
        + arity * VALUE_BYTES // dir_route: the reused route buffer
        + depth * 4 // dir_gather: the reused ascending-position buffer
        + KEY_STATE_DIR_BOOKKEEPING_BYTES
}

/// Inline bookkeeping one armed directory carries (its `Vec` headers and its range / stamp scalars),
/// charged in [`key_state_dir_bytes`] and measured in [`PartitionTable::key_state_bytes`] by this one
/// number, for the same reason [`KEY_TABLE_BOOKKEEPING_BYTES`] exists.
pub const KEY_STATE_DIR_BOOKKEEPING_BYTES: usize =
    8 * core::mem::size_of::<Vec<u32>>() + 2 * core::mem::size_of::<Vec<u64>>() + 10 * 8;

/// Bytes of **inline scalar bookkeeping** one [`PartitionTable`] carries, charged
/// [`crate::state::reserve_eager_key_table_bytes`] and measured
/// [`PartitionTable::key_table_bytes`] — in both cases by this one number, so a fix that adds
/// field pays for it in the ledger instead of spending gate G45's per-rule drift budget. It is
/// list, not a guess: every term names the fields it covers.
///  (tier F, gate G55): the charge of the one scan carrier a keyed rule may hold.** The carrier
/// itself is the rule's `per_key_reserve` — the same arithmetic the residency carriers are charged
/// with, so a `Threshold`/`Slots`/`Counter` rule pays tens of bytes and only an unbounded-span `Nfa`
/// carrier pays a horizon-sized amount (which is what `Caps::max_fallback_scan_bytes_per_rule`
/// disarms by default). The pinned key tuple the scan filters on is `key_arity` values, and
/// reused route buffer plus the tier's counters are the fixed term.
pub fn scan_charge_of(per_key_reserve: usize, key_arity: usize) -> usize {
    per_key_reserve + 2 * key_arity * VALUE_BYTES + SCAN_FALLBACK_BOOKKEEPING_BYTES
}

/// Fixed side of [`scan_charge_of`], a list rather than a guess — every term names what it covers
/// the inline `Option<Carrier>` slot (`Carrier` itself lives in the table, and its heap contents are
/// counted separately by `Carrier::bytes_measured`), the two reused buffers' `Vec` headers
/// (`scan_route`, `scan_want`; their *contents* are the `2 × key_arity × VALUE_BYTES` term),
/// tier's ten counters, and a named per-block allocator margin for the heap blocks the tier adds.
/// G45 measured the need for that margin: with the tier armed by default, its live-heap ledger was
/// 31 B over the sum of published terms across a 17-rule grid cell (~2 B / rule), which is block
/// bookkeeping, not a missing field.
/// The only term here is the **per-block allocator margin** for the heap blocks the tier adds (
/// scratch carrier's arrays and the route buffer's data): G45 measured 31 B of unaccounted live
/// heap across a 17-rule cell when the tier armed by default, i.e. ~2 B / rule of block bookkeeping.
/// The tier's **inline** fields — the `Option<Carrier>` slot, the two reused `Vec` headers, the caps
/// and the ten counters, plus the six numbers the same tier puts in the rule's `PartitionPlan` — are
/// paid for once, in [`KEY_TABLE_BOOKKEEPING_BYTES`], where every other inline table field is paid
/// for; charging them twice (here and there) would make the published ledger a fiction.
pub const SCAN_FALLBACK_BOOKKEEPING_BYTES: usize = 64;

pub const KEY_TABLE_BOOKKEEPING_BYTES: usize = 32
    // the earlier header the walk never visits
    + 16 // the two invalidation stamps `bytes_gen`, `shape_gen`
    + 32 // the two byte-level memos that remain (`copy_measured_published`,
         //   `carrier_published`); the `key_table_bytes` memo was removed by
    + 32 // the four attribution counters (key_table / copy_measured / carrier
         //   walks, carrier slots measured)
    + 48 // the `Vec` headers of `slot_index` and `slot_hashes`
    + 48 // the five slot-index counters plus the entry level
    + 32 // the maintained byte sums (`kt_coords`, `kt_routes`) and the two
          //   route-index attribution counters (`route_entries_placed`,
          //   `route_index_rebuilds`)
    + 40 // : the two key-content ceilings (`max_key_bytes`,
          //   `max_key_table_bytes`), the widest key content ever bound, and the two content
          //   refusal tallies. Priced because G45's independent heap measurement found them: the
          //   17-rule cell's live heap grew 680 B over the published ledger, which is exactly 5 x
          //   8 B x 17 tables. A field nothing prices is a hole in the ledger.
    + 32 // the probe posture — the seed every cached probe key in this table
          //   was computed with, the declared chain ceiling, the insert-maintained chain level, and
          //   the chain refusal tally. Priced for the same reason as the line above: G45 measures
          //   the heap independently, and a word nothing prices is a hole in the ledger.
    //  (tier F): the scan tier's inline fields, priced by `size_of` so the ledger cannot rot when
    // a field is added. Present whether or not the tier is armed: `scan_scratch` is an inline
    // `Option<Carrier>` slot (its heap contents are charged separately by `scan_charge_of`), the two
    // reused buffers' headers, the two declared bounds, the tier's seven counters, and the six
    // numbers the same tier writes into the rule's `PartitionPlan`. G45 caught the need: arming
    // tier by default raised a 17-rule cell's live heap by ~275 B / rule while `fallback_scan_bytes`
    // published 0 for the disarmed Ring posture. A field nothing prices is a hole in the ledger.
    + core::mem::size_of::<Option<Carrier>>()
    + 2 * core::mem::size_of::<Vec<Value>>()
    + 2 * core::mem::size_of::<usize>()
    + 7 * core::mem::size_of::<u64>()
    + 6 * core::mem::size_of::<usize>();

/// Bytes the published-level machinery holds for a table with this `key_cap`: the live slot
/// list and its inverse, the per-slot interval verdict, the per-slot holed flag, the failing
/// dirty sets and their inverses. Like [`route_index_bytes`], it is sized from the **declared**
/// `Caps::max_keys_per_rule`, charged in [`crate::state::reserve_eager_key_table_bytes`], measured
/// back from live capacities by [`PartitionTable::key_table_bytes`], and never grown past that
/// bound at run time — the dirty set is deduped per slot precisely so its length cannot exceed
/// `key_cap`. A table that could not size these falls back to the counted full walk
/// (`Report::level_full_walks`), which is the same "refuse the growth, count the fallback" posture
///  established for the route pool.
pub fn level_state_bytes(key_cap: usize) -> usize {
    key_cap
        * (core::mem::size_of::<u32>() // `live`
            + core::mem::size_of::<u32>() // `live_pos`
            + 1 // `lv_covers`
            + 1 // `lv_holed_slot`
            + core::mem::size_of::<u32>() // `lv_failing_pos`
            + core::mem::size_of::<u32>() // `lv_dirty_pos`
            + core::mem::size_of::<u32>() // `lv_failing`
            + core::mem::size_of::<u32>()) // `lv_dirty`
}

/// Bytes of one bound key's coordinate block, as `key_table_bytes` counts it.
fn coord_term_bytes(coords: &[Value]) -> usize {
    coords.iter().map(value_bytes).sum::<usize>() + 16
}

/// Bytes of one route entry — its tuple plus its slot vector — as `key_table_bytes` counts it.
/// Both the maintained sum (`kt_routes`) and the audit walk call this, so the two cannot differ
/// the formula, only in what they visited.
fn route_term_bytes(tuple: &[Value], slots: &Vec<u32>) -> usize {
    tuple.iter().map(value_bytes).sum::<usize>() + slots.capacity() * 4 + 24
}

/// Bytes of **tuple block** one `Value` slot costs the engine: a route / coordinate tuple is
/// `Vec<Value>` whose capacity is exactly its arity (every one is built with
/// `with_capacity(arity)` and never grown), so its block is `arity × size_of::<Value>()`.
/// The ledger and the gate speak this unit; [`PartitionTable::key_table_bytes`] keeps its own
/// content-aware unit (a text coordinate carries its bytes too) because that number is summed
/// into the key-table footprint.
pub const VALUE_BYTES: usize = core::mem::size_of::<Value>();

/// Bytes of tuple block `arity` values cost.
pub fn tuple_block_bytes(arity: usize) -> usize {
    arity * VALUE_BYTES
}

///  (gate G43): the load-time prediction of the tuple bytes one partitioned table can
/// retain.** A table holds at most `key_cap` keys, and each key holds one coordinate tuple
/// (`cand_coords`, bounded by `Caps::max_keys_per_rule`'s companion `PartitionArity` rule)
/// shares one route tuple (`≤ max_route_arity`), both allocated through
/// [`CopyLedger`]. This is the number the load publishes (`Report::route_copy_reserve_bytes`)
/// and the number the gate compares against the bytes actually held: predicted == held.
pub fn route_copy_reserve_bytes(key_cap: usize, route_arity: usize, coord_arity: usize) -> usize {
    key_cap * (route_arity + coord_arity) * VALUE_BYTES
}

///  (gate G43): the byte ledger for the route / key-coordinate tuples the engine owns.**
///
/// The hole this closes is in the earlier closing note: with
/// `Caps::max_replay_arena_bytes = 8` the run retained **256 B** of tuple buffers anyway,
/// because the decide path wrote a key's route tuple into an arena buffer that the arena's own
/// reservation had refused to size. That is the G26 (intern pool, gate G26) and G32 (replay
/// arena) defect class a third time — a declared cap that does not bound what is held. After
///  a tuple has exactly two homes, and both are counted
///
/// * a **capped arena buffer** ([`ReplayArena::want_buf`], [`ReplayArena::route_buf`],
///   [`ReplayArena::coords_buf`]) which refuses to grow past
///   `Caps::max_replay_arena_bytes`,
/// * a **ledger-owned copy**, allocated by [`CopyLedger::take`] against
///   `Caps::max_route_copy_bytes` and retired by [`CopyLedger::release`] when the owner drops it.
///
/// Peak **and** cumulative are published, because the earlier `keys_eagerly_peak` lesson is that
/// tally printed next to a cap gets read as residency.
#[derive(Clone, Debug)]
pub struct CopyLedger {
    /// The declared ceiling (`Caps::max_route_copy_bytes`).
    cap: usize,
    /// Tuple blocks held **right now** — the residency number the cap bounds.
    live: usize,
    /// The largest `live` this ledger has reached. A level, not a tally.
    peak: usize,
    /// Tuples held right now.
    held: u64,
    /// Tuples ever allocated (cumulative).
    handed_out: u64,
    /// Tuple bytes ever allocated (cumulative).
    bytes_total: u64,
    /// Allocations refused because they would cross `cap` — the counted refusal G32 established
    /// for the arena (`Report::arena_fallbacks`, `Report::uncertified_arena_full`).
    refused: u64,
}

impl CopyLedger {
    pub fn new(cap: usize) -> Self {
        Self {
            cap,
            live: 0,
            peak: 0,
            held: 0,
            handed_out: 0,
            bytes_total: 0,
            refused: 0,
        }
    }

    /// The declared ceiling this ledger enforces (`Caps::max_route_copy_bytes`).
    pub fn cap(&self) -> usize {
        self.cap
    }

    /// Tuple bytes held right now (a level).
    pub fn live(&self) -> usize {
        self.live
    }

    /// Peak tuple bytes held at once (a level — the number to compare against `cap`).
    pub fn peak(&self) -> usize {
        self.peak
    }

    /// Tuples held right now.
    pub fn held(&self) -> usize {
        self.held as usize
    }

    /// Tuples ever allocated (a tally).
    pub fn handed_out(&self) -> u64 {
        self.handed_out
    }

    /// Tuple bytes ever allocated (a tally).
    pub fn bytes_total(&self) -> u64 {
        self.bytes_total
    }

    /// Times an allocation was refused for crossing the cap.
    pub fn refused(&self) -> u64 {
        self.refused
    }

    /// Allocate a tuple block for `arity` values, **charging it here**. `None` = the declared
    /// cap would not hold it: the caller refuses the operation rather than allocating past
    /// published bound (for a table that is the same sticky over-cap refusal a key-cap overflow
    /// produces; for a metered build it is `UncertifiedWhy::ReplayArenaFull`).
    pub fn take(&mut self, arity: usize) -> Option<Vec<Value>> {
        let cost = tuple_block_bytes(arity);
        if self.live + cost > self.cap {
            self.refused += 1;
            return None;
        }
        self.live += cost;
        if self.live > self.peak {
            self.peak = self.live;
        }
        self.held += 1;
        self.handed_out += 1;
        self.bytes_total += cost as u64;
        Some(Vec::with_capacity(arity))
    }

    /// Retire a tuple block of `capacity` values. Every transient copy must come through here
    /// an unreleased one turns `peak` into a tally, which is the misreading named.
    pub fn release(&mut self, capacity: usize) {
        let cost = tuple_block_bytes(capacity);
        self.live = self.live.saturating_sub(cost);
        self.held = self.held.saturating_sub(1);
    }

    /// The owner dropped everything it held (`PartitionTable::reset`): the charges go to zero,
    /// the cumulative counters and the peak do not.
    pub fn clear_live(&mut self) {
        self.live = 0;
        self.held = 0;
    }
}

/// `(lo, guard)` when `tail` is a single `past(lo,hi,guard)` atom — the shape whose match is
/// settled by `lo` own witnesses and cannot be unsetled by older history (
/// [`PartitionTable::monotone_witness`]). One definition, used by the table at load and by the cold
/// arm, so the resident, directory and walk paths cannot disagree about which tails settle early.
pub fn monotone_witness_of(tail: &Pattern) -> Option<(usize, usize)> {
    match tail {
        Pattern::Past { lo, guard, .. } if *lo >= 1 => Some((*lo, *guard as usize)),
        _ => None,
    }
}

/// The capped key table of one partitioned rule.
#[derive(Clone, Debug)]
pub struct PartitionTable {
    /// The rule's tail and horizon, kept so `reset` can rebuild carriers from the same
    /// plan the loader frozen.
    tail: Pattern,
    horizon: usize,
    /// the declared keyed-window posture in store positions (0 = count-window, the shipped
    /// default). It bounds the reverse walk and its fold, it is what the coverage proof is about,
    /// and non-zero takes the resident carrier out of the answer path.
    key_window: usize,
    /// 3′ (G60): `within(T)`** in the schema's declared unit. Non-`None` means the decide floor is
    /// a time floor read from the store's time axis at `now = candidate stamp`; `None` is today's
    /// posture. Load has already proved the schema declares a unit and `T` fits the cap.
    key_time_window: Option<i64>,
    /// **witness-monotone tail.** A rule whose whole tail is one `past(lo,hi,g)` atom matches
    /// when at least `lo` of the key's own feeds satisfy `g`, so more (older) evidence can only add
    /// matches, never remove one. `witness_lo` is that `lo` (0 = the tail is not of this shape,
    /// no early exit is sound); `witness_guard` is the guard `g` names. It makes a proved match
    /// independent of what retention took: the walk may stop at the witness, and the truncation law
    /// which exists to protect *absence* verdicts — does not apply to it.
    witness_lo: usize,
    witness_guard: usize,
    /// the witness-queue cap (in positions) this table's carriers were admitted with.
    /// A keyed carrier names no store position and so holds no queue, but the number is
    /// threaded rather than defaulted so the reserve, the `Monitor::new` carriers and every
    /// later carrier rebuild are provably the same build (`predicted == measured == held`).
    queue_slots: usize,
    /// the representation choice these carriers were built under (`Caps::window_repr`,
    /// frozen at load). Every rebuild in this file re-enters `state::build_state_bounded` with
    /// it, so a key carrier cannot come back in a representation the reserve did not charge.
    window_repr: crate::pattern::WindowRepr,
    /// One pre-built carrier per slot. `Monitor::new` builds `key_cap` of them, so
    /// binding a key never allocates and never grows at decide.
    states: Vec<Carrier>,
    /// Per-key **resume floor**: the value of `scan_upto` when the key was bound.
    /// Commit credit (`scan_upto`) may only extend a carrier's coverage over positions
    /// table actually scanned *while that key was bound*; below this floor the positions
    /// were committed while the key did not exist, so only its own replay covers them.
    /// Table bookkeeping, charged to `key_table_bytes` (measured), not to the carrier
    /// reserve (predicted).
    bind_scan: Vec<i64>,
    /// Newest store position a commit pass of this table has scanned. A bound key has
    /// therefore *considered* every position up to here: either it was folded into that
    /// key's carrier, or the route lookup proves the event does not feed it.
    scan_upto: i64,
    /// slot -> bound key coordinates (`None` = free and pristine).
    bound: Vec<Option<Key>>,
    /// feed tuple -> slots whose key shares that feed tuple. Kept **sorted** by
    /// [`key_cmp`] so a lookup is a binary search: a `BTreeMap<Vec<Value>, _>` would
    /// need `Ord` on `Value`, and the kernel deliberately has no value ordering outside
    /// `Sort::orderable` (`value::Sort::orderable`, `guard::check_kind`).
    ///
    /// ** every `Vec<Value>` in here, and every `Key::coords`, is allocated by
    /// [`CopyLedger::take`] against `Caps::max_route_copy_bytes` — the table is the only place
    /// those tuples are born, so the ledger's level is the retention and gate G43 can assert it
    /// equals the bytes measured from capacities.
    routes: Vec<(Vec<Value>, Vec<u32>)>,
    ///  (gate G43): the ledger that owns the retained coordinate / route tuples.
    copies: CopyLedger,
    /// pristine slot ids, available for binding.
    free: Vec<u32>,
    pub key_cap: usize,
    /// keys materialize at commit (`PartitionPlan::materialize_on_commit`), frozen into
    /// table at `Monitor::new` so no call can switch modes mid-run.
    pub materialize: bool,
    /// Oldest store position of the **contiguous run of commit probes** this table has walked
    /// Every event in `[scan_from, scan_upto]` was routed, so an event inside that run
    /// that did not create a key is *proof* that it does not feed that key — which is the only
    /// reason a key created at commit may be credited with coverage below its own birth. Reset on
    /// a gap (a retention, or a scan that restarted) so the credit can never paper over
    /// un-probed history.
    scan_from: i64,
    /// Bumped by every mutation that can change a coverage level (fold, bind, reset, probe), so
    /// the published levels `partial_carriers` / `worst_watermark_lag` can be memoized without
    /// going stale.
    mutation: u64,
    /// Keys created by a **commit** rather than by a decision. Non-zero only in eager mode,
    /// which is what makes the G36 claim non-vacuous.
    pub keys_materialized_eagerly: u64,
    /// peak residency of commit-made keys.** `keys_materialized_eagerly` is
    /// **cumulative tally** — the number of keys the commit pass ever created, which over a churn
    /// run counts the same slot many times once the cap is reached. This is the residency half
    /// the same fact: the largest number of eagerly-bound keys that were **live in the table at
    /// once**, tracked per slot (`eager_slot`) so a lazy rebind or a reset retires the credit.
    /// Without it, "3 251 keys materialized" at `max_keys_per_rule = 2` reads as if the table ever
    /// held 3 251 keys (it never held more than 2).
    pub keys_eagerly_peak: u64,
    /// Live commit-made keys right now (`eager_slot` population).
    eager_live: u64,
    /// slot -> bound by a commit rather than by a decision.
    eager_slot: Vec<bool>,
    /// Commit-time materializations refused because the table was at `max_keys_per_rule`.
    /// The same cap, the same sticky `over_cap` flag and the same `UncertifiedWhy::KeyCapExceeded`
    /// verdict class as a lazy refusal — G37's over-cap arm asserts the class is identical.
    pub keys_eagerly_refused: u64,
    ///  (gate G51): the incrementally maintained published coverage levels.** Before
    /// `coverage_levels` re-walked every slot of `bound` whenever the table had mutated at all
    /// measured at 1 789 / 7 655 / 30 485 ns for 1 025 / 4 097 / 16 385 keys, once per decide
    /// once per commit pass. The state below keeps the two
    /// levels as state instead
    ///
    /// * `lv_covers[slot]` — whether this slot satisfied the interval rule for `lv_params`,
    ///   request the state was last measured against;
    /// * `lv_failing` — the slots for which that is false (`lv_partial == lv_failing.len()`), so
    ///   healthy table holds an **empty** failing set and a publish costs O(changed slots);
    /// * `lv_dirty` — the slots whose own coverage data moved since the last publish, deduped by
    ///   `lv_dirty_pos`, so its length is bounded by `key_cap` (declared, charged, never grown
    ///   past the bound; the peak is published beside the cumulative counts);
    /// * `lv_holed` — how many bound slots have a hole behind their watermark
    ///   (`covered_through < bind_scan`). A holed slot's coverage does **not** follow the scan
    ///   cursor, so as soon as one exists the cheap path is unsound and the publish falls back
    ///   a full walk of the live slots — counted (`level_full_walks`), never silent.
    lv_valid: bool,
    lv_params: (i64, i64, i64),
    lv_partial: u64,
    lv_covers: Vec<u8>,
    lv_failing: Vec<u32>,
    lv_failing_pos: Vec<u32>,
    lv_dirty: Vec<u32>,
    lv_dirty_pos: Vec<u32>,
    lv_holed: u64,
    /// Per-slot cache of the holed test (`covered_through < bind_scan`), so `lv_holed` is
    /// maintained count rather than a re-walk.
    lv_holed_slot: Vec<u8>,
    /// the live slot list** (`live` plus its inverse `live_pos`). `bound` is `key_cap` long
    /// and mostly empty in the shapes that matter, so walking `bound` costs O(**declared** key cap)
    /// the defect named for `slot_of` ("it does not care whether the key was ever seen").
    /// Every walk now iterates `live`, so it costs O(resident keys).
    live: Vec<u32>,
    live_pos: Vec<u32>,
    ///  (gate G51): the invalidation stamps of the three byte levels.** `mutation` is
    /// stamp the *coverage* levels care about — it moves on every probe, fold and bind — so memoizing
    /// a **byte** level on it re-walked the whole table on every commit that merely folded an event.
    /// measured `key_table_bytes` (1 667 / 6 891 ns at 1 025 / 4 097 keys),
    /// `copy_bytes_measured` and `carrier_bytes` (one `NodeState::bytes_measured` tree walk per
    /// **carrier**, bound or free) were re-walked on every `Monitor::commit`, which is the mechanism
    /// behind `decide_after_commit` costing 7.5x `decide_warm`. These stamps move only when what
    /// they measure moves
    ///
    /// * `bytes_gen` — a retained tuple block was born, replaced or retired (`bind_at`, `reset`);
    /// * `shape_gen` — a carrier was rebuilt (`reset`; `Monitor::new` builds them all at load).
    pub bytes_gen: u64,
    pub shape_gen: u64,
    /// The memo of the two levels that cannot be maintained cheaply: `(stamp at the time of
    /// walk, the walked value)` — `copy_bytes_measured` against `bytes_gen` and `carrier_bytes`
    /// against `shape_gen`. A memo of a measurement, never a second number: the walks are
    /// [`PartitionTable::copy_bytes_measured_walk`] and [`PartitionTable::carrier_bytes_walk`],
    /// gate G51 asserts memo == walk after every drive. `key_table_bytes` has no memo since the change
    /// it is **maintained** (`kt_coords` / `kt_routes`), which is what Job 4 of demands.
    copy_measured_published: core::cell::Cell<(u64, usize)>,
    carrier_published: core::cell::Cell<(u64, usize)>,
    ///  (Job 4, gate G51): the maintained key-table bytes.** `kt_coords` is the coordinate
    /// blocks of the bound keys, `kt_routes` the route tuples and their slot vectors — the two terms
    /// of `key_table_bytes` that move at run time. They move **only where the tuples move**
    /// ([`PartitionTable::bind_at`], [`PartitionTable::reset`]), each update made with the same
    /// helper the audit walk uses ([`coord_term_bytes`], [`route_term_bytes`]), so the maintained sum
    /// and the walk cannot drift in formula — only in bookkeeping, which gate G51 reddens.
    /// Everything else `key_table_bytes` reports is sized at load, so the published level is an O(1)
    /// read: measured the walk at **1 667 / 6 891 / 42 045 ns per decide** for 1 025 / 4 097 /
    /// 16 385 keys.
    kt_coords: usize,
    kt_routes: usize,
    /// Per-key coordinate content ceiling (`Caps::max_key_bytes`): the retained content one bound
    /// key's coordinates may carry. `0` turns the ceiling off, which is how a caller opts out on
    /// purpose; the load path never passes zero.
    max_key_bytes: usize,
    /// The key-table byte ceiling this table enforces at bind (`Caps::max_key_table_bytes`); `0`
    /// turns it off. Today the same field is published and never enforced, which is the half of the
    /// audit that has no test.
    max_key_table_bytes: usize,
    /// Widest single-key coordinate content ever bound (a level).
    key_content_max_seen: usize,
    /// Binds refused by the per-key content ceiling (a tally).
    keys_over_key_bytes: u64,
    /// Binds refused because the key table was out of budget in content bytes (a tally).
    keys_over_key_table_bytes: u64,
    /// The seed every probe key in this table is computed with (`Caps::hash_seed`, default
    /// [`crate::value::DEFAULT_HASH_SEED`]). Stored on the table because `slot_hashes`,
    /// `route_hashes` and `dir_hash` cache probe keys: they must all have been produced by one
    /// seed, and storing it here is what makes that an invariant rather than a convention.
    hash_seed: u64,
    /// The longest probe chain this table has built at insert, over the key-slot, route and
    /// directory indexes (a high-water level: a rebuild that shortens a chain does not lower it, and
    /// `reset` clears the indexes it describes). Maintained at the insert sites (`place_slot`, `place_route`, the directory's
    /// placement), where the walk is already being paid — never reconstructed by a scan, and never
    /// inferred from what a lookup happened to walk (a lookup-based tally understates a chain nobody
    /// probed, which is exactly the state a flooding caller wants to be in). Published as
    /// `Report::probe_chain_max`.
    probe_chain_max: usize,
    /// The chain ceiling this table enforces at bind (`Caps::max_probe_chain`); `0` means the
    /// structural bound only (the array is 2x the entry count, so a chain cannot exceed the mask).
    max_probe_chain: usize,
    /// Binds refused because placing the new key's slot would extend a probe chain past
    /// `max_probe_chain` (a tally). Refusal is the same sticky over-cap refusal a key-count overflow
    /// gives, so no verdict can flip across it.
    keys_over_probe_chain: u64,
    ///  (O3, gate G52): what the route index was asked to do.** `route_entries_placed` counts
    /// the incremental placements (one per route entry born); `route_index_rebuilds` counts the whole
    /// rebuilds, which after only a *removal* (a rebind, i.e. the `fault-key-truncate` control)
    /// or a `reset` can force. A new-key ingest that rebuilds the index per bind is exactly
    /// quadratic G52 exists to keep dead: it measured **136 500 ns / event** at 65 536 keys that way.
    pub route_entries_placed: u64,
    pub route_index_rebuilds: u64,
    ///  attribution counters**: how many times each byte level was actually walked, and how
    /// many carriers the carrier walk visited. Before these are the publish-path cost; after
    /// it they count audit-twin walks only, and the fast path reports 0.
    key_table_walks: core::cell::Cell<u64>,
    copy_measured_walks: core::cell::Cell<u64>,
    carrier_walks: core::cell::Cell<u64>,
    carrier_slots_measured: core::cell::Cell<u64>,
    /// Counters for the level machinery: publishes served by the cheap delta path, publishes that
    /// had to walk, the cumulative slots those walks visited, and the peaks of the two bounded
    /// scratch sets (levels, beside the cumulative counts — the rule that a tally printed next
    /// to a level gets read as one).
    pub level_publishes: u64,
    pub level_delta_publishes: u64,
    pub level_full_walks: u64,
    pub level_slots_walked: u64,
    pub level_failing_peak: u64,
    pub level_dirty_peak: u64,
    /// how many positions of **its own stream** a key's carrier must fold before it may
    /// answer, derived at load from the rule's declared span (`Some(span.hi)` for a rule
    /// whose carriers are suffix-local, `None` when the only sound completion is "considered
    /// the whole retained store"). This is the depth half of the interval rule
    /// ([`PartitionTable::covers`]) and the reason a span-bounded replay knows when it may
    /// stop.
    pub needed_folds: Option<usize>,
    /// Sticky: at least one key could not be made resident. Every decision about
    /// non-resident key is then `Uncertified`, never a guess.
    pub over_cap: bool,
    pub keys_over_cap: u64,
    /// Sticky (ruling rule 3): a committed event's **feed tuple** contained a value
    /// intern pool did not admit, so it could not be routed to any bound key — a bound key's
    /// coordinates are interned identities, and `key_cmp` compares those identities. Feeding
    /// it to nothing would leave a carrier that silently missed events (the under-deny class
    /// gate G24 refuses), so the table marks itself and every later keyed decision on it is
    /// `UncertifiedWhy::ValueNotInterned`.
    pub value_not_interned: bool,
    /// How many committed events were refused that way. Published as a level, like
    /// `keys_over_cap`.
    pub intern_refused_feeds: u64,
    pub key_interns: u64,
    /// the flat route pool and its hash index.** `routes` stays the authority (still
    /// kept sorted, exactly as before), but the commit hot path neither binary-searches it nor
    /// materializes the event's feed tuple in order to search it: `route_index` is an
    /// open-addressed `u32` array over a **pool whose size is fixed at load**
    /// ([`route_index_slots`] of `key_cap`, hence bounded by the declared
    /// `Caps::max_keys_per_rule`), mapping a route-tuple probe key to an index into `routes`.
    /// `route_hashes` is parallel to `routes`; the index is rebuilt from `routes` whenever
    /// generation differs, which is what stops a sorted insert or a removal from moving an
    /// entry out from under a cached slot.
    route_index: Vec<u32>,
    route_index_mask: usize,
    route_hashes: Vec<u64>,
    routes_gen: u64,
    route_index_gen: u64,
    ///  (O2, gate G51): the key-slot index.** `slot_of` used to be a linear scan of `bound`,
    /// measured at **745 / 3 070 / 12 293 ns per decide** for 1 025 / 4 097 / 16 385 resident keys
    ///
    /// not care whether the key was ever seen, it costs O(**declared** key cap) either way. The
    /// index is the same open-addressed shape built for routes: a `u32` array
    /// [`slot_index_slots(key_cap)`] cells mapping a coordinate-tuple probe key to the **slot** that
    /// owns it, with `slot_hashes` parallel to `bound` holding each resident slot's cached probe key
    /// so a collision is settled without touching the tuple. It is insert / delete, not generation-
    /// rebuilt: `place_slot` on a bind, `remove_slot` (backward-shift, so no tombstone can truncate
    /// probe chain) when a rebind replaces an occupant, and a counted full clear on `reset`.
    ///
    /// Soundness does not rest on the hash: a hit is confirmed by comparing the stored coordinates,
    /// exactly as the scan did, so two different keys can never share a slot and a probe collision
    /// cannot reach a verdict or a witness position. `slot_of_scan` is the audit twin a gate runs
    /// against it, and a probe chain that ran off the end of the array answers from that scan
    /// counts itself (`Report::slot_index_fallbacks`) rather than inventing a `None`.
    slot_index: Vec<u32>,
    slot_index_mask: usize,
    slot_hashes: Vec<u64>,
    slot_index_entries: usize,
    slot_index_probes: core::cell::Cell<u64>,
    slot_index_rebuilds: core::cell::Cell<u64>,
    slot_index_fallbacks: core::cell::Cell<u64>,
    slot_index_refusals: core::cell::Cell<u64>,
    slot_scan_probes: core::cell::Cell<u64>,
    // No probe-length or repair counters live here: a table's footprint is what `admit::reserve`
    // predicts and gate G45 measures against the published ledger, so a counter field here is a
    // byte no formula charges (17 tables x 48 B was 816 B of drift the pin caught). The walks
    // below take a `report::ProbeTally` by borrow and the session that owns it does the counting.
    /// Feed-tuple lookups performed at commit.
    pub route_probes: u64,
    /// (key, event) carrier updates performed at commit.
    pub key_commits: u64,
    pub partition_rebuilds: u64,
    pub rebuild_events: u64,
    ///  (gate G54): the per-key state directory.** A key the `key_cap` residency table cannot
    /// hold is answered from *state*, not from a store walk: for a rule whose carriers are bounded by
    /// their own declaration (`needed_folds = Some(depth)`) the whole per-key minimum is the route's
    /// feed count plus its newest `depth` feed positions, so the commit pass posts those into
    /// **fixed-stride arena allocated at load** ([`PartitionTable::with_key_state_dir`], charged by
    /// `admit::key_state_charge_of`) and a decide for a non-resident key folds that posting into one
    /// scratch carrier. Nothing here grows at run time: `dir_cap` is the load-declared bound
    /// `dir_entries` never exceeds it. Identity is confirmed against the **event** the entry names
    /// (exact routing, `PartitionPlan::feed_determines_key`), never against the hash alone, so
    /// probe collision cannot reach a verdict. When the directory stops being able to account for
    /// every retained position (`dir_full`, or a route tuple the plan cannot name) the only legal
    /// answer is the refusal the shipped build gave — `fold_posted` returns false and `decide_keyed` refuses
    /// `UncertifiedWhy::KeyCapExceeded`. Arming is posture-specific: under
    /// `KeyMaterialization::OnCommit` the commit pass already binds every route it sees up to
    /// cap, so the residency table *is* the directory and `dir_cap` stays 0.
    dir_cap: usize,
    dir_depth: usize,
    /// feed count per entry (saturating; only ever read against `dir_depth`).
    dir_count: Vec<u32>,
    /// `dir_cap * dir_depth` store positions, in a ring written at `(count % depth)`.
    dir_ring: Vec<u32>,
    dir_hash: Vec<u64>,
    dir_index: Vec<u32>,
    dir_index_mask: usize,
    /// Entries allocated so far (the arena is append-only: postings are never retired one at a time,
    /// only whole, by `reset`).
    dir_entries: usize,
    /// The directory's own **contiguous routed range**: every position in `[dir_from, dir_upto]` was
    /// probed, so a route the directory does not hold provably has no feed event inside it. Restarted
    /// at a gap, exactly like `scan_from`.
    dir_from: i64,
    dir_upto: i64,
    /// Sticky: the directory stopped being able to account for every route (bound reached, a probe
    /// chain ran past the array, or a position did not fit the `u32` stride). With this set, "not
    /// found" is no longer evidence of absence and every directory answer is refused.
    dir_full: bool,
    ///  (gate G55): which cause set `dir_full`.** A capacity or probe-chain overrun is a fact
    /// about the arena, and `dir_clear` (called by every `reset`, i.e. by every retention) empties
    /// the arena and the index, so both premises are gone and the latch must lift — before the change it
    /// never did, which is how one transient overflow degraded a rule for its whole life (measured
    /// 16 / 200 keys answered at a declared horizon of 128 with a 4096-position store, `dir_full` still
    /// set after a retention and a re-`commit`). A position that did not fit the `u32` stride is
    /// different: store positions are absolute and never come back, so that cause stays sticky.
    dir_sticky_pos: bool,
    /// Counters: probes and inserts, and the refusals this path served (`dir_refusals` is the number
    /// of decisions the directory could not support exactly, so the answer rate it bought is
    /// readable beside the rate it refused).
    dir_probes: u64,
    dir_inserts: u64,
    dir_refusals: u64,
    /// positions re-posted by ** — the directory work
    /// retention costs, published beside the commit pass's postings so the O(min(W, retained)) once
    /// per retention claim is a number and not a paragraph.
    dir_reposts: u64,
    ///  (tier F, gate G55): the exact-scan fallback.** `scan_cap_bytes` is the load-declared
    /// byte bound (0 = disarmed) and `scan_steps_bound` the declared worst case in steps; both are
    /// frozen at `Monitor::new` from `admit`'s numbers. Nothing here grows at run time: the one
    /// carrier is built by the same builder as the residency carriers and **reset through it**, so an
    /// overflow answer cannot inherit another key's state.
    scan_cap_bytes: usize,
    scan_steps_bound: usize,
    scan_scratch: Option<Carrier>,
    scan_route: Vec<Value>,
    scan_want: Vec<Value>,
    scan_probes: u64,
    scan_folds: u64,
    scan_answers: u64,
    scan_refusals_budget: u64,
    scan_refusals_short: u64,
    scan_refusals_not_interned: u64,
    scan_refusals_copy: u64,
    /// Reused buffers (capacity is the declared bound; a steady decide allocates nothing).
    dir_route: Vec<Value>,
    dir_gather: Vec<u32>,
    /// The one carrier a directory answer is folded into, built at load by the same builder as
    /// residency carriers and reset through it, so an overflow answer cannot inherit another key's
    /// state. Charged to the directory reserve (`admit::key_state_charge_of` adds `per_key_reserve`),
    /// measured by `key_state_bytes`, and deliberately **not** in `states`: the carrier triplet
    /// `predicted == measured == held` (gates G3 / G25) counts residency carriers, which this is not.
    scratch: Option<Carrier>,
}

impl PartitionTable {
    pub fn new(
        tail: &Pattern,
        horizon: usize,
        key_cap: usize,
        needed_folds: Option<usize>,
        queue_slots: usize,
        materialize: bool,
        window_repr: crate::pattern::WindowRepr,
        copy_cap: usize,
        key_window: usize,
        key_time_window: Option<i64>,
    ) -> Self {
        let states = (0..key_cap)
            // **A time window needs position tags too** (gate G60): the floor a `within(T)` rule
            // resolves is a store position, and an untagged carrier cannot answer "is this match at or
            // above the floor" at all - it falls back to `holds()` and ignores the floor, which is
            // wrong `deny` for a key whose feed expired. So the arming test is "any window posture".
            .map(|_| {
                state::build_state_bounded(
                    tail,
                    horizon,
                    true,
                    queue_slots,
                    window_repr,
                    crate::pattern::position_tags_armed(if key_time_window.is_some() {
                        1
                    } else {
                        key_window
                    }),
                )
            })
            .collect();
        // the route index is allocated HERE, at load, from the declared `key_cap`
        // same reason the carriers are allocated here: a commit that binds a key must never
        // grow a table at decide time, and the index's byte cost is a number the loader can
        // state before any event is seen (`route_index_bytes(key_cap)`, charged
        // `state::reserve_eager_key_table_bytes` and measured by `key_table_bytes`).
        let slots = route_index_slots(key_cap);
        // Load-time shape test, not a runtime one: whether the tail can settle on a witness alone is
        // a property of the declared pattern, decided once here so no decide path re-derives it.
        // `lo == 0` is excluded: `past(0,..)` matches on no evidence at all, which is a different
        // construct from the `formerly` reading this is for.
        let (witness_lo, witness_guard) = match monotone_witness_of(tail) {
            Some((lo, g)) => (lo, g),
            None => (0, 0),
        };
        Self {
            tail: tail.clone(),
            horizon,
            key_window,
            key_time_window,
            witness_lo,
            witness_guard,
            queue_slots,
            window_repr,
            states,
            bind_scan: vec![-1; key_cap],
            scan_upto: -1,
            scan_from: -1,
            bound: (0..key_cap).map(|_| None).collect(),
            routes: Vec::new(),
            route_index: vec![NO_ROUTE; slots],
            route_index_mask: slots - 1,
            route_hashes: Vec::with_capacity(key_cap),
            routes_gen: 0,
            route_index_gen: u64::MAX,
            // allocated at load, from the declared cap, like the route index and
            // carriers. A bind must never grow a table at decide time, and the byte cost is
            // number the loader can state before any event is seen (`slot_index_bytes(key_cap)`,
            // charged in `state::reserve_eager_key_table_bytes`).
            slot_index: vec![NO_SLOT; slot_index_slots(key_cap)],
            slot_index_mask: slot_index_slots(key_cap) - 1,
            slot_hashes: vec![0; key_cap],
            slot_index_entries: 0,
            slot_index_probes: core::cell::Cell::new(0),
            slot_index_rebuilds: core::cell::Cell::new(0),
            slot_index_fallbacks: core::cell::Cell::new(0),
            slot_index_refusals: core::cell::Cell::new(0),
            slot_scan_probes: core::cell::Cell::new(0),
            free: (0..key_cap as u32).rev().collect(),
            key_cap,
            copies: CopyLedger::new(copy_cap),
            materialize,
            needed_folds,
            mutation: 0,
            keys_materialized_eagerly: 0,
            keys_eagerly_peak: 0,
            eager_live: 0,
            eager_slot: vec![false; key_cap],
            keys_eagerly_refused: 0,
            lv_valid: false,
            lv_params: (0, 0, 0),
            lv_partial: 0,
            lv_covers: vec![0; key_cap],
            lv_failing: Vec::with_capacity(key_cap),
            lv_failing_pos: vec![u32::MAX; key_cap],
            lv_dirty: Vec::with_capacity(key_cap),
            lv_dirty_pos: vec![u32::MAX; key_cap],
            lv_holed: 0,
            lv_holed_slot: vec![0; key_cap],
            live: Vec::with_capacity(key_cap),
            live_pos: vec![u32::MAX; key_cap],
            bytes_gen: 0,
            shape_gen: 0,
            copy_measured_published: core::cell::Cell::new((u64::MAX, 0)),
            carrier_published: core::cell::Cell::new((u64::MAX, 0)),
            kt_coords: 0,
            kt_routes: 0,
            max_key_bytes: 0,
            max_key_table_bytes: 0,
            key_content_max_seen: 0,
            keys_over_key_bytes: 0,
            keys_over_key_table_bytes: 0,
            hash_seed: crate::value::DEFAULT_HASH_SEED,
            probe_chain_max: 0,
            max_probe_chain: 0,
            keys_over_probe_chain: 0,
            route_entries_placed: 0,
            route_index_rebuilds: 0,
            key_table_walks: core::cell::Cell::new(0),
            copy_measured_walks: core::cell::Cell::new(0),
            carrier_walks: core::cell::Cell::new(0),
            carrier_slots_measured: core::cell::Cell::new(0),
            level_publishes: 0,
            level_delta_publishes: 0,
            level_full_walks: 0,
            level_slots_walked: 0,
            level_failing_peak: 0,
            level_dirty_peak: 0,
            over_cap: false,
            keys_over_cap: 0,
            value_not_interned: false,
            intern_refused_feeds: 0,
            key_interns: 0,
            route_probes: 0,
            key_commits: 0,
            partition_rebuilds: 0,
            rebuild_events: 0,
            // unarmed until `with_key_state_dir` is called with the loader's numbers.
            dir_cap: 0,
            dir_depth: 0,
            dir_count: Vec::new(),
            dir_ring: Vec::new(),
            dir_hash: Vec::new(),
            dir_index: Vec::new(),
            dir_index_mask: 0,
            dir_entries: 0,
            dir_from: -1,
            dir_upto: -1,
            dir_full: false,
            dir_sticky_pos: false,
            dir_probes: 0,
            dir_inserts: 0,
            dir_refusals: 0,
            dir_reposts: 0,
            dir_route: Vec::new(),
            dir_gather: Vec::new(),
            scratch: None,
            // disarmed until `with_scan_fallback` is called with the loader's numbers.
            scan_cap_bytes: 0,
            scan_steps_bound: 0,
            scan_scratch: None,
            scan_route: Vec::new(),
            scan_want: Vec::new(),
            scan_probes: 0,
            scan_folds: 0,
            scan_answers: 0,
            scan_refusals_budget: 0,
            scan_refusals_short: 0,
            scan_refusals_not_interned: 0,
            scan_refusals_copy: 0,
        }
    }

    pub fn keys_live(&self) -> usize {
        // a maintained count (the live list), not a count of `bound`. `keys_live_walk()` is
        // the audit twin a gate compares it against.
        self.live.len()
    }

    /// The unmemoized form of [`PartitionTable::keys_live`]: counts `bound` slot by slot.
    /// Gate G51 asserts the two agree after every drive, so the maintained count cannot drift.
    pub fn keys_live_walk(&self) -> usize {
        self.bound.iter().filter(|b| b.is_some()).count()
    }

    ///  audit twin of the free list**: `(stale, missing)`. `stale` counts list entries that
    /// name a slot which still holds a key; `missing` counts key-less slots the list failed to name,
    /// with a slot named twice reported as a single miss. The list is maintained at the mutation
    /// sites — `bind_at` pops, `reset` pushes the slots it retires back instead of rebuilding the
    /// whole vector — so this walk is what makes "the free list is the complement of the bound slots"
    /// a gated fact rather than a comment. `tests/fault_tick_carrier_reset_cost` runs it after every
    /// retention tick.
    pub fn free_list_differential(&self) -> (u64, u64) {
        let mut stale = 0u64;
        let mut seen = vec![false; self.key_cap];
        for &s in self.free.iter() {
            let s = s as usize;
            if self.bound[s].is_some() {
                stale += 1;
                continue;
            }
            if seen[s] {
                // Named twice: the complement is already wrong whatever the missing count says.
                return (stale, 1);
            }
            seen[s] = true;
        }
        let missing = self
            .bound
            .iter()
            .enumerate()
            .filter(|(i, b)| b.is_none() && !seen[*i])
            .count() as u64;
        (stale, missing)
    }

    /// The maintained free list's length, the number the differential above is compared against.
    pub fn free_slots_held(&self) -> usize {
        self.free.len()
    }

    ///  (gate G43): tuple bytes this table retains right now** — the level the declared
    /// `Caps::max_route_copy_bytes` bounds.
    pub fn copy_bytes_held(&self) -> usize {
        self.copies.live()
    }

    /// Peak tuple bytes this table has ever retained at once (a level).
    pub fn copy_peak(&self) -> usize {
        self.copies.peak()
    }

    /// Tuple blocks retained right now (a level).
    pub fn copies_held(&self) -> usize {
        self.copies.held()
    }

    /// Tuple blocks this table ever allocated (a tally).
    pub fn copies_handed_out(&self) -> u64 {
        self.copies.handed_out()
    }

    /// Tuple bytes this table ever allocated (a tally).
    pub fn copy_bytes_total(&self) -> u64 {
        self.copies.bytes_total()
    }

    /// Binds refused because the declared copy cap would not hold the tuples (the counted
    /// refusal; the verdict class is the same `UncertifiedWhy::KeyCapExceeded` a key-cap
    /// overflow gives).
    pub fn copy_refused(&self) -> u64 {
        self.copies.refused()
    }

    /// The copy ceiling this table enforces (`Caps::max_route_copy_bytes`).
    pub fn copy_cap(&self) -> usize {
        self.copies.cap()
    }

    /// The **content** bytes the bound keys and routes retain, in the unit
    /// [`PartitionTable::key_table_bytes`] prices them: a text coordinate carries its string, not a
    /// slot. This is the pair of [`PartitionTable::copy_bytes_held`], which counts tuple *blocks*
    /// (`arity x size_of::<Value>()`). Both are maintained at the bind and retire paths by the same
    /// term helpers the audit walk uses, so the gap between them is a measured amplification rather
    /// than a modelling choice — which is what the key-cap family was missing.
    pub fn key_content_bytes(&self) -> usize {
        self.kt_coords + self.kt_routes
    }

    /// The widest coordinate content one bound key of this table has carried (a level).
    pub fn key_content_max(&self) -> usize {
        self.key_content_max_seen
    }

    /// The per-key coordinate content ceiling this table enforces (`Caps::max_key_bytes`), and its
    /// per-table twin (`Caps::max_key_table_bytes`). The over-cap refusal text names both, so a
    /// caller reading a verdict can tell which of the three key ceilings bound without opening the
    /// policy or the report.
    pub fn key_bytes_ceiling(&self) -> usize {
        self.max_key_bytes
    }

    pub fn key_table_bytes_ceiling(&self) -> usize {
        self.max_key_table_bytes
    }

    /// Binds refused because one key's coordinates were past the declared per-key content ceiling
    /// (`Caps::max_key_bytes`). Counted apart from `keys_over_cap` so a caller can tell which of the
    /// two key ceilings bound: the count cap or the content ceiling.
    pub fn keys_over_key_bytes(&self) -> u64 {
        self.keys_over_key_bytes
    }

    /// Binds refused because the key table's content budget (`Caps::max_key_table_bytes`) was full.
    pub fn keys_over_key_table_bytes(&self) -> u64 {
        self.keys_over_key_table_bytes
    }

    /// The same bytes **measured from the live vectors' capacities** — the `predicted == held`
    /// half of gate G43. If any code path lets a retained tuple be born outside
    /// [`CopyLedger::take`], this stops equalling [`PartitionTable::copy_bytes_held`].
    pub fn copy_bytes_measured(&self) -> usize {
        if self.copy_measured_published.get().0 != self.bytes_gen {
            self.copy_measured_published
                .set((self.bytes_gen, self.copy_bytes_measured_walk()));
        }
        self.copy_measured_published.get().1
    }

    /// The unmemoized twin: walks `bound` **and** `routes` capacity by capacity. Retained
    /// tuple blocks change only when one is born or retired, so the memo's stamp (`bytes_gen`) moves
    /// exactly there — a fold or a probe cannot change it, and no longer pays for the walk.
    pub fn copy_bytes_measured_walk(&self) -> usize {
        self.copy_measured_walks
            .set(self.copy_measured_walks.get() + 1);
        let coords: usize = self
            .bound
            .iter()
            .flatten()
            .map(|k| tuple_block_bytes(k.coords.capacity()))
            .sum();
        let routes: usize = self
            .routes
            .iter()
            .map(|(t, _)| tuple_block_bytes(t.capacity()))
            .sum();
        coords + routes
    }

    pub fn is_over_cap(&self) -> bool {
        self.over_cap
    }

    /// Carrier bytes of every slot, bound or free (the reserve is an allocation, so
    /// free carriers count: they are held). Includes each carrier's coverage watermark
    /// (`state::WATERMARK_BYTES`), which the load-time reserve predicts.
    pub fn carrier_bytes(&self) -> usize {
        if self.carrier_published.get().0 != self.shape_gen {
            self.carrier_published
                .set((self.shape_gen, self.carrier_bytes_walk()));
        }
        self.carrier_published.get().1
    }

    /// The unmemoized carrier walk (audit twin of [`PartitionTable::carrier_bytes`]): one
    /// `NodeState::bytes_measured` tree walk per carrier, bound or free. Counted, because
    /// publish path's cost is a claim: `Report::carrier_walks` says how many times it ran
    /// `Report::carrier_slots_measured` how many carriers it visited.
    pub fn carrier_bytes_walk(&self) -> usize {
        self.carrier_walks.set(self.carrier_walks.get() + 1);
        self.carrier_slots_measured
            .set(self.carrier_slots_measured.get() + self.states.len() as u64);
        self.states.iter().map(|s| s.bytes_measured()).sum()
    }

    pub fn key_table_walks(&self) -> u64 {
        self.key_table_walks.get()
    }

    pub fn copy_measured_walks(&self) -> u64 {
        self.copy_measured_walks.get()
    }

    pub fn carrier_walks(&self) -> u64 {
        self.carrier_walks.get()
    }

    pub fn carrier_slots_measured(&self) -> u64 {
        self.carrier_slots_measured.get()
    }

    /// Bytes held by the key table itself (coordinates, the route index, the slot bookkeeping).
    /// Measured from capacities, not estimated — and since the change (Job 4) an **O(1) read of maintained
    /// state**: the two terms that move at run time are kept as `kt_coords` / `kt_routes`, every other
    /// term is sized at load. measured this same number as a walk at **1 667 / 6 891 / 42 045 ns
    /// per decide** (1 025 / 4 097 / 16 385 keys), paid on every publish.
    /// [`PartitionTable::key_table_bytes_walk`] is the unmemoized audit twin; gate G51 asserts the two
    /// agree after every phase of the drive.
    pub fn key_table_bytes(&self) -> usize {
        self.kt_coords
            + self.kt_routes
            + self.route_index_held_bytes()
            + self.slot_index_held_bytes()
            + self.level_state_held_bytes()
            + self.key_state_bytes()
            + self.free.capacity() * 4
            + self.states.capacity() * 8
            + self.bind_scan.capacity() * 8
            + KEY_TABLE_BOOKKEEPING_BYTES
    }

    /// The unmemoized walk (audit twin of [`PartitionTable::key_table_bytes`]): every bound
    /// coordinate, every route tuple, every slot-vector capacity, through the same term helpers
    /// maintained sums use. `Report::key_table_walks` counts how often this ran — since the change the fast
    /// path never runs it, so a non-zero count means an arm asked for the walk.
    pub fn key_table_bytes_walk(&self) -> usize {
        self.key_table_walks.set(self.key_table_walks.get() + 1);
        let coords: usize = self
            .bound
            .iter()
            .flatten()
            .map(|k| coord_term_bytes(&k.coords))
            .sum();
        let routes: usize = self
            .routes
            .iter()
            .map(|(t, slots)| route_term_bytes(t, slots))
            .sum();
        let route_index: usize = self.route_index_held_bytes();
        let levels: usize = self.level_state_held_bytes();
        let slot_index: usize = self.slot_index_held_bytes();
        coords
            + routes
            + route_index
            + slot_index
            + levels
            + self.key_state_bytes()
            + self.free.capacity() * 4
            + self.states.capacity() * 8
            + self.bind_scan.capacity() * 8
            + KEY_TABLE_BOOKKEEPING_BYTES
    }

    /// The unmemoized twin of [`PartitionTable::key_content_bytes`]: walk every bound key's
    /// coordinate term and every route entry's term, bypassing the maintained sums. Same term helpers
    /// as the maintained path (the independence being graded is the memo and the mutation coverage,
    /// exactly as for [`PartitionTable::key_table_bytes_walk`]).
    pub fn key_content_walk(&self) -> usize {
        let coords: usize = self
            .bound
            .iter()
            .flatten()
            .map(|k| coord_term_bytes(&k.coords))
            .sum();
        let routes: usize = self
            .routes
            .iter()
            .map(|(t, slots)| route_term_bytes(t, slots))
            .sum();
        coords + routes
    }

    ///  (gate G54): arm the per-key state directory, at load.** Called by `Monitor::new` with
    /// the numbers `admit` priced (`PartitionPlan::{dir_entries, dir_depth, dir_arity}`), so
    /// published reserve and the allocation are the same arithmetic. An unarmed table (`entries == 0`,
    /// the eager posture, or a rule whose carriers are not bounded by their own declaration) posts
    /// nothing and answers nothing from the directory: it refuses exactly as it did before.
    pub fn with_key_state_dir(mut self, entries: usize, depth: usize, arity: usize) -> Self {
        if entries == 0 || depth == 0 {
            return self;
        }
        // The stride is `entries * depth` positions; a declaration whose product would not fit is
        // left unarmed (a refusal at decide, never a wrong answer and never a panic).
        if entries.checked_mul(depth).is_none() || entries > (isize::MAX as usize / 2) {
            return self;
        }
        self.dir_cap = entries;
        self.dir_depth = depth;
        self.dir_count = vec![0u32; entries];
        self.dir_ring = vec![0u32; entries * depth];
        self.dir_hash = vec![0u64; entries];
        let slots = route_index_slots(entries);
        self.dir_index = vec![NO_SLOT; slots];
        self.dir_index_mask = slots - 1;
        self.dir_route = Vec::with_capacity(arity);
        self.dir_gather = Vec::with_capacity(depth);
        self.scratch = Some(state::build_state_bounded(
            &self.tail,
            self.horizon,
            true,
            self.queue_slots,
            self.window_repr,
            self.tags_armed(),
        ));
        self
    }

    /// Does this table hold a state directory at all?
    pub fn key_state_dir_armed(&self) -> bool {
        self.dir_cap > 0
    }

    /// Bytes the directory holds, measured from live capacities the way every other key-table term
    /// is. The prediction is [`key_state_dir_bytes`] plus one carrier's `per_key_reserve` (
    /// scratch), and the pair is asserted equal by gate G54's priced arm.
    pub fn key_state_bytes(&self) -> usize {
        if self.dir_cap == 0 {
            return 0;
        }
        self.dir_count.capacity() * 4
            + self.dir_ring.capacity() * 4
            + self.dir_hash.capacity() * 8
            + self.dir_index.capacity() * ROUTE_INDEX_SLOT_BYTES
            + self.dir_route.capacity() * VALUE_BYTES
            + self.dir_gather.capacity() * 4
            + KEY_STATE_DIR_BOOKKEEPING_BYTES
            + match &self.scratch {
                Some(c) => c.bytes_measured(),
                None => 0,
            }
    }

    /// The unmemoized twin (there is nothing memoized here — the directory is appended to, never
    /// maintained — so the two are the same walk, and the differential stays the same shape as
    /// other byte levels).
    pub fn key_state_bytes_walk(&self) -> usize {
        self.key_state_bytes()
    }

    ///  telemetry, published as `Report:{key_state_dir_probes, key_state_dir_inserts,
    /// key_state_dir_refusals, key_state_dir_full}`: the answer rate the directory bought is only
    /// auditable if the refusals it did not serve are published beside it.
    pub fn key_state_dir_probes(&self) -> u64 {
        self.dir_probes
    }
    pub fn key_state_dir_inserts(&self) -> u64 {
        self.dir_inserts
    }
    pub fn key_state_dir_refusals(&self) -> u64 {
        self.dir_refusals
    }
    pub fn key_state_dir_full(&self) -> bool {
        self.dir_full
    }
    /// Directory entries in use right now (a level, beside the declared `dir_cap`).
    pub fn key_state_dir_entries(&self) -> usize {
        self.dir_entries
    }

    /// ** positions the directory re-posted after retentions (see).
    pub fn key_state_dir_reposts(&self) -> u64 {
        self.dir_reposts
    }

    /// The carrier a directory answer was folded into, if the last `fold_posted` succeeded.
    pub fn scratch_state(&self) -> Option<&NodeState> {
        self.scratch.as_ref().map(|c| &c.tree)
    }

    ///  (tier F, gate G55): arm the exact-scan fallback with the loader's numbers.** `charge`
    /// is the declared reserve (`scan_charge_of`); 0 leaves the tier disarmed, in which case
    /// key-cap refusal is exactly what it was before the change. The carrier is built by the same builder
    /// the residency and directory carriers use, so a scan answer can never inherit another key's
    /// ring, and it is allocated here — at load — never at decide.
    /// Set this table's key-content ceilings: per bound key (`Caps::max_key_bytes`) and per table
    /// (`Caps::max_key_table_bytes`). Either `0` leaves that ceiling off; the load path passes both.
    pub fn with_key_content_ceilings(mut self, max_key_bytes: usize, max_key_table_bytes: usize) -> Self {
        self.max_key_bytes = max_key_bytes;
        self.max_key_table_bytes = max_key_table_bytes;
        self
    }

    /// Set this table's probe posture: the seed its probe keys use (`Caps::hash_seed`) and the
    /// chain ceiling it enforces at bind (`Caps::max_probe_chain`, `0` = structural bound only).
    /// The seed defaults to the public constant, so a caller that never calls this keeps the
    /// pre-change probe history exactly.
    pub fn with_probe_posture(mut self, hash_seed: u64, max_probe_chain: usize) -> Self {
        self.hash_seed = hash_seed;
        self.max_probe_chain = max_probe_chain;
        self
    }

    /// The seed this table hashes with, after the mutation control (which forces the public
    /// default whatever was declared).
    fn pseed(&self) -> u64 {
        probe_seed(self.hash_seed)
    }

    /// Fold a probe length reached by an insert into the table's chain level. One comparison on
    /// the path the insert already walks; the mutation control stops it here, which is what the
    /// differential arm in the hash-chain gate detects.
    fn note_probe_chain(&mut self, steps: usize) {
        if FAULT_PROBE_CHAIN_UNMAINTAINED {
            return;
        }
        if steps > self.probe_chain_max {
            self.probe_chain_max = steps;
        }
    }

    /// Longest probe chain this table's indexes hold (a level; insert-maintained).
    pub fn probe_chain_max(&self) -> usize {
        self.probe_chain_max
    }

    /// The declared chain ceiling (`Caps::max_probe_chain`); `0` = structural bound only.
    pub fn probe_chain_ceiling(&self) -> usize {
        self.max_probe_chain
    }

    /// Binds refused by the chain ceiling (a tally).
    pub fn keys_over_probe_chain(&self) -> u64 {
        self.keys_over_probe_chain
    }

    /// Probe steps a placement of `h` in the key-slot index would take: the offset of the first
    /// empty cell from `h`'s home cell. Exact for linear probing without tombstones (the invariant
    /// `remove_slot`'s backward shift maintains), and it is the same walk `place_slot` is about to
    /// pay — this is a bound check, not a second scan of the table.
    fn slot_chain_at_insert(&self, h: u64) -> usize {
        if self.slot_index.is_empty() {
            return 0;
        }
        let mask = self.slot_index_mask;
        let mut at = 0usize;
        while at <= mask {
            if self.slot_index[(h as usize + at) & mask] == NO_SLOT {
                return at + 1;
            }
            at += 1;
        }
        at + 1
    }

    pub fn with_scan_fallback(mut self, charge: usize, arity: usize, steps_bound: usize) -> Self {
        if charge == 0 {
            return self;
        }
        self.scan_cap_bytes = charge;
        self.scan_steps_bound = steps_bound;
        self.scan_route = Vec::with_capacity(arity);
        self.scan_want = Vec::with_capacity(arity);
        self.scan_scratch = Some(state::build_state_bounded(
            &self.tail,
            self.horizon,
            true,
            self.queue_slots,
            self.window_repr,
            self.tags_armed(),
        ));
        self
    }

    /// ** pin the queried key's coordinates into the tier's own reused buffer, so the scan can
    /// hold them while it takes `&mut arena` for its route probes. The caller does this while
    /// coordinates still live in the arena's buffer, which is the one borrow the scan cannot do
    /// alongside its own mutation of that arena.
    pub fn pin_scan_coords(&mut self, coords: &[Value]) {
        self.scan_route.clear();
        self.scan_route.extend_from_slice(coords);
    }

    pub fn scan_armed(&self) -> bool {
        self.scan_cap_bytes > 0
    }

    /// The load-declared worst case of one scan, in steps (`2 × store_horizon` unless a smaller
    /// ceiling was declared). `decide_keyed` prints it in the `BudgetExhausted` refusal.
    pub fn scan_steps_bound(&self) -> usize {
        self.scan_steps_bound
    }

    /// Bytes the fallback tier holds, measured from live capacities the way every other level is.
    pub fn scan_bytes(&self) -> usize {
        if self.scan_cap_bytes == 0 {
            return 0;
        }
        (match &self.scan_scratch {
            Some(c) => c.bytes_measured(),
            None => 0,
        }) + self.scan_route.capacity() * VALUE_BYTES
            + self.scan_want.capacity() * VALUE_BYTES
            + SCAN_FALLBACK_BOOKKEEPING_BYTES
    }

    pub fn scan_bytes_walk(&self) -> usize {
        self.scan_bytes()
    }

    /// The carrier a scan answer was folded into, if the last `fold_scanned` succeeded.
    pub fn scan_state(&self) -> Option<&NodeState> {
        self.scan_scratch.as_ref().map(|c| &c.tree)
    }

    pub fn scan_probes(&self) -> u64 {
        self.scan_probes
    }
    pub fn scan_folds(&self) -> u64 {
        self.scan_folds
    }
    pub fn scan_answers(&self) -> u64 {
        self.scan_answers
    }
    pub fn scan_refusals_budget(&self) -> u64 {
        self.scan_refusals_budget
    }
    pub fn scan_refusals_short(&self) -> u64 {
        self.scan_refusals_short
    }
    pub fn scan_refusals_not_interned(&self) -> u64 {
        self.scan_refusals_not_interned
    }
    pub fn scan_refusals_copy(&self) -> u64 {
        self.scan_refusals_copy
    }

    ///  (tier F, gate G55): answer a non-resident key by scanning the retained store exactly
    /// as the cold arm does, metered.** The bound is the rule's fold quota read as **this key's own
    /// feed count**, not as a position window: `covers`' fold arm (`state::NodeState::covers`, via
    /// [`PartitionTable::covers`]) asks for `folded_depth >= needed_folds`, so a sparse or absent
    /// key probes back to the oldest retained position. That is why a `required_span` *position*
    /// bound is not sufficient for a slow path. The fold then runs ascending from the boundary
    /// probe found, because the carriers are incremental ascending machines (and G34 pins that
    /// flipping the direction moves no verdict).
    ///
    /// Both halves charge the step meter — the cold arm deliberately does not charge its probe
    /// (`replay_feeds`: "Probe only — no fold, no meter charge"), so this tier's published step
    /// count is honest even though it is larger than cold's for the same walk.
    ///
    /// `Ok(())` means `scan_state()` now holds the state a full cold replay of the **retained**
    /// store builds for this key over the required span. Every case that cannot be made exact
    /// returns the reason, and the caller turns it into the honest refusal class — never a verdict
    /// from a short scan (the G28 law).
    pub fn fold_scanned(
        &mut self,
        plan: &PartitionPlan,
        kp: Option<&KindPlan>,
        store: &crate::store::Store,
        guards: &[crate::guard::CompiledGuard],
        arena: &mut ReplayArena,
        rep: &mut crate::report::Report,
        steps: &mut crate::report::Steps,
        req_from: i64,
        req_through: i64,
        oldest_retained: i64,
    ) -> Result<(), ScanWhy> {
        if self.scan_cap_bytes == 0 {
            return Err(ScanWhy::Disarmed);
        }
        rep.fallback_scans += 1;
        let mut scratch = match self.scan_scratch.take() {
            Some(c) => c,
            None => {
                self.scan_refusals_short += 1;
                return Err(ScanWhy::Short);
            }
        };
        // The coordinates and the per-kind route tuple are **stolen** out of the table's reused
        // buffers (`scan_route` pins the queried coordinates, `scan_want` holds the route tuple
        // the kind currently under the probe), which is what `fold_posted` does with `dir_gather`
        // the scan filters on the coordinates while it also mutates the route buffer, so neither can
        // be borrowed from `self` across the other. A steady scan of this tier allocates nothing
        // beyond the carrier it rebuilds.
        let coords_pin = core::mem::take(&mut self.scan_route);
        let mut want = core::mem::take(&mut self.scan_want);
        let (outcome, probes, folds) = self.scan_run(
            &mut scratch,
            &coords_pin[..],
            &mut want,
            plan,
            kp,
            store,
            guards,
            arena,
            rep,
            steps,
            req_from,
            req_through,
            oldest_retained,
        );
        self.scan_scratch = Some(scratch);
        self.scan_route = coords_pin;
        self.scan_want = want;
        self.scan_probes += probes as u64;
        self.scan_folds += folds as u64;
        match outcome {
            Ok(()) => {
                self.scan_answers += 1;
                Ok(())
            }
            Err(why) => {
                match why {
                    ScanWhy::Budget => self.scan_refusals_budget += 1,
                    ScanWhy::NotInterned(_) => self.scan_refusals_not_interned += 1,
                    ScanWhy::Copy => self.scan_refusals_copy += 1,
                    ScanWhy::Short | ScanWhy::Disarmed | ScanWhy::Truncated => {
                        self.scan_refusals_short += 1
                    }
                }
                Err(why)
            }
        }
    }

    /// The probe-and-fold walk itself. Split out so `fold_scanned` can put the stolen buffers
    /// and the scratch carrier back on every path — including the refusals — which is what keeps
    /// refused scan from leaving the table in a state a later decision could answer.
    fn scan_run(
        &self,
        scratch: &mut Carrier,
        coords: &[Value],
        want: &mut Vec<Value>,
        plan: &PartitionPlan,
        kp: Option<&KindPlan>,
        store: &crate::store::Store,
        guards: &[crate::guard::CompiledGuard],
        arena: &mut ReplayArena,
        rep: &mut crate::report::Report,
        steps: &mut crate::report::Steps,
        req_from: i64,
        req_through: i64,
        oldest_retained: i64,
    ) -> (Result<(), ScanWhy>, usize, usize) {
        // Fresh carrier through the same builder the residency and directory carriers use: a scan
        // answer can never inherit a previous key's ring.
        *scratch = state::build_state_bounded(
            &self.tail,
            self.horizon,
            true,
            self.queue_slots,
            self.window_repr,
            self.tags_armed(),
        );
        // A candidate kind that declares no feed coordinate can be fed by no retained event, so
        // answer is the empty-history one — certified rather than guessed, because the walk below
        // still marks every retained position considered (the cold arm reaches the same fact at
        // `has_route = false`, `eval.rs`).
        let has_route = kp.is_some();
        let entries = store.entries();
        let mut probes = 0usize;
        let mut folds = 0usize;
        let mut start = 0usize;
        let mut stopped_at_quota = false;
        // witnesses the probe counted, and whether they settled the tail.
        let witness = self.monotone_witness();
        let mut witnesses = 0usize;
        let mut proved = false;
        // ---- window posture ----
        // Index of the oldest position the window can read. With the knob off this is 0, i.e.
        // the walk runs to the retained floor exactly as before.
        // `req_from` is the caller's floor, and the caller computed it with
        // `apply_window`, which is time-aware. Asking `key_window == 0` here threw that floor away for
        // `within(T)` rule and walked to the retained bottom (61 probes measured), so the walk's cost was
        // the whole store instead of the window. The posture test is "any window armed", not "position window".
        let win_stop: usize = if self.window_armed() {
            (req_from - oldest_retained).max(0) as usize
        } else {
            0
        };
        if has_route {
            if let Some(d) = self.needed_folds {
                let mut counted = 0usize;
                let mut i = entries.len();
                while i > win_stop {
                    i -= 1;
                    // ** the rule's declared scan ceiling binds *independent of the caller's
                    // budget*. Without this check `Caps::max_fallback_scan_steps_per_rule` is
                    // published number that nothing enforces — which is exactly what gate G55's
                    // ceiling arm reddened when it first ran. The default (2 x store_horizon) is
                    // derivation no real walk can exceed, so this arm is inert by default.
                    if probes + folds >= self.scan_steps_bound {
                        return (Err(ScanWhy::Budget), probes, folds);
                    }
                    if !steps.charge(1) {
                        return (Err(ScanWhy::Budget), probes, folds);
                    }
                    probes += 1;
                    let e = &entries[i];
                    let ep = match plan.kind_plan(e.kind()) {
                        Some(p) => p,
                        None => continue,
                    };
                    let mut owned: Option<Vec<Value>> = None;
                    let eroute = match route_probe(
                        plan,
                        e.kind(),
                        store.fields(e),
                        &mut arena.route,
                        &mut owned,
                        &mut arena.copies,
                    ) {
                        Some(r) => r,
                        None => {
                            // A tuple the copy cap would not hold is not a routing fact. Skipping
                            // position would answer from a history that missed an event
                            // under-deny class gate G24 refuses — so the scan stops instead.
                            // **Reachability, stated honestly:** every fixture tried
                            // makes the loader refuse first (`RefusalKind::RouteCopyCap` /
                            // `TooManyKeys` — the retained-tuple prediction is charged against the same
                            // cap), so no gate drives a *live* mid-scan refusal through this arm. The
                            // cold arm's `route_probe` `continue` (`eval.rs`, `decide_keyed_cold`) is
                            // the site where a mid-run refusal becomes a **definite** verdict from
                            // scan that skipped events; that hole is real, older than this tier,
                            // recorded as open rather than papered over with an
                            // arm this fixture cannot produce.
                            settle_copy(&mut owned, &mut arena.copies);
                            return (Err(ScanWhy::Copy), probes, folds);
                        }
                    };
                    let verdict = if has_uninterned(eroute).is_some() {
                        settle_copy(&mut owned, &mut arena.copies);
                        Err(ScanWhy::NotInterned(e.pos))
                    } else {
                        PartitionPlan::key_route_into(ep, coords, want);
                        if key_cmp(eroute, &want[..]) == core::cmp::Ordering::Equal {
                            counted += 1;
                            if counted >= d {
                                start = i;
                                stopped_at_quota = true;
                            }
                            if let Some((lo, gid)) = witness {
                                // The witness test is the guard the tail names, applied here rather
                                // than at fold time. It costs no extra meter step: the probe already
                                // charged one for this position, and the atoms the program read are
                                // tallied into `Report::guard_atoms_evaluated` the way the fold's
                                // commit pass tallies its own.
                                let ctx = KeyCtx {
                                    coord_of_field: &ep.coord_of_field,
                                    values: coords,
                                };
                                if guards[gid]
                                    .eval_keyed_charged(store.entry_ref(e), Some(&ctx), rep)
                                    == Some(true)
                                {
                                    witnesses += 1;
                                    if witnesses >= lo {
                                        start = i;
                                        proved = true;
                                    }
                                }
                            }
                        }
                        settle_copy(&mut owned, &mut arena.copies);
                        Ok(())
                    };
                    if verdict.is_err() {
                        return (verdict, probes, folds);
                    }
                    if stopped_at_quota || proved {
                        break;
                    }
                }
                // **G56: the floor is not evidence about this key.** A walk that ran to the oldest
                // retained position without collecting `d` of the key's own feeders has an
                // incomplete window whenever retention has dropped positions: the missing feeders
                // may sit below the floor. `covers()` reads a `covered_from` of `oldest_retained`
                // as "considered everything the store retains", which is true of the *store*
                // silent about the *key*, so an absence verdict from here is an under-deny.
                let floor_cut_in = if self.window_armed() {
                    // Only retention INSIDE the window is missing evidence the rule can read,
                    // a window floor below position 0 means retention cannot have cut into it.
                    oldest_retained > req_from.max(0)
                } else {
                    oldest_retained > 0
                };
                if !stopped_at_quota && !proved && floor_cut_in {
                    return (Err(ScanWhy::Truncated), probes, folds);
                }
            }
        }
        // the **quota proof**. Under the count posture a `past(lo,hi)` verdict is about
        // key's newest `d` own feeds, so a walk that collected all `d` of them — and whose oldest
        // one lies inside the declared window — has settled the verdict in BOTH directions: an older
        // own feed can neither add nor remove a match among the newest `d`. This is the allow-side
        // counterpart of the witness exit. Without it, the over-cap scan refuses `allow` for
        // every long-lived key with at least `d` own events (gate G58 measured 318 of 1,020 such
        // cases at this pin, warm refusing while cold answered — a warm / cold break, not a safety
        // break). The test is deliberately on the PRE-CLAMP `start`: if the `d`-th own feed sits
        // below the window floor, the fold below reads fewer than `d` own feeds, the carrier's ring
        // is partial, and the quota would be a proof this walk never produced. That condition holds
        // AUTOMATICALLY here, because the probe above walks `while i > win_stop` and can therefore
        // collect no own feed from below the floor — so `stopped_at_quota` already means "quota met
        // on in-window feeds". It is stated rather than written as code because if the probe's floor
        // ever moves, this sentence is the proof that breaks (and gate G58 arm 3 is the arm that
        // goes red when the semantics it rests on changes).
        let quota_proved = stopped_at_quota;
        // ----: the forward fold lives inside the window too ----
        // Clamping only the probe leaves the fold walking from `start`, so a "bounded" walk
        // still charges a store-length fold and the load-declared bound is not the cost. The
        // clamp sits before the loop for that reason, not after it.
        let start = if start < win_stop { win_stop } else { start };
        for idx in start..entries.len() {
            if probes + folds >= self.scan_steps_bound {
                return (Err(ScanWhy::Budget), probes, folds);
            }
            if !steps.charge(1) {
                return (Err(ScanWhy::Budget), probes, folds);
            }
            folds += 1;
            if !has_route {
                continue;
            }
            let e = &entries[idx];
            let ep = match plan.kind_plan(e.kind()) {
                Some(p) => p,
                None => continue,
            };
            let mut owned: Option<Vec<Value>> = None;
            let eroute = match route_probe(
                plan,
                e.kind(),
                store.fields(e),
                &mut arena.route,
                &mut owned,
                &mut arena.copies,
            ) {
                Some(r) => r,
                None => {
                    settle_copy(&mut owned, &mut arena.copies);
                    return (Err(ScanWhy::Copy), probes, folds);
                }
            };
            if has_uninterned(eroute).is_some() {
                settle_copy(&mut owned, &mut arena.copies);
                return (
                    Err(ScanWhy::NotInterned(e.pos)),
                    probes,
                    folds,
                );
            }
            PartitionPlan::key_route_into(ep, coords, want);
            let same = key_cmp(eroute, &want[..]) == core::cmp::Ordering::Equal;
            settle_copy(&mut owned, &mut arena.copies);
            if !same {
                continue;
            }
            let ctx = KeyCtx {
                coord_of_field: &ep.coord_of_field,
                values: coords,
            };
            scratch.commit_keyed(e.pos, store.entry_ref(e), guards, Some(&ctx), rep, steps);
        }
        scratch.covered_through = entries.last().map(|e| e.pos as i64).unwrap_or(-1);
        scratch.covered_from = if stopped_at_quota || proved {
            entries[start].pos as i64
        } else if self.window_armed() {
            req_from
        } else {
            oldest_retained
        };
        // a proved monotone match needs no completeness proof over the window. Coverage exists
        // to justify an ABSENCE verdict ("nothing in the window matches, and I read the whole
        // window"); a match already settled is untouched by whatever the window lost to retention,
        // so the walk that found it answers. The absence paths still go through `covers()` and
        // truncation law exactly as before.
        if proved || quota_proved {
            return (Ok(()), probes, folds);
        }
        if scratch.covers(
            req_from,
            req_through,
            self.needed_folds,
            oldest_retained,
            self.key_window > 0,
        ) {
            (Ok(()), probes, folds)
        } else {
            (Err(ScanWhy::Short), probes, folds)
        }
    }

    /// Can this directory account for the whole retained store (`[oldest_retained, through]`)? That
    /// is what turns "this route is not in the directory" into the verdict *absence* rather than
    /// refusal, and what licenses the coverage credit below.
    fn dir_covers(&self, oldest_retained: i64, through: i64) -> bool {
        self.dir_cap > 0
            && !self.dir_full
            && self.dir_from >= 0
            && self.dir_from <= oldest_retained
            && self.dir_upto >= through
    }

    /// post one committed event.** One probe per (event, rule), no allocation and no growth
    /// the arena is fixed-stride and bounded by the declared `dir_cap`. Every posted position extends
    /// the directory's contiguous routed range, including a position whose kind cannot feed the rule
    /// (it extends the range and names no entry, which is exactly the coverage argument uses for
    /// `scan_from`/`scan_upto`). A route beyond the declared bound, a probe chain that runs past
    /// array, or a position that does not fit the `u32` stride sets `dir_full`: after that, absence is
    /// no longer provable and every directory answer becomes a refusal.
    pub fn post(
        &mut self,
        plan: &PartitionPlan,
        kind: u32,
        fields: &[Value],
        pos: u64,
        store: &crate::store::Store,
    ) {
        if self.dir_cap == 0 || self.dir_full {
            return;
        }
        let p = pos as i64;
        // The run starts here, or restarts at a gap — the same rule `note_probe` uses for
        // `scan_from`, because the directory's absence-proof is the same argument.
        if self.dir_from < 0 || p != self.dir_upto + 1 {
            self.dir_from = p;
        }
        self.dir_upto = p;
        if pos > u32::MAX as u64 {
            // The one cause a reset cannot repair: store positions are absolute.
            self.dir_full = true;
            self.dir_sticky_pos = true;
            self.dir_refusals += 1;
            return;
        }
        self.dir_route.clear();
        if PartitionPlan::route_into(plan, kind, fields, &mut self.dir_route).is_none() {
            return;
        }
        let h = route_tuple_hash(&self.dir_route[..], self.pseed());
        let at = match self.dir_find(h, &self.dir_route[..], plan, store) {
            DirProbe::Found(i) => i,
            DirProbe::Empty(slot) => {
                if self.dir_entries >= self.dir_cap {
                    // A capacity overrun is a fact about the arena, and `dir_clear` empties the arena
                    // this cause is liftable, unlike the `u32` stride one (gate G55).
                    self.dir_full = true;
                    self.dir_refusals += 1;
                    return;
                }
                // The chain this placement sits at is the offset of the probe cell from the home
                // cell — the number of cells a lookup for `h` had to cross to get here. Derived in
                // O(1) from `slot` and `h`, so the level costs no walk.
                let home = (h as usize) & self.dir_index_mask;
                self.note_probe_chain((slot.wrapping_sub(home) & self.dir_index_mask) + 1);
                let i = self.dir_entries;
                self.dir_entries += 1;
                self.dir_hash[i] = h;
                self.dir_index[slot] = match u32::try_from(i) {
                    Ok(v) => v,
                    Err(_) => {
                        self.dir_full = true;
                        self.dir_sticky_pos = true;
                        self.dir_refusals += 1;
                        return;
                    }
                };
                self.dir_inserts += 1;
                i
            }
            DirProbe::Full => {
                // A probe chain that ran past the array: also arena-scoped, also liftable.
                self.dir_full = true;
                self.dir_refusals += 1;
                return;
            }
        };
        let count = self.dir_count[at] as usize;
        let depth = self.dir_depth;
        let w = if count < depth { count } else { count % depth };
        if let Some(slot) = self.dir_ring.get_mut(at * depth + w) {
            *slot = pos as u32;
        }
        // a rotation-preserving clamp.** The stored count is three things at once — the ring
        // write index (`count % depth`), the gather window (`(count - take)..count`), and the quota
        // witness (`count >= depth`, `PartitionTable::covers`) — so it must stay congruent to
        // true feed count modulo `depth` and must never stop moving. A saturating counter froze
        // write index at `u32::MAX % depth`, so the "newest `depth` positions" ring kept naming
        // positions ~2^32 feeds old, and `covers`' older-edge waiver arm could then license
        // definite verdict over stale positions (or `dir_entry_eq` failed and the route read as
        // absent). Folding by `depth` keeps both invariants and makes overflow unreachable instead
        // merely unlikely.
        let mut next = count + 1;
        if next > 2 * depth {
            next -= depth;
        }
        self.dir_count[at] = next as u32;
    }

    /// re-post the window the retention kept, so absence is provable again.**
    ///
    /// `reset` — run by every retention — calls `dir_clear`, which drops every posting and sets
    /// `dir_from = -1`: the postings it held named positions that no longer exist, and answering an
    /// absence from them would be answering from evidence the store no longer has (G56's class). From
    /// then on the only thing that re-establishes the directory's contiguous routed range is
    /// commit pass, and it posts **only newly appended positions**. So the range is as wide as
    /// refill, and the windowed coverage check (`dir_from <= req_from`, in `fold_into_scratch`) is
    /// true exactly when **at least W positions have been committed since the last retention** — not
    /// "cut size >= W", which is the rule a fixture that refills exactly `cut` positions cannot.
    /// Under small-batch truncation (a cut of a few positions per batch, which is what a real
    /// deployment does) the directory therefore never answers absence again, and every absent key
    /// pays the walk: measured **86.3 charged steps / 42.7 scan probes per ask at W=128**, 342.3 at
    /// W=512 (G57's `the_directory_answers_absence_again_after_a_retention`).
    ///
    /// This closes the gap at the point where the retained window becomes known: `Monitor::rebuild`
    /// re-posts `[floor, newest]`, the exact span a windowed decide can read, so the same argument
    /// commit pass makes — every position in the range was routed, and this route is not among them
    /// is available again immediately, for **O(min(W, retained)) postings once per retention** instead
    /// of O(W) probes per ask. Positions above `cursor` (the slot's commit watermark) are skipped on
    /// purpose: `commit` posts those, and posting one twice would fold one event twice.
    ///
    /// Two bounds, both deliberate
    /// * **window posture only.** With `key_window == 0` the span a decide must prove over is the whole
    ///   retained store, so re-posting costs O(retained) per retention — a different trade, and
    ///   count posture (its answers, its refusals and every G54 / G55 / G24 cost figure) stays exactly as
    ///   it was.
    /// * **the directory's declared cap.** `post` sets `dir_full` the moment the arena cannot name one
    ///   more route, and `dir_full` makes every directory answer a refusal (`fold_posted` false,
    ///   `dir_covers` false): a re-post the load-priced budget cannot pay **stops** rather than leaving
    ///   a partial range that reads as complete. That is the existing G54 / G55 law, reused, not a new
    ///   one. Nothing here allocates: the arena, index and counters are the ones
    ///   `with_key_state_dir` priced at load, so `key_state_bytes` and `key_state_reserve_bytes` do
    ///   not move by one byte.
    pub fn repost_window(
        &mut self,
        plan: &PartitionPlan,
        store: &crate::store::Store,
        cursor: i64,
    ) -> usize {
        if self.dir_cap == 0 || self.dir_full {
            return 0;
        }
        // the re-post range is the window floor in *either* posture, so a `within(T)` rule gets
        // its directory re-posted too instead of falling back to the scan tier after every cut.
        let floor = match self.window_floor(store) {
            Some(f) => f,
            None => return 0,
        };
        let first = store.first_pos() as i64;
        let newest = match store.entries().last() {
            Some(e) => e.pos as i64,
            None => return 0,
        };
        // `floor` above is that one arithmetic for both postures, so the re-posted range and the range
        // decide will ask about cannot drift apart.
        let lo = floor.max(first);
        let hi = newest.min(cursor.max(first - 1));
        if hi < lo {
            // The commit pass starts at or below `lo`, so it will establish the range itself.
            return 0;
        }
        let mut reposted = 0usize;
        for i in (lo - first) as usize..=(hi - first) as usize {
            let e = match store.entries().get(i) {
                Some(e) => e,
                None => break,
            };
            self.post(plan, e.kind(), store.entry_ref(e).fields, e.pos, store);
            reposted += 1;
            if self.dir_full {
                // The budget ran out mid-range: the range is NOT complete and `dir_full` is what
                // says so, so every directory answer for this rule is refused until the commit pass
                // or the next retention repairs the arena. Fail-closed, exactly as an overrun during
                // `commit` already is.
                break;
            }
        }
        self.dir_reposts += reposted as u64;
        reposted
    }

    /// Probe the directory. A hash hit is only a candidate: identity is confirmed by reading
    /// event the entry names (its newest posted position) and comparing **that event's feed tuple**
    /// with the route being probed — sound because `feed_determines_key` means an event's feed tuple
    /// is its route, and the store is the authority for those values. A chain that runs past
    /// array reports `Full`, which arms the refusal rather than inventing an absence.
    fn dir_find(
        &self,
        h: u64,
        route: &[Value],
        plan: &PartitionPlan,
        store: &crate::store::Store,
    ) -> DirProbe {
        if self.dir_cap == 0 {
            return DirProbe::Full;
        }
        let mask = self.dir_index_mask;
        if mask == 0 {
            return DirProbe::Full;
        }
        let mut i = (h as usize) & mask;
        for _ in 0..=mask {
            let at = match self.dir_index.get(i) {
                Some(v) => *v,
                None => return DirProbe::Full,
            };
            if at == NO_SLOT {
                return DirProbe::Empty(i);
            }
            let e = at as usize;
            if e < self.dir_entries
                && self.dir_hash[e] == h
                && self.dir_entry_eq(e, route, plan, store)
            {
                return DirProbe::Found(e);
            }
            i = (i + 1) & mask;
        }
        DirProbe::Full
    }

    fn dir_entry_eq(
        &self,
        at: usize,
        route: &[Value],
        plan: &PartitionPlan,
        store: &crate::store::Store,
    ) -> bool {
        let count = self.dir_count[at] as usize;
        if count == 0 {
            return false;
        }
        let depth = self.dir_depth;
        let pos = match self.dir_ring.get(at * depth + (count - 1) % depth) {
            Some(p) => *p as u64,
            None => return false,
        };
        let first = store.first_pos();
        if pos < first {
            return false;
        }
        let entry = match store.entries().get((pos - first) as usize) {
            Some(e) => e,
            None => return false,
        };
        let ev = store.entry_ref(entry);
        let kp = match plan.kind_plan(ev.kind) {
            Some(k) => k,
            None => return false,
        };
        if kp.feed.len() != route.len() {
            return false;
        }
        for (slot, want) in kp.feed.iter().zip(route.iter()) {
            match ev.fields.get(*slot as usize) {
                Some(v) if *v == *want => {}
                _ => return false,
            }
        }
        true
    }

    /// answer a non-resident key from its posting.** `true` = `scratch_state()` now holds
    /// state a cold replay of the **retained** store builds for this key over the required span,
    /// the caller may render a verdict from it. Every path that cannot be made exact answers `false`,
    /// and the caller's `UncertifiedWhy::KeyCapExceeded` refusal is then exactly the refusal the shipped build
    /// gave: an unarmed or `dir_full` directory, a posting whose oldest entry retention truncated
    /// away, a carrier that still does not cover the required span, and a step budget that ran out
    /// mid-fold all refuse. A route with **no** posting is an absence verdict only while the directory
    /// accounts for the whole retained store (`dir_covers`) — the same evidence the commit pass uses
    /// to credit a bound key with positions it routed but did not fold.
    pub fn fold_posted(
        &mut self,
        route: &[Value],
        plan: &PartitionPlan,
        kp: &KindPlan,
        coords: &[Value],
        store: &crate::store::Store,
        guards: &[crate::guard::CompiledGuard],
        steps: &mut crate::report::Steps,
        rep: &mut crate::report::Report,
        req_from: i64,
        req_through: i64,
        oldest_retained: i64,
        now: i64,
    ) -> bool {
        let mut scratch = match self.scratch.take() {
            Some(c) => c,
            None => {
                self.dir_refusals += 1;
                return false;
            }
        };
        let mut gathered = core::mem::take(&mut self.dir_gather);
        let ok = self.fold_into_scratch(
            &mut scratch,
            &mut gathered,
            route,
            plan,
            kp,
            coords,
            store,
            guards,
            steps,
            rep,
            req_from,
            req_through,
            oldest_retained,
            now,
        );
        self.scratch = Some(scratch);
        self.dir_gather = gathered;
        if !ok {
            self.dir_refusals += 1;
        }
        ok
    }

    fn fold_into_scratch(
        &mut self,
        scratch: &mut Carrier,
        gathered: &mut Vec<u32>,
        route: &[Value],
        plan: &PartitionPlan,
        kp: &KindPlan,
        coords: &[Value],
        store: &crate::store::Store,
        guards: &[crate::guard::CompiledGuard],
        steps: &mut crate::report::Steps,
        rep: &mut crate::report::Report,
        req_from: i64,
        req_through: i64,
        oldest_retained: i64,
        now: i64,
    ) -> bool {
        if self.dir_cap == 0 || self.dir_full {
            return false;
        }
        self.dir_probes += 1;
        let h = route_tuple_hash(route, self.pseed());
        let at = match self.dir_find(h, route, plan, store) {
            DirProbe::Found(i) => Some(i),
            DirProbe::Empty(_) => None,
            // A chain overrun must refuse, not read as absence.
            DirProbe::Full => return false,
        };
        // Per posture: a count-window answer needs the directory to have routed the WHOLE retained
        // store (anything older is invisible and may name this key). A position-window answer only
        // needs the window: positions older than `req_from` cannot change the verdict, which is
        // whole point of declaring the window.
        // ---- **(c1) a `within(T)` keyed rule bounds its absence claim in the declared window** ----
        // The whole-retained-store proof below is a statement in store positions: "the directory routed
        // everything the store still holds, and none of it named this key". For a rule that declared a
        // window, the claim is narrower than that - it ranges over `[now - T, now]` - and the store attests
        // in O(1) that the window is intact: every discard sits below the newest stamp any discard reached
        // (`Store::newest_discarded` / `intact_window`). No walk, no rebuild: the honesty-without-a-walk
        // half of the keyed retention design.
        let covers_store = if let Some(t) = self.key_time_window {
            self.dir_cap > 0
                && !self.dir_full
                && self.dir_from >= 0
                && self.dir_from <= req_from.max(0)
                && self.dir_upto >= req_through
                && store.intact_window(now) >= t
        } else if self.key_window > 0 {
            self.dir_cap > 0
                && !self.dir_full
                && self.dir_from >= 0
                && self.dir_from <= req_from.max(0)
                && self.dir_upto >= req_through
        } else {
            self.dir_covers(oldest_retained, req_through)
        };
        // Fresh carrier, built by the same builder the residency carriers use: an overflow answer can
        // never inherit a previous key's ring.
        *scratch = state::build_state_bounded(
            &self.tail,
            self.horizon,
            true,
            self.queue_slots,
            self.window_repr,
            self.tags_armed(),
        );
        let depth = self.dir_depth;
        let oldest_folded: i64 = match at {
            None => {
                if !covers_store {
                    return false;
                }
                // Absence is a verdict: every retained position was routed and none named this route.
                if self.window_armed() { req_from } else { oldest_retained }
            }
            Some(e) => {
                let count = self.dir_count[e] as usize;
                if count == 0 {
                    return false;
                }
                let take = count.min(depth);
                gathered.clear();
                let start = count - take;
                for k in start..count {
                    match self.dir_ring.get(e * depth + k % depth) {
                        Some(p) => gathered.push(*p),
                        None => return false,
                    }
                }
                let first = store.first_pos();
                let ctx = KeyCtx {
                    coord_of_field: &kp.coord_of_field,
                    values: coords,
                };
                let mut oldest = i64::MAX;
                let mut folded_any = false;
                for &p in gathered.iter() {
                    let pos = p as u64;
                    if self.window_armed() && (pos as i64) < req_from {
                        // Outside the declared window: the rule cannot read it, so it must not be
                        // folded. This is the exact drop the posture buys — no tombstone needed,
                        // because a key with nothing in the window is in its initial state.
                        continue;
                    }
                    if pos < first {
                        // Retention took part of this key's posting: the fold would be short, so
                        // answer would be a guess. Refuse.
                        return false;
                    }
                    let entry = match store.entries().get((pos - first) as usize) {
                        Some(e) => e,
                        None => return false,
                    };
                    // ---- hot-ask attribution (H1) ----
                    // The tier's replay count: this position came out of the posted ring, not out
                    // of a store walk, and it costs one step right here. Counted before the charge
                    // so a posting the meter ran out on is still attributed. Postings the window
                    // floor drops above are read, compared and discarded un-charged; they are
                    // bounded by the declared posting depth, not by the store.
                    rep.directory_postings_used += 1;
                    if !steps.charge(1) {
                        return false;
                    }
                    scratch.commit_keyed(
                        pos,
                        store.entry_ref(entry),
                        guards,
                        Some(&ctx),
                        rep,
                        steps,
                    );
                    folded_any = true;
                    if (pos as i64) < oldest {
                        oldest = pos as i64;
                    }
                }
                // Every posting this key has is outside the window: the answer is the initial
                // state, and the window floor is what the fold vouches for.
                if folded_any {
                    oldest
                } else {
                    req_from
                }
            }
        };
        // The keyed coverage credit, taken from the directory's own contiguous routed range.
        scratch.covered_through = self.dir_upto.max(oldest_folded);
        scratch.covered_from = if covers_store {
            if self.window_armed() {
                req_from.min(oldest_folded)
            } else {
                oldest_retained.min(oldest_folded)
            }
        } else {
            oldest_folded
        };
        scratch.covers(
            req_from,
            req_through,
            self.needed_folds,
            oldest_retained,
            self.window_armed(),
        )
    }

    /// Drop every posting: called by `reset`, where the retained store the postings describe
    /// stopped being the store the table has routed. Until the commit pass routes the retained range
    /// again, `dir_covers` is false and every directory answer is a refusal.
    fn dir_clear(&mut self) {
        if self.dir_cap == 0 {
            return;
        }
        for s in self.dir_index.iter_mut() {
            *s = NO_SLOT;
        }
        for i in 0..self.dir_entries.min(self.dir_count.len()) {
            self.dir_count[i] = 0;
            self.dir_hash[i] = 0;
        }
        self.dir_entries = 0;
        self.dir_from = -1;
        self.dir_upto = -1;
        //  (gate G55):** the arena and the index are both empty here, so the capacity
        // probe-chain causes of `dir_full` are gone and the latch lifts. The `u32` stride cause does
        // not lift: store positions are absolute (`store.rs:547-551`) and never come back.
        if !self.dir_sticky_pos {
            self.dir_full = false;
        }
    }

    /// Bytes held by the level state (live list, per-slot verdicts, failing / dirty sets
    /// their inverses), measured from capacities the way `key_table_bytes` is. The prediction is
    /// [`level_state_bytes`] and gate G51 asserts the two agree.
    pub fn level_state_held_bytes(&self) -> usize {
        self.live.capacity() * core::mem::size_of::<u32>()
            + self.live_pos.capacity() * core::mem::size_of::<u32>()
            + self.lv_covers.capacity()
            + self.lv_holed_slot.capacity()
            + self.lv_failing_pos.capacity() * core::mem::size_of::<u32>()
            + self.lv_dirty_pos.capacity() * core::mem::size_of::<u32>()
            + self.lv_failing.capacity() * core::mem::size_of::<u32>()
            + self.lv_dirty.capacity() * core::mem::size_of::<u32>()
    }

    /// Bytes held by the flat route index: the `u32` slot array plus one cached probe
    /// key per possible entry. Measured from capacities the way `key_table_bytes` is;
    /// prediction is [`route_index_bytes`], and gate G42 asserts the two agree.
    pub fn route_index_held_bytes(&self) -> usize {
        self.route_index.capacity() * ROUTE_INDEX_SLOT_BYTES + self.route_hashes.capacity() * 8
    }

    /// Can this table serve the in-place route lookup? False only under a mutation
    /// control that restores the earlier shape (`fault-tuple-routing`), or for a table whose
    /// index could not be sized. Either way the caller takes the counted tuple path
    /// (`Report::route_index_fallbacks`); it does not guess.
    pub fn route_index_usable(&self) -> bool {
        !route_index_disabled() && !self.route_index.is_empty()
    }

    /// Rebuild the flat index from `routes` when `routes` changed since the last build. Cheap
    /// by construction: at most one entry per bound key, so `O(key_cap)`, and only reachable
    /// after a bind or a reset — never on the steady commit path.
    fn ensure_route_index(&mut self, t: &mut crate::report::ProbeTally) {
        if self.route_index_gen == self.routes_gen {
            return;
        }
        self.route_index_rebuilds += 1;
        for s in self.route_index.iter_mut() {
            *s = NO_ROUTE;
        }
        self.route_hashes.clear();
        let seed = self.pseed();
        self.route_hashes
            .extend(self.routes.iter().map(|e| route_tuple_hash(&e.0, seed)));
        for i in 0..self.route_hashes.len() {
            let h = self.route_hashes[i];
            self.place_route(h, i, t);
        }
        self.route_index_gen = self.routes_gen;
    }

    fn route_probe_slot(&self, h: u64, at: usize) -> usize {
        (h as usize + at) & self.route_index_mask
    }

    /// First empty slot on the probe chain of `h`. Insert-only: the lookup path compares
    /// stored coordinates, this one does not need to because it places a known-fresh entry.
    fn place_route(&mut self, h: u64, entry: usize, t: &mut crate::report::ProbeTally) {
        let mut at = 0usize;
        while at <= self.route_index_mask {
            let i = self.route_probe_slot(h, at);
            t.note_route_walk(at);
            if self.route_index[i] == NO_ROUTE {
                self.route_index[i] = entry as u32;
                self.note_probe_chain(at + 1);
                return;
            }
            at += 1;
        }
    }

    /// the commit hot path's route lookup.** Hash the event's feed tuple in place (no
    /// tuple is built), probe the flat pool, and confirm by comparing the stored route
    /// coordinates against the same event fields. `Some(i)` names the `routes` entry the commit
    /// fan-out walks; `None` is the proof that no bound key takes this event — the same proof
    /// the binary search used to produce, and what licenses the eager coverage credit
    /// [`PartitionTable::bind_eager`].
    ///
    /// The confirmation compares **values**, the same equality the binary search settled on
    /// `key_cmp(a, b) == Equal` and `a == b` agree coordinate by coordinate (`key_cmp` orders
    /// interned text by symbol id and `Value`'s derived equality compares that same id;
    /// bypassed text never equals an interned one in either). The probe key only selects
    /// slot, so a collision cannot merge two routes and no verdict can depend on it.
    pub fn route_lookup_fields(
        &mut self,
        plan: &PartitionPlan,
        kind: u32,
        fields: &[Value],
        t: &mut crate::report::ProbeTally,
    ) -> Option<usize> {
        let kp = match plan.kind_plan(kind) {
            Some(k) => k,
            None => return None,
        };
        self.ensure_route_index(t);
        if self.routes.is_empty() || self.route_index.is_empty() {
            return None;
        }
        let h = feed_tuple_hash(fields, &kp.feed, self.pseed());
        let mut at = 0usize;
        loop {
            let i = self.route_probe_slot(h, at);
            let cell = self.route_index[i];
            t.note_route_walk(at);
            if cell == NO_ROUTE {
                return None;
            }
            // Same hash, so a collision is settled by the coordinates: `feed` indexes
            // event's fields positionally, exactly as `route_into` would have copied them.
            if self.route_hashes[cell as usize] == h
                && route_eq_fields(&self.routes[cell as usize].0, fields, &kp.feed)
            {
                return Some(cell as usize);
            }
            at += 1;
            if at > self.route_index_mask {
                return None;
            }
        }
    }

    /// The table's mutation stamp: bumped by every change that can move a measured level
    /// (`key_table_bytes`) or a coverage level (`coverage_levels`). `Monitor::publish_keys` uses it
    /// as the memo key, which is what takes the per-decision O(keys) table walk out of the steady
    /// path.
    pub fn mutation_stamp(&self) -> u64 {
        self.mutation
    }

    /// Direct key lookup (coordinate equality), **O(1) in the resident key count** since the change
    /// (O2): one probe of [`PartitionTable`]'s key-slot index, confirmed against the stored
    /// coordinates. Before that it was a scan of `bound` — 745 / 3 070 / 12 293 ns per decide at
    /// 1 025 / 4 097 / 16 385 keys — paid by every keyed decide and every bind.
    ///
    /// The confirmation is the scan's own equality (`k.coords == coords`, coordinate by coordinate),
    /// so the probe key only selects a cell: a collision cannot merge two keys, and no verdict, key
    /// identity or ordering can depend on it. A table whose index the load could not size, and
    /// probe chain that ran off the end of the array, answer from [`PartitionTable::slot_of_scan`]
    /// and count it (`Report::slot_index_fallbacks`) — the lookup result never depends on which path
    /// served it, and gate G51 asserts exactly that.
    pub fn slot_of(&self, coords: &[Value], t: &mut crate::report::ProbeTally) -> Option<u32> {
        if self.slot_index.is_empty() {
            return self.slot_of_scan(coords);
        }
        self.slot_index_probes.set(self.slot_index_probes.get() + 1);
        let h = route_tuple_hash(coords, self.pseed());
        let mut at = 0usize;
        loop {
            let i = (h as usize + at) & self.slot_index_mask;
            let cell = self.slot_index[i];
            t.note_slot_walk(at);
            if cell == NO_SLOT {
                return None;
            }
            if self.slot_hashes[cell as usize] == h {
                match self.bound.get(cell as usize).and_then(|b| b.as_ref()) {
                    // panic-safe: the index names only slots inside `bound`.
                    Some(k) if k.coords == coords[..] => return Some(cell),
                    _ => {}
                }
            }
            at += 1;
            if at > self.slot_index_mask {
                // Cannot happen while `slot_index_slots` keeps the array at 2x the entry bound; if
                // it ever did, the honest answer is the scan's, counted, not a fabricated miss.
                self.slot_index_fallbacks
                    .set(self.slot_index_fallbacks.get() + 1);
                return self.slot_of_scan(coords);
            }
        }
    }

    /// The audit twin of [`PartitionTable::slot_of`]: the linear scan over `bound`
    /// engine used before the index existed. Kept as the differential control gate G51 runs against
    /// the fast path, so a lookup divergence shows up as a mismatch count and a position divergence
    /// rather than being silently tolerated.
    pub fn slot_of_scan(&self, coords: &[Value]) -> Option<u32> {
        self.slot_scan_probes.set(self.slot_scan_probes.get() + 1);
        self.bound
            .iter()
            .position(|b| match b {
                Some(k) => k.coords == coords,
                None => false,
            })
            .map(|i| i as u32)
    }

    /// Bytes the key-slot index holds, measured from live capacities (the prediction is
    /// [`slot_index_bytes`]; the published level is `Report::slot_index_bytes`).
    pub fn slot_index_held_bytes(&self) -> usize {
        self.slot_index.capacity() * ROUTE_INDEX_SLOT_BYTES + self.slot_hashes.capacity() * 8
    }

    /// Resident slots the index currently holds an entry for. Must equal
    /// [`PartitionTable::keys_live`]; the differential publishes both.
    pub fn slot_index_entries(&self) -> usize {
        self.slot_index_entries
    }

    pub fn slot_index_probes(&self) -> u64 {
        self.slot_index_probes.get()
    }

    pub fn slot_index_rebuilds(&self) -> u64 {
        self.slot_index_rebuilds.get()
    }

    pub fn slot_index_fallbacks(&self) -> u64 {
        self.slot_index_fallbacks.get()
    }

    pub fn slot_index_refusals(&self) -> u64 {
        self.slot_index_refusals.get()
    }

    pub fn slot_scan_probes(&self) -> u64 {
        self.slot_scan_probes.get()
    }

    /// Put the newly bound slot into the key-slot index. The array is sized at 2x
    /// declared entry bound and one entry exists per bound slot, so there is always an empty cell on
    /// the chain: the index **refuses rather than grows** if that argument ever fails, and
    /// refusal is published (`Report::slot_index_refusals`) instead of being papered over.
    fn place_slot(&mut self, h: u64, slot: u32, t: &mut crate::report::ProbeTally) {
        if self.slot_index.is_empty() || slot as usize >= self.slot_hashes.len() {
            return;
        }
        self.slot_hashes[slot as usize] = h;
        let mut at = 0usize;
        while at <= self.slot_index_mask {
            let i = (h as usize + at) & self.slot_index_mask;
            t.note_slot_walk(at);
            if self.slot_index[i] == NO_SLOT {
                self.slot_index[i] = slot;
                self.slot_index_entries += 1;
                self.note_probe_chain(at + 1);
                return;
            }
            at += 1;
        }
        self.slot_index_refusals
            .set(self.slot_index_refusals.get() + 1);
    }

    /// Take a slot out of the key-slot index: only a **rebind** reaches here, because this
    /// module refuses eviction, and the backward shift below is what keeps a probe chain unbroken
    /// without tombstones — a stale cell left behind could otherwise truncate the chain of a key
    /// placed past it, which is the "lookup says `None` for a resident key" bug class.
    fn remove_slot(&mut self, h: u64, slot: u32, t: &mut crate::report::ProbeTally) {
        if self.slot_index.is_empty() {
            return;
        }
        let mask = self.slot_index_mask;
        // Find the cell that names this slot.
        let mut at = 0usize;
        let mut i = usize::MAX;
        while at <= mask {
            let c = (h as usize + at) & mask;
            t.note_slot_walk(at);
            if self.slot_index[c] == slot {
                i = c;
                break;
            }
            if self.slot_index[c] == NO_SLOT {
                return;
            }
            at += 1;
        }
        if i == usize::MAX {
            return;
        }
        self.slot_index[i] = NO_SLOT;
        self.slot_hashes[slot as usize] = 0;
        self.slot_index_entries -= 1;
        // Backward shift: move every following entry back into the hole while its own landing cell
        // lies behind the hole, then stop at the first empty cell.
        let mut hole = i;
        let mut j = (i + 1) & mask;
        while self.slot_index[j] != NO_SLOT {
            let moved = self.slot_index[j];
            let k = (self.slot_hashes[moved as usize] as usize) & mask;
            let must_move = if j <= hole {
                k <= hole && k > j
            } else {
                k <= hole || k > j
            };
            if must_move {
                self.slot_index[hole] = moved;
                self.slot_index[j] = NO_SLOT;
                hole = j;
            }
            j = (j + 1) & mask;
        }
    }

    /// Clear and re-arm the key-slot index: `reset` put every slot back on `free`, so no
    /// entry may survive it. Counted, because a rebuild is the O(key_cap) event in this machinery.
    fn rebuild_slot_index(&mut self) {
        self.slot_index_rebuilds
            .set(self.slot_index_rebuilds.get() + 1);
        for c in self.slot_index.iter_mut() {
            *c = NO_SLOT;
        }
        for h in self.slot_hashes.iter_mut() {
            *h = 0;
        }
        self.slot_index_entries = 0;
    }

    ///  audit differential**: resolve every resident key both ways — the index and
    /// scan — and report `(keys checked, mismatches)`. A mismatch is a lookup divergence, which
    /// would move a verdict (a resident key answered as absent, so bound again) or a witness
    /// position; gate G51 requires 0.
    pub fn slot_index_differential(&self) -> (u64, u64) {
        let mut checked = 0u64;
        let mut mismatches = 0u64;
        for (i, b) in self.bound.iter().enumerate() {
            let k = match b {
                Some(k) => k,
                None => continue,
            };
            checked += 1;
            let indexed = self.slot_of(&k.coords, &mut crate::report::ProbeTally::default());
            let scanned = self.slot_of_scan(&k.coords);
            if indexed != scanned || indexed != Some(i as u32) {
                mismatches += 1;
            }
        }
        if self.slot_index_entries != self.live.len() {
            mismatches += 1;
        }
        (checked, mismatches)
    }

    /// Slots an event with this feed tuple must update. Kept for readers of the design;
    /// commit fan-out uses the indexed form below, because borrowing this slice while
    /// committing into a slot is what forced `to_vec()` (one allocation per committed event
    /// per partitioned rule).
    pub fn slots_for_route(&self, route: &[Value]) -> &[u32] {
        match self.route_entry_scan(route) {
            Some(i) => self.routes[i].1.as_slice(),
            None => &[],
        }
    }

    /// The route entry a feed tuple resolves to (`None` = no bound key shares it). Together with
    /// [`PartitionTable::route_slot_at`] this lets the commit loop walk the fan-out **in place**: no
    /// `Vec` is built, and the borrow of the table for a commit is sequenced through an index instead
    /// of through a borrowed slice.
    ///
    ///  (O3):** `routes` is an **append-only pool**, not a sorted vector, so this is the flat
    /// index's lookup and not a binary search. The index is current by construction (a bind places its
    /// own entry; only a removal or a `reset` can invalidate it, and both bump `routes_gen`), and
    /// confirmation is the same [`key_cmp`] equality the binary search settled on, so a hash collision
    /// cannot merge two routes.
    pub fn route_entry_of(&mut self, route: &[Value], t: &mut crate::report::ProbeTally) -> Option<usize> {
        self.ensure_route_index(t);
        if self.route_index.is_empty() || self.routes.is_empty() {
            // The counted tuple shape (`fault-tuple-routing`, or a table whose index the load could
            // not size): the scan twin, slower by construction and published as a fallback.
            return self.route_entry_scan(route);
        }
        let h = route_tuple_hash(route, self.pseed());
        let mut at = 0usize;
        loop {
            let i = self.route_probe_slot(h, at);
            let cell = self.route_index[i];
            t.note_route_walk(at);
            if cell == NO_ROUTE {
                return None;
            }
            if self.route_hashes[cell as usize] == h
                && key_cmp(&self.routes[cell as usize].0, route) == Ordering::Equal
            {
                return Some(cell as usize);
            }
            at += 1;
            if at > self.route_index_mask {
                return None;
            }
        }
    }

    /// How many bound slots a route entry feeds (the published fan-out of one event).
    pub fn route_slot_count(&self, entry: usize) -> usize {
        self.routes.get(entry).map(|e| e.1.len()).unwrap_or(0)
    }

    /// The `j`-th slot of a route entry. `None` = the entry shrank under us (a rebind),
    /// which the commit loop treats as "this event feeds nothing more".
    pub fn route_slot_at(&self, entry: usize, j: usize) -> Option<u32> {
        self.routes.get(entry).and_then(|e| e.1.get(j)).copied()
    }

    /// The audit twin of [`PartitionTable::route_entry_of`]: a linear scan over the pool
    /// comparing [`key_cmp`] equality. Since the pool stopped being sorted there is no binary search
    /// to fall back to, so this is both the counted tuple path under `fault-tuple-routing` and
    /// differential a gate can run against the index. It is never on the commit hot path.
    pub fn route_entry_scan(&self, route: &[Value]) -> Option<usize> {
        self.routes
            .iter()
            .position(|e| key_cmp(&e.0, route) == Ordering::Equal)
    }

    pub fn coords_of(&self, slot: u32) -> Option<&[Value]> {
        self.bound
            .get(slot as usize)
            .and_then(|b| b.as_ref())
            .map(|k| k.coords.as_slice())
    }

    pub fn state(&self, slot: u32) -> Option<&NodeState> {
        self.states.get(slot as usize).map(|c| &c.tree)
    }

    pub fn state_mut(&mut self, slot: u32) -> Option<&mut NodeState> {
        self.states.get_mut(slot as usize).map(|c| &mut c.tree)
    }

    /// The carrier of one key, watermark and all (coverage checks read this).
    pub fn carrier(&self, slot: u32) -> Option<&Carrier> {
        self.states.get(slot as usize)
    }

    /// Newest store position this table has scanned at commit. `Monitor::commit` maintains
    /// it next to the slot cursor.
    pub fn scan_upto(&self) -> i64 {
        self.scan_upto
    }

    /// Set the table's scan cursor (only ever moves forward; a retention goes through
    /// `reset`, which drops every binding). This is the **non-probing** form: the commit pass
    /// calls it when it found nothing new to walk, so no event was routed and no eager key can
    /// be credited for this range. Use [`PartitionTable::note_probe`] for a position the pass
    /// actually routed.
    pub fn note_scan(&mut self, upto: i64) {
        if upto > self.scan_upto {
            self.scan_upto = upto;
        }
    }

    /// A commit pass routed the event at `pos`: the cursor moves, the contiguous probed run is
    /// extended (or restarted at a gap), and the coverage memo is invalidated.
    ///
    /// The run matters because it is what licenses the eager coverage credit
    /// [`PartitionTable::bind_eager`]: inside one unbroken run every event was looked up in
    /// route index, so "no key was created here" is evidence that the event feeds no key
    /// including a key created later. Across a gap (retention, a restarted cursor) that evidence
    /// does not exist, so the run restarts and the credit cannot reach behind it.
    pub fn note_probe(&mut self, pos: i64) {
        if self.scan_upto < 0 || pos != self.scan_upto + 1 {
            self.scan_from = pos;
        }
        if pos > self.scan_upto {
            self.scan_upto = pos;
        }
        self.mutation = self.mutation.wrapping_add(1);
    }

    /// Oldest position of the current contiguous probed run (`-1` = nothing probed).
    pub fn scan_from(&self) -> i64 {
        self.scan_from
    }

    /// **The per-key attestation a whole-history keyed claim reads.** A whole-word tail
    /// (`pattern::whole_word_claim`) ranges over every event this key ever fed, and the store can name
    /// only what it kept: `first_pos()` is the oldest position it still holds, so no scan of the
    /// retained content can say whether the discarded range ever held a feed of **this** key.
    ///
    /// What can say it is the coverage interval the carrier already maintains and the loader already
    /// prices (`state::COVERAGE_BYTES`: `covered_through` and `covered_from`, plus the `bind_scan`
    /// commit credit that [`PartitionTable::covered_from_of`] and [`PartitionTable::coverage_of`] are
    /// built from). A carrier whose considered interval spans **every position the store ever held**
    /// has, by the meaning of that interval, either folded each position or proved by the route lookup
    /// that it does not feed this key — **including the positions retention removed from the store**,
    /// which is why a cut that did take one of this key's events is still safe to answer over: that
    /// event is inside the carrier. So this is wider than a stored low-water feed position would be,
    /// and wider only in that direction — complete evidence, never a guess. It costs no state, because
    /// these are the same integers [`PartitionTable::covers`] already asks for.
    ///
    /// What `bind_scan` is **not**: it is `scan_upto` at the moment the key was bound — the table's
    /// scan cursor, not a record of where this key ever fed. Read on its own it says nothing about this
    /// key's history, which is why both edges of the interval are consulted here (the carried route
    /// answering 0 of 66 keyed arms before this function existed is the proof that it was never the
    /// per-key history mark a later comment treated it as).
    pub fn attest_key_history(&self, slot: u32, store: &crate::store::Store) -> KeyHistory {
        let highest_discarded = Self::highest_discarded(store);
        let (c, floor) = match (self.states.get(slot as usize), self.bind_scan.get(slot as usize)) {
            (Some(c), Some(f)) => (c, *f),
            // An unbound slot has no observation of any key's history.
            _ => return KeyHistory::Unobserved { highest_discarded },
        };
        if c.covered_through < 0 {
            // Empty interval: the carrier has considered nothing, which is a different claim from
            // "considered a range that turned out to hold no event of this key".
            return KeyHistory::Unobserved { highest_discarded };
        }
        if c.covered_through < floor && !Self::fault_keyed_attest_hole_blind() {
            // The holed case `lv_holed` counts: the commit credit does not reach across the hole, so
            // part of this key's history is neither folded nor proved not to feed it.
            return KeyHistory::Holed {
                covered_from: c.covered_from,
                covered_through: c.covered_through,
                bind_scan: floor,
                highest_discarded,
            };
        }
        // The two edges, read honestly. `covered_from_of` / `coverage_of` extend a carrier's own
        // watermark by the table's commit credit — which is sound only when a commit pass actually
        // probed that range while the key was bound, and the run was unbroken. Read naively, the credit
        // is a lie for the case that matters most here: a monitor minted **after** the cut has
        // `scan_upto == -1` (no pass ever ran), its bind floor is `-1`, and `covered_from_of` then
        // reports `floor + 1 = 0` — "considered from the beginning", for a carrier that began its walk
        // at the store's floor. So the run is tested, not assumed.
        // The two edges, read honestly, and the credit only when the run that earns it is tested.
        // `covered_from_of` / `coverage_of` extend a carrier's own watermark by the table's commit
        // credit; read naively that credit is a lie for the case that matters most here. A monitor
        // minted **after** the cut has `scan_upto == -1` (no commit pass ever ran), its bind floor is
        // `-1`, and `covered_from_of` then answers `floor + 1 = 0` — "considered from the beginning",
        // for a carrier whose walk started at the store's floor. So the run is tested, not assumed, and
        // the numbers the refusal carries are the numbers the carrier actually holds.
        let own_from = c.covered_from;
        let own_through = c.covered_through;
        let newest_ever = store.next_pos() as i64 - 1;
        // An unbroken commit run that started at or below position 0. While the key is bound, every
        // position in that run is probed with exact routing, and `feed_determines_key` (the law at
        // `feed_determines_key_is_load_bearing_on_the_partitioned_route`) is what makes a probe
        // evidence about *this* key: an event of this key in the probed range would have been folded.
        let probed = self.scan_upto >= 0 && self.scan_from <= 0;
        let considered_from =
            if probed && floor < own_from { own_from.min(self.scan_from) } else { own_from };
        let considered_through = if probed { own_through.max(self.scan_upto) } else { own_through };
        // The two edges of the law, each with its own control. A whole-word keyed claim is a claim
        // about the key's whole word, so the carrier's attestation has to reach both ends of the
        // history the store ever held: the first position it ever appended, and the last.
        let reaches_the_beginning = Self::fault_keyed_attest_reach_blind() || considered_from <= 0;
        let reaches_the_newest = considered_through >= newest_ever;
        if reaches_the_beginning && reaches_the_newest {
            KeyHistory::Intact { considered_from, considered_through, highest_discarded }
        } else {
            KeyHistory::Unattested { considered_from, considered_through, highest_discarded }
        }
    }

    /// **Control: `fault-keyed-attest-hole-blind`** — the attestation stops testing the hole, so a
    /// carrier whose own watermark is behind its `bind_scan` floor (`covered_through < bind_scan`, the
    /// case `lv_holed` counts) reports `Intact`, and a dirty keyed slot answers across a cut from a word
    /// that was never fully observed. Gate (this arm alone, and nothing else in the suite):
    /// `tests/fault_retention_polarity::a_carrier_whose_walk_ran_out_below_its_bind_floor_attests_a_hole_not_an_intact_history`,
    /// where the dropped feature turns the refusal into a certified `deny(witness [9])`.
    fn fault_keyed_attest_hole_blind() -> bool {
        cfg!(feature = "fault-keyed-attest-hole-blind")
    }

    /// **Control: `fault-keyed-attest-reach-blind`** — the attestation stops requiring the observation to
    /// reach the store's first position (its own walk, or an actually-probed commit run under the bind
    /// floor), so a carrier that began its scan at the store's floor — a monitor minted **after** the
    /// cut, which never saw a sub-floor position — certifies an absence over history it never observed.
    /// Gate: `tests/fault_retention_polarity::the_keyed_route_across_a_harmless_cut_answers_what_the_keyed_reference_answers`,
    /// whose pinned carried-route availability (4 of 66) goes to **11 of 66** under this feature — seven more
    /// "certified" keyed answers resting on history no carrier of that monitor ever saw.
    /// `a_keyed_carrier_first_bound_after_the_cut_has_no_observation_below_the_floor` is the same condition on
    /// one key, and it stays green under this arm only because the empty-interval state is tested first.
    fn fault_keyed_attest_reach_blind() -> bool {
        cfg!(feature = "fault-keyed-attest-reach-blind")
    }

    /// The highest position this store has discarded (`-1` before any discard). Positions are absolute
    /// and every retention route drops from the oldest end, so the discarded range is
    /// `[0, first_pos)` whichever route removed it — the position counterpart of
    /// [`crate::store::Store::newest_discarded`], which is the stamp counterpart.
    pub fn highest_discarded(store: &crate::store::Store) -> i64 {
        if store.dropped() == 0 {
            -1
        } else {
            store.first_pos() as i64 - 1
        }
    }

    /// **Coverage** of one bound key: the newest position whose events the carrier can be
    /// trusted to have seen — its own watermark, extended by the table's scan cursor when
    /// the key was bound for that whole stretch (`bind_scan`). Short
    /// [`PartitionTable::covers`] being true the carrier may not answer definitely.
    pub fn coverage_of(&self, slot: u32) -> i64 {
        let (covered, floor) = match (
            self.states.get(slot as usize),
            self.bind_scan.get(slot as usize),
        ) {
            (Some(c), Some(f)) => (c.covered_through, *f),
            _ => return -1,
        };
        if covered < floor {
            // The key has a hole behind its watermark: commit credit does not apply until
            // a resume has walked over it.
            covered
        } else {
            covered.max(self.scan_upto)
        }
    }

    /// The **lower** coverage edge of one bound key: the oldest store position this
    /// key's scans have considered, crediting the commit passes that ran while the key was
    /// bound — the same `bind_scan` rule [`PartitionTable::coverage_of`] uses for the upper
    /// edge, applied at the other end of the interval.
    pub fn covered_from_of(&self, slot: u32) -> i64 {
        let c = match self.states.get(slot as usize) {
            Some(c) => c,
            None => return 0,
        };
        let floor = match self.bind_scan.get(slot as usize) {
            Some(f) => *f,
            None => return 0,
        };
        if c.covered_through >= floor {
            c.covered_from.min(floor + 1)
        } else {
            c.covered_from
        }
    }

    /// May this key's carrier answer a rule whose required span is `[req_from,
    /// req_through]` over a store whose oldest retained position is `oldest_retained`?
    ///
    /// The interval rule, keyed form: the covered interval must contain the required
    /// span **and** the carrier must have folded `needed_folds` positions of its own key's
    /// stream, or have considered everything the store retains. The fold half is what makes
    /// the reverse scan sound for a **sparse** key: it can consider far more store positions
    /// than its window can read, so the interval alone would call a short carrier covered.
    ///
    /// The waiver is tested **first**: in a steady keyed decide the store has not grown,
    /// so the covered interval reaches the oldest retained position and the fold depth — a walk
    /// of the construct tree — never has to be read. Same rule, one integer comparison fewer on
    /// the hot path; ~2 ns per key per
    /// decision.
    /// The declared keyed-window posture for this rule (0 = count-window).
    /// The declared `within(T)` of this rule, if any — the same number `apply_window` places the floor
    /// from, published so a refusal can name it.
    pub fn declared_time_window(&self) -> Option<i64> {
        self.key_time_window
    }

    pub fn key_window(&self) -> usize {
        self.key_window
    }

    /// `(lo, guard)` when the tail is a single `past(lo,hi,guard)` atom: `lo` own feeds satisfying
    /// `guard` inside the window settle the match, and no amount of older history can unsettle it.
    /// `None` means the tail needs the whole window read, so every coverage and truncation rule
    /// applies in full.
    pub fn monotone_witness(&self) -> Option<(usize, usize)> {
        if self.witness_lo == 0 {
            None
        } else {
            Some((self.witness_lo, self.witness_guard))
        }
    }

    /// Has retention cut into the span this rule's verdict ranges over? **Per posture**, and it is the
    /// same split the scan arm (`fold_into_scratch`, `ScanWhy::Truncated`) and the cold keyed arm
    /// (`decide_keyed_cold`, gate G56) already run — the resident arm was the instance that read only
    /// the window form, which was the fault: a warm ask certified an absence that the cold ask of the
    /// same store refused.
    ///
    /// * **a declared extent** (`within T`, or a position window): the rule cannot read older evidence
    ///   than its floor, so only a discard that reached *inside* it is missing evidence. Dropped
    ///   positions are `[0, first_pos)`; they intersect the declared range only when the retained
    ///   floor is above the floor the rule was priced with (`req_from`, from `apply_window`), and a
    ///   floor at or below position 0 cannot be cut. This is the half gate
    ///   `tests/fault_retention_polarity::a_keyed_window_absence_is_certified_only_while_the_window_is_attestable`
    ///   keeps from becoming an over-refusal.
    /// * **count posture** (no declared extent): the reach is a count of **this key's own** events, so
    ///   the retained floor says nothing about the key at all — any drop could have taken one of its
    ///   feeders, and the fold quota at the call site is what settles the answer (G56's "the floor is
    ///   not evidence about this key", which the cold and scan arms already read this way).
    pub fn cut_reaches_the_lookback(&self, store: &crate::store::Store, req_from: i64) -> bool {
        if self.key_time_window.is_some() {
            return store.first_pos() as i64 > req_from.max(0);
        }
        if self.key_window == 0 {
            // `fault-keyed-absence-floor-blind` (the floor-blindness control) restores the shipped shape: the count
            // posture answers "nothing was cut into my lookback" unconditionally, so the resident arm
            // never asks for the quota and certifies an absence the cold arm refuses.
            if Self::fault_keyed_absence_floor_blind() {
                return false;
            }
            return store.first_pos() > 0;
        }
        let newest = store.entries().last().map(|e| e.pos as i64).unwrap_or(-1);
        store.first_pos() as i64 > (newest - self.key_window as i64 + 1).max(0)
    }

    /// The mutation control for that fault, in the one form the repo uses for these: a named query that
    /// says which defect the feature restores. Off by default; nothing else reads it.
    fn fault_keyed_absence_floor_blind() -> bool {
        cfg!(feature = "fault-keyed-absence-floor-blind")
    }

    /// How many of this key's own feeders its carrier has actually folded. A carrier holding
    /// rule's full quota holds the newest `d` feeds the rule can read, and every dropped position
    /// is older than all of them, so the answer is provable; below the quota, a feed retention
    /// took could still have ranked inside the window, and the answer is not.
    pub fn folded_of(&self, slot: u32) -> Option<usize> {
        self.states
            .get(slot as usize)
            .and_then(|c| c.tree.folded_depth())
            .map(|d| d as usize)
    }

    pub fn needed_folds(&self) -> Option<usize> {
        self.needed_folds
    }

    /// Clamp a count-window span request into the declared window: under the window posture
    /// rule cannot read older positions than `through - W + 1`, so the walk, the fold it
    /// charges, and the completeness proof all live inside that range.
        

/// The span a keyed decide is allowed to read. Two postures, one arithmetic each
    ///
    /// * **time window** (`within T`,3′): the floor comes from the store's time axis at
    ///   `now = candidate stamp` — [`Store::time_window`] — so advancing `now` moves the floor with zero
    ///   appends, and an empty window is reported as an empty range rather than as "the last N events".
    ///   Two answers are not spans and fail closed: `UntimedStore` (no basis to compute a floor from)
    ///   and `RefusedEvidence` (a capacity refusal sits inside the window, so its evidence is
    ///   known-incomplete — safety /.6).
    /// * **position window** (today's shipped posture): `from = through - W + 1`, unchanged.
    pub fn apply_window(
        &self,
        req: super::eval::RequiredSpan,
        store: &super::store::Store,
        now: i64,
    ) -> WindowAnswer {
        if let Some(t) = self.key_time_window {
            if now == crate::value::UNDECLARED_TIME {
                return WindowAnswer::CandidateUntimed;
            }
            if store.candidate_is_backdated(now) {
                return WindowAnswer::CandidateBeforeEvidence;
            }
            if store.window_covers_refused(now, t) {
                return WindowAnswer::RefusedEvidence;
            }
            return match store.time_window(now, t) {
                super::store::TimeWindow::Untimed => WindowAnswer::UntimedStore,
                super::store::TimeWindow::Empty => WindowAnswer::Span(super::eval::RequiredSpan {
                    // Empty range: `from > through`. A rule may conclude from a genuinely empty window;
                    // what it may not do is read evidence outside it.
                    from: req.through + 1,
                    ..req
                }),
                super::store::TimeWindow::At(f) => WindowAnswer::Span(super::eval::RequiredSpan {
                    // Deliberately not clamped up to `oldest_retained`: a floor below the retained start
                    // is the store telling us the window was cut, and the existing truncation law turns
                    // exactly that into `Uncertified(Truncated)`.
                    from: f,
                    ..req
                }),
            };
        }
        if self.key_window == 0 {
            return WindowAnswer::Span(req);
        }
        // **Replace**, do not clamp. The count posture's span is `[through - d + 1, through]`,
        // `d` being the rule's own-event quota; taking the tighter of the two would leave
        // walk asking after `d` positions and calling the interval proof complete — which is
        // wrong `allow`, not a cheaper answer. Under the posture the positions the rule can read
        // are the window, and the quota only says how many of this key's own feeds inside it
        // automaton can hold.
        let from = req.through.saturating_sub(self.key_window as i64) + 1;
        WindowAnswer::Span(super::eval::RequiredSpan { from, ..req })
    }


    /// Whether the resident carrier may answer a windowed read without a rebuild. A `within(T)` rule
    /// qualifies on the same two conditions as a position window (posture armed + carriers tagged),
    /// because the floor it is handed is a store position either way.
    /// The window floor as a store position, for either posture.
    ///
    /// * position posture (`key_window = W`): `newest - W + 1`, exactly as before;
    /// * time posture (`within T`): the first retained position stamped `>= newest_committed_stamp - T`
    ///   the *same* arithmetic `apply_window` uses on the decide path, so the ranges a commit prepares
    ///   (directory re-posts, scan starts, probe and pending floors) and the ranges a decide asks about
    ///   cannot drift apart. `now` here is the store's newest committed stamp, which is also what
    ///   retention tick uses; a candidate's later stamp only ever moves the floor forward.
    /// * no window posture: `None`, and every caller keeps its old whole-history behaviour.
    pub fn window_floor(&self, store: &crate::store::Store) -> Option<i64> {
        if let Some(t) = self.key_time_window {
            return Self::time_floor_pos(store, t);
        }
        if self.key_window == 0 {
            return None;
        }
        let newest = store.entries().last()?;
        Some(newest.pos as i64 - self.key_window as i64 + 1)
    }

    /// The time-posture floor as a free function, so the cold tier (which has
    /// `PartitionPlan`, not a `PartitionTable`) and the table agree on one arithmetic. Returns `None`
    /// only when the store is undeclared-time; an empty window yields the position past the newest
    /// entry, never "everything".
    pub fn time_floor_pos(store: &crate::store::Store, t: i64) -> Option<i64> {
        let now = store.newest_time()?;
        Some(match store.time_window(now, t) {
            crate::store::TimeWindow::At(p) => p,
            crate::store::TimeWindow::Empty => store
                .entries()
                .last()
                .map(|e| e.pos as i64 + 1)
                .unwrap_or(store.first_pos() as i64),
            crate::store::TimeWindow::Untimed => i64::MIN,
        })
    }

    /// Position tags must be armed for *either* window posture. Seven carrier-building
    /// sites asked `position_tags_armed(self.key_window)`, false for a `within(T)` rule, so a carrier
    /// rebuilt after a retention cut came back **untagged** and answered `holds()`, ignoring the floor -
    /// which is how an expired feed kept settling `deny` once the floor sites were routed. One predicate,
    /// so the class cannot come back per-site.
    pub fn tags_armed(&self) -> bool {
        crate::pattern::position_tags_armed(if self.key_time_window.is_some() {
            1
        } else {
            self.key_window
        })
    }

    pub fn window_armed(&self) -> bool {
        self.key_window > 0 || self.key_time_window.is_some()
    }

    pub fn window_resident_exact(&self) -> bool {
        (self.key_window > 0 || self.key_time_window.is_some())
            && self
                .states
                .first()
                .map(|c| c.window_expiry_ready())
                .unwrap_or(false)
    }

    pub fn covers(&self, slot: u32, req_from: i64, req_through: i64, oldest_retained: i64) -> bool {
        let c = match self.states.get(slot as usize) {
            Some(c) => c,
            None => return false,
        };
        let through = self.coverage_of(slot);
        let from = self.covered_from_of(slot);
        // A window floor below position 0 asks the carrier to have considered history the store never
        // held. Clamping the requirement at 0 is the honest reading — there is nothing below it
        // it does NOT license answering across a retention cut: `replay_into` still leaves
        // `covered_from = oldest_retained` when a cut landed inside the window, which fails this test
        // (floor >= 0 there), and `eval`'s `cut_reaches_the_lookback` law answers `Truncated` in that case.
        let need_from = if req_from < 0 { 0 } else { req_from };
        if through < req_through || from > need_from {
            return false;
        }
        // ---- window posture ----
        // Under a position window, covering [req_from, req_through] is the whole completeness
        // proof. The count-window waivers below ask for proof about positions the rule cannot
        // read ("the fold reached the retained floor", "the fold found its own N events").
        // Retention cutting INTO the window is caught where the walk runs: its floor is inside
        // the window, and `oldest_retained > req_from` is the Truncated condition there.
        if self.key_window > 0 {
            return true;
        }
        if from <= oldest_retained {
            return true;
        }
        match (self.needed_folds, c.tree.folded_depth()) {
            (Some(d), Some(f)) => (f as usize) >= d,
            _ => false,
        }
    }

    /// The two published coverage levels of this table — **maintained**, not recomputed (
    /// gate G51).
    ///
    /// Before this was a memo over a walk: any mutation to the table (a probe, a fold, a bind)
    /// invalidated it, and the walk re-read every slot of `bound` and called `coverage_of` / `covers`
    /// for each — 1 789 / 7 655 / 30 485 ns at 1 025 / 4 097 / 16 385 keys, paid by *every* keyed
    /// decide and *every* commit pass: the memo *hit* costs
    /// 17 ns, which is the shape of the fix). The maintained form costs O(slots that changed) in
    /// steady case
    ///
    /// * a slot's own coverage moved → it is in `lv_dirty` and gets one evaluation;
    /// * a slot currently failing the interval rule is re-evaluated too (it may have caught up);
    /// * everything else keeps the contribution recorded in `lv_covers`, which is sound because its
    ///   data did not move and the request did not move adversely.
    ///
    /// **When the cheap path is not sound, the publish walks — loudly and countedly.** The argument
    /// "nothing else can have changed its mind" needs every bound slot's *upper* edge to follow
    /// scan cursor. An open slot has `coverage_of >= scan_upto`, so `scan_upto >= required` plus
    /// `lv_holed == 0` (no slot with a hole behind its watermark) plus a required span whose oldest
    /// edge did not move backwards licenses the delta. Otherwise this calls
    /// [`PartitionTable::level_walk`], which re-derives both levels from the live slots and bumps
    /// `level_full_walks` / `level_slots_walked`.
    pub fn coverage_levels(
        &mut self,
        required: i64,
        req_from: i64,
        oldest_retained: i64,
    ) -> (u64, i64) {
        let req = (required, req_from, oldest_retained);
        self.level_publishes += 1;
        let cheap = self.lv_valid
            && (req == self.lv_params
                || (self.lv_holed == 0
                    && self.scan_upto >= required
                    && oldest_retained <= self.lv_params.2));
        if !cheap {
            return self.level_walk(req);
        }
        self.lv_params = req;
        self.level_delta_publishes += 1;
        // The slots that could have changed their mind: the ones whose own coverage moved, plus
        // ones currently recorded as failing (they may have caught up). Duplicates are harmless
        // `apply_slot` reads the recorded contribution, so evaluating a slot twice is a no-op
        // second time.
        let mut moved = core::mem::take(&mut self.lv_dirty);
        if moved.len() as u64 > self.level_dirty_peak {
            self.level_dirty_peak = moved.len() as u64;
        }
        for i in 0..moved.len() {
            let s = moved[i];
            self.lv_dirty_pos[s as usize] = u32::MAX;
            self.apply_slot(s, req);
        }
        // Put the scratch back rather than dropping it: its capacity is the declared bound,
        // re-growing it on the next publish would be an allocation the load never charged (gate
        // G10 counts exactly this: a keyed commit allocates zero times).
        moved.clear();
        self.lv_dirty = moved;
        // Then the slots currently recorded as failing: each may have caught up. Walked in place,
        // because `apply_slot` can swap-remove from this very set — the step rule is "advance only
        // when index `i` still holds the slot just evaluated", which visits every entry once.
        let mut i = 0usize;
        while i < self.lv_failing.len() {
            let s = self.lv_failing[i];
            self.apply_slot(s, req);
            if i >= self.lv_failing.len() || self.lv_failing[i] == s {
                i += 1;
            }
        }
        // The lag is driven by the *worst* upper edge, and a slot whose upper edge is short of
        // requirement fails the interval rule, so it is already in the failing set: the worst case
        // is O(failing), which is 0 on a healthy table.
        let mut lag = 0i64;
        for k in 0..self.lv_failing.len() {
            let s = self.lv_failing[k];
            let through = self.coverage_of(s);
            if through < required {
                lag = lag.max(required - through);
            }
        }
        (self.lv_partial, lag.max(0))
    }

    /// Re-derive both levels from the live slots. This is the fallback the maintained form
    /// falls back to, and it is exactly the old `coverage_levels` walk — kept as the audit twin
    /// [`PartitionTable::coverage_levels_walk`] so a gate can assert the two agree.
    fn level_walk(&mut self, req: (i64, i64, i64)) -> (u64, i64) {
        self.level_full_walks += 1;
        self.level_slots_walked += self.live.len() as u64;
        for i in 0..self.lv_failing.len() {
            self.lv_failing_pos[self.lv_failing[i] as usize] = u32::MAX;
        }
        self.lv_failing.clear();
        for i in 0..self.lv_dirty.len() {
            self.lv_dirty_pos[self.lv_dirty[i] as usize] = u32::MAX;
        }
        self.lv_dirty.clear();
        let (required, req_from, oldest_retained) = req;
        let mut lag = 0i64;
        for k in 0..self.live.len() {
            let s = self.live[k];
            let passes = self.covers(s, req_from, required, oldest_retained);
            self.lv_covers[s as usize] = passes as u8;
            if !passes {
                self.push_failing(s);
            }
            let through = self.coverage_of(s);
            if through < required {
                lag = lag.max(required - through);
            }
        }
        self.lv_partial = self.lv_failing.len() as u64;
        if self.lv_failing.len() as u64 > self.level_failing_peak {
            self.level_failing_peak = self.lv_failing.len() as u64;
        }
        self.lv_valid = true;
        self.lv_params = req;
        (self.lv_partial, lag.max(0))
    }

    /// The unmemoized walk, kept as the **audit twin** of the maintained levels: gate G51
    /// asserts `coverage_levels() == coverage_levels_walk()` after every drive, so a maintained
    /// number that drifts from the walk reddens a gate rather than shipping a wrong level.
    pub fn coverage_levels_walk(
        &self,
        required: i64,
        req_from: i64,
        oldest_retained: i64,
    ) -> (u64, i64) {
        let mut partial = 0u64;
        let mut lag = 0i64;
        for k in 0..self.live.len() {
            let s = self.live[k];
            let through = self.coverage_of(s);
            if through < required {
                lag = lag.max(required - through);
            }
            if !self.covers(s, req_from, required, oldest_retained) {
                partial += 1;
            }
        }
        (partial, lag.max(0))
    }

    /// Record what one slot's interval rule says right now, and move the published level by
    /// difference.
    fn apply_slot(&mut self, slot: u32, req: (i64, i64, i64)) {
        let bound = self
            .bound
            .get(slot as usize)
            .map(|b| b.is_some())
            .unwrap_or(false);
        let passes = bound && self.covers(slot, req.1, req.0, req.2);
        if let Some(c) = self.lv_covers.get_mut(slot as usize) {
            *c = passes as u8;
        }
        let failing_now = self
            .lv_failing_pos
            .get(slot as usize)
            .map(|p| *p != u32::MAX)
            .unwrap_or(false);
        let should_fail = bound && !passes;
        if should_fail && !failing_now {
            self.push_failing(slot);
        } else if !should_fail && failing_now {
            self.pop_failing(slot);
        }
        if self.lv_failing.len() as u64 > self.level_failing_peak {
            self.level_failing_peak = self.lv_failing.len() as u64;
        }
    }

    fn push_failing(&mut self, slot: u32) {
        self.lv_failing_pos[slot as usize] = self.lv_failing.len() as u32;
        self.lv_failing.push(slot);
        self.lv_partial = self.lv_failing.len() as u64;
    }

    fn pop_failing(&mut self, slot: u32) {
        let at = self.lv_failing_pos[slot as usize];
        if at == u32::MAX {
            return;
        }
        let at = at as usize;
        self.lv_failing_pos[slot as usize] = u32::MAX;
        let last = match self.lv_failing.pop() {
            Some(v) => v,
            None => return,
        };
        if last != slot {
            // Swap-remove: the last entry takes this slot's place, and its inverse moves with it.
            self.lv_failing[at] = last;
            self.lv_failing_pos[last as usize] = at as u32;
        }
        self.lv_partial = self.lv_failing.len() as u64;
    }

    /// A slot's own coverage data moved (fold, replay, bind, reset): put it on the bounded dirty
    /// list so the next publish re-evaluates exactly it.
    fn note_slot_dirty(&mut self, slot: u32) {
        let at = match self.lv_dirty_pos.get_mut(slot as usize) {
            Some(p) => p,
            None => return,
        };
        if *at != u32::MAX {
            return; // already queued: the dedup is what bounds `lv_dirty` by `key_cap`
        }
        *at = self.lv_dirty.len() as u32;
        self.lv_dirty.push(slot);
        if self.lv_dirty.len() as u64 > self.level_dirty_peak {
            self.level_dirty_peak = self.lv_dirty.len() as u64;
        }
    }

    /// Maintain `lv_holed` across a change of one slot's covered interval: a slot is *holed* when
    /// its watermark is behind the `bind_scan` floor, which is the case whose coverage does not
    /// follow the scan cursor, and therefore the case that makes the cheap publish unsound.
    fn note_hole_state(&mut self, slot: u32) {
        let (ct, floor) = match (
            self.states.get(slot as usize),
            self.bind_scan.get(slot as usize),
        ) {
            (Some(c), Some(f)) => (c.covered_through, *f),
            _ => return,
        };
        let holed = self
            .bound
            .get(slot as usize)
            .map(|b| b.is_some())
            .unwrap_or(false)
            && ct < floor;
        let was = self.lv_holed_slot[slot as usize] != 0;
        if holed == was {
            return;
        }
        self.lv_holed_slot[slot as usize] = holed as u8;
        if holed {
            self.lv_holed += 1;
        } else {
            self.lv_holed = self.lv_holed.saturating_sub(1);
        }
    }

    /// Put a slot on the live list. **There is no `remove_live`**, and that is the point
    /// this module refuses eviction (the `fault-key-truncate` control is what proves the suite
    /// notices), so a slot leaves the live list only through [`PartitionTable::reset`], which
    /// clears the whole list. A rebind onto a taken slot keeps the slot live — it is the same slot
    /// answering about a different key, and the dirty set is what re-evaluates its contribution.
    fn add_live(&mut self, slot: u32) {
        if self.live_pos[slot as usize] != u32::MAX {
            return;
        }
        self.live_pos[slot as usize] = self.live.len() as u32;
        self.live.push(slot);
    }

    /// Bound carriers whose coverage is short of the span they must cover (published as
    /// `Report::partial_carrier_keys`) makes this the interval rule, not one edge. The
    /// published level comes from [`PartitionTable::coverage_levels`]; this is the on-demand form
    /// for a caller that asks once, and since the change it iterates the **live** slots, so its cost is
    /// O(resident keys) and not O(declared key cap).
    pub fn partial_carriers(&self, required: i64, req_from: i64, oldest_retained: i64) -> u64 {
        let mut n = 0u64;
        for k in 0..self.live.len() {
            let s = self.live[k];
            if !self.covers(s, req_from, required, oldest_retained) {
                n += 1;
            }
        }
        n
    }

    /// Worst watermark lag over the bound keys, in store positions (0 = everything
    /// covered). Published as `Report::watermark_lag_max`; the walk that produces it is
    /// [`PartitionTable::coverage_levels`], which names both levels at once.
    pub fn worst_watermark_lag(&self, required: i64) -> i64 {
        let mut lag = 0i64;
        for k in 0..self.live.len() {
            let s = self.live[k];
            lag = lag.max(required - self.coverage_of(s));
        }
        lag.max(0)
    }

    /// Bind a key to a pristine slot. `None` = the table is at its cap: the table is now
    /// flagged `over_cap` and no key is dropped to make room — **or** the declared route-copy
    /// cap would not hold the two tuples this key needs (`CopyLedger::refused` counts that
    /// separately, and the refusal class is the same `UncertifiedWhy::KeyCapExceeded`).
    ///
    ///  (gate G50): for an admitted policy the tuple branch inside `bind_at` is
    /// unreachable.** `admit` now prices the retained half of `Caps::max_route_copy_bytes`
    /// (`admit::key_capacity`, `Report::key_ceiling_by_route_copy`) and refuses a declaration whose
    /// tables could not keep their tuples, so an admitted run reports `route_copy_refused == 0`
    /// `keys_over_cap == 0` for a demand inside the declared cap. The branch stays live as
    /// enforcement point: `fault-declared-capacity` restores the earlier loader, and G50 / G43 go red
    /// alone on exactly these counters.
    pub fn bind(&mut self, coords: &[Value], route: &[Value], t: &mut crate::report::ProbeTally) -> Option<u32> {
        let floor = self.scan_upto;
        self.bind_at(coords, route, floor, t)
    }

    ///  eager binding.** The commit pass found an event whose feed tuple names no resident
    /// key, and the rule's plan guarantees that tuple **is** the key tuple
    /// (`PartitionPlan::feed_determines_key`, checked at load). Bind it now, so the key's carrier
    /// is built by commits and a later decision about it is an O(1) read.
    ///
    /// The floor this key gets is `scan_from - 1`, not `scan_upto`: every position in
    /// table's contiguous probed run was routed, and none of them created this key, so none
    /// them feeds it ([`PartitionTable::note_probe`]). That is the whole win, and it is only
    /// sound under exact routing — with a feed subset, "the route lookup missed" would not mean
    /// "this key is not involved", which is why `admit` refuses that combination
    /// (`RefusalKind::MaterializeScope`) instead of running it.
    ///
    /// `None` = at cap. The refusal is the same refusal lazy binding gives (sticky `over_cap`,
    /// `keys_over_cap`, and every later decision about a non-resident key is
    /// `UncertifiedWhy::KeyCapExceeded`), counted additionally as
    /// [`PartitionTable::keys_eagerly_refused`] so the posture consequence is a number. It also
    /// ends the probed run: the refused event's own feeder lies inside it, so nothing created
    /// afterwards may claim coverage of positions before it.
    pub fn bind_eager(&mut self, route: &[Value], t: &mut crate::report::ProbeTally) -> Option<u32> {
        if self.free.is_empty() {
            self.keys_eagerly_refused += 1;
            // **The eager refusal latches `over_cap`, exactly like every other
            // bind refusal.** This is not cosmetic: `retention_may_keep_resident()` is
            // `window_resident_exact() && !over_cap`, so an un-latched eager refusal lets the retention
            // **carry** run on a table that has already refused keys — carriers kept across a cut whose
            // table has a hole in it. That is the shape that once flipped a published E7 ask from `deny`
            // to `allow` (see [`PartitionTable::reset_keep_resident`]'s note), and "the key was refused,
            // so it does not matter" is not a proof: the carry is a claim about the *whole table*.
            // Counting `keys_over_cap` here as well as `keys_eagerly_refused` keeps the two routes
            // distinguishable (which pass refused) while making the *consequence* — every later decision
            // about a non-resident key is `KeyCapExceeded`, and no carry — identical.
            #[cfg(not(feature = "fault-eager-refusal-unlatched"))]
            {
                self.over_cap = true;
                self.keys_over_cap += 1;
            }
            #[cfg(feature = "fault-eager-refusal-unlatched")]
            {
                // The finding, on purpose: count the refusal, move the probed run, leave the table
                // un-latched. `retention_may_keep_resident()` then answers true on a table that has
                // refused keys.
            }
            if self.scan_upto >= 0 {
                self.scan_from = self.scan_upto + 1;
            }
            if fault_key_truncate().is_none() {
                return None;
            }
            // G24 control only: fall through so the eviction path is the *same* code lazy binding
            // takes (`keys_over_cap`, evict slot 0, keep answering from a carrier that missed
            // events). G37 asserts the refusal class with the control off.
        }
        let floor = if self.scan_from > 0 {
            self.scan_from - 1
        } else {
            -1
        };
        let slot = self.bind_at(route, route, floor, t)?;
        self.keys_materialized_eagerly += 1;
        if !self.eager_slot[slot as usize] {
            self.eager_slot[slot as usize] = true;
            self.eager_live += 1;
            if self.eager_live > self.keys_eagerly_peak {
                self.keys_eagerly_peak = self.eager_live;
            }
        }
        Some(slot)
    }

    fn bind_at(&mut self, coords: &[Value], route: &[Value], floor: i64, t: &mut crate::report::ProbeTally) -> Option<u32> {
        if let Some(s) = self.slot_of(coords, t) {
            return Some(s);
        }
        //  (gate G43): take the copy budget before touching the table.** A bound key
        // retains a coordinate tuple and (unless it shares one already) a route tuple, and both
        // are born in [`CopyLedger::take`] against the declared
        // `Caps::max_route_copy_bytes`. Taking first means a refusal leaves the table exactly as
        // it was — no half-bound key whose carrier would silently miss events (the class gate
        // G28 keeps dead) — and reports the same sticky over-cap refusal a key-cap overflow
        // gives, with the ledger's own `refused` counter naming which cap bound.
        //  (content-priced key coordinates): the per-key content ceiling is checked HERE,
        // before the copy budget is taken, for the same reason the budget is taken before the table
        // is touched: a refusal must leave the table exactly as it was. The unit is the one
        // `key_table_bytes` charges (so the ceiling and the measured footprint cannot disagree about
        // what a key costs), and the refusal is the sticky over-cap refusal a key-count overflow
        // already gives: every later decision about a key that is not resident is `KeyCapExceeded`,
        // never a guess over a history with a hole in it.
        if !FAULT_KEY_CONTENT_UNCAPPED && self.max_key_bytes != 0 {
            let charge: usize = coord_term_bytes(coords);
            if charge > self.max_key_bytes {
                self.over_cap = true;
                self.keys_over_cap += 1;
                self.keys_over_key_bytes += 1;
                return None;
            }
            if charge > self.key_content_max_seen {
                self.key_content_max_seen = charge;
            }
        }
        if !FAULT_KEY_CONTENT_UNCAPPED
            && self.max_key_table_bytes != 0
            && self.key_table_bytes() + coord_term_bytes(coords) > self.max_key_table_bytes
        {
            // The key table is out of budget in the unit `key_table_bytes` reports — the same
            // quantity the run report compares against the declared ceiling, so the ceiling cannot
            // mean one thing at the bind and another in the report. Refusing here is the only honest
            // response: the alternative, and what the shipped build did, is to bind the key, publish
            // `key_table_bytes_over_ceiling = 1` after the fact, and keep answering from the table
            // that just went over. The projection adds this key's coordinate term only: a route entry
            // may be shared with a key already resident, and a projection that assumed a new one
            // would refuse binds the table can actually honour.
            self.over_cap = true;
            self.keys_over_cap += 1;
            self.keys_over_key_table_bytes += 1;
            return None;
        }
        // **A probe chain is a cost the caller can choose.** The key-slot index is
        // open-addressed, so a coordinate whose probe key lands at the end of an occupied run makes
        // every later lookup of anything sharing that home cell walk the run. `Caps::max_probe_chain`
        // bounds the run at the one place a key is retained, and it bounds it the same way every
        // other key ceiling does: the sticky over-cap refusal, which answers every later decision
        // about a key that is not resident with `KeyCapExceeded`. That is deliberate — a refusal that
        // changed allow to deny would be a second, undocumented verdict channel, and this one cannot:
        // an unbound key was never answerable except as refused.
        //
        // The check is the walk `place_slot` is about to take (`slot_chain_at_insert`), taken one
        // step earlier so the table is left exactly as it was, as G43 requires of every bind refusal.
        if !FAULT_PROBE_CHAIN_UNBOUND
            && self.max_probe_chain != 0
            && self.slot_chain_at_insert(route_tuple_hash(coords, self.pseed())) > self.max_probe_chain
        {
            self.over_cap = true;
            self.keys_over_cap += 1;
            self.keys_over_probe_chain += 1;
            return None;
        }
        let mut coords_v = match self.copies.take(coords.len()) {
            Some(v) => v,
            None => {
                self.over_cap = true;
                self.keys_over_cap += 1;
                return None;
            }
        };
        coords_v.extend_from_slice(coords);
        let coords_v = fault_collapse(coords_v);
        let mut route_v = match self.copies.take(route.len()) {
            Some(v) => v,
            None => {
                self.over_cap = true;
                self.keys_over_cap += 1;
                self.copies.release(coords_v.capacity());
                return None;
            }
        };
        let slot = match self.free.pop() {
            Some(s) => s,
            None => {
                self.over_cap = true;
                self.keys_over_cap += 1;
                match fault_key_truncate() {
                    // G24 mutation control: evict a bound key and keep answering. The
                    // evicted key's carrier keeps the events it had, so every later
                    // answer about it is taken from a carrier that missed events.
                    Some(victim) => victim,
                    None => {
                        // Nothing was mutated, so the two ledger charges go back.
                        self.copies.release(coords_v.capacity());
                        self.copies.release(route_v.capacity());
                        return None;
                    }
                }
            }
        };
        //  (O2): is this slot already somebody's? (Only the `fault-key-truncate` control and
        // full table can get here, but the index must not keep an entry for a key that stops
        // existing.) `slot_hashes` is parallel to `bound`, so the hash to remove with is already
        // stored; reading it after the retire block is safe because that block does not touch it.
        let rebind_from = self
            .bound
            .get(slot as usize)
            .map(|b| b.is_some())
            .unwrap_or(false);
        if let Some(prev) = self.bound.get(slot as usize).and_then(|b| b.as_ref()) {
            // Reaching this slot means its previous occupant is gone: retire the blocks it owned
            // so the ledger stays a **residency** number. The search re-uses the stored route
            // coordinates directly (no `clone` — that copy was one of the uncounted ones).
            let prev_cap = prev.coords.capacity();
            let found = self
                .routes
                .binary_search_by(|e| key_cmp(&e.0, &prev.coords))
                .ok();
            if let Some(i) = found {
                self.kt_routes -= route_term_bytes(&self.routes[i].0, &self.routes[i].1);
                self.routes[i].1.retain(|s| *s != slot);
                if self.routes[i].1.is_empty() {
                    let route_cap = self.routes[i].0.capacity();
                    self.routes.remove(i);
                    self.copies.release(route_cap);
                    // The index caches positions in `routes`, so any removal invalidates it. This is
                    // the **only** thing that can force a whole rebuild since the change — a bind cannot,
                    // because a bind appends. Counted, so a gate sees it.
                    self.routes_gen = self.routes_gen.wrapping_add(1);
                } else {
                    self.kt_routes += route_term_bytes(&self.routes[i].0, &self.routes[i].1);
                }
            }
            //  (Job 4): the evicted occupant's coordinate block stops being retained.
            self.kt_coords -= coord_term_bytes(&prev.coords);
            self.copies.release(prev_cap);
        }
        //  (O2): the key-slot index loses the evicted occupant before it gains the new one, so
        // a rebind can never leave two entries naming one slot or a tombstone truncating a chain.
        if rebind_from {
            let h = self.slot_hashes[slot as usize];
            self.remove_slot(h, slot, t);
        }
        if self.eager_slot[slot as usize] {
            // The slot is being re-bound; whatever credit it carried for residency is over.
            self.eager_live = self.eager_live.saturating_sub(1);
            self.eager_slot[slot as usize] = false;
        }
        self.bound[slot as usize] = Some(Key { coords: coords_v });
        // the fresh carrier has considered nothing, and commit credit may only extend
        // it over positions scanned after it came into existence.
        // Invariant: a slot taken from `free` holds a pristine carrier (`Monitor::new`
        // builds them, `reset` rebuilds them, and nothing writes into an unbound slot,
        // because `slots_for_route` only names bound slots), so binding allocates nothing
        // at decide and cannot inherit another key's state.
        if let Some(c) = self.states.get_mut(slot as usize) {
            c.covered_through = -1;
        }
        if let Some(f) = self.bind_scan.get_mut(slot as usize) {
            *f = floor;
        }
        // this slot is resident now, so it joins the live list, its holed state is
        // recorded, and the published levels re-evaluate exactly this slot at the next publish.
        self.add_live(slot);
        self.note_hole_state(slot);
        self.note_slot_dirty(slot);
        //  (O2): and it becomes findable in O(1).
        self.place_slot(route_tuple_hash(coords, self.pseed()), slot, t);
        self.mutation = self.mutation.wrapping_add(1);
        //  (O3, gate G52): the route entry is **appended**, never sorted into place, and
        // flat index learns about it on the spot. Before this, every bind paid a memmove over every
        // existing route entry (`routes.insert`) and then a full re-stamp of the route index
        // (`ensure_route_index` clearing `route_index_slots(key_cap)` cells and re-hashing every
        // route) — measured at **136 500 ns per new-key event** at 65 536 keys, against **51 ns** for
        // the same walk with a resident key. `routes` is the authority and the index is the lookup,
        // so the order of the pool is free: nothing in this module or in a verdict depends on it.
        // What is not free is a *stale* index, so an entry that moves or dies still bumps
        // `routes_gen` (the removal path below), and the one rebuild that follows is counted
        // (`route_index_rebuilds`) — a new-key ingest that never removes an entry never rebuilds.
        let entry = self.route_entry_of(route, t);
        match entry {
            Some(i) => {
                self.kt_routes -= route_term_bytes(&self.routes[i].0, &self.routes[i].1);
                self.routes[i].1.push(slot);
                self.kt_routes += route_term_bytes(&self.routes[i].0, &self.routes[i].1);
                // The route entry already existed, so the block taken above was never needed
                // retire it. `copies.handed_out` still counts it — a bind may allocate two
                // blocks and retain one, and the gate publishes both numbers rather than
                // silently publishing one.
                self.copies.release(route_v.capacity());
            }
            None => {
                route_v.extend_from_slice(route);
                let h = route_tuple_hash(&route_v[..], self.pseed());
                let slots_v = vec![slot];
                let at = self.routes.len();
                self.kt_routes += route_term_bytes(&route_v[..], &slots_v);
                self.route_hashes.push(h);
                self.routes.push((route_v, slots_v));
                self.place_route(h, at, t);
                self.route_entries_placed += 1;
            }
        }
        //  (Job 4): the coordinate block this key owns is now retained, so the maintained byte
        // sum gains exactly what the audit walk would count for it.
        self.kt_coords += coord_term_bytes(
            self.bound[slot as usize]
                .as_ref()
                .map(|k| k.coords.as_slice())
                .unwrap_or(&[]),
        );
        self.key_interns += 1;
        // this bind may have born a coordinate block, a route block, or both, and the rebind
        // path retired the previous occupant's. That is the only thing the byte levels measure, so
        // it is the only thing that invalidates them.
        self.bytes_gen = self.bytes_gen.wrapping_add(1);
        Some(slot)
    }

    /// Commit one event into one key's carrier, with that key's coordinates in scope for
    /// `key.<field>` atoms. `false` = the slot is not bound, or the carrier has a hole
    /// behind its watermark and must be repaired by a metered resume (`replay_into`) before
    /// it may take more history — folding here would splice a gap into the carrier, which
    /// is the shipped shape: an answer built from history with a hole in it.
    pub fn commit_into(
        &mut self,
        slot: u32,
        pos: u64,
        ev: crate::value::EventRef<'_>,
        guards: &[crate::guard::CompiledGuard],
        coord_of_field: &[u8],
        rep: &mut crate::report::Report,
        steps: &mut crate::report::Steps,
    ) -> bool {
        let covered = match self.states.get(slot as usize) {
            Some(c) => c.covered_through,
            None => return false,
        };
        if (pos as i64) <= covered {
            // Already inside this carrier's covered prefix: replay folded it, or an earlier
            // pass did. Re-folding would double-count the event.
            return self
                .bound
                .get(slot as usize)
                .map(|b| b.is_some())
                .unwrap_or(false);
        }
        if covered < self.bind_scan[slot as usize] {
            // Hole behind the watermark (the key was bound after this position was
            // committed, and its own replay never reached it). Refuse, and let
            // decision see a short carrier rather than a spliced one.
            return false;
        }
        self.fold_into(slot, pos, ev, guards, coord_of_field, rep, steps)
    }

    /// Unconditional fold, used by the replay paths (which decide for themselves that
    /// position is the next one to consider) and by `commit_into` once the watermark rules
    /// have passed.
    fn fold_into(
        &mut self,
        slot: u32,
        pos: u64,
        ev: crate::value::EventRef<'_>,
        guards: &[crate::guard::CompiledGuard],
        coord_of_field: &[u8],
        rep: &mut crate::report::Report,
        steps: &mut crate::report::Steps,
    ) -> bool {
        let key = match self.bound.get(slot as usize).and_then(|b| b.as_ref()) {
            Some(k) => k,
            None => return false,
        };
        let ctx = KeyCtx {
            coord_of_field,
            values: &key.coords,
        };
        match self.states.get_mut(slot as usize) {
            Some(st) => {
                st.commit_keyed(pos, ev, guards, Some(&ctx), rep, steps);
                st.mark_covered(pos as i64);
                self.key_commits += 1;
                // this slot's covered interval moved, so it is the only thing the published
                // levels have to re-look.
                self.note_hole_state(slot);
                self.note_slot_dirty(slot);
                self.mutation = self.mutation.wrapping_add(1);
                true
            }
            None => false,
        }
    }

    /// Replay a key's own history into its carrier: the retained events whose feed tuple
    /// equals the key's route. Counted, because this is the latency the design doc prices
    /// (`partition_rebuilds`, `rebuild_events`).
    ///
    /// **Span-bounded, and the scan runs right to left.** For a rule whose carriers are
    /// suffix-local (`pattern::suffix_local_bounded`, decided at load), a **probe** enters at
    /// the newest retained position and walks **backwards**, counting this key's feeder events
    /// until the carrier has enough of them (`needed_folds`) — at which point nothing older
    /// can change one bit of what the carrier's rings hold, so the rest of the store is not
    /// this rule's business. The fold pass then walks that bounded range **forwards**, because
    /// the carriers are incremental ascending machines (`WindowState::commit` overwrites
    /// slot that ages out, `last_pos` is the read point): a probe may decide *where* a build
    /// starts, but a feed applied older-than-already-folded would splice a hole into the ring.
    /// That is also why `commit` keeps its oldest→newest direction.
    ///
    /// Why folds and not positions: a keyed carrier's rings are indexed by **its own key's
    /// stream** (`WindowState::keyed`), and that stream is sparse in store positions — a key
    /// owning one event in seventeen needs seventeen store positions per folded event. So
    /// honest position bound of a keyed build is "the position of the key's `hi`-th newest
    /// feeder", which is where this probe stops and what `rebuild_events` measures. The bound
    /// is the rule's **declared span**, never a remembered history endpoint: a cursor keyed on
    /// a store length is a remembered history endpoint and is out of bounds here. A build
    /// with no budgeted fold (`needed_folds == None`: `#` counters,
    /// regex subtrees, open windows) probes the whole retained store, and which of the two
    /// happened is a published number (`Report::{bounded_builds, full_builds}`), so the claim
    /// cannot rest on a corpus that never needed a full build.
    ///
    /// **Resumable (re-proved by G34 under the flipped direction).** The covered interval
    /// `[covered_from, covered_through]` says what this key has already considered, so
    /// resumed call folds only the pending newest stretch instead of re-walking covered ground
    /// (which would double-count events the rings already hold). One case cannot be resumed
    /// the carrier is flush with the newest event, still short of the fold quota, and
    /// positions below its covered edge were never considered — an older feed cannot be
    /// appended to a carrier that already absorbed newer ones, so the key's carrier is
    /// **rebuilt** inside the bounded range instead (`bounded_rebuilds`). `false` = the budget
    /// ran out mid-fold; the interval is left exactly where the fold got to, which is what
    /// makes the carrier resumable *and* unanswerable (gate G28).
    pub fn replay_into(
        &mut self,
        slot: u32,
        plan: &PartitionPlan,
        store: &crate::store::Store,
        guards: &[crate::guard::CompiledGuard],
        arena: &mut ReplayArena,
        rep: &mut crate::report::Report,
        steps: &mut crate::report::Steps,
    ) -> bool {
        // the scan takes the store, not a slice of entries — the field values it routes on
        // live in the store's pool, so `entry_ref` is the only way to name them.
        let entries = store.entries();
        arena.coords.clear();
        match self.bound.get(slot as usize).and_then(|b| b.as_ref()) {
            Some(k) => arena.coords.extend(k.coords.iter().cloned()),
            None => return false,
        }
        arena.want_kind = u32::MAX;
        // Did this scan run in the arena, or did it allocate per probe? Gate G32 requires
        // `arena_reuses > 0` (the claim cannot be vacuous on a run that built nothing)
        // `arena_fallbacks` prices the case where the cap would not hold the build.
        if arena.fits() && !fault_unbounded_arena() {
            rep.arena_reuses += 1;
        } else {
            rep.arena_fallbacks += 1;
        }
        self.partition_rebuilds += 1;
        // The scan rewrites coverage intervals and sometimes whole carriers, so any memoized
        // level of this table is stale from here on. the slot goes on the dirty list
        // at entry, and its holed state is re-checked where the intervals actually land.
        self.note_slot_dirty(slot);
        self.mutation = self.mutation.wrapping_add(1);
        if entries.is_empty() {
            rep.full_builds += 1;
            return true;
        }
        let first = entries[0].pos as i64;
        let newest = entries[entries.len() - 1].pos as i64;
        // ---- window posture ----
        // The oldest position this rule can read. A key whose feeds are all older than this is
        // in its initial state, so the replay neither reads them nor inherits state folded
        // them: the carrier starts fresh, and the walk starts inside the window.
        let win_start_idx: usize = match self.window_floor(store) {
            None => 0,
            Some(f) => (f.max(first) - first).max(0) as usize,
        };
        let needed = self.needed_folds;
        let refused_before = arena.copies().refused();
        let (raw_from, raw_through) = match self.states.get(slot as usize) {
            Some(c) => c.covered_span(),
            None => return false,
        };
        let mut upper = self.coverage_of(slot);
        let mut depth = self
            .states
            .get(slot as usize)
            .and_then(|c| c.tree.folded_depth())
            .unwrap_or(0);
        let short_of_span = match needed {
            Some(d) => depth < d as u64,
            None => false,
        };
        // Retention that cut into the window is missing evidence this key may have had, and
        // replay cannot see it: leave the carrier vouching only for the retained range, which
        // fails the caller's interval test and sends the question to the walk — where
        // posture's `Truncated` law fires. Answering from initial state here would be the exact
        // wrong-`allow` G56 pins for the other posture.
        let cut_into_window = self
            .window_floor(store)
            .map_or(false, |f| first > f.max(0));
        if self.window_armed() {
            // Inheriting a carrier folded from pre-window events would answer the count-window
            // semantics under a window declaration. Drop it: the fold below re-derives the state
            // from inside the window, and that is a complete derivation for this posture.
            self.states[slot as usize] = state::build_state_bounded(
                &self.tail,
                self.horizon,
                true,
                self.queue_slots,
                self.window_repr,
                self.tags_armed(),
            );
            rep.bounded_rebuilds += 1;
            upper = -1;
            depth = 0;
        }
        if raw_from <= raw_through
            && upper >= newest
            && short_of_span
            && self.covered_from_of(slot) > first
        {
            // The carrier is caught up with the newest event, still holds fewer of this key's
            // own events than its declared span can read, and has never considered
            // positions below its covered edge. Appending those older feeds would splice
            // hole into the rings, so drop this key's carrier and build it again inside
            // bounded range. Priced, not hidden: `Report::bounded_rebuilds`.
            self.states[slot as usize] = state::build_state_bounded(
                &self.tail,
                self.horizon,
                true,
                self.queue_slots,
                self.window_repr,
                self.tags_armed(),
            );
            rep.bounded_rebuilds += 1;
            upper = -1;
            depth = 0;
        }
        // ---- phase 1: the right-to-left probe, bounded by the declared span AND the floor ----
        // Entries at or below `upper` are already considered for this key, so the probe stops
        // there: re-walking covered ground buys nothing and re-folding it would double-count.
        let probe_floor = if upper >= newest {
            // nothing pending above the covered interval except the older stretch
            0
        } else {
            (upper + 1 - first).max(0).min(entries.len() as i64) as usize
        };
        // The absolute floor: `max(store.first_pos(), window_floor)`, in entry-index space
        // (`win_start_idx` is 0 when the rule declares no window posture, so this clamp is a
        // no-op for the whole-history posture). It was applied only under a **position** window
        // (`key_window > 0`), so a `within(T)` rule - whose window is the time axis and whose
        // `key_window` is 0 - walked to the bottom of the retained store on every first touch:
        // measured 1 024 / 4 096 / 16 384 `rebuild_events` per cold ask at those store sizes,
        // identical for `within(8)` and `within(4096)` (gate
        // `tests/fault_cold_build_span`). The same floor the decide path asks about
        // (`window_floor` is the one arithmetic `apply_window` uses), and the same one the cold
        // tier already clamps itself to, so the two keyed tiers cannot disagree.
        let probe_floor = probe_floor.max(floor_clamp(self.key_window, win_start_idx));
        let mut start = probe_floor;
        let mut stopped_at_span = false;
        let mut probed = 0u64;
        // Phase 1 counts `probed` but does NOT charge the meter, and that is load-bearing, not an
        // oversight. A per-position charge was tried and broke three laws at once
        // G28(c) `repeated 200-step decisions never converged` (the probe re-charges the same
        // positions every call, because probe progress is not a persisted watermark, so coverage
        // never advances), G33 `no folds at all - the arm is vacuous` (the probe ate the budget
        // before phase 2 ran), and G42 `the churn rule answers differently across
        // KeyMaterialization x BuildDirection` (a budget-dependent refusal class, so two postures
        // stop agreeing). The probe is therefore priced by the DECLARED SPAN, which bounds this
        // loop (`probe_floor` >= the window floor) and is published through
        // `Report::rebuild_events`; billing it per position needs a per-slot probe watermark
        // (load-priced) first, and that is its own change, not a one-line charge.
        if let Some(d) = needed {
            let mut counted = depth;
            let mut i = entries.len();
            while i > probe_floor {
                i -= 1;
                probed += 1;
                if self.replay_feeds(plan, store.entry_ref(&entries[i]), arena) {
                    counted += 1;
                    if counted >= d as u64 {
                        // The span bound engaged: everything this rule can read is between
                        // here and the newest event (gate G33's non-vacuity counter).
                        start = i;
                        stopped_at_span = true;
                        break;
                    }
                }
            }
        }
        // ---- phase 2: fold the bounded range oldest -> newest, under the meter ----
        let mut considered = 0u64;
        let mut ran_out = false;
        let pending_floor = if upper >= newest {
            start
        } else {
            start.max((upper + 1 - first).max(0).min(entries.len() as i64) as usize)
        };
        // The same floor as the probe: the fold must not walk positions the probe refused to
        // examine, or the two phases disagree about the range this build considered.
        let pending_floor = pending_floor.max(floor_clamp(self.key_window, win_start_idx));
        let mut i = pending_floor;
        let n = entries.len();
        while i < n {
            let e = &entries[i];
            if (e.pos as i64) <= upper {
                // already folded by a commit pass or an earlier scan: skip, do not re-fold
                i += 1;
                continue;
            }
            considered += 1;
            if !self.replay_step(slot, plan, e, store.entry_ref(e), guards, arena, rep, steps) {
                ran_out = true;
                break;
            }
            i += 1;
        }
        // `rebuild_events` is the cost measure the design doc asks for: how many store
        // entries the rebuild touched. Under the span bound it is
        // the entries between the newest end and the probe's stop, not the whole store
        // (gate G33).
        self.rebuild_events += probed.max(considered);
        // ---- hot-ask attribution (H1) ----
        // Every position this scan **looked at**, charged or not: the right-to-left probes of
        // phase 1 plus the positions of the phase-2 fold pass. A position that turns out not to
        // feed this key is marked covered and costs no step, so this is the number that says
        // whether a keyed decide is walking foreign positions the step meter never bills. It is
        // a sum over both phases on purpose: a position examined twice by one build (once by the
        // probe, once by the fold) is looked at twice.
        rep.replay_positions_examined += probed + considered;
        self.note_hole_state(slot);
        self.note_slot_dirty(slot);
        // A scan that had to refuse a tuple copy cannot claim it considered everything: mark
        // table so every later decision about a non-resident key is a refusal, never an answer
        // from a carrier that missed an event (the class, gate G28). Unreachable for a policy
        // `admit` loaded — the load refuses when the copy cap would not hold a scan's tuples
        // and gate G43 asserts the counter stays 0 in every green arm.
        if arena.copies().refused() > refused_before {
            self.over_cap = true;
            self.keys_over_cap += 1;
        }
        if cut_into_window {
            // The carrier re-derived inside the window cannot vouch for the part of the window
            // retention took, so its honest edge is the retained floor — not the window floor.
            // That fails the caller's interval test, and the question falls to the walk, where
            // the posture's `Truncated` law answers. Claiming the window here would mint
            // wrong `allow` the posture exists to avoid.
            if let Some(c) = self.states.get_mut(slot as usize) {
                c.covered_from = first;
            }
        }
        if stopped_at_span {
            rep.bounded_builds += 1;
        } else {
            rep.full_builds += 1;
        }
        if probe_floor > 0 {
            // A tally, not a level: this build continued (or bounded) work an earlier call
            // started. `Report::scan_resumes` is the number that proves convergence came
            // resumed work rather than restarts (gate G28).
            rep.scan_resumes += 1;
        }
        !ran_out
    }

    /// Phase 1 of [`PartitionTable::replay_into`]: does this retained event feed the key being
    /// replayed? Probe only — no fold, no meter charge, exactly as before the change (a feeder probe
    /// costs a route-tuple compare; the meter charges folds). Reuses the arena's `route`/
    /// `want` buffers and the per-kind `want` cache, so the probe does not allocate either.
    fn replay_feeds(
        &self,
        plan: &PartitionPlan,
        ev: crate::value::EventRef<'_>,
        arena: &mut ReplayArena,
    ) -> bool {
        let kind_plan = match plan.kind_plan(ev.kind) {
            Some(kp) => kp,
            None => return false,
        };
        let mut owned: Option<Vec<Value>> = None;
        let a = &mut *arena;
        let route = match route_probe(
            plan,
            ev.kind,
            ev.fields,
            &mut a.route,
            &mut owned,
            &mut a.copies,
        ) {
            Some(r) => r,
            None => return false,
        };
        let mut owned_want: Option<Vec<Value>> = None;
        let cached = !fault_unbounded_arena() && a.want_kind == ev.kind;
        if !cached {
            key_route_probe(
                kind_plan,
                &a.coords,
                &mut a.want,
                &mut owned_want,
                &mut a.copies,
            );
            a.want_kind = ev.kind;
        }
        let want: &[Value] = match owned_want.as_ref() {
            Some(v) => &v[..],
            None => &a.want[..],
        };
        let feeds = key_cmp(route, want) == Ordering::Equal;
        settle_copy(&mut owned, &mut a.copies);
        settle_copy(&mut owned_want, &mut a.copies);
        feeds
    }

    /// Phase 2 of [`PartitionTable::replay_into`]: consider one entry, folding it when it
    /// feeds this key. `false` = the step meter ran out **before** this entry was folded, so
    /// the covered interval stops below it and the next scan re-examines it. An entry that is
    /// considered and found not to feed this key still extends the covered interval: "looked
    /// and ruled it out" is coverage, "did not look" is not.
    fn replay_step(
        &mut self,
        slot: u32,
        plan: &PartitionPlan,
        e: &crate::store::Entry,
        ev: crate::value::EventRef<'_>,
        guards: &[crate::guard::CompiledGuard],
        arena: &mut ReplayArena,
        rep: &mut crate::report::Report,
        steps: &mut crate::report::Steps,
    ) -> bool {
        let p = e.pos as i64;
        let kind_plan = match plan.kind_plan(ev.kind) {
            Some(kp) => kp,
            None => {
                if let Some(c) = self.states.get_mut(slot as usize) {
                    c.mark_covered(p);
                }
                self.note_hole_state(slot);
                self.note_slot_dirty(slot);
                return true;
            }
        };
        // The probe writes into the arena, or — under a cap too small for this rule, or under
        // `fault-unbounded-arena` — into a ledger-owned copy that is charged and then settled.
        let mut owned: Option<Vec<Value>> = None;
        let a = &mut *arena;
        let route = match route_probe(
            plan,
            ev.kind,
            ev.fields,
            &mut a.route,
            &mut owned,
            &mut a.copies,
        ) {
            Some(r) => r,
            None => {
                settle_copy(&mut owned, &mut a.copies);
                if let Some(c) = self.states.get_mut(slot as usize) {
                    c.mark_covered(p);
                }
                self.note_hole_state(slot);
                self.note_slot_dirty(slot);
                return true;
            }
        };
        // The key's own route tuple is per *kind* (`route_slots` is per kind), so it is
        // rebuilt only when the kind changes — the per-event `key_route` allocation the ledger
        // priced is what this removes. Under `fault-unbounded-arena` the cache is bypassed, so
        // the control restores the old shape exactly, allocations included.
        let mut owned_want: Option<Vec<Value>> = None;
        let cached = !fault_unbounded_arena() && a.want_kind == ev.kind;
        if !cached {
            key_route_probe(
                kind_plan,
                &a.coords,
                &mut a.want,
                &mut owned_want,
                &mut a.copies,
            );
            a.want_kind = ev.kind;
        }
        let want: &[Value] = match owned_want.as_ref() {
            Some(v) => &v[..],
            None => &a.want[..],
        };
        let matches = key_cmp(route, want) != Ordering::Equal;
        settle_copy(&mut owned, &mut a.copies);
        settle_copy(&mut owned_want, &mut a.copies);
        if matches {
            // Considered, and provably not this key's event: the interval may extend over it,
            // and it costs no fold.
            if let Some(c) = self.states.get_mut(slot as usize) {
                c.mark_covered(p);
            }
            self.note_hole_state(slot);
            self.note_slot_dirty(slot);
            return true;
        }
        // This one IS the key's own feed. Counted **before** the charge so an event the meter ran
        // out on is still attributed: it was examined, and the next call re-examines it.
        rep.replay_own_events += 1;
        if !steps.charge(1) {
            // Not considered: the interval stops below this event so a resume re-examines it.
            // Counted either way — this is the cost the gate prices.
            return false;
        }
        self.fold_into(
            slot,
            e.pos,
            ev,
            guards,
            &kind_plan.coord_of_field,
            rep,
            steps,
        );
        true
    }

    /// Drop every binding and rebuild every carrier from the rule's own tail (retention
    /// repair): no carrier survives a reset carrying events it has not seen — and no carrier
    /// survives it claiming coverage it does not have (every watermark goes back to `-1`).
    ///
    /// **The scope is the bound keys, not the declared key cap.** Every structure this touches has an
    /// entry per slot of `Caps::max_keys_per_rule`, and a table with 4 096 slots holding 1 resident
    /// key used to rebuild 4 096 carriers, clear 4 096 index cells, 4 096 `eager_slot` flags, 4 096
    /// `bind_scan` credits and a fresh 4 096-entry free list — on every retention tick, per rule.
    /// Measured before this change (`tickcost 1 1024 2048 0 4096`): 2 813 carrier slots revalidated
    /// per event for **1** live key; at 128 rules x 512 keys, 65 472 slots per event for 32 live keys
    /// (`carrier_slots_revalidated / keys_live = 2 046`), and the tick is a 47x cost multiplier on the
    /// same policy shape with no tick.
    ///
    /// The bound keys are exactly the slots that can hold anything worth repairing, and the live list
    /// (`self.live`, differentially gated against [`PartitionTable::keys_live_walk`] by G51) is the
    /// authoritative list of them. Everything else is already in the state the reset wants:
    ///
    /// * an **unbound** slot holds a pristine carrier by invariant (`Monitor::new` builds them, a reset
    ///   rebuilds the ones it retires, and `slots_for_route` only ever names bound slots), so rebuilding
    ///   a carrier for an unbound slot builds a second pristine carrier for nothing;
    /// * `free` is the complement of the live list, so pushing the retired slots back onto it restores
    ///   the whole list without rebuilding it (the allocation this used to do every tick, per rule);
    /// * the per-slot level memos (`lv_covers`, `lv_holed_slot`, `lv_failing_pos`, `lv_dirty_pos`) are
    ///   only read for live slots, and every slot that ever had level state is on the live list at the
    ///   moment the reset runs — so clearing the live slots leaves no stale level state behind, which is
    ///   the invariant the next generation's `note_hole_state` depends on;
    /// * the key-slot **index** loses exactly the entries that existed, one backward-shift removal per
    ///   bound key (the same `remove_slot` a rebind uses), instead of a whole-array clear and rebuild.
    ///
    /// Two mutation controls, both gated in `tests/fault_tick_carrier_reset_cost`:
    /// `fault-reset-walks-the-cap` restores the whole-cap walk (the cost, and the count, the finding is
    /// about); `fault-reset-skips-index-removal` keeps the lazy scope and drops the one index update
    /// path, which is the state the "counted and differential" claim exists to catch.
    pub fn reset(&mut self, t: &mut crate::report::ProbeTally) {
        self.routes.clear();
        // the postings describe the store this table routed, and `reset` says that store is no
        // longer the one it has read. Clear them, so an overflow key is refused until the retained
        // range is routed again rather than answered from positions retention removed.
        self.dir_clear();
        //  (Job 4): every retained coordinate and route block went with `routes` and `bound`,
        // so the maintained byte sums go back to zero rather than being re-walked.
        self.kt_coords = 0;
        self.kt_routes = 0;
        // Every retained tuple block went with `routes` and `bound`: retire the charges so
        // ledger keeps publishing residency rather than a running total (gate G43).
        self.copies.clear_live();
        self.routes_gen = self.routes_gen.wrapping_add(1);
        // No slot is bound any more, so no key-slot index entry may survive a reset. The shipping
        // path removes one entry per bound key; the control restores the whole-array rebuild.
        if FAULT_RESET_WALKS_THE_CAP {
            self.rebuild_slot_index();
        } else if !FAULT_RESET_SKIPS_INDEX_REMOVAL {
            for k in 0..self.live.len() {
                let s = self.live[k];
                let h = self.slot_hashes[s as usize];
                self.remove_slot(h, s, t);
            }
        }
        // the carriers were rebuilt and every retained tuple went away, so both byte memos
        // are stale.
        self.bytes_gen = self.bytes_gen.wrapping_add(1);
        self.shape_gen = self.shape_gen.wrapping_add(1);
        // The scope of the walk: bound keys in the shipping build, every slot of the declared cap
        // under the control. The control also rebuilds the free list whole, which is what the lazy
        // path replaces by pushing the retired slots back.
        let scope = if FAULT_RESET_WALKS_THE_CAP { self.key_cap } else { self.live.len() };
        if FAULT_RESET_WALKS_THE_CAP {
            self.free = (0..self.key_cap as u32).rev().collect();
        }
        // Hoisted: the loop borrows `states` mutably. This is the rebuild / reset path, and it is where
        // `within(T)` rule's carriers were coming back untagged after a retention cut.
        let armed = self.tags_armed();
        for k in 0..scope {
            let s = if FAULT_RESET_WALKS_THE_CAP { k } else { self.live[k] as usize };
            if self.eager_slot[s] {
                // The flag is per slot; the count is kept so the eager tier's level stays honest.
                self.eager_live = self.eager_live.saturating_sub(1);
                self.eager_slot[s] = false;
            }
            if !FAULT_RESET_WALKS_THE_CAP {
                // The slot stops being somebody's key and goes back to the free list. Its `bound`
                // entry is the other half of the same fact.
                self.free.push(s as u32);
            }
            self.bound[s] = None;
            self.states[s] = state::build_state_bounded(
                &self.tail,
                self.horizon,
                true,
                self.queue_slots,
                self.window_repr,
                armed,
            );
            self.bind_scan[s] = -1;
            // The slot is not resident, so its place in the live list goes and its level memos go
            // with it. The scratch sets are released, not dropped: their capacity is the declared bound.
            self.live_pos[s] = u32::MAX;
            self.lv_failing_pos[s] = u32::MAX;
            self.lv_dirty_pos[s] = u32::MAX;
            self.lv_covers[s] = 0;
            self.lv_holed_slot[s] = 0;
        }
        self.eager_live = 0;
        // The repair's own unit: one carrier repair per **bound key**, which is what the repair
        // actually did. `commit_store_scans` charges rules x retained store for the same event, which
        // is a different quantity; this is the number that moves with the resident population, and
        // `tests/fault_tick_carrier_reset_cost` requires it to equal the bound keys, not the cap.
        t.note_carrier_reset(scope as u64);
        self.live.clear();
        self.lv_failing.clear();
        self.lv_dirty.clear();
        self.lv_partial = 0;
        self.lv_holed = 0;
        self.lv_valid = false;
        self.scan_upto = -1;
        // A reset invalidates the probed run as well: nothing has been routed since, so no
        // later eager binding may claim coverage of the positions before it.
        self.scan_from = -1;
        self.mutation = self.mutation.wrapping_add(1);
        debug_assert_eq!(self.keys_live_walk(), 0, "reset left a bound key behind");
        debug_assert_eq!(self.slot_index_entries, 0, "reset left a key-slot index entry behind");
        debug_assert_eq!(self.free.len(), self.key_cap, "reset left the free list short");
    }

    /// Whether a retention cut may carry this rule's resident keys across it. Two conditions, and
    /// the second is not a performance guard:
    ///
    /// * expiry is carried by the carrier's own position tags ([`PartitionTable::window_resident_exact`]),
    ///   so a windowed read discards exactly the positions retention removes;
    /// * the table never went over its key cap. At cap the route stops being placed for the keys
    ///   that do not fit (`over_cap` is latched by the same branch that refuses an eager bind or a
    ///   route copy), so a bound carrier can fall behind the retained range while still looking
    ///   bound. `reset` cures that by destroying the carrier; a carry must not, so over cap the
    ///   carry is off and those keys keep lazy replay (`replay_into`) and the `Uncertified` laws.
    pub fn retention_may_keep_resident(&self) -> bool {
        if FAULT_RESIDENT_CARRY_OFF {
            return false;
        }
        self.window_resident_exact() && !self.over_cap
    }

    /// Retention repair for a rule whose carriers can **expire on their own position tags**
    /// ([`PartitionTable::window_resident_exact`]): keep every binding, every route block and
    /// every carrier, and move nothing. Only the state directory goes, exactly as in `reset`.
    ///
    /// What is NOT touched is the load-bearing part: the carrier's own honesty bookkeeping
    /// (`covered_from`, `covered_through`, and the `bind_scan` credit that `commit_into` checks a
    /// fold against) carries through **exactly as the last pass left it**. Inventing a floor there
    /// would fabricate coverage — a bound key stops receiving folds as soon as its route stops
    /// being placed, and a carrier frozen at an old position while the retained range slides under
    /// it must fail `covers`, not be credited for the range. Measured, and the reason this
    /// paragraph exists: an earlier version moved `covered_from` to the retained floor and
    /// re-based `bind_scan` under it, and on the published E7 trace that flipped one ask
    /// (`arm=T128 round=11 cand=c-hot-103`) from `deny` to `allow`.
    ///
    /// `reset` above is the general law, and it is what the untagged tails still need: a carrier
    /// that absorbed pre-window evidence cannot be read as if it had not, so it is thrown away
    /// and the next decide re-derives the key by walking the retained range (`replay_into`,
    /// metered). A **tag-exact** carrier is different by construction: every match it holds
    /// carries the store position of the own feed that set it (`WindowState::match_positions`,
    /// `WindowAggState::match_pos`), and a windowed read takes `floor` as an argument
    /// (`NodeState::accepted_at`) and drops every tag below it. Retention can only remove
    /// positions **below** the floor the same read is already filtering out, so nothing the
    /// dropped positions contributed can reach a verdict — which is the same license the resident
    /// read already has between retentions, extended across the cut.
    ///
    /// What is NOT kept is deliberate:
    /// * the state directory (`dir_clear`) — its postings name positions the store dropped, and
    ///   answering an absence from them is G56's class. `Monitor::rebuild` re-posts the retained
    ///   window right after, exactly as it does for a full reset, so absence is provable again at
    ///   the same price (O(min(W, retained)) postings, once per retention).
    /// * the scan watermark (`scan_upto` / `scan_from`), back to `-1` for the same reason as in
    ///   `reset`: nothing has been routed since the cut, so no later binding may claim the
    ///   positions before it.
    /// * the truncation law. `eval`'s resident-site check (`cut_reaches_the_lookback` + the fold quota) is
    ///   untouched, so a cut that reached **into** the window while the carrier holds fewer of
    ///   its own feeders than the declared quota still answers `Uncertified(Truncated)` — gate
    ///   G57's `retention_outside_the_window_is_not_a_truncation` and gate G56 stay the law here.
    ///
    /// The cost this moves: under `reset`, the first decide for each resident key after a
    /// retention re-binds a pristine carrier and re-walks the retained range — measured at
    /// 740-1,264 examined positions per ask at foreign density 240/2,400 (H1's table), every
    /// retention. Here the fold that keeps the carrier current is the one the commit pass already
    /// does (`commit_into`, `Report::key_commits`), paid per committed event in ingest, and the
    /// decide pays its one probe.
    pub fn reset_keep_resident(&mut self, t: &mut crate::report::ProbeTally) -> usize {
        debug_assert!(self.retention_may_keep_resident());
        self.dir_clear();
        // The kept population is the live list, which is the authoritative list of bound slots
        // (G51's differential is what makes that a fact rather than a hope), so the carry path does
        // not sweep the declared key cap to find out how many keys it is keeping.
        #[cfg(not(feature = "fault-reset-walks-the-cap"))]
        let kept = self.live.len();
        // The control counts the keys it is keeping by sweeping the declared cap, as it used to.
        #[cfg(feature = "fault-reset-walks-the-cap")]
        let kept = (0..self.key_cap).filter(|i| self.bound[*i].is_some()).count();
        // The maintained levels: same invalidation as `reset` (the memo is stale, the next
        // publish walks the live slots), but the live set survives because the bindings do.
        for i in 0..self.live.len() {
            let s = self.live[i] as usize;
            self.lv_failing_pos[s] = u32::MAX;
            self.lv_dirty_pos[s] = u32::MAX;
        }
        self.lv_failing.clear();
        self.lv_dirty.clear();
        self.lv_partial = 0;
        self.lv_holed = 0;
        // Only a live slot can hold level state: `lv_covers` / `lv_holed_slot` are written by
        // `note_hole_state` and `levels_passing` for slots on the live list, and a reset clears the
        // memos of every slot it retires. So the carry path — which retires nothing — clears the live
        // slots rather than sweeping the declared key cap.
        if FAULT_RESET_WALKS_THE_CAP {
            for c in self.lv_covers.iter_mut() {
                *c = 0;
            }
            for h in self.lv_holed_slot.iter_mut() {
                *h = 0;
            }
        } else {
            for k in 0..self.live.len() {
                let s = self.live[k] as usize;
                self.lv_covers[s] = 0;
                self.lv_holed_slot[s] = 0;
            }
        }
        for k in 0..self.live.len() {
            self.note_hole_state(self.live[k]);
        }
        // The carry path rebuilds no carrier and walks exactly the bound keys once. Counted in
        // slots, so "the repair went lazy per key" is a number rather than a comment — and the gate
        // requires this number to equal the resident keys x rules, not the declared key cap x rules.
        #[cfg(not(feature = "fault-reset-walks-the-cap"))]
        t.note_carrier_revalidated(kept as u64);
        // The control books the sweep it actually made: the whole declared cap, walked once to count
        // the bindings and once to re-validate them.
        #[cfg(feature = "fault-reset-walks-the-cap")]
        t.note_carrier_revalidated(self.key_cap as u64 + kept as u64);
        self.lv_valid = false;
        self.scan_upto = -1;
        self.scan_from = -1;
        self.mutation = self.mutation.wrapping_add(1);
        kept
    }

    /// The pristine carrier of a free slot, for an unbound-key verdict
    /// (`NodeState::accepted()` of a key with no events is a *certified* answer as long
    /// as the table never dropped a key — i.e. `!over_cap` — **and** the carrier's
    /// watermark says it considered the retained history, which is what checks).
    pub fn free_state(&self) -> Option<&NodeState> {
        self.free
            .last()
            .and_then(|s| self.states.get(*s as usize))
            .map(|c| &c.tree)
    }

    /// Enumerate bound keys: `(coords, slot)`, in table order.
    pub fn keys(&self) -> Vec<(&[Value], u32)> {
        let mut out = Vec::with_capacity(self.keys_live());
        for (i, b) in self.bound.iter().enumerate() {
            if let Some(k) = b {
                out.push((k.coords.as_slice(), i as u32));
            }
        }
        out
    }

    /// Threshold-bounded audit sweep over one key coordinate. Memory is `O(threshold)`,
    /// never `O(keys)`; `Coverage::complete` is false exactly when keys were refused.
    pub fn sweep_distinct(&self, coord: usize, threshold: usize) -> Coverage {
        let mut d = Distinct::new(threshold);
        for (coords, _) in self.keys() {
            if let Some(v) = coords.get(coord) {
                d.see(v);
            }
        }
        Coverage {
            keys_seen: d.count(),
            distinct_held: d.held(),
            threshold,
            keys_live: self.keys_live(),
            keys_over_cap: self.keys_over_cap,
            complete: !self.over_cap,
        }
    }
}

/// The mandatory coverage statement of an audit sweep:
/// sweep result is never a bare "no violations".
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Coverage {
    /// Distinct keys seen, saturating at `threshold + 1`.
    pub keys_seen: u64,
    /// Values the bounded set is holding: `<= threshold` always.
    pub distinct_held: usize,
    pub threshold: usize,
    pub keys_live: usize,
    pub keys_over_cap: u64,
    /// False when the table refused a key: then a "clean" sweep is
    /// `Uncertified(CoverageIncomplete)`, not a claim of cleanliness.
    pub complete: bool,
}

/// Count-to-`k+1` saturation: a distinct counter whose memory is bounded by
/// threshold the answer is asked.
#[derive(Clone, Debug)]
pub struct Distinct {
    threshold: usize,
    seen: Vec<Value>,
    count: u64,
}

impl Distinct {
    pub fn new(threshold: usize) -> Self {
        Self {
            threshold,
            seen: Vec::new(),
            count: 0,
        }
    }

    pub fn see(&mut self, v: &Value) {
        if self.count > self.threshold as u64 {
            return; // already saturated: the answer cannot change, so neither can the set
        }
        if self.seen.iter().any(|s| s == v) {
            return;
        }
        self.count += 1;
        if self.seen.len() < self.threshold {
            self.seen.push(v.clone());
        }
    }

    /// The saturating count: exact up to `threshold + 1`, then pinned there.
    pub fn count(&self) -> u64 {
        self.count
    }

    /// Values retained: never more than `threshold`, whatever the domain size.
    pub fn held(&self) -> usize {
        self.seen.len()
    }
}

/// The reused buffers one metered carrier build needs. They are **owned by
/// monitor** and sized from load-time numbers (`PartitionPlan::max_route_arity`, the rule's
/// key arity), so a first-touch replay scans the retained history without allocating per
/// event — the allocation the cost ledger priced at ~2 per replayed entry
///
/// publishes `arena_bytes` / `arena_reuses` / `arena_fallbacks`.
#[derive(Clone, Debug)]
pub struct ReplayArena {
    /// the feed tuple of the event currently being considered
    pub(crate) route: Vec<Value>,
    /// the route tuple the key being rebuilt is reachable by, for the kind in hand
    pub(crate) want: Vec<Value>,
    /// the key's own coordinates, copied out of the table so the scan borrows nothing
    pub(crate) coords: Vec<Value>,
    /// kind whose route tuple is currently cached in `want` (`u32::MAX` = nothing cached)
    pub(crate) want_kind: u32,
    /// The declared ceiling (`Caps::max_replay_arena_bytes`). Nothing in the arena grows past
    /// it; a build that needs more is refused or takes the published slow path.
    cap_bytes: usize,
    ///  (gate G43): the ledger for the tuples the slow paths hand out.** Before these
    /// were `Vec::with_capacity` calls charged only into a cumulative tally, and the arena's own
    /// buffers grew past `cap_bytes` unchecked. Now every tuple is either a capped arena buffer
    /// ([`ReplayArena::want_buf`] and friends) or a copy taken here, against
    /// `Caps::max_route_copy_bytes`, with its bytes retired on release so `peak` is residency.
    /// `pub(crate)` so the decide paths charge a probe the same way the replay paths do.
    pub(crate) copies: CopyLedger,
    /// Times a buffer of this arena grew (the arena's own allocations: at most three per monitor,
    /// and `needed_bytes` predicts their total). Published as `Report::arena_buffer_grows`.
    buffer_grows: u64,
    /// What the loaded rules need, in bytes, computed at `Monitor::new`.
    needed_bytes: usize,
    /// Set by `reserve`: false when the needed buffers would not fit the cap.
    fit: bool,
}

impl ReplayArena {
    pub fn new(cap_bytes: usize, copy_cap: usize) -> Self {
        Self {
            route: Vec::new(),
            want: Vec::new(),
            coords: Vec::new(),
            want_kind: u32::MAX,
            cap_bytes,
            copies: CopyLedger::new(copy_cap),
            buffer_grows: 0,
            needed_bytes: 0,
            fit: true,
        }
    }

    /// Reserve for the widest feed tuple and the widest key tuple any loaded rule needs.
    /// **Returns false when that reservation would exceed the declared cap**, leaving
    /// buffers empty; each caller then takes its published route. `Monitor::commit` takes
    /// metered slow path (allocate per probe, counted by `Report::arena_fallbacks`); a metered
    /// decide-time build **refuses** instead, because a keyed build that cannot hold its own
    /// route tuple would leave a carrier that missed events — the shipped class that gate
    /// G28 keeps dead. This is the "cap set absurdly low" arm of gate G32.
    pub fn reserve(&mut self, route_arity: usize, coord_arity: usize) -> bool {
        let per = core::mem::size_of::<Value>();
        self.needed_bytes = (route_arity * 2 + coord_arity) * per;
        if self.needed_bytes > self.cap_bytes {
            self.route = Vec::new();
            self.want = Vec::new();
            self.coords = Vec::new();
            self.want_kind = u32::MAX;
            self.fit = false;
            return false;
        }
        // `reserve_exact`, deliberately: `Vec::reserve` rounds a small-element buffer up to 128
        // bytes (4 slots of a 32-byte `Value` for a 2-slot request), so the arena would retain
        // 384 B for plans that declare 192 B. Measured-from-capacity accounting is only honest if
        // the capacity is the number the reservation asked for — `needed_bytes` is
        // prediction, `bytes()` is the measurement, and gate G43 requires them equal.
        if route_arity > 0 {
            self.route.reserve_exact(route_arity);
            self.want.reserve_exact(route_arity);
            self.buffer_grows += 2;
        }
        if coord_arity > 0 {
            self.coords.reserve_exact(coord_arity);
            self.buffer_grows += 1;
        }
        self.want_kind = u32::MAX;
        self.fit = true;
        true
    }

    // ----: the buffers are hard-capped ----
    //
    // The gap G43 closes: `reserve` refusing to size these buffers used to be the end of
    // cap's authority — the decide path then wrote a route tuple into `want` and grew it anyway,
    // so an 8 B cap retained 256 B. A caller now has to *ask* for a buffer, and asking is what
    // enforces the ceiling: `None` means the cap would be crossed, and the caller refuses (
    // metered build) or marks the table over-cap (a commit), which is the G32 posture.

    /// Would growing `buf` to `arity` values cross the declared arena cap?
    fn growth_fits(&self, buf: &Vec<Value>, arity: usize) -> bool {
        let extra = arity.saturating_sub(buf.capacity());
        self.bytes() + tuple_block_bytes(extra) <= self.cap_bytes
    }

    /// The `want` (key route tuple) buffer sized to `arity`, or `None` when sizing it would
    /// cross `Caps::max_replay_arena_bytes`.
    pub fn want_buf(&mut self, arity: usize) -> Option<&mut Vec<Value>> {
        if !self.growth_fits(&self.want, arity) {
            return None;
        }
        if arity > self.want.capacity() {
            self.want.reserve_exact(arity);
            self.buffer_grows += 1;
        }
        Some(&mut self.want)
    }

    /// The `route` (feed tuple) buffer sized to `arity`, or `None` (see [`ReplayArena::want_buf`]).
    pub fn route_buf(&mut self, arity: usize) -> Option<&mut Vec<Value>> {
        if !self.growth_fits(&self.route, arity) {
            return None;
        }
        if arity > self.route.capacity() {
            self.route.reserve_exact(arity);
            self.buffer_grows += 1;
        }
        Some(&mut self.route)
    }

    /// The `coords` (pinned key) buffer sized to `arity`, or `None` (
    /// [`ReplayArena::want_buf`]).
    pub fn coords_buf(&mut self, arity: usize) -> Option<&mut Vec<Value>> {
        if !self.growth_fits(&self.coords, arity) {
            return None;
        }
        if arity > self.coords.capacity() {
            self.coords.reserve_exact(arity);
            self.buffer_grows += 1;
        }
        Some(&mut self.coords)
    }

    /// Can the counted slow path hold `n` simultaneous tuples of `arity` values inside
    /// `Caps::max_route_copy_bytes`? Checked **before** a scan starts, so a probe inside
    /// scan never has to fail.
    pub fn slow_path_fits(&self, n: usize, arity: usize) -> bool {
        self.copies.live() + n * tuple_block_bytes(arity) <= self.copies.cap()
    }

    /// A copy the caller holds for the length of one probe, charged to the arena's ledger.
    pub fn take_copy(&mut self, arity: usize) -> Option<Vec<Value>> {
        self.copies.take(arity)
    }

    /// Retire a copy the arena handed out (its bytes stop being residency).
    pub fn release_copy(&mut self, capacity: usize) {
        self.copies.release(capacity);
    }

    /// The arena's tuple ledger (published counters; gate G43).
    pub fn copies(&self) -> &CopyLedger {
        &self.copies
    }

    /// How many times the arena's own buffers were grown (`needed_bytes` predicts the bytes;
    /// the counter makes the prediction checkable).
    pub fn buffer_grows(&self) -> u64 {
        self.buffer_grows
    }

    /// Do the arena buffers exist for the tuples the loaded rules need? `false` after
    /// reservation that did not fit the cap.
    pub fn fits(&self) -> bool {
        self.fit && self.route.capacity() > 0
    }

    /// The declared ceiling, in bytes (`Caps::max_replay_arena_bytes`).
    pub fn cap_bytes(&self) -> usize {
        self.cap_bytes
    }

    /// What the loaded rules need, in bytes — computed at `Monitor::new`, before any event
    /// is seen, so the cap is checked against a number rather than against a surprise.
    pub fn needed_bytes(&self) -> usize {
        self.needed_bytes
    }

    /// Bytes **reserved** by the arena buffers (measured from capacities, the way
    /// `key_table_bytes` is). Gate G32 asserts this stays at or below `cap_bytes` under
    /// 2^16 first-touch sweep.
    pub fn bytes(&self) -> usize {
        (self.route.capacity() + self.want.capacity() + self.coords.capacity())
            * core::mem::size_of::<Value>()
    }

    pub fn coords(&self) -> &[Value] {
        &self.coords
    }

    /// The kind whose route tuple is currently cached in `want`.
    pub fn want_kind(&self) -> u32 {
        self.want_kind
    }
}

///  mutation control (`--features fault-tuple-routing`): the commit pass stops using
/// flat route index and goes back to the earlier shape — materialize a feed tuple per
/// (event, partitioned rule) and binary-search the sorted route table with it. Nothing else
/// moves: the same keys are fed, the same folds happen, no verdict changes, which is exactly
/// why gate G42 can use it as the control that proves its commit ceiling is a measurement.
pub fn route_index_disabled() -> bool {
    cfg!(feature = "fault-tuple-routing")
}

/// Does the stored route tuple equal the feed tuple of this event, coordinate by coordinate,
/// without copying anything? This is the confirmation half
/// [`PartitionTable::route_lookup_fields`] and it must agree with `key_cmp(a, b) == Equal`
/// see the note there. Positional: `route_into` builds `route[j] = fields[feed[j]]`, so
/// comparison walks `j`, not the field index.
fn route_eq_fields(stored: &[Value], fields: &[Value], feed: &[u8]) -> bool {
    stored.len() == feed.len()
        && feed
            .iter()
            .enumerate()
            .all(|(j, f)| stored[j] == fields[*f as usize])
}

/// The feed-tuple analogue of `eval`'s `uninterned_coord`, applied **in place** to the event's
/// own field vector (: no tuple is built to ask it). Only reachable for a kind whose
/// declared feed fields can carry text — `KindPlan::feed_can_be_uninterned` is the load-time
/// fact that skips it elsewhere.
pub fn feed_has_uninterned(fields: &[Value], feed: &[u8]) -> Option<usize> {
    feed.iter()
        .position(|f| matches!(fields[*f as usize], Value::UninternedText(_)))
}

///  mutation control (`--features fault-unbounded-arena`): the metered build paths stop
/// using the bounded arena and allocate a fresh tuple per probed event again — the earlier
/// shape, i.e. ~2 allocations per replayed store entry. Off by
/// default; gate G32 goes red under it, which is the proof that the arena — not the fixture
/// is what bounds first-touch allocation.
pub fn fault_unbounded_arena() -> bool {
    cfg!(feature = "fault-unbounded-arena")
}

/// How much of the window floor a keyed build's scan floors itself at.
///
/// The floor is `max(store.first_pos(), window_floor)` in entry-index space, and it applies in both
/// window postures: a `within(T)` rule cannot read below its time floor any more than a
/// position-windowed rule can read below its position floor. `win_start_idx` is already 0 when the
/// rule declares no window at all, so the whole-history posture keeps its walk.
#[cfg(not(feature = "fault-cold-floor-unclamped"))]
fn floor_clamp(_key_window: usize, floor_idx: usize) -> usize {
    floor_idx
}

/// Mutation control: the clamp is applied only under a **position** window (`key_window > 0`), which
/// is the shipped defect - a `within(T)` rule's first touch walks the whole retained store again.
/// Gate `tests/fault_cold_build_span` goes red under it.
#[cfg(feature = "fault-cold-floor-unclamped")]
fn floor_clamp(key_window: usize, floor_idx: usize) -> usize {
    if key_window > 0 {
        floor_idx
    } else {
        0
    }
}

/// One feed-tuple probe: the tuple lands in the arena when the arena has a buffer for it,
/// in a **ledger-owned** allocation (`owned`, held alive for the length of the probe) when it
/// does not — the published slow path, or the `fault-unbounded-arena` control. The bytes are
/// charged to [`CopyLedger`] (cumulative *and* peak), so the tally
/// `Report::arena_free_bytes` cannot be misread as residency and the cap
/// `Caps::max_route_copy_bytes` actually bounds the tuple. The caller must hand the buffer back
/// with [`ReplayArena::release_copy`] (or the table's own ledger, for a retained tuple) when
/// probe is over.
pub fn route_probe<'a>(
    plan: &PartitionPlan,
    kind: u32,
    fields: &[Value],
    arena: &'a mut Vec<Value>,
    owned: &'a mut Option<Vec<Value>>,
    copies: &mut CopyLedger,
) -> Option<&'a [Value]> {
    if fault_unbounded_arena() || arena.capacity() == 0 {
        let kp = plan.kind_plan(kind)?;
        let mut v: Vec<Value> = copies.take(kp.feed.len())?;
        for f in kp.feed.iter() {
            v.push(fields[*f as usize].clone());
        }
        collapse_in_place(&mut v);
        *owned = Some(v);
        return Some(match owned.as_ref() {
            Some(v) => &v[..],
            None => &[],
        });
    }
    plan.route_into(kind, fields, arena)
}

/// As [`route_probe`], for the route tuple a key is reachable.
pub fn key_route_probe<'a>(
    kp: &KindPlan,
    coords: &[Value],
    arena: &'a mut Vec<Value>,
    owned: &'a mut Option<Vec<Value>>,
    copies: &mut CopyLedger,
) -> &'a [Value] {
    if fault_unbounded_arena() || arena.capacity() == 0 {
        let mut v: Vec<Value> = match copies.take(kp.route_slots.len()) {
            Some(v) => v,
            None => return &[],
        };
        for s in kp.route_slots.iter() {
            v.push(coords[*s as usize].clone());
        }
        collapse_in_place(&mut v);
        *owned = Some(v);
        return match owned.as_ref() {
            Some(v) => &v[..],
            None => &[],
        };
    }
    PartitionPlan::key_route_into(kp, coords, arena)
}

/// Retire a probe's ledger-owned copy. Every probe that took one must settle it — an unsettled
/// copy turns `Report::arena_free_peak` into a tally, which is the misreading named.
pub fn settle_copy(owned: &mut Option<Vec<Value>>, copies: &mut CopyLedger) {
    if let Some(v) = owned.take() {
        copies.release(v.capacity());
    }
}

/// the rest of the key. `(who:0, where:0)` and `(who:0, where:1)` then share one carrier.
/// Arity is preserved (a truncated key would trip an index invariant and panic instead
/// answering wrongly, and the point of this control is the wrong answer, not the crash).
/// Applied to the key **and** to the feed tuple, so the collapsed key is still fed. Off by
/// default; gate G22 shows the red run.
/// The in-place form of [`fault_collapse`], for tuples built into a reused buffer.
fn collapse_in_place(tuple: &mut Vec<Value>) {
    if cfg!(feature = "fault-key-collision") && tuple.len() > 1 {
        let first = tuple[0].clone();
        for slot in tuple.iter_mut() {
            *slot = first.clone();
        }
    }
}

fn fault_collapse(coords: Vec<Value>) -> Vec<Value> {
    if cfg!(feature = "fault-key-collision") && coords.len() > 1 {
        let first = coords[0].clone();
        return coords.iter().map(|_| first.clone()).collect();
    }
    coords
}

/// G24 mutation control: on key-cap overflow, evict a resident key and keep answering.
/// Off by default; gate G24 shows the red run.
fn fault_key_truncate() -> Option<u32> {
    if cfg!(feature = "fault-key-truncate") {
        Some(0)
    } else {
        None
    }
}
