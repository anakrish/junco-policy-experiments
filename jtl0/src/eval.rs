// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Decision kernel: `decide(rule, history, candidate) -> Verdict`.
//!
//! Verdict shape: a verdict is either
//! a *computed* Allow / Deny with a reason and position witnesses, or `Uncertified` with
//! the *why*. There is no path from `decide` to a structure that can grow, and no path
//! from `decide` to an interner or a rebuild.
//!
//! Polarity is a **mode**, and the duality law is one line
//! ([`admit::Mode::violated_by`]): `Require` denies on non-membership, `Forbid` denies
//! on membership. That is what makes `Forbid: t` ≡ `Require: ~t` a law of this kernel
//! rather than a convention (gate G7).
//!
//! Two entry points, one semantics
//! * [`decide`] — cold: builds the state and replays the retained history under a step
//!   meter. Used by the differential corpus and by callers with no warm state.
//! * [`Monitor`] — warm: one maintained state per rule, updated at commit, read in O(1)
//!   at decision time. Retention marks it dirty; [`Monitor::rebuild`] is the explicit,
//!   metered repair.

use crate::admit::{CompiledRule, LoadedPolicy, Mode};
use crate::partition::{self, PartitionPlan, PartitionTable};
use crate::report::{Report, Steps};
use crate::state::{self, Carrier, NodeState};
use crate::store::Store;
use crate::value::{render_event_into, Event, Value};
use alloc::format;
use alloc::sync::Arc;
use alloc::string::{String, ToString};
use alloc::vec::Vec;
use core::fmt;

/// Why a decision could not be made certifiably. Distinct from a verdict: an
/// `Uncertified` answer never claims the rule held or failed.
///
/// One class per failure mode (gate G18): the class is what a caller branches on, so
/// two different causes must not share a class. Before, asking for a rule
/// loader had refused came back `HorizonExceeded`, which blames the store's history for
/// a decision the loader already made.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UncertifiedWhy {
    /// Events the rule needs are no longer retained (retention truncated them).
    Truncated,
    /// The store cannot physically hold the history the rule needs.
    HorizonExceeded,
    /// The step meter ran out. Reported as exhaustion, never laundered into a deny.
    BudgetExhausted,
    /// The rule id names no loaded rule: it was refused at load or never declared. No
    /// carrier exists for it, so no verdict is derivable at any budget, and no history
    /// is too short — there is nothing to look.
    RuleNotLoaded,
    /// Tier 1.5: the decision asked about a key that is not resident and the rule's key
    /// table is at `MAX_KEYS`, so that key was **refused** rather than evicted. Any other
    /// answer would come from a carrier that missed events (gate G24: silent truncation
    /// is the bug, this class is the cure).
    KeyCapExceeded,
    ///  ( /, ruling rule 3): a partitioned rule was handed a key value the intern
    /// pool would not admit, so it has no canonical identity. Key identity in `partition`
    /// **is** interned identity (`key_cmp` orders `Symbol` ids, and feed-tuple routing
    /// compares them), so answering anyway — bind it, route on a tuple nothing can match, or
    /// replay a carrier that missed an event — is the under-deny class `KeyRefScope` and gate
    /// G24 refuse. A refusal, not a degraded answer: the caller raises the intern caps or
    /// interns the value.
    ValueNotInterned,
    /// a metered carrier build was asked for and the **replay arena** could not hold
    /// the tuples that build needs (`Caps::max_replay_arena_bytes` smaller than the rule's
    /// declared feed / key arities). The engine refuses rather than allocate its way past
    /// published cap, and refuses rather than answer from a carrier that missed events
    /// (the shipped class gate G28 keeps dead): the watermark stays where it was, so
    /// caller raising the cap gets the same answer a sufficient cap would have given.
    ReplayArenaFull,
    /// ** text identity is `(id, table)`, and this question would have compared values from two
    /// different tables.** Every `TextIntern` mints ids from 0, so id 0 in one pool and id 0 in another
    /// are different spellings; answering across tables is what produced a measured false `Deny` on an
    /// `alice`-only trace against a `who == "bob"` rule, and the `partitioned by: who` variant counting
    /// "4 matches" out of another subject's carrier state. Refused rather than answered, because both
    /// wrong answers are reachable from it: the false deny when an id collides with a literal it should
    /// not match, and the false allow when a rule's real literals stop matching because the store's
    /// values were re-minted (a policy reload, or per-worker event construction).
    TextTableIdentity,
    /// ** this monitor's cached carriers were built from a different `Store` than the one it is being
    /// asked about.** A `Monitor` holds derived state — windows, counters, key tables — keyed by
    /// **rule index**, with no store in the key, so re-pointing one monitor at a second store answers
    /// from the first store's history. A measured case had a `forbid` rule denying on store B, which was
    /// **empty**, because the monitor had been committed against store A; a fresh monitor gave the
    /// correct `Allow`. Nothing refused, nothing was published, and no counter moved.
    ///
    /// `Store::revision` cannot carry this: it restarts at 0, so a brand-new store can look exactly like
    /// a store the monitor already read, and two stores can share every revision value. Identity is
    /// [`Store::store_id`](crate::store::Store::store_id), minted at construction; the revision stays
    /// what it always was — how far one store's history has moved.
    StoreIdentity,
}

/// Positions the denying evaluation is justified.
///
/// `positions` are **absolute store positions** (`store.rs`: positions never renumber on
/// retention), so `epoch` and `first_retained` travel with them: a reader of a log entry
/// can tell which history the positions were counted against and what retention has
/// already removed. How each carrier chooses its positions is documented on
/// [`state::NodeState::witnesses`]; gate G19 checks that every denial in the corpus
/// names at least one position, that each one is inside the retained history, and that
/// each one lies within the rule's own declared lookback.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Witness {
    pub rule_id: String,
    pub positions: Vec<u32>,
    /// True when the witness buffer was full and positions were dropped (the reserve
    /// caps it; see `state::witness_cap`).
    pub overflow: bool,
    /// Absolute position of the newest event the carriers had reached — the point
    /// rule was read at, and the fallback position when the denial is a non-match.
    pub read_point: i64,
    /// `Store::revision()` at decision time: the epoch these positions were counted.
    pub epoch: u64,
    /// `Store::first_pos()`: the oldest position still retained.
    pub first_retained: u64,
    /// **A contract, not a hint.** Positions the carriers named that this payload does not carry,
    /// because `Caps::max_denial_payload_bytes` ended the list at its newest `positions.len()`
    /// entries. `0` means the payload is **complete**: `bytes()` is the whole content the walk
    /// built, and the `reason` carries no `; ceiling:` marker. Any value above `0` means the
    /// payload was cut, and the marker in `reason` is the machine-readable accounting of what came
    /// out — `"; ceiling: {N} of {M} positions and {R} reason bytes elided under {C} B; content
    /// digest {16 hex}"`, where `N == positions_elided`, `M == positions.len() + N`, `C` is the
    /// ceiling as enforced, and the digest is a fold over the whole content (both rule ids, the
    /// complete reason text, every named position). The run-level totals are on
    /// `Report::denial_payload_content_true_bytes` / `_max` and `Report::payload_oversize`.
    ///
    /// This field is a `u32` sitting in `Witness`'s existing padding: an inline
    /// `Option<struct>` of the same five numbers costs 48 B per payload, 816 B across the 17 rule
    /// slots of gate G45's worst grid cell, and that gate's margin at the cell is 168 B. So the
    /// per-payload truth lives in text the caller reads anyway, and only this number is a field.
    pub positions_elided: u32,
}

/// Everything a denial says, built into **reused buffers**.
///
/// The cost ledger priced a denial at **+590 ns and +21 allocations** over an allow
///  ): a `String` reason built by `format!`, a rendered
/// candidate, a `String` per justification piece, two `rule_id` clones and a `Vec` of witness
/// positions. Witnesses and reasons are mandatory — a denial must not look cheap by hiding its
/// evidence — so the allocation diet **built the same bytes into a reused buffer** rather than
/// fewer of them, and the horizon-sized growth of that content is bounded out loud instead. Each
/// rule slot owns one
/// payload buffer (`Slot::payload`), reserved empty at `Monitor::new` and filled in place on
/// every denial; `Denial` hands it over by shared handle.
///
/// One honest escape hatch, counted in `Report::payload_fallbacks`: a caller that still holds
/// the previous verdict from this slot cannot have its payload rewritten under it, so a fresh
/// buffer is allocated.
///
/// The content a caller is handed is bounded by [`Caps::max_denial_payload_bytes`], which is the
/// ceiling **the cap's name claims**: when it bites, [`Witness::positions_elided`] says so as a
/// number and the `reason` says so as text. Naming the elision is not the same crime as hiding it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct DenialPayload {
    pub rule_id: String,
    /// Human-readable, computed from the rule's own numbers.
    pub reason: String,
    pub witness: Witness,
}

/// Worst-case bytes of the elision marker [`cap_payload`] appends to a truncated payload. The
/// four numbers it prints are each at most 20 digits (`usize`) and the digest is 16 hex.
pub const PAYLOAD_MARKER_BOUND: usize = 192;

impl DenialPayload {
    fn blank() -> Self {
        Self {
            rule_id: String::new(),
            reason: String::new(),
            witness: Witness {
                rule_id: String::new(),
                positions: Vec::new(),
                overflow: false,
                read_point: -1,
                epoch: 0,
                first_retained: 0,
                positions_elided: 0,
            },
        }
    }

    /// Empty the buffers **keeping their capacity**: this is the reuse.
    fn reset(&mut self) {
        self.rule_id.clear();
        self.reason.clear();
        self.witness.rule_id.clear();
        self.witness.positions.clear();
        self.witness.overflow = false;
        self.witness.read_point = -1;
        self.witness.epoch = 0;
        self.witness.first_retained = 0;
        self.witness.positions_elided = 0;
    }

    /// Bytes of content the denial carries. `Caps::max_denial_payload_bytes` bounds **this**
    /// number for every payload a caller is handed; when the built content was larger,
    /// [`DenialPayload::truncation`] carries the true total and the digest.
    pub fn bytes(&self) -> usize {
        self.rule_id.len()
            + self.witness.rule_id.len()
            + self.reason.len()
            + self.witness.positions.len() * core::mem::size_of::<u32>()
    }
}

/// The denial verdict: a shared handle on the payload buffer. Field access is
/// unchanged — `Denial` derefs to its payload, so `d.rule_id`, `d.reason`
/// `d.witness.positions` read exactly as they did when the fields were inline.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Denial {
    payload: Arc<DenialPayload>,
    /// Mode as the author wrote it (rendered to the author).
    pub author_mode: Mode,
    /// Mode after law L1.
    pub compiled_mode: Mode,
}

impl Denial {
    /// The payload buffer this denial was built into.
    pub fn payload(&self) -> &DenialPayload {
        &self.payload
    }
}

impl core::ops::Deref for Denial {
    type Target = DenialPayload;
    fn deref(&self) -> &DenialPayload {
        &self.payload
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Uncertification {
    pub rule_id: String,
    pub why: UncertifiedWhy,
    pub note: String,
    /// What was measured, with units, when the reason has a number behind it (G18).
    /// Empty only when the reason genuinely has no number.
    pub measured: String,
    /// The bound that binds, named. Empty only when nothing binds.
    pub cap: String,
}

/// Constructor for the common case: a measured quantity that exceeded a named cap.
/// 3' /.6 (G60): place the window, or refuse the decision.** The two non-span answers are not
/// facts about the key - they are facts about what the store can no longer show - so the only honest
/// output is `Uncertified(Truncated)` with the reason, and a counter, so a caller can tell "the window
/// was empty" from "the window could not be placed".
/// **(c1) a keyed absence needs the window it ranges over to be attestable.** A `within(T)` keyed rule
/// that finds nothing can only mean "nothing in `[now - T, now]`" if the store can show that nothing inside
/// that window was ever discarded. Its floor is computed from the retained store, which cannot tell "nothing
/// older is in the window" from "in-window evidence was discarded" — so the store's attestation
/// ([`Store::intact_window`, one comparison]) is what licenses the absence. It is checked on the **negative**
/// answer only: a denial already proved by this key's retained witnesses is settled and needs nothing about
/// what was discarded (the witness-monotone law, `PartitionTable::witness_lo`). Gate
/// `tests/g63_hot_ask_constant_work` is the control that keeps that distinction: 212 of its asks are denials
/// proved from retained evidence, and refusing them for a cut the witnesses outlived would be #16 in reverse.
fn unattested_keyed_absence(
    rule: &CompiledRule,
    table: &partition::PartitionTable,
    store: &Store,
    now: i64,
    rep: &mut Report,
) -> Option<Uncertification> {
    let t = match table.declared_time_window() {
        Some(t) => t,
        None => return None,
    };
    if store.intact_window(now) >= t {
        return None;
    }
    rep.window_fail_closed += 1;
    Some(uncert_over(
        &rule.id,
        UncertifiedWhy::Truncated,
        "this keyed rule declares `within(T)` and answered from an absence, but the window that absence \
         ranges over is not attestable: its floor was computed from the retained store, which cannot tell \
         \"nothing older is inside the window\" from \"in-window evidence was discarded\". The store \
         attests that difference with the newest stamp any discard reached; a discard inside the window \
         forfeits it, and an absence read from the shorter range is a claim the state does not support."
            .to_string(),
        format!(
            "dropped = {} by retention, of which {} by window cut; newest discarded stamp = {}, intact \
             window at this ask = {}, declared extent = {}",
            store.dropped(),
            store.time_dropped(),
            store.newest_discarded(),
            store.intact_window(now),
            t,
        ),
        "no discard inside the declared window".to_string(),
    ))
}

fn window_span(
    table: &partition::PartitionTable,
    req: RequiredSpan,
    store: &Store,
    now: i64,
    id: &str,
    rep: &mut Report,
) -> Result<RequiredSpan, Uncertification> {
    match table.apply_window(req, store, now) {
        partition::WindowAnswer::Span(s) => Ok(s),
        partition::WindowAnswer::UntimedStore => {
            rep.window_fail_closed += 1;
            Err(uncert_over(
                id,
                UncertifiedWhy::Truncated,
                "the rule declares `within(T)` but this store has no declared time basis, so no floor                  could be computed; answering from the retained history would be an under-deny"
                    .to_string(),
                "store.is_timed() = false".to_string(),
                "a declared TimeUnit and a timed stream".to_string(),
            ))
        }
        partition::WindowAnswer::CandidateUntimed => {
            rep.window_fail_closed += 1;
            Err(uncert_over(
                id,
                UncertifiedWhy::Truncated,
                "the rule declares `within(T)` but this candidate declares no timestamp, so \"now\" does                  not exist; treating the window as empty would be an allow built on the absence of a clock"
                    .to_string(),
                "candidate.time = UNDECLARED_TIME".to_string(),
                "Candidate::at(...) with a declared stamp".to_string(),
            ))
        }
        partition::WindowAnswer::CandidateBeforeEvidence => {
            rep.window_fail_closed += 1;
            rep.backdated_candidates += 1;
            Err(uncert_over(
                id,
                UncertifiedWhy::Truncated,
                "the candidate is stamped before the newest evidence this store has seen (committed or                  refused), so its window is measured against a mark that has already moved past it: an                  earlier capacity refusal inside that window would be invisible, and a threshold verdict                  from it is an under-deny (round 17, gate G60)".to_string(),
                format!(
                    "candidate stamp = {now}, evidence high-water = {}",
                    store.evidence_high_water().unwrap_or(0),
                ),
                "candidate.time >= Store::evidence_high_water()".to_string(),
            ))
        }
        partition::WindowAnswer::RefusedEvidence => {
            rep.window_fail_closed += 1;
            Err(uncert_over(
                id,
                UncertifiedWhy::Truncated,
                format!(
                    "the store refused an append for capacity at stamp {} and that stamp lies inside                      this rule's window, so the window's evidence is known-incomplete: a threshold                      verdict from a short count is a false allow (gate G59/G60)",
                    store.capacity_refused_time().unwrap_or(0),
                ),
                format!(
                    "capacity_refusals = {}, refused high-water = {}",
                    store.capacity_refusals(),
                    store.capacity_refused_time().unwrap_or(0),
                ),
                "no append may be refused inside a rule's window".to_string(),
            ))
        }
    }
}

fn uncert_over(
    id: &str,
    why: UncertifiedWhy,
    note: String,
    measured: impl Into<String>,
    cap: impl Into<String>,
) -> Uncertification {
    Uncertification {
        // The rule id is caller-chosen text and this struct is what an operator reads when the
        // engine declines to answer, so it enters escaped (audit injection). Ids the parser
        // produced are unchanged: the escape is the identity on them.
        rule_id: crate::render::escape_control(id),
        why,
        note,
        measured: measured.into(),
        cap: cap.into(),
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Verdict {
    Allow,
    Deny(Denial),
    Uncertified(Uncertification),
}

impl Verdict {
    pub fn is_deny(&self) -> bool {
        matches!(self, Verdict::Deny(_))
    }
    pub fn is_uncertified(&self) -> bool {
        matches!(self, Verdict::Uncertified(_))
    }
    /// Certified membership answer of the tail over the committed history, when
    /// verdict is certified. `Allow` from a `Forbid` rule means "not a member", from
    /// `Require` rule "a member" — so this is derived from the mode, never stored.
    pub fn membership(&self, mode: Mode) -> Option<bool> {
        match self {
            Verdict::Allow => Some(!mode.violated_by(true)),
            Verdict::Deny(_) => Some(mode.violated_by(true)),
            Verdict::Uncertified(_) => None,
        }
    }
}

impl fmt::Display for Verdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Verdict::Allow => write!(f, "allow"),
            Verdict::Deny(d) => write!(f, "deny({}: {})", d.rule_id, d.reason),
            Verdict::Uncertified(u) => {
                write!(f, "uncertified({:?}: {}", u.why, u.note)?;
                if !u.measured.is_empty() {
                    write!(f, " | measured {}", u.measured)?;
                }
                if !u.cap.is_empty() {
                    write!(f, " | cap {}", u.cap)?;
                }
                write!(f, ")")
            }
        }
    }
}

/// What a slot maintains: one carrier for one claim, or a capped table of carriers for
/// family of claims (Tier 1.5 `partition by …`).
#[derive(Clone, Debug)]
pub enum SlotBody {
    Plain(Carrier),
    Keys(PartitionTable),
}

/// A maintained state slot for one rule.
#[derive(Clone, Debug)]
pub struct Slot {
    pub body: SlotBody,
    /// this rule's **fold quota** (`CompiledRule::build_depth`), kept on the slot so
    /// published coverage level (`partial_carrier_keys`) can apply the interval rule without
    /// re-reading the policy. `None` = the rule's carriers are not suffix-local, so the only
    /// sound completion is "considered the whole retained store".
    pub build_depth: Option<usize>,
    /// Absolute position of the newest event this slot's **scan** has walked over
    /// (-1 = none). This is a scan cursor, not a completeness claim: the thing a verdict
    /// may rely on is the carrier's coverage watermark (`state::Carrier::covered_through`,
    /// per key for a partitioned slot). They agree for an unpartitioned slot, and they
    /// legitimately differ for a keyed one (one scan serves every key in the table).
    pub consumed_upto: i64,
    /// True when retained history no longer agrees with what was consumed
    /// (retention happened); the slot may not be trusted until rebuilt.
    ///
    /// **`dirty == false` does not mean "covers the span"** this slice: a metered build that
    /// ran out of budget leaves `dirty == false` and a short watermark. Only the watermark
    /// decides coverage; this field only says whether retention invalidated the carrier.
    pub dirty: bool,
    /// this slot's reused denial-payload buffers (see [`DenialPayload`]). Allocated
    /// empty at `Monitor::new`; a warm denial fills it in place unless a caller still holds
    /// the verdict built from it.
    payload: Arc<DenialPayload>,
}

/// Warm path: per-rule maintained state, updated at commit, read at decision time.
#[derive(Clone, Debug)]
pub struct Monitor {
    slots: Vec<Slot>,
    /// `Store::dropped()` observed at the last sync; a change means retention happened.
    dropped_seen: u64,
    revision_seen: u64,
    /// Newest store position this monitor has been shown (`required_through` of the last
    /// store it touched). The coverage counters are published against it, which is what
    /// makes `partial_carrier_keys` and `watermark_lag_max` readable from a report line.
    store_newest_seen: i64,
    /// Oldest **retained** store position of that store. A carrier whose covered
    /// interval reaches this position has considered everything the store holds, which is
    /// one case where the fold quota does not have to be met — and the lower edge of
    /// required span for a rule with no declared span to stop.
    store_first_seen: u64,
    /// the **monitor-owned replay arena** — the buffers the metered build paths
    /// write into: the feed tuple of the event in hand, the route tuple the key being rebuilt
    /// is reachable by, and that key's coordinates. Reserved at `Monitor::new` from load-time
    /// numbers (widest declared feed arity, widest key arity) and capped by
    /// `Caps::max_replay_arena_bytes`. This is what removes the per-(event, rule) `Vec`s
    /// cost ledger priced at ~2 allocations per replayed store entry and ~7.5 per keyed
    /// commit, and it is bounded:
    /// commit that cannot use it takes the counted slow path, and a decide-time build that
    /// cannot use it is refused (`UncertifiedWhy::ReplayArenaFull`, gate G32).
    arena: partition::ReplayArena,
    /// the key-materialization mode this monitor's tables were built with
    /// (`LoadedPolicy::key_materialization`), kept here so the published level
    /// (`Report::key_materialization_on_commit`) describes the running engine, not a policy that
    /// was loaded somewhere else.
    key_materialization: crate::admit::KeyMaterialization,
    /// the key-table byte ceiling this monitor's tables were admitted with
    /// (`LoadedPolicy::max_key_table_bytes`), kept here so the run report can say what the measured
    /// `key_table_bytes` was measured against, rather than leaving the ceiling on the load report
    /// only.
    max_key_table_bytes: usize,
    /// publishes in which some key table was measured holding more than `max_key_table_bytes`
    /// (a tally owned by the monitor, since it is the monitor that knows the declared ceiling).
    key_table_publishes_over_ceiling: u64,
    /// the largest key table this monitor has ever measured (a level: peak beside current, the
    /// same pairing the pool counters publish).
    key_table_peak: u64,
    /// The probe-walk and repair counters of this session, in one block owned here. They are not in
    /// `Schema` (a schema is policy identity, compared as such by G11 / G12 / G14) and not in
    /// `PartitionTable` (a table's footprint is what `admit::reserve` predicts and gate G45 measures
    /// against the published ledger, so a counter field there is a byte no formula charges). The
    /// walks take this block by borrow and this is where the levels accumulate.
    probe: crate::report::ProbeTally,
    /// ** The text-table latch**: the two tables that were found not to agree, set at the first
    /// `commit` that paired this policy with a store whose text values were minted by a different table
    /// than the policy's literals (or with a store holding values from two tables). Every later ask is
    /// `Uncertified(TextTableIdentity)` without re-deriving the fact.
    ///
    /// It is a **latch, not a load refusal**, and that is a fact about a signature rather than an
    /// oversight: `load(&Policy, &Caps, horizon)` has no store in scope, so the store↔policy half of
    /// text-table identity cannot be checked there. What `load` *can* see — one policy holding literals from
    /// two tables — it does refuse (`RefusalKind::MixedLiteralTextTables`). Latching at the monitor
    /// rather than recomputing per ask is the fail-closed choice: a later `commit` against a store that
    /// happens to match must not launder the mismatch this monitor was already shown.
    text_table_mismatch: Option<(u32, u32)>,
    /// **Which store this monitor's carriers were built from**
    /// ([`Store::store_id`](crate::store::Store::store_id)), or
    /// [`NO_STORE`](crate::store::NO_STORE) until it has been shown one. This is the missing half of the
    /// cache key: `slots` are indexed by rule, so without this token a monitor cannot tell "the store
    /// moved on" from "this is a different store".
    store_seen: u64,
    /// **The store-identity latch**: the two stores found not to agree. Set by the first `commit`,
    /// `rebuild` or ask that brings a store this monitor has never seen; every later surface refuses
    /// without re-deriving the fact. A later `commit` against the original store does **not** clear it —
    /// a monitor that has been shown two histories must not be laundered back into answering from
    /// whichever one it touched last.
    store_mismatch: Option<(u64, u64)>,
}

impl Monitor {
    pub fn new(loaded: &LoadedPolicy) -> Self {
        // The reused buffers are sized from the loaded plans, i.e. from load-time numbers,
        // before any event or candidate is seen (admissibility test 1: the bound exists
        // before the work does).
        let arity = loaded
            .rules
            .iter()
            .filter_map(|r| r.partition.as_ref())
            .map(|p| p.max_route_arity())
            .max()
            .unwrap_or(0);
        let key_arity = loaded
            .rules
            .iter()
            .filter_map(|r| r.partition.as_ref())
            .map(|p| p.cand_coords.len())
            .max()
            .unwrap_or(0);
        let mut arena =
            partition::ReplayArena::new(loaded.max_replay_arena_bytes, loaded.max_route_copy_bytes);
        // `false` = the declared cap is smaller than what these rules' plans need. Nothing is
        // reserved beyond the cap in that case, and every build either takes the published
        // slow path (commit) or is refused (a metered decide-time build).
        let _arena_fits = arena.reserve(arity, key_arity);
        Self {
            // Tier 1.5: a partitioned rule's whole key table is allocated HERE, at load,
            // so binding a key at decide cannot allocate (
            // no path from `decide` to a structure that can grow) and the reserve
            // the loader charged (`key_cap x per-key`) is exactly the memory held (G25).
            slots: loaded
                .rules
                .iter()
                .map(|r| Slot {
                    body: match &r.partition {
                        Some(p) => SlotBody::Keys(
                            PartitionTable::new(
                                &r.tail,
                                // under the window posture the per-key state horizon is
                                // declared window: a key with no feed inside the window is in its
                                // initial state, so state older than the window cannot change
                                // verdict. Holding it is what made the table grow with every
                                // distinct key ever seen.
                                if p.key_window == 0 {
                                    loaded.store_horizon
                                } else {
                                    p.key_window.min(loaded.store_horizon)
                                },
                                p.key_cap,
                                r.build_depth,
                                loaded.witness_queue_slots(),
                                // the mode is a load-time number, so a table cannot materialize
                                // at commit in one run and bind lazily in the next. `admit` only ever
                                // sets `materialize_on_commit` together with `feed_determines_key`
                                // (otherwise it refuses), so the conjunction here is belt-and-braces.
                                p.materialize_on_commit && p.feed_determines_key,
                                // same representation the reserve charged, frozen per table.
                                loaded.window_repr,
                                //  (gate G43): the declared ceiling on the route / coordinate
                                // tuples this table retains.
                                loaded.max_route_copy_bytes,
                                p.key_window,
                                p.key_time_window,
                            )
                            //  (gate G54):** arm the per-key state directory with the numbers
                            // loader priced (`admit::key_state_charge_of` charges the same arithmetic).
                            // `dir_entries` is 0 for a rule whose carriers are not bounded by their own
                            // declaration, for a feed-subset rule, and for the `OnCommit` posture, where
                            // the commit pass already binds every route it sees up to the cap.
                            .with_key_state_dir(
                                p.dir_entries,
                                p.dir_depth,
                                p.dir_arity,
                            )
                            //  (tier F, gate G55):** arm the exact-scan fallback with the numbers
                            // `admit` priced (`partition::scan_charge_of`). 0 leaves it unarmed, and an
                            // unarmed rule answers an over-cap key exactly as the shipped build did.
                            .with_scan_fallback(
                                if p.scan_armed > 0 { p.scan_charge } else { 0 },
                                p.keys.len(),
                                p.scan_steps_bound,
                            )
                            // : the key-content ceilings this load declared. `key_cap` and
                            // `max_route_copy_bytes` bound slots; these bound the text those slots
                            // retain, enforced at the one place a key is retained (`bind_at`).
                            .with_key_content_ceilings(
                                loaded.max_key_bytes,
                                loaded.max_key_table_bytes,
                            )
                            // : the probe posture this load declared. The seed is what
                            // every cached probe key in this table was computed with (stored here
                            // because the caches must all agree); the chain ceiling is enforced at
                            // `bind_at`.
                            .with_probe_posture(loaded.hash_seed, loaded.max_probe_chain)
                        ),
                        None => SlotBody::Plain(state::build_state_bounded(
                            &r.tail,
                            loaded.store_horizon,
                            false,
                            loaded.witness_queue_slots(),
                            loaded.window_repr,
                            // A whole-store (unkeyed) carrier never carries position tags:
                            //  posture is a keyed-rule posture (`pattern::position_tags_armed`).
                            false,
                        )),
                    },
                    build_depth: r.build_depth,
                    consumed_upto: -1,
                    dirty: false,
                    payload: Arc::new(DenialPayload::blank()),
                })
                .collect(),
            dropped_seen: 0,
            revision_seen: 0,
            text_table_mismatch: None,
            store_seen: crate::store::NO_STORE,
            store_mismatch: None,
            store_newest_seen: -1,
            store_first_seen: 0,
            arena,
            key_materialization: loaded.key_materialization,
            max_key_table_bytes: loaded.max_key_table_bytes,
            key_table_publishes_over_ceiling: 0,
            key_table_peak: 0,
            probe: crate::report::ProbeTally::default(),
        }
    }

    pub fn slots(&self) -> &[Slot] {
        &self.slots
    }

    /// Carrier bytes held, counting every key carrier a partitioned rule reserves. Equal
    /// to the loader's `state_bytes_measured` / `state_bytes_predicted` by construction;
    /// gate G25 asserts it, as G3 does for unpartitioned rules.
    pub fn measured_state_bytes(&self) -> usize {
        self.slots
            .iter()
            .map(|s| match &s.body {
                SlotBody::Plain(t) => t.bytes_measured(),
                SlotBody::Keys(t) => t.carrier_bytes(),
            })
            .sum()
    }

    /// Bytes held by the key tables (coordinates, route index, slot bookkeeping). Kept
    /// separate from the carriers on purpose: the carrier reserve is exact arithmetic,
    /// while a table's own cost depends on how many keys bound, so it is published
    /// measured — never predicted-and-claimed.
    pub fn key_table_bytes(&self) -> usize {
        self.slots
            .iter()
            .map(|s| match &s.body {
                SlotBody::Keys(t) => t.key_table_bytes(),
                _ => 0,
            })
            .sum()
    }

    ///  (tier F):** the bytes the load's fallback-tier reserve actually holds across every keyed
    /// rule — the measured twin of the load-declared `Report::fallback_scan_reserve_bytes`, and
    /// term gate G45 puts on the published side of its heap ledger. A rule the byte cap left unarmed
    /// measures 0, so the pair agrees in both postures.
    pub fn fallback_scan_bytes(&self) -> usize {
        self.slots
            .iter()
            .map(|s| match &s.body {
                SlotBody::Keys(t) => t.scan_bytes(),
                _ => 0,
            })
            .sum()
    }

    ///  audit twin of [`Monitor::key_table_bytes`]**: walk `bound` and `routes` slot by slot,
    /// bypassing the table's memo. Gate G51 asserts the two agree after every drive, so a memoized
    /// byte level that drifts from the definition reddens a gate rather than shipping a wrong number.
    pub fn key_table_bytes_walk(&self) -> usize {
        self.slots
            .iter()
            .map(|s| match &s.body {
                SlotBody::Keys(t) => t.key_table_bytes_walk(),
                _ => 0,
            })
            .sum()
    }

    /// The retained key content across every keyed rule, in `key_table_bytes`' unit: coordinate
    /// terms and route terms, no fixed per-table structure. The pair of
    /// [`Monitor::copy_bytes_held`], which counts tuple **blocks**.
    pub fn key_content_held(&self) -> usize {
        self.slots
            .iter()
            .map(|s| match &s.body {
                SlotBody::Keys(t) => t.key_content_bytes(),
                _ => 0,
            })
            .sum()
    }

    ///  audit twin of [`Monitor::key_content_held`]**: the same sum with the maintained
    /// levels bypassed, so a maintained content level that stops tracking a mutation route reddens a
    /// gate instead of shipping a wrong number.
    pub fn key_content_walk(&self) -> usize {
        self.slots
            .iter()
            .map(|s| match &s.body {
                SlotBody::Keys(t) => t.key_content_walk(),
                _ => 0,
            })
            .sum()
    }

    ///  audit twin of the tuple-ledger level**: the ledger's `held` (maintained by
    /// `CopyLedger::{take, release}`) against the bytes measured from live vector capacities.
    pub fn copy_bytes_measured_walk(&self) -> usize {
        self.slots
            .iter()
            .map(|s| match &s.body {
                SlotBody::Keys(t) => t.copy_bytes_measured_walk(),
                _ => 0,
            })
            .sum()
    }

    ///  audit twin of [`Monitor::measured_state_bytes`]**: the tree walk per carrier, with
    /// memo bypassed.
    pub fn measured_state_bytes_walk(&self) -> usize {
        self.slots
            .iter()
            .map(|s| match &s.body {
                SlotBody::Keys(t) => t.carrier_bytes_walk(),
                SlotBody::Plain(c) => c.bytes_measured(),
            })
            .sum()
    }

    /// The two tables' level counters, published like `state_bytes_held`: `keys_live`,
    /// `key_table_bytes`, `keys_over_cap`, `key_interns`, `route_probes`, `key_commits`,
    /// `partition_rebuilds`, `rebuild_events`, plus the coverage levels
    /// (`scan_resumes`, `partial_carrier_keys`, `watermark_lag_max`) measured against
    /// newest store position this monitor has seen. Gate G25 asserts each tier-1.5 counter
    /// is non-zero on an ordinary keyed run; gate G28 asserts the ones are.
    /// (`Report::scan_resumes` is published where the scan happens, not here: it is a tally
    /// of scans across **both** metered build paths.)
    fn publish_keys(&mut self, rep: &mut Report) {
        let mut acc = Report::new();
        let mut partial = 0u64;
        let mut lag = 0i64;
        let oldest = self.store_first_seen as i64;
        for s in self.slots.iter_mut() {
            // The required span for this slot, measured against the newest store position
            // this monitor has seen (the earlier interval rule, published as a level).
            let req_from = match s.build_depth {
                Some(d) => (self.store_newest_seen - d as i64 + 1).max(oldest),
                None => oldest,
            };
            let Slot { body, .. } = s;
            match body {
                SlotBody::Keys(t) => {
                    acc.keys_live += t.keys_live() as u64;
                    // the byte levels are memoized **in the table**, against the stamp of what
                    // they measure (`bytes_gen` moves only when a retained tuple block is born or
                    // retired; `shape_gen` only when a carrier is rebuilt). The old memo lived here
                    // was keyed on the table's `mutation` stamp, which a probe or a fold also bumps — so
                    // every commit that merely folded an event re-walked `bound`, `routes` and every
                    // carrier. `Report:{key_table_walks, copy_measured_walks, carrier_walks,
                    // carrier_slots_measured}` are the counters that priced that defect.
                    let held = t.key_table_bytes() as u64;
                    acc.key_table_bytes += held;
                    acc.key_table_bytes_peak = acc.key_table_bytes_peak.max(held);
                    //  (gate G54):** the state directory's held bytes (the measured twin
                    // `admit::key_state_charge_of`'s directory term, and a term of
                    // `key_table_bytes` above) and its telemetry, so the claim "overflow keys are
                    // answered from state" is auditable as probes and refusals rather than prose.
                    acc.key_state_bytes += t.key_state_bytes() as u64;
                    acc.key_state_dir_probes += t.key_state_dir_probes();
                    acc.key_state_dir_inserts += t.key_state_dir_inserts();
                    acc.key_state_dir_refusals += t.key_state_dir_refusals();
                    acc.key_state_dir_reposts += t.key_state_dir_reposts();
                    acc.key_state_dir_full =
                        acc.key_state_dir_full.max(t.key_state_dir_full() as u64);
                    //  (tier F, gate G55):** the exact-scan fallback's held bytes and telemetry,
                    // published beside the directory's, so the answer rate each tier bought and
                    // work each refused are readable from one report.
                    acc.fallback_scan_bytes += t.scan_bytes() as u64;
                    acc.fallback_scan_probes += t.scan_probes();
                    acc.fallback_scan_folds += t.scan_folds();
                    acc.fallback_answers += t.scan_answers();
                    acc.fallback_refusals_budget += t.scan_refusals_budget();
                    acc.fallback_refusals_short += t.scan_refusals_short();
                    acc.fallback_refusals_not_interned += t.scan_refusals_not_interned();
                    acc.fallback_refusals_copy += t.scan_refusals_copy();
                    // Review: `fallback_rules_armed` / `_disarmed` were filled only on the LOAD
                    // report, so a run report read 0 for a tier that was plainly answering. Same
                    // number, both reports: the posture the load priced is what the run spent.
                    if t.scan_armed() {
                        acc.fallback_rules_armed += 1;
                    } else {
                        acc.fallback_rules_disarmed += 1;
                    }
                    acc.keys_over_cap += t.keys_over_cap;
                    acc.key_interns += t.key_interns;
                    acc.route_probes += t.route_probes;
                    // the flat route pool is part of what the key table holds (it is also
                    // inside the memoized `key_table_bytes` walk); publishing it separately is
                    // what lets G42 compare it against the load-time prediction
                    // `partition::route_index_bytes(key_cap)`.
                    acc.route_index_bytes += t.route_index_held_bytes() as u64;
                    acc.route_entries_placed += t.route_entries_placed;
                    acc.route_index_rebuilds += t.route_index_rebuilds;
                    //  (O2, gate G51): the key-slot index — its held bytes beside the load-time
                    // prediction `partition::slot_index_bytes(key_cap)`, and the counters that say
                    // which lookup path served a decide.
                    acc.slot_index_bytes += t.slot_index_held_bytes() as u64;
                    acc.slot_index_probes += t.slot_index_probes();
                    acc.slot_index_rebuilds += t.slot_index_rebuilds();
                    acc.slot_index_fallbacks += t.slot_index_fallbacks();
                    acc.slot_index_refusals += t.slot_index_refusals();
                    acc.slot_scan_probes += t.slot_scan_probes();
                    acc.slot_index_entries =
                        acc.slot_index_entries.max(t.slot_index_entries() as u64);
                    acc.key_commits += t.key_commits;
                    acc.partition_rebuilds += t.partition_rebuilds;
                    acc.rebuild_events += t.rebuild_events;
                    acc.intern_refused_feeds += t.intern_refused_feeds;
                    acc.keys_materialized_eagerly += t.keys_materialized_eagerly;
                    acc.keys_eagerly_refused += t.keys_eagerly_refused;
                    acc.keys_eagerly_peak += t.keys_eagerly_peak;
                    //  (gate G43): the tuple ledger of this table — level (`held`, `peak`)
                    // tally (`handed_out`, `bytes_total`) published apart, so a tally cannot be
                    // read as residency.
                    acc.route_copy_bytes_held += t.copy_bytes_held() as u64;
                    acc.route_copy_bytes_measured += t.copy_bytes_measured() as u64;
                    acc.route_copy_peak += t.copy_peak() as u64;
                    acc.route_copies_held += t.copies_held() as u64;
                    acc.route_copies_total += t.copies_handed_out();
                    acc.route_copy_bytes_total += t.copy_bytes_total();
                    acc.route_copy_refused += t.copy_refused();
                    //  (gate G51): how the two coverage levels were produced — the O(changed
                    // slots) delta path, or a counted walk of the live keys — and the bytes
                    // maintained state holds, beside its load-time prediction.
                    acc.level_publishes += t.level_publishes;
                    acc.level_delta_publishes += t.level_delta_publishes;
                    acc.level_full_walks += t.level_full_walks;
                    acc.level_slots_walked += t.level_slots_walked;
                    acc.level_failing_peak = acc.level_failing_peak.max(t.level_failing_peak);
                    acc.level_dirty_peak = acc.level_dirty_peak.max(t.level_dirty_peak);
                    acc.level_state_bytes += t.level_state_held_bytes() as u64;
                    acc.max_route_copy_bytes = acc.max_route_copy_bytes.max(t.copy_cap());
                    // The content pair of the tuple-block numbers above: what the retained keys and
                    // routes actually hold, and the two key-content refusals counted apart from the
                    // count-cap refusals (`keys_over_cap`) so a caller can tell which ceiling bound.
                    acc.key_content_held += t.key_content_bytes() as u64;
                    acc.keys_over_key_bytes += t.keys_over_key_bytes();
                    acc.keys_over_key_table_bytes += t.keys_over_key_table_bytes();
                    // The chain level is a level, not a sum: the number that matters is the worst
                    // table's chain, because that is the one a hostile input aims at.
                    acc.keys_over_probe_chain += t.keys_over_probe_chain();
                    acc.probe_chain_max = acc.probe_chain_max.max(t.probe_chain_max() as u64);
                    // One walk, memoized: this used to be two walks per decision, each
                    // calling `covers` (which read the fold depth, a tree walk).
                    let (p, l) = t.coverage_levels(self.store_newest_seen, req_from, oldest);
                    partial += p;
                    lag = lag.max(l);
                    //  attribution, read **after** every measurement this publish took, so
                    // walk done by this publish is charged to this publish rather than the next one.
                    acc.key_table_walks += t.key_table_walks();
                    acc.copy_measured_walks += t.copy_measured_walks();
                    acc.carrier_walks += t.carrier_walks();
                    acc.carrier_slots_measured += t.carrier_slots_measured();
                }
                // An unpartitioned rule has one carrier; a short one belongs in the same
                // published number, because "N carriers are answering from incomplete
                // history" must count every carrier, not only keyed ones.
                SlotBody::Plain(c) => {
                    if !c.covers(req_from, self.store_newest_seen, s.build_depth, oldest, false) {
                        partial += 1;
                        lag = lag.max(self.store_newest_seen - c.covered_through);
                    }
                }
            }
        }
        rep.keys_live = acc.keys_live;
        rep.key_table_bytes = acc.key_table_bytes;
        // The ceiling beside the measured bytes. `key_table_bytes_over_ceiling` and
        // `key_table_bytes_peak` are the monitor's own view across publishes — the tables report
        // bytes, and "was that over what the operator declared?" is a question about the declared
        // number, so the monitor answers it and keeps the running answer.
        rep.key_content_held = acc.key_content_held;
        rep.keys_over_key_bytes = acc.keys_over_key_bytes;
        rep.keys_over_key_table_bytes = acc.keys_over_key_table_bytes;
        rep.keys_over_probe_chain = acc.keys_over_probe_chain;
        rep.probe_chain_max = acc.probe_chain_max;
        rep.max_key_table_bytes = self.max_key_table_bytes;
        if acc.key_table_bytes_peak > self.max_key_table_bytes as u64 {
            self.key_table_publishes_over_ceiling += 1;
        }
        self.key_table_peak = self.key_table_peak.max(acc.key_table_bytes_peak);
        rep.key_table_bytes_over_ceiling = self.key_table_publishes_over_ceiling;
        rep.key_table_bytes_peak = self.key_table_peak;
        // Probe LENGTH and repair cost, published from this session's own block: the index walks and
        // the retention repairs reported their steps here as they happened, so nothing measured is
        // stored on a schema or on a per-rule table.
        self.probe.publish(rep);
        //  (gate G54):** the directory's held bytes and telemetry, assigned from the table's
        // own cumulative counters exactly like `key_commits` / `slot_index_probes` above (the table
        // owns the tally; the Report carries the current view). `key_state_rules`
        // `key_state_reserve_bytes` are load-report numbers and are not touched here.
        rep.key_state_bytes = acc.key_state_bytes;
        rep.key_state_dir_probes = acc.key_state_dir_probes;
        rep.key_state_dir_inserts = acc.key_state_dir_inserts;
        rep.key_state_dir_refusals = acc.key_state_dir_refusals;
        rep.key_state_dir_full = acc.key_state_dir_full;
        //  (tier F):** the scan tier's levels, published by the same call as the directory's.
        rep.fallback_scan_bytes = acc.fallback_scan_bytes;
        rep.fallback_scan_probes = acc.fallback_scan_probes;
        rep.fallback_scan_folds = acc.fallback_scan_folds;
        rep.fallback_answers = acc.fallback_answers;
        rep.fallback_refusals_budget = acc.fallback_refusals_budget;
        rep.fallback_refusals_short = acc.fallback_refusals_short;
        rep.fallback_refusals_not_interned = acc.fallback_refusals_not_interned;
        rep.fallback_refusals_copy = acc.fallback_refusals_copy;
        rep.fallback_rules_armed = acc.fallback_rules_armed;
        rep.fallback_rules_disarmed = acc.fallback_rules_disarmed;
        rep.keys_over_cap = acc.keys_over_cap;
        rep.key_interns = acc.key_interns;
        rep.route_probes = acc.route_probes;
        rep.route_index_bytes = acc.route_index_bytes;
        rep.route_entries_placed = acc.route_entries_placed;
        rep.route_index_rebuilds = acc.route_index_rebuilds;
        rep.slot_index_bytes = acc.slot_index_bytes;
        rep.slot_index_probes = acc.slot_index_probes;
        rep.slot_index_rebuilds = acc.slot_index_rebuilds;
        rep.slot_index_fallbacks = acc.slot_index_fallbacks;
        rep.slot_index_refusals = acc.slot_index_refusals;
        rep.slot_scan_probes = acc.slot_scan_probes;
        rep.slot_index_entries = acc.slot_index_entries;
        rep.key_commits = acc.key_commits;
        rep.partition_rebuilds = acc.partition_rebuilds;
        rep.rebuild_events = acc.rebuild_events;
        rep.intern_refused_feeds = acc.intern_refused_feeds;
        // which keys the store made resident, and which the cap refused. Both are tallies,
        // like `key_interns`; the posture consequence of eager mode is that these two numbers are
        // no longer the same set as the keys anyone asked about (gate G37).
        rep.keys_materialized_eagerly = acc.keys_materialized_eagerly;
        rep.keys_eagerly_refused = acc.keys_eagerly_refused;
        rep.keys_eagerly_peak = acc.keys_eagerly_peak;
        // the route / coordinate tuple ledger, level and tally side by side.
        rep.route_copy_bytes_held = acc.route_copy_bytes_held;
        rep.route_copy_bytes_measured = acc.route_copy_bytes_measured;
        rep.route_copy_peak = acc.route_copy_peak;
        rep.route_copies_held = acc.route_copies_held;
        rep.route_copies_total = acc.route_copies_total + self.arena.copies().handed_out();
        rep.route_copy_bytes_total = acc.route_copy_bytes_total + self.arena.copies().bytes_total();
        rep.route_copy_refused = acc.route_copy_refused + self.arena.copies().refused();
        rep.max_route_copy_bytes = acc.max_route_copy_bytes;
        //  (gate G51): how the two levels above were produced, and the bytes the maintained
        // level state holds. Published as counters, never inferred.
        rep.level_publishes = acc.level_publishes;
        rep.level_delta_publishes = acc.level_delta_publishes;
        rep.level_full_walks = acc.level_full_walks;
        rep.level_slots_walked = acc.level_slots_walked;
        rep.level_failing_peak = acc.level_failing_peak;
        rep.level_dirty_peak = acc.level_dirty_peak;
        rep.level_state_bytes = acc.level_state_bytes;
        // the byte-level walk attribution, assigned from the tables' cumulative counters
        // (a tally of work done, published beside the levels it produced).
        rep.key_table_walks = acc.key_table_walks;
        rep.copy_measured_walks = acc.copy_measured_walks;
        rep.carrier_walks = acc.carrier_walks;
        rep.carrier_slots_measured = acc.carrier_slots_measured;
        // `scan_resumes` is a tally of scans, incremented where the scan happens (both
        // metered build paths), so publishing must not touch it.
        rep.partial_carrier_keys = partial;
        rep.watermark_lag_max = rep.watermark_lag_max.max(lag);
        rep.key_materialization_on_commit =
            if self.key_materialization == crate::admit::KeyMaterialization::OnCommit {
                1
            } else {
                0
            };
        // the payload buffers are a level too (bytes held, not a tally).
        rep.payload_bytes_held = self.payload_bytes() as u64;
        // what the replay machinery **retains** — the arena's own buffers, which are hard
        // capped by `Caps::max_replay_arena_bytes` since the change (before that, a write could grow an
        // unsubscribed buffer past the cap: the gap gate G43 reddens). The slow path's bytes are
        // separate tally (`arena_free_bytes`) with their own peak (`arena_free_peak`), so
        // cumulative number is never mistaken for residency.
        rep.arena_bytes = self.arena.bytes() as u64;
        rep.max_replay_arena_bytes = self.arena.cap_bytes();
        // The slow path's numbers are **assigned** from the ledger, not accumulated: the ledger is
        // already cumulative, and `publish_keys` runs on every commit and every warm decide.
        // (A cold `decide` has no monitor, so `note_arena_copies` adds its own into the same
        // fields — the two paths never share a `Report` in one run.)
        rep.arena_free_bytes = self.arena.copies().bytes_total();
        rep.arena_free_peak = self.arena.copies().peak() as u64;
        rep.arena_buffer_grows = self.arena.buffer_grows();
        rep.arena_needed_bytes = self.arena.needed_bytes() as u64;
    }

    /// Bytes held by the reused denial-payload buffers (capacity-based, measured, like
    /// `key_table_bytes`). This is the memory buys in exchange for an allocation-free
    /// denial path, published rather than assumed.
    pub fn payload_bytes(&self) -> usize {
        self.slots
            .iter()
            .map(|s| {
                s.payload.reason.capacity()
                    + s.payload.rule_id.capacity()
                    + s.payload.witness.rule_id.capacity()
                    + s.payload.witness.positions.capacity() * core::mem::size_of::<u32>()
                    + 32
            })
            .sum()
    }

    ///  audit twin of the published coverage levels** (gate G51): recompute
    /// `partial_carrier_keys` / `watermark_lag_max` by walking every live key of every partitioned
    /// slot, with the same required span [`Monitor::publish_keys`] measures against. The maintained
    /// path is a *count*; this is the *walk*, and the gate asserts they agree, so a maintained
    /// number that drifts from the definition reddens a gate instead of shipping a wrong level.
    pub fn published_levels_walk(&self) -> (u64, i64) {
        let oldest = self.store_first_seen as i64;
        let mut partial = 0u64;
        let mut lag = 0i64;
        for s in self.slots.iter() {
            let req_from = match s.build_depth {
                Some(d) => (self.store_newest_seen - d as i64 + 1).max(oldest),
                None => oldest,
            };
            match &s.body {
                SlotBody::Keys(t) => {
                    let (p, l) = t.coverage_levels_walk(self.store_newest_seen, req_from, oldest);
                    partial += p;
                    lag = lag.max(l);
                }
                SlotBody::Plain(c) => {
                    if !c.covers(req_from, self.store_newest_seen, s.build_depth, oldest, false) {
                        partial += 1;
                        lag = lag.max(self.store_newest_seen - c.covered_through);
                    }
                }
            }
        }
        (partial, lag.max(0))
    }

    ///  audit twin of `Report::keys_live`**: count the bound slots slot by slot instead
    /// reading the maintained live list.
    pub fn keys_live_walk(&self) -> usize {
        self.slots
            .iter()
            .map(|s| match &s.body {
                SlotBody::Keys(t) => t.keys_live_walk(),
                _ => 0,
            })
            .sum()
    }

    ///  audit twin of every keyed rule's free list**: sums the per-table
    /// `(stale, missing)` pair from [`PartitionTable::free_list_differential`] and the held lengths.
    /// The reset pushes retired slots back onto each list instead of rebuilding it, so the pair is
    /// what a gate checks after a tick; see `tests/fault_tick_carrier_reset_cost`.
    pub fn free_list_differential(&self) -> (u64, u64, u64) {
        let mut held = 0u64;
        let mut stale = 0u64;
        let mut missing = 0u64;
        for s in self.slots.iter() {
            if let SlotBody::Keys(t) = &s.body {
                held += t.free_slots_held() as u64;
                let (st, mi) = t.free_list_differential();
                stale += st;
                missing += mi;
            }
        }
        (held, stale, missing)
    }

    ///  audit twin of the key-slot lookup** (gate G51): for every resident key of every
    /// partitioned slot, resolve it twice — once through the key-slot index, once by the linear scan
    /// over `bound` — and return `(keys checked, mismatches)`. A mismatch is a lookup divergence,
    /// a lookup divergence is a verdict divergence: a resident key answered as absent gets bound
    /// again on a fresh carrier, which changes both the answer and the witness positions. The gate
    /// requires 0, and publishes the checked count so the arm cannot be vacuous.
    pub fn slot_lookup_differential(&self) -> (u64, u64) {
        let mut checked = 0u64;
        let mut mismatches = 0u64;
        for s in self.slots.iter() {
            if let SlotBody::Keys(t) = &s.body {
                let (c, m) = t.slot_index_differential();
                checked += c;
                mismatches += m;
            }
        }
        (checked, mismatches)
    }

    /// Keys that were refused because a table was at its cap. Published as a level, like
    /// `keys_live`, so a run that refused a key cannot report a clean sweep.
    pub fn keys_over_cap(&self) -> u64 {
        self.slots
            .iter()
            .map(|s| match &s.body {
                SlotBody::Keys(t) => t.keys_over_cap,
                _ => 0,
            })
            .sum()
    }

    /// Resident keys across every partitioned slot.
    pub fn keys_live(&self) -> usize {
        self.slots
            .iter()
            .map(|s| match &s.body {
                SlotBody::Keys(t) => t.keys_live(),
                _ => 0,
            })
            .sum()
    }

    /// Audit sweep of a partitioned rule's key table: threshold-bounded distinct counting
    /// plus the coverage statement every sweep must carry (`partition::Coverage`).
    /// `None` = that rule id has no key table (unpartitioned, or not loaded).
    pub fn sweep(
        &self,
        loaded: &LoadedPolicy,
        rule_id: &str,
        coord: usize,
        threshold: usize,
    ) -> Option<partition::Coverage> {
        let i = loaded.rules.iter().position(|r| r.id == rule_id)?;
        match &self.slots.get(i)?.body {
            SlotBody::Keys(t) => Some(t.sweep_distinct(coord, threshold)),
            SlotBody::Plain(_) => None,
        }
    }

    /// Retention invalidates maintained state. Checked on **both** paths: a caller that
    /// truncates and then asks a question without committing anything in between must
    /// still get `Uncertified(Truncated)`, not a verdict over the shortened history.
    ///
    /// **Scoped to what the retention invalidated (gate G54).** A slot is voided only
    /// where there is maintained state for the retention to void. A keyed table with no
    /// resident carrier holds nothing a dropped position was ever folded into, so
    /// blanket bit here minted `Uncertified(Truncated)` for a verdict the retained store
    /// already supports: the next decision about such a key binds a pristine carrier whose
    /// metered replay reads only what the store still retains, which is the cold replay
    /// the retained store by construction. An unpartitioned slot keeps the blanket bit — it
    /// has exactly one carrier, so the blanket bit *is* the scope — and a keyed table with
    /// resident carriers keeps it too: gate G29's dirty-slot arm and gate G36's coverage
    /// credit are the red half of that claim, and `Monitor::rebuild` still resets them.
    ///
    /// Also records the newest store position, which is the point every carrier's coverage
    /// watermark is measured against.
    fn note_retention(&mut self, store: &Store) {
        self.store_newest_seen = self.store_newest_seen.max(required_through(store));
        self.store_first_seen = self.store_first_seen.max(store.first_pos());
        if store.dropped() != self.dropped_seen {
            for s in self.slots.iter_mut() {
                if let SlotBody::Keys(t) = &s.body {
                    if t.keys_live() == 0 {
                        continue;
                    }
                }
                s.dirty = true;
            }
            self.dropped_seen = store.dropped();
        }
    }

    /// Commit every event newer than each slot's **own** cursor.
    ///
    /// Cost is `events newer than the cursor x rules`, never `store.len() x rules`.
    /// Gate G17 is the red proof that the previous shape — walk `store.entries()`
    /// and `continue` past everything older than a shared cursor — was O(store length)
    /// per call: 260 ns / event at H=1 000 and 30 µs / event at H=100 000 for one new event
    /// That is the endpoint-free-rescan bug class the L-slot
    /// exists to prevent, so it is treated as a design bug: each slot resumes at
    /// `slot.consumed_upto` and the loop never revisits a consumed entry. The count
    /// entries walked is published (`Report::commit_store_scans`) so the claim stays
    /// falsifiable without a stopwatch.
    /// The store-identity check for this monitor: binds the store on first contact, and
    /// on a disagreement returns the two tokens and **latches** them. Latching is the fail-closed
    /// choice — a monitor that has been shown two histories must not start answering again because it
    /// was later shown the first one. All three surfaces (`commit`, `rebuild`, `decide`) call this, so
    /// there is one rule and one place that knows it.
    ///
    /// `fault-store-identity-ignored` restores the finding as measured: the monitor records nothing and
    /// never disagrees, so one monitor driven across two stores answers from whichever it committed
    /// against. The store still mints its token — the mutant removes the *comparison*, which is the
    /// part that was missing.
    fn note_store(&mut self, store: &Store) -> Option<(u64, u64)> {
        #[cfg(feature = "fault-store-identity-ignored")]
        {
            let _ = store;
            None
        }
        #[cfg(not(feature = "fault-store-identity-ignored"))]
        {
            if let Some(pair) = self.store_mismatch {
                return Some(pair);
            }
            let id = store.store_id();
            if self.store_seen == crate::store::NO_STORE {
                self.store_seen = id;
                return None;
            }
            if self.store_seen != id {
                let pair = (self.store_seen, id);
                self.store_mismatch = Some(pair);
                return Some(pair);
            }
            None
        }
    }

    pub fn commit(&mut self, loaded: &LoadedPolicy, store: &Store, rep: &mut Report) {
        // ** Store identity.** A `commit` folds store events into carriers keyed by rule
        // index, so folding a store this monitor has never been shown would splice two histories into
        // one cache — and the ask afterwards could not tell which events its counters came from. The
        // refusal takes **no** work: nothing is folded, no cursor or revision is advanced, so the
        // monitor's view of the store it *does* own stays coherent. The mismatch is counted here (the
        // engine refused to engage a store) and every later ask says so out loud.
        if self.note_store(store).is_some() {
            count_uncertified(rep, UncertifiedWhy::StoreIdentity);
            return;
        }
        // ** Text-table identity.** A `commit` is the first place this monitor has both a
        // policy and a store in scope, so it is where the store↔policy half of the finding is noticed:
        // `load(&Policy, &Caps, horizon)` has no store to compare against, which is why that half is a
        // latch here and not a load refusal. Latching rather than recomputing per ask is the fail-closed
        // choice — a later `commit` against a store that happens to match must not launder the mismatch
        // this monitor was already shown.
        if self.text_table_mismatch.is_none() {
            if let Some(pair) = text_table_conflict(loaded, store, None) {
                self.text_table_mismatch = Some(pair);
            }
        }
        self.note_retention(store);
        self.revision_seen = store.revision();
        let first = store.first_pos() as i64;
        let store_newest = required_through(store);
        let entries = store.entries();
        // Destructured so the reused scratch buffers and the slot being folded are disjoint
        // borrows: the fan-out below writes `scratch.route` while it commits into a table.
        let Self {
            slots,
            arena,
            store_newest_seen: _,
            store_first_seen: _,
            dropped_seen: _,
            revision_seen: _,
            text_table_mismatch: _,
            store_seen: _,
            store_mismatch: _,
            key_materialization: _,
            max_key_table_bytes: _,
            key_table_publishes_over_ceiling: _,
            key_table_peak: _,
            probe,
        } = self;
        // ** (feed-subset fanout): the per-event cost of this call, measured where the work is.
        // `call_fanout_sum` is the carriers one event touched **across the whole policy** in this
        // call — the sum over rules of that rule's widest bucket — which is the quantity the load's
        // `commit_fanout_ceiling` bounds and the adversarial multiplication (16 rules x 1 024 keys)
        // produces. It lives in the report, not in the table: `PartitionTable` is inline in
        // `SlotBody`, and gate G45's worst cell has a 168 B ledger margin, so a per-rule counter
        // here would be a protected-pin move for a number that is a level of the run.
        let mut call_fanout_sum: u64 = 0;
        for (i, slot) in slots.iter_mut().enumerate() {
            // Oldest position this slot has not consumed. A retention may have removed
            // older positions than the cursor, which is why the clamp is `first`:
            // slot is already `dirty` in that case and may not answer until `rebuild`.
            // For an unpartitioned slot the cursor and the carrier's coverage watermark
            // must agree (one carrier, one scan), so the later of the two drives
            // resume — a decide-time repair that walked the store must not be re-walked
            // and re-folded here.
            let cursor = match &slot.body {
                SlotBody::Plain(c) => slot.consumed_upto.max(c.covered_through),
                SlotBody::Keys(_) => slot.consumed_upto,
            };
            let resume = (cursor.saturating_add(1)).max(first);
            let offset = (resume - first) as usize;
            if offset >= entries.len() {
                // Nothing new to fold, but the scan cursor still tells the coverage
                // counters where this table has read to.
                if let SlotBody::Keys(t) = &mut slot.body {
                    t.note_scan(store_newest);
                }
                continue;
            }
            let mut steps = Steps::new(usize::MAX);
            // This rule's widest route bucket in this call (0 = nothing folded here).
            let mut rule_fanout_max: u64 = 0;
            match &mut slot.body {
                SlotBody::Plain(tree) => {
                    for e in entries[offset..].iter() {
                        rep.commit_store_scans += 1;
                        tree.commit(e.pos, store.entry_ref(e), &loaded.guards, rep, &mut steps);
                        // The carrier has now considered this position: the watermark
                        // moves with it, so a later decision can see that this carrier
                        // covers the span instead of inferring it from `dirty`.
                        tree.mark_covered(e.pos as i64);
                        slot.consumed_upto = e.pos as i64;
                    }
                    // One event, one carrier: the control half of the fan-out arithmetic. An
                    // unpartitioned rule cannot fan out at all, which is what makes the keyed
                    // rule's bucket a choice rather than a law.
                    rule_fanout_max = 1;
                }
                SlotBody::Keys(table) => {
                    let plan = match loaded.rules[i].partition.as_ref() {
                        Some(p) => p,
                        None => continue,
                    };
                    let mut used_arena = false;
                    for e in entries[offset..].iter() {
                        // The event's own charge in this rule, measured over the whole body of the
                        // loop - scan cursor, directory post, route probe and folds. The tally
                        // `commit_steps` divided by events is an average, and a stream whose every
                        // event feeds one value is not an average.
                        let event_steps_before = steps.used;
                        rep.commit_store_scans += 1;
                        slot.consumed_upto = e.pos as i64;
                        // Every bound key has now *considered* this position: the ones it
                        // feeds are folded below, and the route lookup proves the others
                        // are not this key's event. That is what lets a bound key's
                        // coverage extend to the table scan cursor, so a key that
                        // was not fed by the newest events is not falsely partial.
                        table.note_probe(e.pos as i64);
                        //  (gate G54):** the per-key state directory. Every probed position
                        // extends the directory's contiguous routed range, and a position whose kind
                        // can feed the rule also posts into its route's entry (count + newest
                        // `build_depth` positions). This is what lets a key the `key_cap` table could
                        // not hold be answered later without a store walk. Fixed-stride, bounded by
                        // the declared `dir_entries`, and a no-op for an unarmed table.
                        table.post(plan, e.kind(), store.entry_ref(e).fields, e.pos, store);
                        // Which keys does this event feed? One route lookup, then exactly
                        // keys that share that route. The fan-out is published (`route_probes`,
                        // `key_commits`), never averaged away.
                        let kp = match plan.kind_plan(e.kind()) {
                            Some(k) => k,
                            None => continue,
                        };
                        // two route-lookup shapes, one authority.** The shipping path
                        // hashes the feed tuple **in place** out of the event's own field vector,
                        // probes the flat route pool that `PartitionTable::new` sized from
                        // declared `Caps::max_keys_per_rule`, and confirms against the stored
                        // coordinates: no tuple is materialized per (event, rule), and the sorted
                        // binary search comes off the hot path. The tuple form (`route_probe` into
                        // the monitor's reused buffer + `route_entry_of`) stays as the counted
                        // fallback — a table whose index could not be sized, or
                        // `fault-tuple-routing` control, which is what proves gate G42's commit
                        // ceiling is a measurement and not a restatement of the current code.
                        table.route_probes += 1;
                        let entry = match route_and_bind(
                            plan,
                            kp,
                            store.entry_ref(e),
                            table,
                            arena,
                            rep,
                            &mut used_arena,
                            probe,
                        ) {
                            Some(x) => x,
                            None => continue,
                        };
                        let bucket = table.route_slot_count(entry);
                        if bucket as u64 > rule_fanout_max {
                            rule_fanout_max = bucket as u64;
                        }
                        for j in 0..bucket {
                            let s = match table.route_slot_at(entry, j) {
                                Some(s) => s,
                                None => break,
                            };
                            // `commit_into` applies the watermark rules: fold only what
                            // extends the carrier's covered prefix, never what would splice
                            // a hole into it. A `false` here is not a lost event — it means
                            // that carrier is short and the next decision about it comes
                            // back `Uncertified(BudgetExhausted)` with the watermark named,
                            // and its scan resumes.
                            let fold_before = steps.used;
                            table.commit_into(
                                s,
                                e.pos,
                                store.entry_ref(e),
                                &loaded.guards,
                                &kp.coord_of_field,
                                rep,
                                &mut steps,
                            );
                            // The per-fold constant the declared step ceiling multiplies the bucket
                            // by, measured rather than assumed.
                            let charge = (steps.used - fold_before) as u64;
                            if charge > rep.commit_fold_charge_max {
                                rep.commit_fold_charge_max = charge;
                            }
                        }
                        let cost = (steps.used - event_steps_before) as u64;
                        if cost > rep.commit_steps_per_event_max {
                            rep.commit_steps_per_event_max = cost;
                        }
                    }
                    if used_arena {
                        // A commit pass that fed its route tuples through the arena rather
                        // than allocating one per event (gate G32's non-vacuity counter).
                        rep.arena_reuses += 1;
                    }
                }
            }
            rep.commit_steps += steps.used as u64;
            call_fanout_sum = call_fanout_sum.saturating_add(rule_fanout_max);
            if rule_fanout_max > rep.commit_fanout_max {
                rep.commit_fanout_max = rule_fanout_max;
            }
        }
        // The fan-out levels, published per call: this call's per-event width across the policy is
        // a max, not a sum, and the two declared numbers come from the load that admitted the policy
        // so the measured worst case and the bound it is graded against arrive in the same report.
        if call_fanout_sum > rep.commit_fanout_work_max {
            rep.commit_fanout_work_max = call_fanout_sum;
        }
        rep.commit_fanout_ceiling = loaded.commit_fanout_ceiling as u64;
        rep.commit_fanout_keyed_rules = loaded.commit_fanout_keyed_rules as u64;
        rep.commit_steps_ceiling_per_event = loaded.commit_steps_ceiling_per_event as u64;
        rep.max_commit_steps_per_event = loaded.max_commit_steps_per_event as u64;
        // G20: the state a warm run actually holds is measured here, not only predicted
        // at load. Assignment, not accumulation: state bytes are a property of
        // loaded rules (fixed rings, no growth), so committing twice must not double it.
        rep.state_bytes_held = self.measured_state_bytes() as u64;
        // G25: same treatment for the key table — a level, not a tally.
        self.publish_keys(rep);
        // the store's footprint is published from declared numbers, so an ingest claim
        // can be graded without an external allocator: capacity comes from the reservation
        // (`Store::with_reserve`), the field bytes from the declared kind arity, and anything
        // that grew past the reservation is a counter rather than an amortized surprise.
        Self::publish_store_levels(store, rep);
    }

    /// The store's footprint, published as levels from live measurements: what it is **charged**
    /// (pool slots x slot size), what its retained events **actually hold** (`Store::approx_bytes`
    /// — pool slots plus the out-of-line text each retained value carries), and what its three
    /// arrays **still reserve** (`capacity_retained_bytes`, which a trim does not lower). One
    /// implementation, called at commit and again after a retention cut: the cut is exactly the
    /// moment where "in use" and "still reserved" are supposed to converge, so a report that only
    /// refreshed at commit would never show the gap the cut was meant to close.
    fn publish_store_levels(store: &Store, rep: &mut Report) {
        rep.store_entries_capacity = store.entries_capacity() as u64;
        rep.store_reserved_bytes = store.entries_reserved_bytes() as u64;
        // the field pool replaces the per-event field vector, so the store's footprint is one
        // declared reservation plus three published views of it — in use, held, and peak beside
        // the cumulative tally. Gate G41 asserts `predicted == declared == held` on raw bytes.
        rep.store_field_pool_cap_bytes = store.field_pool_cap_bytes() as u64;
        rep.store_field_pool_reserved_bytes = store.field_pool_reserved_bytes() as u64;
        rep.store_field_pool_bytes = store.field_pool_bytes() as u64;
        rep.store_field_pool_len = store.field_pool_len() as u64;
        rep.store_field_pool_peak_bytes = store.field_pool_peak_bytes() as u64;
        rep.store_field_pool_appended = store.field_pool_values_appended();
        rep.store_field_pool_refusals = store.field_pool_refusals();
        rep.store_compat_appends = store.compat_appends();
        rep.store_field_pool_regrowths = store.field_pool_regrowths() as u64;
        rep.store_regrowths = store.regrowths() as u64;
        rep.store_event_clones = store.event_clones();
        // O(1): the tally is maintained on the store's own mutation paths. Calling
        // `Store::approx_bytes` here made this publish — and therefore every commit — walk the
        // retained store: measured on the E7 fixture at 34 -> 267 ns per event (W128 posture).
        rep.store_content_bytes = store.content_bytes() as u64;
        // The content half of the charge, also O(1): the same tally the store keeps on its three
        // mutation paths, never a walk. `store_value_bytes_walk` is the gate-only twin.
        rep.store_value_bytes = store.value_bytes() as u64;
        rep.store_value_bytes_peak = store.value_bytes_peak() as u64;
        rep.store_value_bytes_max = store.value_bytes_max() as u64;
        rep.store_value_refusals = store.value_content_refusals();
        rep.store_charged_bytes = store.charged_bytes() as u64;
        rep.store_charged_ceiling_bytes = store.charged_ceiling_bytes() as u64;
        rep.max_value_bytes = store.max_value_bytes();
        rep.store_capacity_retained_bytes = store.capacity_retained_bytes() as u64;
        rep.store_time_index_bytes = store.time_index_bytes() as u64;
        // What the cuts gave back, beside what is still held. Published here because this is the call
        // the retention tick makes right after a cut: the pair is the whole answer to whether the
        // memory is coming back, and either number on its own reads innocent.
        rep.store_capacity_released_bytes = store.capacity_released_bytes();
        rep.store_capacity_releases = store.capacity_releases();
    }

    /// Explicit, metered repair after retention. Only legal when the retained history
    /// still covers what the rules need; otherwise the rules stay `Uncertified`.
    ///
    /// **Resumable.** A carrier that runs out of budget mid-repair keeps
    /// coverage watermark it earned, and the next call continues from it instead
    /// restarting, so repeated small budgets converge to the state one large budget builds.
    /// The reset-to-pristine half runs once per retention (or per still-`dirty` slot), not
    /// once per call, and the step meter is charged on every exit path — including
    /// refusals.
    pub fn rebuild(
        &mut self,
        loaded: &LoadedPolicy,
        store: &Store,
        budget: usize,
        rep: &mut Report,
    ) -> Result<(), Uncertification> {
        // ** Store identity:** repairing carriers against a store this monitor was not
        // built from would rebuild them from the wrong history, which is the finding's bug dressed as
        // its remedy. Refused before a step is charged, and the refusal names `POLICY_SCOPE` because
        // `rebuild` is a whole-policy call with no single rule to attribute — the same convention
        // `admit`'s policy-level refusals use.
        if let Some(pair) = self.note_store(store) {
            count_uncertified(rep, UncertifiedWhy::StoreIdentity);
            return Err(store_identity_uncert(POLICY_SCOPE, pair));
        }
        let mut steps = Steps::new(budget);
        let required = required_through(store);
        // The repair counters for this pass, in a block owned here and folded into the session's at
        // every exit. The tables cannot hold them — a table's footprint is what `admit::reserve`
        // predicts and gate G45 measures against the published ledger — and borrowing `self.probe`
        // while a slot's table is borrowed would not compile.
        let mut probe = crate::report::ProbeTally::default();
        // A retention this monitor has not seen yet invalidates every carrier. After that,
        // a slot only resets if it is still `dirty` (an earlier pass never got to it).
        let global_invalidation = store.dropped() != self.dropped_seen;
        for (i, slot) in self.slots.iter_mut().enumerate() {
            let rule = &loaded.rules[i];
            let needed = rule.span.hi.unwrap_or(usize::MAX);
            if store.dropped() > 0 && needed > store.len() {
                // a refusal that did work charges for it.
                rep.commit_steps += steps.used as u64;
                self.probe.merge(&probe);
                return Err(uncert_over(
                    &rule.id,
                    UncertifiedWhy::Truncated,
                    format!(
                        "retention dropped {} events; rule needs {} positions of lookback and only {} are retained — rebuilding would answer a different question",
                        store.dropped(),
                        needed,
                        store.len()
                    ),
                    format!("lookback needed = {needed}, retained = {}", store.len()),
                    format!("dropped = {} by retention", store.dropped()),
                ));
            }
            let reset_this = global_invalidation || slot.dirty;
            let cursor = slot.consumed_upto;
            match &mut slot.body {
                SlotBody::Plain(tree) => {
                    if reset_this {
                        *tree = state::build_state_bounded(
                            &rule.tail,
                            loaded.store_horizon,
                            false,
                            loaded.witness_queue_slots(),
                            loaded.window_repr,
                            false,
                        );
                        slot.consumed_upto = -1;
                    }
                } // A partitioned slot cannot be pre-rebuilt: with a feed subset the keys
                // are candidate-pinned, so nothing here knows which keys to rebuild until
                // someone asks. `reset` drops every binding (and every watermark) when
                // retention invalidated the table; the next decision about a key binds
                // pristine carrier and replays that key's own history, metered, counted
                // (`partition_rebuilds`, `rebuild_events`) and resumable.
                SlotBody::Keys(table) => {
                    if reset_this {
                        // A rule whose carriers expire on their own position tags, and whose key
                        // cap was never exceeded, keeps its bindings, route blocks and carriers
                        // through the cut; only the directory moves. Every other keyed rule keeps
                        // the shipped repair: drop everything and let the next decide re-derive
                        // the key by a metered, resumable walk (`replay_into`). Over cap that is
                        // not a fallback — a bound key there stops receiving folds, and `reset`
                        // is what keeps its answer honest.
                        if table.retention_may_keep_resident() {
                            rep.resident_carriers_kept += table.reset_keep_resident(&mut probe) as u64;
                        } else {
                            table.reset(&mut probe);
                        }
                        rep.commit_store_scans += store.len() as u64;
                        // re-post the retained window into the state directory.** `reset`
                        // cleared the directory's contiguous routed range, and the commit pass below
                        // only ever posts newly appended positions, so without this the directory
                        // cannot prove an absence again until W positions have arrived (measured at
                        // the shipped build: 86.3 charged steps / 42.7 scan probes per absent-key ask at W=128 for
                        // every small-batch truncation). O(min(W, retained)) postings, once per
                        // retention, bounded by the directory's declared cap.
                        if let Some(plan) = rule.partition.as_ref() {
                            let reposted = table.repost_window(plan, store, cursor);
                            rep.key_state_dir_reposts += reposted as u64;
                        }
                    }
                }
            }
            // `dirty` now means only "retention has been accounted for". Whether
            // carrier covers the span is the watermark's business (see the coverage gate
            // `decide`), which is exactly the confusion gate G28 exists to keep dead.
            slot.dirty = false;
            if matches!(slot.body, SlotBody::Keys(_)) {
                continue;
            }
            let scanned = {
                let tree = match &mut slot.body {
                    SlotBody::Plain(t) => t,
                    SlotBody::Keys(_) => unreachable!("the Keys arm continues above"), // panic-ok: the keyed slot is handled by the `matches!` guard directly above, which returns for a Keys body
                };
                let req = required_span(&loaded.rules[i], store);
                resume_carrier_plain(tree, loaded, store, &mut steps, rep, req)
            };
            if let Err((covered_from, covered)) = scanned {
                // the covered interval stays where the scan actually stopped. The
                // carrier is short, it is not caught up, and the next call continues from
                // **older** edge it reached — the build advances from the newest end, so
                // unfed region is the older one.
                rep.commit_steps += steps.used as u64;
                self.dropped_seen = store.dropped();
                let req = required_span(&loaded.rules[i], store);
                self.probe.merge(&probe);
                self.publish_keys(rep);
                // The same bug as the two cold-replay loops above, on the warm path: a carrier whose
                // build ran out of steps is short, and the law (G28) is that no verdict comes from it.
                // The mutant reports the short build as complete, so the decision is taken from a carrier
                // that never covered the older edge.
                #[cfg(feature = "fault-budget-settles-partial")]
                return Ok(());
                #[cfg(not(feature = "fault-budget-settles-partial"))]
                return Err(short_carrier_refusal(
                    &rule.id,
                    "this rule's carrier",
                    covered_from,
                    covered,
                    &req,
                    steps.used,
                    budget,
                ));
            }
            if let SlotBody::Plain(c) = &slot.body {
                slot.consumed_upto = slot.consumed_upto.max(c.covered_through);
            }
        }
        rep.commit_steps += steps.used as u64;
        self.dropped_seen = store.dropped();
        self.store_newest_seen = self.store_newest_seen.max(required);
        self.probe.merge(&probe);
        self.publish_keys(rep);
        Ok(())
    }

    /// Warm decision: reads the maintained accept bit (O(1)), after the shared
    /// availability checks.
    pub fn decide(
        &mut self,
        loaded: &LoadedPolicy,
        store: &Store,
        rule_id: &str,
        candidate: &Event,
        budget: usize,
        rep: &mut Report,
    ) -> Verdict {
        let i = match loaded.rules.iter().position(|r| r.id == rule_id) {
            Some(i) => i,
            None => {
                // G18: a rule that is not loaded has no carrier, so this is not
                // history problem. Before this said `HorizonExceeded` with a note
                // that named the real cause while the class blamed the store.
                let u = uncert_over(
                    rule_id,
                    UncertifiedWhy::RuleNotLoaded,
                    format!(
                        "rule id `{rule_id}` is not in the loaded policy (loaded ids: {}); a rule the loader refused has no maintained state and no replay plan, so no history, budget or store setting can make it decidable — fix the refusal, or ask for a loaded id",
                        loaded_ids_note(loaded)
                    ),
                    format!("requested id `{rule_id}`; rules loaded = {}", loaded.rules.len()),
                    format!("a decidable rule id must name one of the {} loaded rules", loaded.rules.len()),
                );
                count_uncertified(rep, u.why);
                return Verdict::Uncertified(u);
            }
        };
        let rule = &loaded.rules[i];
        // ** Store identity, first check on the ask path — ahead of `note_retention` and
        // `availability`, because both of those would happily describe store B in terms of the history
        // the carriers were built from.** One number comparison, before any carrier work. Answering
        // here is the measured wrong verdict: a rule denied on an empty store because the monitor had
        // been committed against a different one.
        if let Some(pair) = self.note_store(store) {
            let u = store_identity_uncert(&rule.id, pair);
            count_uncertified(rep, u.why);
            return Verdict::Uncertified(u);
        }
        self.note_retention(store);
        if let Some(u) = availability(rule, store, candidate.time, policy_time_promise(loaded)) {
            count_uncertified(rep, u.why);
            return Verdict::Uncertified(u);
        }
        // ** Text-table identity:** three number comparisons and one pass over the
        // candidate's at-most-8 fields, before any carrier work. A question that would compare text
        // values minted by two tables has no honest answer in either direction — a false deny when a
        // foreign id happens to equal a literal, a false allow when the rule's real literal stops
        // matching — so it is refused, counted, and named.
        if let Some(pair) = self
            .text_table_mismatch
            .or_else(|| text_table_conflict(loaded, store, Some(candidate)))
        {
            let u = text_table_uncert(&rule.id, pair);
            count_uncertified(rep, u.why);
            return Verdict::Uncertified(u);
        }
        let mut steps = Steps::new(budget);
        steps.charge(1);
        // **Retention and staleness travel with the slot, but the attestation is per key**: the flag
        // is set only when the dirty gate handed a keyed slot to this arm (see the note there).
        let mut stale_state = false;
        if self.slots[i].dirty && !fault_silent_truncate() {
            // **Retention outside a rule's attested window does not invalidate that rule's state
            // (#16b, keyed half).** `note_retention` marks every slot dirty on any change in
            // `dropped`, which is the store-wide-unit error #16 is made of: for a rule whose carriers
            // expire by **position tags** (`window_resident_exact`, keyed-only today) and whose
            // declared extent the store can still attest end-to-end (`intact_window` at this
            // candidate against the widest extent any rule in this policy declares), the discard
            // landed below everything the carrier can read. The maintained carrier is the same state a
            // rebuild would produce for the question being asked, so the ask proceeds and the slot
            // stops being dirty for it — G57's `retention_outside_the_window_is_not_a_truncation`,
            // applied to the rebuild law instead of only to the truncation law.
            //
            // **The unkeyed half is deliberately NOT exempt, and the grid still refuses.**
            // `WindowState::slot_tag()` requires `self.keyed`, so a `within(T)` rule with an
            // unpartitioned carrier has no position tags to filter a read by; exempting it would
            // certify "the newest `hi` feeds of whatever it was fed" as a window answer. That
            // availability is a memory decision (a position ring per windowed unkeyed carrier moves
            // G38 / G45), recorded as an open item rather than spent here.
            // Gate: `tests/fault_retention_polarity::a_keyed_window_rule_skips_the_rebuild_when_the_cut_stayed_outside_its_attested_window`.
            // Control: `fault-rebuild-exemption-unattested` (drops the attestation test).
            let (tagged, attested) = match &self.slots[i].body {
                SlotBody::Keys(t) => match (policy_time_promise(loaded), t.declared_time_window()) {
                    (Some(widest), Some(_declared)) => (
                        t.window_resident_exact(),
                        fault_rebuild_exemption_unattested()
                            || store.intact_window(candidate.time) >= widest,
                    ),
                    _ => (false, false),
                },
                SlotBody::Plain(_) => (false, false),
            };
            let exempt = tagged && attested;
            if exempt {
                self.slots[i].dirty = false;
            } else if matches!(self.slots[i].body, SlotBody::Keys(_)) {
                //  **The keyed question is per key, so it moves to the ask** (#16b's neighbour; this
                // sits next to that exemption, not inside it, and the window exemption above is
                // untouched). One slot holds **many** keys, and a cut may have taken events of some of
                // them and none of the key being asked about, so "is this slot's maintained state still
                // good?" has no per-slot answer: it is asked of the asked key's carrier, where
                // [`PartitionTable::attest_key_history`] can read the coverage watermark that key left
                // behind. `slot.dirty` is deliberately **not** cleared here: the slot is still stale for
                // every other key it holds, and a later ask about one of those must still be refused.
                // Gate: `tests/fault_retention_polarity::a_keyed_carrier_that_attests_its_key_history_answers_across_the_cut`.
            } else {
                let u = uncert_over(
                    &rule.id,
                    UncertifiedWhy::Truncated,
                    format!(
                        "maintained state was invalidated by retention (revision {}); Monitor::rebuild must succeed before this rule can decide{} ",
                        store.revision(),
                        why_not_exempt(loaded, &self.slots[i].body, store, candidate.time),
                    ),
                    format!("store revision = {}, slots dirty = 1", store.revision()),
                    "maintained state must match the store revision".to_string(),
                );
                count_uncertified(rep, u.why);
                charge_refusal_steps(rep, &steps); //
                return Verdict::Uncertified(u);
            }
            // Whether this ask arrived at a slot that retention invalidated (and was therefore handed
            // to the keyed arm to answer per key rather than per slot).
            stale_state = matches!(self.slots[i].body, SlotBody::Keys(_)) && self.slots[i].dirty;
        }
        match applicability(rule, candidate, &loaded.schema) {
            Err(u) => {
                count_uncertified(rep, u.why);
                charge_refusal_steps(rep, &steps); //
                return Verdict::Uncertified(u);
            }
            Ok(false) => {
                rep.decision_steps += steps.used as u64;
                return Verdict::Allow;
            }
            Ok(true) => {}
        }
        // ---- Tier 1.5: read the carrier of ONE key, not of the rule ----
        if let Some(plan) = &rule.partition {
            // The reused buffers are handed over as a separate borrow so the key probe
            // the replay scan can write them while the key table is borrowed mutably.
            let v = {
                let Self { slots, arena, probe, .. } = self;
                Self::decide_keyed(
                    slots, arena, probe, loaded, store, i, rule, plan, candidate, budget, rep,
                    &mut steps, stale_state,
                )
            };
            self.publish_keys(rep);
            return v;
        }
        // ---- coverage gate (this slice + the interval) ----
        // A definite verdict requires the carrier's covered interval to **contain the span
        // this rule needs**, and the carrier to have folded as many positions as that span
        // can read. Before the interval's lower edge was implied (every build walked
        // the oldest retained position), so `covered_through` alone was the rule;
        // span-bounded build starts at the newest end, so the region it has not reached sits
        // at the older edge and both edges have to be checked (gate G34: a carrier that covers
        // the required span **may** answer, one that misses the older edge **must not**).
        // `dirty == false` is not evidence of coverage and is never consulted here.
        let req = required_span(rule, store);
        let short = match &self.slots[i].body {
            SlotBody::Plain(c) => {
                !c.covers(req.from, req.through, req.folds, req.oldest_retained, false)
            }
            SlotBody::Keys(_) => false, // the keyed arm runs its own coverage gate
        };
        if short {
            let mut refusal: Option<Uncertification> = None;
            {
                let slot = &mut self.slots[i];
                let tree = match &mut slot.body {
                    SlotBody::Plain(t) => t,
                    SlotBody::Keys(_) => unreachable!("the keyed arm returns above, so a Keys slot never reaches this gate"), // panic-ok: the keyed arm returns above; a Keys body under a rule with no `partition` is refused at load by the shape check below
                };
                if let Err((covered_from, covered)) =
                    resume_carrier_plain(tree, loaded, store, &mut steps, rep, req)
                {
                    // The build ran out of budget. Under `fault-partial-carrier` (G28
                    // control) the answer still comes from this partial carrier; by default
                    // it is a refusal that names the interval and the shortfall.
                    let u = short_carrier_refusal(
                        &rule.id,
                        "this rule's carrier",
                        covered_from,
                        covered,
                        &req,
                        steps.used,
                        budget,
                    );
                    count_uncertified(rep, u.why);
                    charge_refusal_steps(rep, &steps); //
                    if !fault_partial_carrier() {
                        refusal = Some(u);
                    }
                }
                if let SlotBody::Plain(c) = &slot.body {
                    // The scan cursor and the one carrier's upper edge stay in step, so
                    // later `commit` cannot re-fold events this resume already folded.
                    slot.consumed_upto = slot.consumed_upto.max(c.covered_through);
                }
            }
            self.publish_keys(rep);
            if let Some(u) = refusal {
                return Verdict::Uncertified(u);
            }
        }
        let inside = match &self.slots[i].body {
            SlotBody::Plain(t) => t.accepted(),
            SlotBody::Keys(_) => {
                let u = uncert_over(
                    &rule.id,
                    UncertifiedWhy::RuleNotLoaded,
                    "the loaded rule declares a key space but its slot holds one carrier: \
                     the monitor was built against a different policy"
                        .to_string(),
                    "slot body = Plain".to_string(),
                    "a partitioned rule needs a key table".to_string(),
                );
                count_uncertified(rep, u.why);
                charge_refusal_steps(rep, &steps); //
                return Verdict::Uncertified(u);
            }
        };
        // The payload buffer and the carrier are **disjoint fields** of the slot, so
        // denial can be built into one while reading the other.
        let slot = &mut self.slots[i];
        let tree = match &slot.body {
            SlotBody::Plain(t) => t,
            SlotBody::Keys(_) => unreachable!("checked above"), // panic-ok: the branch above returns for a Keys slot, so this arm is unreachable by construction
        };
        let verdict = build_verdict(
            &mut slot.payload,
            rule,
            inside,
            tree,
            candidate,
            &loaded.schema,
            store,
            loaded.max_denial_payload_bytes,
            rep,
        );
        rep.decision_steps += steps.used as u64;
        verdict
    }

    /// Warm decision on one key of a partitioned rule: pin the key from the candidate,
    /// find its carrier (binding + replaying that key's history if the key has never been
    /// resident), and read it. The table was allocated at load, so nothing here grows;
    /// only cost a new key can impose is a **metered** replay, and running out of budget
    /// is an `Uncertified`, never a partial answer.
    /// 2: the retention tick.** Cut the store to what the policy can still
    /// everything older than `now - max_window`, where `now` is the **newest committed stamp** (never
    /// wall clock, so a replay cuts identically) and `max_window` is the widest `within(T)` any loaded
    /// rule declares. Returns how many positions went.
    ///
    /// `Monitor::commit` deliberately does **not** do this: it takes `&Store`, and making retention
    /// implicit would turn every commit into a store mutation - a wider API decision than this step, so
    /// the host calls the tick between commits. Invariant the gate pins: after the tick, the oldest
    /// retained position **is** the window floor, so nothing held is invisible and nothing visible is
    /// held twice. With no `within(T)` rule the tick is a no-op (the count posture owns retention).
    pub fn retain_window(
        &mut self,
        loaded: &LoadedPolicy,
        store: &mut Store,
        budget: usize,
        rep: &mut Report,
    ) -> Result<usize, Uncertification> {
        // **: a rule with no time extent pins the whole history.** The tick's `max_window` is
        // widest `within(T)`, but cutting to that range also removes evidence an *unwindowed* rule still
        // reads - and one windowed rule would then permanently starve every unwindowed rule in the same
        // policy (a probe from review: `ever_revoked` = `past_open(1, n==2)` went from a certified `deny`
        // to `Uncertified(Truncated)` on every ask, with the rebuild-refusal counter moving on every tick).
        // It fails closed, so nothing is wrong - but memory never falls and the refusal is invisible.
        // So: if any loaded rule lacks a time extent, the tick declines, and the reason is published.
        // The mandatory extent (keyed AND unkeyed) is what unlocks the memory.
        //
        // The extent is read off the **rule**, at load (see `admit::rule_time_extent`), and the two
        // results are carried on the policy: `widest_time_extent` and `rules_without_time_extent`.
        // Reading the extent from `partition.key_time_window` instead asked a question only a
        // partitioned rule can answer, so an unpartitioned `within(T)` rule counted as unwindowed: a
        // policy of one keyed plus one unkeyed `within(T)` rule declined every tick and held the whole
        // horizon (200 000 events retained where the declared windows entitle it to 65, 21.1 MB instead
        // of 3.5 MB). The rule's own extent is the promise the tick is sized from, and it exists
        // whether or not the rule has a key table.
        let unwindowed = loaded.rules_without_time_extent;
        // The level is refreshed here as well as at load: the operator reads the run report, and
        // "why did nothing get cut" must be answerable from the same page as the decline count.
        rep.rules_without_time_extent = unwindowed as u64;
        if unwindowed > 0 {
            note_retention_declined(rep);
            return Ok(0);
        }
        let max_window = loaded.widest_time_extent;
        let now = match store.newest_time() {
            Some(t) => t,
            None => return Ok(0),
        };
        let window = match max_window {
            Some(w) => w,
            None => return Ok(0),
        };
        let dropped = store.truncate_older_than(now, window);
        if dropped > 0 {
            rep.time_dropped_total += dropped;
            // The cut's own footprint numbers, refreshed HERE. A trim lowers what the store is
            // using; whether it lowered what the store is *holding* is a different measurement, and
            // a report that refreshed only at commit would show the usage falling and never show the
            // reservation that stayed.
            Self::publish_store_levels(store, rep);
            // A tick can cut below a rule's *positional* lookback, and `rebuild` then refuses by its own
            // law (G56: rebuilding from a shortened history would answer a different question). That is
            // not a reason to skip the cut - the cut is what the declared window asks for - and not
            // reason to swallow the refusal either: it is counted, and every affected decide fails closed
            // exactly as the truncation law already makes it do. (sizes a `within(T)` rule's lookback
            // from the window instead of `build_depth` positions; then this counter stops moving.)
            if self.rebuild(loaded, store, budget, rep).is_err() {
                rep.retain_rebuild_refusals += 1;
            }
        }
        Ok(dropped)
    }

    fn decide_keyed(
        slots: &mut [Slot],
        arena: &mut partition::ReplayArena,
        probe: &mut crate::report::ProbeTally,
        loaded: &LoadedPolicy,
        store: &Store,
        i: usize,
        rule: &CompiledRule,
        plan: &PartitionPlan,
        candidate: &Event,
        budget: usize,
        rep: &mut Report,
        steps: &mut Steps,
        stale_state: bool,
    ) -> Verdict {
        // `body` and `payload` are destructured apart: the keyed read borrows the table,
        // and the denial is built into the slot's payload buffer at the same time.
        let Slot { body, payload, .. } = &mut slots[i];
        let table = match body {
            SlotBody::Keys(t) => t,
            SlotBody::Plain(_) => {
                let u = uncert_over(
                    &rule.id,
                    UncertifiedWhy::RuleNotLoaded,
                    "the loaded rule declares a key space but its slot holds one carrier"
                        .to_string(),
                    "slot body = Plain".to_string(),
                    "a partitioned rule needs a key table".to_string(),
                );
                count_uncertified(rep, u.why);
                charge_refusal_steps(rep, steps); //
                return Verdict::Uncertified(u);
            }
        };
        if table.value_not_interned {
            let u = uncert_over(
                &rule.id,
                UncertifiedWhy::ValueNotInterned,
                format!(
                    "a committed event for this rule carried an un-interned key value, so it could not be routed to any bound key; the table refused it rather than answer from a carrier that missed events (the under-deny class gate G24 refuses). Raise Caps::max_intern_entries / Caps::max_intern_bytes, or intern the committed values."
                ),
                format!("committed events refused = {}", table.intern_refused_feeds),
                "every committed key value must name an interned identity".to_string(),
            );
            count_uncertified(rep, u.why);
            charge_refusal_steps(rep, steps); //
            return Verdict::Uncertified(u);
        }
        // `admit` resolved these indices against the candidate's kind,
        // `applicability` has already type-checked the candidate against that same kind,
        // so an out-of-range index here is an admit invariant, not input.
        // the coordinates go into the monitor's **reused** buffer (capacity reserved
        // at `Monitor::new`), so the key-table probe costs `arity` clones and no allocation
        // the 1 alloc every keyed warm decision used to pay,
        // "keyed allow = 1.00 allocs").
        //  (gate G43): the buffer is asked for, not assumed.** Writing into
        // `arena.coords` without asking is half of the cap gap G43 closes: with
        // `max_replay_arena_bytes = 8` the reservation refused to size these buffers, the write
        // grew them anyway, and the run retained 256 B against a declared cap of 8. `coords_buf`
        // is the only way in now, and a `None` is the same designed refusal the metered-build
        // gate gives — and it fires **before** anything is written or bound, so the refusal
        // leaves the table exactly as it was and raising the cap reproduces the sufficient-cap
        // answer (the G28 / G32 invariant).
        let cand_arity = plan.cand_coords.len();
        if arena.coords_buf(cand_arity).is_none() {
            let u = arena_full_refusal(
                &rule.id,
                arena,
                "a keyed question needs the key's own coordinates",
            );
            count_uncertified(rep, u.why);
            charge_refusal_steps(rep, steps); //
            return Verdict::Uncertified(u);
        }
        arena.coords.clear();
        for f in plan.cand_coords.iter() {
            arena.coords.push(
                candidate
                    .fields
                    .get(*f as usize)
                    .cloned()
                    .expect("key coordinate out of range: admit/schema invariant violated"), // panic-ok: `admit` resolved the coordinate against the candidate kind and `applicability` re-checked the candidate against that kind; converting a missing coordinate into a default value would be the under-deny bug class
            );
        }
        // Ask for **both** buffers before the coordinate slice exists: `want_buf` is a method on
        // the whole arena, so it cannot be called while a borrow of `arena.coords` is live.
        let want_ready = match plan.kind_plan(candidate.kind) {
            Some(kp) => arena.want_buf(kp.route_slots.len()).is_some(),
            None => true,
        };
        let coords = &arena.coords[..];
        if let Some(v) = uninterned_coord(coords) {
            let u = uncert_over(
                &rule.id,
                UncertifiedWhy::ValueNotInterned,
                format!(
                    "the key coordinate `{v}` is a text the intern pool would not admit, so it has no canonical identity; key identity is interned identity, so binding it would be a second identity for one spelling. Refusing is the designed answer: raise Caps::max_intern_entries / Caps::max_intern_bytes, or intern this value."
                ),
                format!("key ({})", render_key(&coords)),
                "every key coordinate must name an interned value".to_string(),
            );
            count_uncertified(rep, u.why);
            charge_refusal_steps(rep, steps); //
            return Verdict::Uncertified(u);
        }
        let over_cap = |table: &PartitionTable, rep: &mut Report, coords: &[Value]| {
            // the disarm disclosure.** When this rule passed the eligibility line but
            // byte cap left its directory unarmed, the refusal says which number bound it, so
            // operator reads the price of arming at the point of the refusal instead of hunting for
            // it. A rule unarmed by one of the four predicate clauses gets the shipped note unchanged
            // there is no charge to name, because no directory was ever in reach for it.
            let disarmed = if plan.dir_total_cap_bytes > 0 {
                // ** this rule's own charge was within its per-rule ceiling; what bound it is
                // the policy-wide one, so the note says so and names the projected sum. Naming
                // per-rule cap here would point the operator at the wrong number to raise.
                format!(
                    " key_state_bytes_total would reach {} B > max_key_state_bytes_total = {} B; the \
                     per-key state directory is disarmed for this rule (the policy's total opt-in was \
                     already spent), so this key is refused rather than answered from state (raise \
                     max_key_state_bytes_total, or arm fewer keyed rules).",
                    plan.dir_cap_bytes, plan.dir_total_cap_bytes
                )
            } else if plan.dir_charge_refused > 0 {
                format!(
                    " key_state_bytes_per_rule = {} B > max_key_state_bytes_per_rule = {} B; the \
                     per-key state directory is disarmed for this rule, so this key is refused \
                     rather than answered from state (raise the cap to arm it).",
                    plan.dir_charge_refused, plan.dir_cap_bytes
                )
            } else {
                String::new()
            };
            //  (gate G55): the fallback disclosure.** A rule whose scan carrier the byte cap
            // would not pay keeps this refusal as its designed answer, so the note says which number
            // bound it and what arming the tier would cost.
            let scan_disarmed = if plan.scan_charge_refused > 0 {
                if plan.scan_total_cap_bytes > 0 {
                    format!(
                        " fallback_scan_bytes_total would reach {} B > max_fallback_scan_bytes_total \
                         = {} B; the exact-scan fallback is unarmed for this rule (the policy's scan \
                         budget was already spent), so an over-cap key is refused rather than \
                         recomputed (raise max_fallback_scan_bytes_total, or arm fewer keyed rules).",
                        plan.scan_cap_bytes, plan.scan_total_cap_bytes
                    )
                } else {
                    format!(
                        " fallback_scan_bytes_per_rule = {} B > max_fallback_scan_bytes_per_rule = {} \
                         B; the exact-scan fallback is unarmed for this rule, so an over-cap key is \
                         refused rather than recomputed (raise the cap to arm it: the tier answers \
                         any key by scanning the retained store, bounded at {} steps).",
                        plan.scan_charge_refused,
                        plan.scan_cap_bytes,
                        plan.scan_steps_bound
                    )
                }
            } else {
                String::new()
            };
            // The key-content ceilings, named only when one of them actually refused a bind: the
            // over-cap path is shared with the count cap, and whoever reads the verdict has to be able
            // to tell which of the three key ceilings bound. The bytes this key's coordinates carry
            // come from the same function the ceiling was compared against, so the number in the text
            // is the number that refused it.
            let content_note = if table.keys_over_key_bytes() + table.keys_over_key_table_bytes() > 0 {
                format!(
                    " Key-content ceilings on this table: MAX_KEY_BYTES = {} B ({} binds refused), \
                     MAX_KEY_TABLE_BYTES = {} B ({} binds refused); this key's coordinates carry {} B \
                     and the widest content ever seen at this table's bind funnel is {} B.",
                    table.key_bytes_ceiling(),
                    table.keys_over_key_bytes(),
                    table.key_table_bytes_ceiling(),
                    table.keys_over_key_table_bytes(),
                    partition::coordinate_charge_bytes(coords),
                    table.key_content_max(),
                )
            } else {
                String::new()
            };
            // The chain ceiling, named the same way: at the shipped default seed it is the mitigation
            // that carries the load, so whoever reads the verdict has to be able to see that a chain
            // bound this table rather than the count or the content.
            let probe_note = if table.keys_over_probe_chain() > 0 {
                format!(
                    " Probe-chain ceiling on this table: MAX_PROBE_CHAIN = {} steps ({} binds refused                      at the bind funnel); the longest run this table's indexes hold is {} probes. That                      ceiling is what refuses a caller who chooses hash inputs while                      Report::hash_seed_is_default = 1 — supply entropy via Caps::hash_seed, or raise                      the ceiling if an honest population is what you are seeing (an unaimed                      population at load factor 1/2 builds runs of ~10).",
                    table.probe_chain_ceiling(),
                    table.keys_over_probe_chain(),
                    table.probe_chain_max(),
                )
            } else {
                String::new()
            };
            let u = uncert_over(
                &rule.id,
                UncertifiedWhy::KeyCapExceeded,
                format!(
                    "key ({}) is not resident and the key table is at its cap; no key was \
                     evicted to make room, because an evicted carrier answers from missed \
                     events (gate G24). Refusing is the designed answer: raise \
                     MAX_KEYS_PER_RULE, or partition on a coarser coordinate.{}{}{}{}",
                    render_key(coords),
                    disarmed,
                    scan_disarmed,
                    content_note,
                    probe_note
                ),
                format!(
                    "keys_live = {}, keys refused = {}",
                    table.keys_live(),
                    table.keys_over_cap
                ),
                format!("MAX_KEYS_PER_RULE = {}", table.key_cap),
            );
            count_uncertified(rep, u.why);
            Verdict::Uncertified(u)
        };
        let mut slot = table.slot_of(coords, probe);
        //  **The maintained-state law, asked per key.** A dirty keyed slot is not evidence about every
        // key it holds: retention may have taken events of some keys and none of the one being asked
        // about, and the answer lives in that key's own coverage watermark, so the dirty gate in
        // `Monitor::decide` hands keyed slots here instead of refusing on the slot. `Intact` means every
        // position the store ever held is inside this key's considered interval — the carrier folded the
        // feeds the cut removed, so the whole-history claim still ranges over a complete word. Anything
        // else gets the refusal this site's caller used to give, with the failed condition quoted.
        // `slot.dirty` is NOT cleared: the slot stays stale for the other keys it holds.
        // Gate: `tests/fault_retention_polarity::a_keyed_carrier_that_attests_its_key_history_answers_across_the_cut`.
        //  **the count posture only, exactly as at the resident posture law.** A `within(T)` rule is
        // answered under #16b's slot-level window exemption and G57's window-attestation law; a per-key
        // claim about a whole word must not widen past the store's window attestation, which
        // `a_keyed_window_rule_skips_the_rebuild_when_the_cut_stayed_outside_its_attested_window` pins.
        if stale_state {
            let history = match slot {
                Some(s) => table.attest_key_history(s, store),
                None => partition::KeyHistory::Unobserved {
                    highest_discarded: partition::PartitionTable::highest_discarded(store),
                },
            };
            //  **the count posture only.** A rule with a declared `within(T)` answers a retention cut
            // under #16b's slot-level window exemption and G57's window-attestation law, where what has to
            // be attested is the **window** (`Store::intact_window` against the widest declared extent),
            // not one key's word. A per-key whole-word attestation must not stand in for that: it would
            // answer a windowed rule whose window the store cannot attest, which is exactly what
            // `a_keyed_window_rule_skips_the_rebuild_when_the_cut_stayed_outside_its_attested_window`
            // forbids. The two exemptions sit beside each other, one per posture.
            let per_key_exempt = table.declared_time_window().is_none()
                && matches!(history, partition::KeyHistory::Intact { .. });
            if !per_key_exempt {
                let u = uncert_over(
                    &rule.id,
                    UncertifiedWhy::Truncated,
                    format!(
                        "maintained state was invalidated by retention (revision {}); Monitor::rebuild must succeed before this rule can decide{} {}",
                        store.revision(),
                        why_not_exempt_keyed(loaded, table, store, candidate.time),
                        key_history_note(history, store),
                    ),
                    format!("store revision = {}, slots dirty = 1", store.revision()),
                    "maintained state must match the store revision".to_string(),
                );
                count_uncertified(rep, u.why);
                charge_refusal_steps(rep, steps); //
                return Verdict::Uncertified(u);
            }
        }
        // an over-cap table no longer ends the decision here. The refusal below is still
        // answer whenever the state directory cannot support an exact one; what is new is that
        // directory gets the chance first.
        if slot.is_none() && !table.is_over_cap() {
            let route = match plan.kind_plan(candidate.kind) {
                // the route tuple is built into a **capped** arena buffer, and `bind`
                // copies it into ledger-owned blocks inside the table. The `.to_vec()` that used
                // to sit here handed a route tuple to an uncounted owned buffer — the second
                // half of the gap gate G43 reddens.
                Some(kp) => {
                    if !want_ready {
                        let u = arena_full_refusal(
                            &rule.id,
                            arena,
                            "binding a non-resident key needs its route tuple",
                        );
                        count_uncertified(rep, u.why);
                        charge_refusal_steps(rep, steps); //
                        return Verdict::Uncertified(u);
                    }
                    PartitionPlan::key_route_into(kp, coords, &mut arena.want);
                    Some(&arena.want[..])
                }
                // The candidate's kind declares no feed coordinate, so no retained event
                // can carry this key's route: the answer is the empty-history one. It is
                // certified for two reasons and **both** run on this path (verified
                // claim this comment used to make on one of them)
                //   1. the table never refused a key — `is_over_cap` above and a `None`
                //      from `bind` below both end in `over_cap`, and the flag is sticky;
                //   2. the coverage gate below makes the fresh carrier walk the whole
                //      retained history before it may answer, so "empty" here means
                //      "considered every retained position and found nothing that feeds
                //      this key", not "did not look". Without (2) the answer would be
                //      the shipped shape: a carrier that never saw the invalidating event.
                None => None,
            };
            // a failed bind is no longer an immediate refusal — it is the same over-cap state
            // the directory below answers from (and if the directory cannot, the refusal it falls
            // through to is the one this site used to return).
            slot = table.bind(coords, route.unwrap_or(&[]), probe);
        }
        //  (gate G54): a key the residency table cannot hold is answered from state.** The
        // commit pass posted this route's feed count and its newest `build_depth` positions into
        // load-priced directory (`partition::PartitionTable::post`), so the fold is `build_depth`
        // events long — the same span-bounded argument uses for a first touch, from a posting
        // instead of from a store walk (`cold_replay_events` stays 0 and the decisions add no
        // `commit_store_scans`). Anything the directory cannot support exactly falls through
        // exactly the refusal the shipped build gave: `UncertifiedWhy::KeyCapExceeded`, with its payloads.
        if slot.is_none() {
            let req = match window_span(table, required_span(rule, store), store, candidate.time, &rule.id, rep) {
                Ok(s) => s,
                Err(u) => return Verdict::Uncertified(u),
            };
            let posted = match plan.kind_plan(candidate.kind) {
                Some(kp) => {
                    if !want_ready {
                        false
                    } else {
                        PartitionPlan::key_route_into(kp, coords, &mut arena.want);
                        table.fold_posted(
                            &arena.want[..],
                            plan,
                            kp,
                            coords,
                            store,
                            &loaded.guards,
                            steps,
                            rep,
                            req.from,
                            req.through,
                            req.oldest_retained,
                            candidate.time,
                        )
                    }
                }
                None => false,
            };
            if posted {
                if let Some(tree) = table.scratch_state() {
                    let inside = tree.accepted();
                    if !inside {
                        if let Some(u) = unattested_keyed_absence(rule, table, store, candidate.time, rep) {
                            count_uncertified(rep, u.why);
                            charge_refusal_steps(rep, steps);
                            return Verdict::Uncertified(u);
                        }
                    }
                    let verdict = build_verdict(
                        payload,
                        rule,
                        inside,
                        tree,
                        candidate,
                        &loaded.schema,
                        store,
                        loaded.max_denial_payload_bytes,
                        rep,
                    );
                    rep.decision_steps += steps.used as u64;
                    return verdict;
                }
            }
            //  (tier F, gate G55): the exact-scan fallback.** A key neither the residency table
            // nor the state directory can answer is answered by **recomputing** it from the retained
            // store — the cold arm's algorithm, metered, into this table's own scan carrier. This is
            // the tier that makes "every keyed query gets the correct answer whenever the retained
            // store supports one" true, and it is posture-independent: it also covers the shapes
            // directory must hand off (`build_depth = None`, a `fed by` subset, an `Nfa` carrier) at
            // cost of O(retained) steps instead of O(1). It is entered even when the candidate's kind
            // declares no feed plan or the arena buffers were refused, which is where the shipped build read
            // refusal that the cold arm reads as an empty-history verdict.
            if table.scan_armed() {
                // The table pins the coordinates itself (into its own reused buffer), because
                // `coords` borrows `arena.coords` while the scan needs `&mut arena` for its route
                // probes. `take_copy` would be the wrong tool here: it hands out a capacity-charged
                // **empty** buffer for the ledger, not a copy of anything.
                table.pin_scan_coords(coords);
                let scanned = table.fold_scanned(
                    plan,
                    plan.kind_plan(candidate.kind),
                    store,
                    &loaded.guards,
                    arena,
                    rep,
                    steps,
                    req.from,
                    req.through,
                    req.oldest_retained,
                );
                match scanned {
                    Ok(()) => {
                        if let Some(tree) = table.scan_state() {
                            let inside = tree.accepted();
                            if !inside {
                                if let Some(u) =
                                    unattested_keyed_absence(rule, table, store, candidate.time, rep)
                                {
                                    count_uncertified(rep, u.why);
                                    charge_refusal_steps(rep, steps);
                                    return Verdict::Uncertified(u);
                                }
                            }
                            let verdict = build_verdict(
                                payload,
                                rule,
                                inside,
                                tree,
                                candidate,
                                &loaded.schema,
                                store,
                                loaded.max_denial_payload_bytes,
                                rep,
                            );
                            rep.decision_steps += steps.used as u64;
                            return verdict;
                        }
                        charge_refusal_steps(rep, steps);
                        return over_cap(table, rep, arena.coords());
                    }
                    Err(why) => {
                        charge_refusal_steps(rep, steps); // the scan's work is billed
                        return scan_refusal(
                            &rule.id,
                            table,
                            why,
                            arena.coords(),
                            steps,
                            budget,
                            rep,
                        );
                    }
                }
            }
            charge_refusal_steps(rep, steps); // the work this refusal did is charged
            return over_cap(table, rep, coords);
        }
        let slot = match slot {
            Some(s) => s,
            None => {
                charge_refusal_steps(rep, steps); //
                return over_cap(table, rep, coords);
            }
        };
        // ---- coverage gate on ONE key (this slice + the interval) ----
        // The carrier may answer only once its covered interval contains the span this rule
        // needs **and** it has folded the rule's declared span of its own key's stream
        // fold half is what keeps a *sparse* key honest: it can consider tens of thousands
        // store positions and still hold fewer of its own events than its window can read.
        // If it has not, the key's own scan **resumes at the edge it stopped at**
        // (`partition::replay_into` skips what the carrier already considered), so a caller
        // with a 200-step budget converges on the answer a 100 000-step caller gets in one
        // call — gate G28(c), re-proved by G34 with the scan direction flipped.
        let req = match window_span(table, required_span(rule, store), store, candidate.time, &rule.id, rep) {
            Ok(s) => s,
            Err(u) => return Verdict::Uncertified(u),
        };
        // ---- -b: the resident carrier is back in the answer path under a window ----
        // The posture used to force a rebuild on EVERY decide, because the resident carrier folded
        // key's newest N own events wherever they sat and recorded no per-feed position, so it could
        // not say which of them were inside the window (9.00 charged steps / ~1.2 us and a growing
        // `rebuild_events` per ask — G57's cost contract). Now the keyed `past` carriers carry
        // position tags (`WindowState::slot_pos`, `WindowAggState::match_pos`), so the read filters
        // matches whose own feed sat below `floor`, and exact expiry is free: newest tag below
        // floor means the key IS its initial state.
        //
        // `floor` is an ARGUMENT threaded to `accepted_at`, never a carrier field: `holds()`
        // `accepted()` keep their other callers (commit-time evaluation, `Monitor::rebuild`, the cold
        // arm, directory postings), which would otherwise read a floor left behind by a previous
        // decide. A caller with no window passes `i64::MIN` and the tag check is a no-op.
        //
        // The license is `window_resident_exact()`: EVERY carrier of this rule's tail must carry tags.
        // `prev` / `since` / `count` tails and open `past[lo..]` do not, so they keep the rebuild
        // named remaining work, not a silently missed fast path.
        let resident_exact = table.window_resident_exact();
        let floor = if resident_exact { req.from } else { i64::MIN };
        if (table.key_window() > 0 && !resident_exact)
            || !table.covers(slot, req.from, req.through, req.oldest_retained)
        {
            // still in force for untagged tails: with the posture on and no tags, the bounded
            // walk answers, because a carrier that read pre-window evidence cannot be read as if it
            // had not.
            // ----: the arena gate ----
            // A metered build needs the arena's buffers (feed tuple, key route, coordinates).
            // If the declared cap is smaller than what this rule's own plan requires,
            // build is **refused**: growing past a published cap is the unbounded-growth class
            //  )
            // class gate G28 keeps dead. The watermark is untouched, so raising the cap
            // asking again is the same computation a sufficient cap would have run.
            if !arena.fits() && !partition::fault_unbounded_arena() {
                let u = arena_full_refusal(
                    &rule.id,
                    arena,
                    "a metered carrier build needs the tuples of its own plan",
                );
                count_uncertified(rep, u.why);
                charge_refusal_steps(rep, steps); //
                return Verdict::Uncertified(u);
            }
            // The replay is about to refill the coordinate buffer with this key's own
            // coordinates; pin a copy here so a refusal can name the key it was asked about.
            // A first-touch build allocates on `bind` anyway, so this is not the warm path.
            // ** the pin is a ledger-owned copy (charged, peak-tracked, settled below),
            // not an uncounted `to_vec()`.
            let pinned_key: Option<Vec<Value>> = arena.take_copy(cand_arity);
            // The build runs whether or not the gate is armed: `fault-partial-carrier` (
            // G28 control) disables the *refusal*, not the scan, so the fault reproduces
            // exactly — a truncated carrier answering definitely — instead of turning into
            // different bug (an empty carrier answering).
            if !table.replay_into(slot, plan, store, &loaded.guards, arena, rep, steps) {
                let (covered_from, covered) = match table.carrier(slot) {
                    Some(c) => c.covered_span(),
                    None => (0, -1),
                };
                // `replay_into` refilled the coordinate buffer with the bound key's own
                // coordinates, which are the ones this decision pinned, so the payload can
                // name the key without a fresh `Vec`.
                let covered_key = match pinned_key.as_ref() {
                    Some(v) => render_key(&v[..]),
                    // The copy cap would not hold the pin, so the coordinate buffer — which
                    // `replay_into` refilled with this same key's coordinates — names it.
                    None => render_key(arena.coords()),
                };
                if let Some(v) = pinned_key.as_ref() {
                    arena.release_copy(v.capacity());
                }
                let u = short_carrier_refusal(
                    &rule.id,
                    &format!("the carrier of key ({covered_key})"),
                    covered_from,
                    covered,
                    &req,
                    steps.used,
                    budget,
                );
                count_uncertified(rep, u.why);
                // the old exhaustion path returned *before* charging, so a refusal
                // that had already walked 67 events billed 0 steps and a retry looked free.
                charge_refusal_steps(rep, steps);
                if fault_partial_carrier() {
                    // G28 control: answer from the partial carrier anyway. This is this slice,
                    // and the gate exists to make this line expensive to keep.
                } else {
                    return Verdict::Uncertified(u);
                }
            }
        }
        // ---- posture law at the RESIDENT site ----
        // A bounded build that completed inside the window still cannot vouch for the part of
        // window retention took, unless it holds the rule's full quota of this key's own feeders
        // with the quota met, every dropped position is older than everything the automaton keeps,
        // so it cannot change the state. Below the quota it could, and answering from the initial
        // state is the wrong-`allow` this posture exists to remove. The cold arm applies the same
        // test (`!stopped_at_span` && the floor cut in), so warm and cold agree (G22's law).
        //
        // **The floor test is per posture, and #24 was this site reading only one of them.** Under a
        // declared window, only a cut that reaches inside the window takes evidence the rule can
        // read; under the count posture the lookback is a count of **this key's own** events, so any
        // drop reaches it and the quota below is what settles it. That is the same `window_armed`
        // split the scan arm (`fold_into_scratch`) and the cold keyed arm already run; reading only
        // the window form made the count posture answer "nothing was cut into my lookback", and a
        // warm ask returned `Allow` from a one-feeder key history while the cold ask of the same
        // store refused `Truncated` — a wrong absence and a warm/cold split at once. Gate:
        // `tests/fault_retention_polarity::the_keyed_lookback_is_counted_per_key_and_a_cut_that_reaches_it_is_refused`.
        // Control: `fault-keyed-absence-floor-blind`.
        if table.cut_reaches_the_lookback(store, req.from) {
            let short = match (table.needed_folds(), table.folded_of(slot)) {
                (Some(d), Some(f)) => f < d,
                (Some(_), None) => true,
                _ => false,
            };
            // a proved **monotone** match is not disturbed by what the window lost. If
            // carrier already accepts, the tail's `lo` own witnesses are inside what it holds, which
            // is inside the window, and older evidence can only add matches — so the refusal below,
            // which exists to protect *absence* verdicts, would be an over-refusal. Cold applies
            // same test, so warm == cold (G22's law) holds either way.
            let settled = table.monotone_witness().is_some()
                && matches!(table.state(slot), Some(t) if t.accepted_at(floor));
            // **A bare-word factor's reach is this key's whole own word** ( r77 / r268 /
            // r328). `pattern::whole_word_claim` names the tails whose match is a property of the word as
            // a unit — `Test(g)` is "the word is exactly one event satisfying g", `Epsilon` is "the word is
            // empty", `Seq` splits it — and for a keyed rule that word is every event this key ever fed.
            // Such a tail declares no fold quota (`needed_folds() == None`), so the quota test above cannot
            // see it, and the carrier answers over the own-events the store still happens to hold: the
            // certified `Deny` of a 102-event own word and the certified `Allow` of the 1-event word left by
            // a cut were both published, from the same key, with the position the `Deny` cited still in the
            // store. Under the (c) law the claim is over the key's own history and the engine answers only
            // while the retained part provably covers it, so the second answer is a refusal, not a re-answer.
            // Cold applies the same test (`decide_keyed_cold`), so warm == cold (G22's law) holds either way.
            // Control: `fault-keyed-word-reach-blind`.
            // **…unless this key's carrier attests its own history.** The reach is the whole own word,
            // and `attest_key_history` is the per-key proof that the carrier has considered every
            // position the store ever held — the discarded ones included, whose feeds it folded before
            // the cut. A bare-word claim over that carrier's word is a claim over the key's whole
            // history, so the refusal below would be an over-refusal; the cold arm has no carrier to
            // attest from and keeps refusing, which is the restated warm/cold law (cold may refuse where
            // warm certifies, and its refusal names the missing attestation).
            //  **the count posture only.** A rule with a declared `within(T)` is answered under #16b's
            // slot-level window exemption and G57's window-attestation law; this per-key attestation is a
            // claim about the key's *whole word*, not about a window, and letting it speak for a windowed
            // rule would widen past the store's window attestation — which
            // `a_keyed_window_rule_skips_the_rebuild_when_the_cut_stayed_outside_its_attested_window`
            // exists to forbid. The two exemptions sit beside each other, one per posture.
            let history = table.attest_key_history(slot, store);
            let attested_intact =
                table.declared_time_window().is_none() && matches!(history, partition::KeyHistory::Intact { .. });
            let word_reach = !fault_keyed_word_reach_blind()
                && table.needed_folds().is_none()
                && crate::pattern::whole_word_claim(&rule.tail)
                && !attested_intact;
            if (short || word_reach) && !settled {
                // `replay_into` refilled the coordinate buffer with this key's own coordinates,
                // which is what the payload names (same as the short-carrier refusal below).
                let key_name = render_key(arena.coords());
                rep.uncertified_truncated += 1;
                charge_refusal_steps(rep, steps); //
                let w = table.key_window();
                let quota = table.needed_folds().unwrap_or(0);
                let folded = table.folded_of(slot).unwrap_or(0);
                let (reach, cap_tail) = if word_reach {
                    (
                        format!(
                            "this rule's tail contains a bare-word factor (`Test` / `Epsilon` / `All` / \
                             `Seq` / `Star` / `~`), whose match is a property of the whole word: over a \
                             keyed rule that word is every event this key ever fed, and a dropped \
                             position cannot be ruled out as one of them. {}",
                            key_history_note(history, store),
                        ),
                        "bare-word tail: the reach is this key's whole own word".to_string(),
                    )
                } else if w == 0 {
                    (
                        "this rule declares no window, so its lookback is a count of this key's own \
                         events and a dropped position cannot be ruled out as one of them".to_string(),
                        "no declared window: the reach is a count of own events".to_string(),
                    )
                } else {
                    (
                        format!(
                            "the keyed window (W = {w} positions) reaches below the oldest retained \
                             position"
                        ),
                        format!("window = {w} positions"),
                    )
                };
                return Verdict::Uncertified(uncert_over(
                    &rule.id,
                    UncertifiedWhy::Truncated,
                    format!(
                        "{reach}; the carrier of key ({key_name}) holds {folded} of the {quota} of its \
                         own feeders this rule declares it needs, so a feeder that retention took could \
                         still rank inside the lookback, and refusing is the designed answer"
                    ),
                    format!("key ({key_name}), folded {folded} of quota {quota}"),
                    format!(
                        "oldest retained position = {}, dropped = {}, {}",
                        store.first_pos(),
                        store.dropped(),
                        cap_tail,
                    ),
                ));
            }
        }
        let tree = match table.state(slot) {
            Some(t) => t,
            None => {
                // After a replay the coordinate buffer holds this key's own coordinates
                // (`replay_into` refills it), which is what the payload names.
                charge_refusal_steps(rep, steps); //
                return over_cap(table, rep, arena.coords());
            }
        };
        let inside = tree.accepted_at(floor);
        if !inside {
            if let Some(u) = unattested_keyed_absence(rule, table, store, candidate.time, rep) {
                count_uncertified(rep, u.why);
                charge_refusal_steps(rep, steps);
                return Verdict::Uncertified(u);
            }
        }
        let verdict = build_verdict(
            payload,
            rule,
            inside,
            tree,
            candidate,
            &loaded.schema,
            store,
            loaded.max_denial_payload_bytes,
            rep,
        );
        rep.decision_steps += steps.used as u64;
        verdict
    }
}

/// A key, rendered for a payload (`(agent: 1, path: 0)`), bounded in the unit the finding
/// measured: **bytes handed to the caller**. The defect was that an over-cap decision embedded
/// the oversized key text, which measured 66 108 B and 19 allocations for a single ask — 132 MB
/// of prose for 2 000 asks about one hostile key. A refusal has to *identify* the key, not
/// reprint it, so past [`REFUSAL_KEY_RENDER_BYTES`] the rendering keeps a prefix and appends the
/// elided count, the full length and a digest of the whole key. Short keys — every key the gates
/// and the published rows use — render exactly as they always did.
fn render_key(coords: &[Value]) -> String {
    #[cfg(feature = "fault-refusal-key-verbatim")]
    {
        render_key_verbatim(coords)
    }
    #[cfg(not(feature = "fault-refusal-key-verbatim"))]
    {
        render_key_bounded(coords)
    }
}

/// The defect, kept compilable as the mutation control for `tests/fault_refusal_prose_size`:
/// every coordinate formatted whole and joined, no ceiling in sight.
#[cfg(feature = "fault-refusal-key-verbatim")]
fn render_key_verbatim(coords: &[Value]) -> String {
    coords
        .iter()
        .map(|v| v.to_string())
        .collect::<Vec<String>>()
        .join(", ")
}

#[cfg(not(feature = "fault-refusal-key-verbatim"))]
fn render_key_bounded(coords: &[Value]) -> String {
    let mut out = String::new();
    let mut digest = PROSE_DIGEST_OFFSET;
    let mut full = 0usize;
    for (i, v) in coords.iter().enumerate() {
        if i > 0 {
            prose_fold(&mut digest, ", ");
            full += 2;
            let room = REFUSAL_KEY_RENDER_BYTES - out.len();
            push_bounded(&mut out, ", ", room);
        }
        match v {
            // The two variants that carry caller text are hashed in place: formatting them into
            // a temporary first would pay for the very bytes the refusal is not allowed to print.
            Value::Entity(s) => emit_coord(&mut out, &mut digest, &mut full, "@", Some(s), ""),
            Value::UninternedText(t) => {
                emit_coord(&mut out, &mut digest, &mut full, "", Some(t.text()), "")
            }
            // `text#{id}` and nothing else, deliberately: this string is inside the stored denial
            // digest, and by the time a denial reaches here the ask has already been screened for
            // table identity (`Monitor::decide`), so every value in scope came from one table and the
            // id is unambiguous. Appending the token would move every stored disclosure digest for no
            // honesty gain. A cross-table ask says so in its own words instead
            // (`UncertifiedWhy::TextTableIdentity`).
            Value::Text(s) => emit_coord(&mut out, &mut digest, &mut full, &format!("text#{}", s.id()), None, ""),
            Value::Int(x) => emit_coord(&mut out, &mut digest, &mut full, &format!("{x}"), None, ""),
            Value::Decimal(x) => emit_coord(&mut out, &mut digest, &mut full, &format!("{x}"), None, "/1000"),
            Value::Bool(b) => emit_coord(&mut out, &mut digest, &mut full, &format!("{b}"), None, ""),
        }
    }
    if out.len() < full {
        out.push_str(&format!(
            "… {} B elided of {} B, key digest {:016x}",
            full - out.len(),
            full,
            digest,
        ));
    }
    out
}

/// One coordinate into the bounded rendering. `head` and `tail` are short and shape-determined;
/// `body` is the only part that can be long, it is caller text so it is **escaped** (audit
/// injection), and it is hashed rather than formatted whole. `full` counts the bytes the escaped
/// rendering would need, which is what the `… N B elided of M B` marker is a statement about; the
/// digest keeps folding the text as authored, so the key identity does not depend on the escaping.
fn emit_coord(
    out: &mut String,
    digest: &mut u64,
    full: &mut usize,
    head: &str,
    body: Option<&str>,
    tail: &str,
) {
    prose_fold(digest, head);
    if let Some(b) = body {
        prose_fold(digest, b);
    }
    prose_fold(digest, tail);
    let room = REFUSAL_KEY_RENDER_BYTES - out.len();
    push_bounded(out, head, room);
    *full += head.len();
    if let Some(b) = body {
        let room = REFUSAL_KEY_RENDER_BYTES - out.len();
        let (_written, total) = crate::render::escape_control_bounded_into(out, b, room);
        *full += total;
    }
    let room = REFUSAL_KEY_RENDER_BYTES - out.len();
    push_bounded(out, tail, room);
    *full += tail.len();
}

/// Append at most `room` bytes, never splitting a UTF-8 character (a key may be any text a
/// caller chose, and slicing it at a byte index would panic inside a refusal).
fn push_bounded(out: &mut String, text: &str, room: usize) {
    if room == 0 || text.is_empty() {
        return;
    }
    if text.len() <= room {
        out.push_str(text);
        return;
    }
    let mut cut = room;
    while cut > 0 && !text.is_char_boundary(cut) {
        cut -= 1;
    }
    out.push_str(&text[..cut]);
}

/// The ids of the loaded policy, as a refusal names them. The defect: `Monitor::decide`'s
/// unknown-rule note joined **every** loaded id (139 allocations per ask at 128 rules, and rule
/// ids are free-form strings, so nothing bounded the note). The fix keeps the part that makes the
/// refusal actionable — the id that was asked for, which the caller already has, and the count —
/// and caps the list itself by both entries and bytes, identifying the whole set by digest.
fn loaded_ids_note(loaded: &LoadedPolicy) -> String {
    #[cfg(feature = "fault-refusal-ids-whole")]
    {
        let ids: Vec<String> = loaded.rules.iter().map(|r| r.id.clone()).collect();
        if ids.is_empty() { "none".to_string() } else { ids.join(", ") }
    }
    #[cfg(not(feature = "fault-refusal-ids-whole"))]
    {
        let mut out = String::new();
        let mut digest = PROSE_DIGEST_OFFSET;
        let mut shown = 0usize;
        for (i, r) in loaded.rules.iter().enumerate() {
            prose_fold(&mut digest, &r.id);
            if i + 1 < loaded.rules.len() {
                prose_fold(&mut digest, ", ");
            }
            if shown >= REFUSAL_ID_LIST_MAX || out.len() >= REFUSAL_ID_LIST_BYTES {
                continue;
            }
            if shown > 0 {
                out.push_str(", ");
            }
            // The id is caller text; the digest above folds the ids as authored, so the id set is
            // still identified exactly even where the excerpt is escaped.
            crate::render::escape_control_into(&mut out, &r.id);
            shown += 1;
        }
        let elided = loaded.rules.len() - shown;
        if elided > 0 {
            out.push_str(&format!(
                "… {} of {} ids elided, id-set digest {:016x}",
                elided,
                loaded.rules.len(),
                digest,
            ));
        }
        if out.is_empty() {
            "none".to_string()
        } else {
            out
        }
    }
}

/// FNV-1a's published 64-bit offset basis and prime.
const PROSE_DIGEST_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const PROSE_DIGEST_PRIME: u64 = 0x0000_0100_0000_01b3;

/// Fold text into a prose digest. Unkeyed on purpose: this is not a lookup key and not policy
/// identity — those go through the keyed hashes in `partition` / `value` — it is a short
/// reference a host can recompute from data it already holds to confirm *which* key, or which id
/// set, a refusal means. The digest is never compared by the engine.
fn prose_fold(digest: &mut u64, text: &str) {
    prose_fold_bytes(digest, text.as_bytes());
}

/// The same fold over raw bytes, so a payload can digest witness positions as well as text.
fn prose_fold_bytes(digest: &mut u64, b: &[u8]) {
    let mut i = 0;
    // Eight bytes per round: the only cost this adds to a refusal is one pass over bytes the bind
    // funnel already touched, and a byte-at-a-time fold measured +35 us on a 64 KiB key. Word-wise
    // keeps the same chain (one multiply per word, the tail byte-wise) at an eighth of the rounds.
    while i + 8 <= b.len() {
        let w = u64::from_le_bytes([
            b[i],
            b[i + 1],
            b[i + 2],
            b[i + 3],
            b[i + 4],
            b[i + 5],
            b[i + 6],
            b[i + 7],
        ]);
        *digest = (*digest ^ w).wrapping_mul(PROSE_DIGEST_PRIME);
        i += 8;
    }
    while i < b.len() {
        *digest = (*digest ^ b[i] as u64).wrapping_mul(PROSE_DIGEST_PRIME);
        i += 1;
    }
}

/// The most a refusal may spend naming a key, in bytes of rendered text, and the upper bound on
/// the elision marker that follows it ("… N B elided of M B, key digest <16 hex>", both counts
/// `usize::MAX`-wide). Stated as constants so a gate bounds a refusal by arithmetic instead of
/// fitting a number to the current wording.
pub const REFUSAL_KEY_RENDER_BYTES: usize = 96;
pub const REFUSAL_KEY_MARKER_BOUND: usize = 96;

/// The most a refusal may spend listing the ids a policy loaded: at most this many ids, at most
/// this many bytes of joined id text, plus this bound on the `… N of M ids elided, id-set digest
/// <16 hex>` marker that follows them.
pub const REFUSAL_ID_LIST_MAX: usize = 16;
pub const REFUSAL_ID_LIST_BYTES: usize = 512;
pub const REFUSAL_ID_MARKER_BOUND: usize = 96;

/// The newest store position a carrier must have **considered** before it may answer this
/// store definitely: the newest retained position. The rule's declared span is what makes
/// that the right target — `availability` has already refused any store that no longer
/// retains `rule.span.hi` positions of history, so a carrier that has walked every retained
/// position has necessarily walked the whole span the rule inspects.
///
/// This is the quantity the coverage watermark is compared against, and it is the whole
/// the fix: completeness is *measured*, never inferred from `dirty` or from the mere
/// fact that a build was started.
pub fn required_through(store: &Store) -> i64 {
    store.entries().last().map(|e| e.pos as i64).unwrap_or(-1)
}

/// The span a carrier must have considered before it may answer **this** rule, in absolute
/// store positions.
///
/// `through` is the newest retained position (the earlier `required_through`). `from` is the oldest
/// position the rule's declared span can reach: `required_through - build_depth + 1`, clamped
/// to the oldest retained position. `folds` is the rule's fold quota — the same number, read
/// as "positions of the stream this carrier actually reads", because a keyed carrier's rings
/// are indexed by its own key's events (`needed_folds` in `partition`). `oldest_retained`
/// witnesses the one case where the quota does not have to be met: if the carrier considered
/// everything the store retains, there is no older history to have missed.
#[derive(Clone, Copy, Debug)]
pub struct RequiredSpan {
    pub from: i64,
    pub through: i64,
    pub folds: Option<usize>,
    pub oldest_retained: i64,
}

/// Publish a declined retention tick. The counter is the only place an operator can see that memory
/// is not falling and why, so the gate that claims the decline is published goes red when this stops
/// moving.
#[cfg(not(feature = "fault-retention-decline-unpublished"))]
fn note_retention_declined(rep: &mut Report) {
    rep.retain_skipped_unbounded += 1;
}

/// Mutation control: the tick still declines (no verdict moves) and the counter stays flat, so a
/// policy pinned at its horizon is indistinguishable from a healthy one in the run report.
#[cfg(feature = "fault-retention-decline-unpublished")]
fn note_retention_declined(_rep: &mut Report) {}

pub fn required_span(rule: &CompiledRule, store: &Store) -> RequiredSpan {
    let through = required_through(store);
    let oldest_retained = store.first_pos() as i64;
    let from = match rule.build_depth {
        Some(d) => (through - d as i64 + 1).max(oldest_retained),
        None => oldest_retained,
    };
    RequiredSpan {
        from,
        through,
        folds: rule.build_depth,
        oldest_retained,
    }
}

/// Resume one **unpartitioned** carrier's coverage under the meter; the scan direction is
/// newest-first.
///
/// The **start of the build is chosen from the newest end**: for a rule with a declared span
/// (`req.folds`), a fresh carrier only needs the last `req.folds` retained positions, because
/// its rings are that long and nothing older can change one bit of what it reports
/// (`pattern::suffix_local_bounded`). So the bounded build starts at `len - folds` and never
/// walks the rest of the store — `cold_replay_events` is bounded by the declared span, not by
/// the history (gate G33). The folds themselves still go **oldest → newest**, because
/// carriers are incremental ascending machines: `commit` overwrites the ring slot that ages
/// out and `last_pos` is the read point, so applying an older position after a newer one would
/// splice a hole into the state.
///
/// A carrier that already has a covered interval is **resumed**, not restarted: only
/// pending newest stretch is folded, which is what makes repeated small budgets converge
/// (gate G28(c), re-proved by G34). A rule with no declared span to stop at
/// (`req.folds == None`: a `#` counter, a regex subtree, an open window) starts at the oldest
/// retained position, exactly as before the change, and that is counted too (`full_builds`).
///
/// `Err((covered_from, covered_through))` says the budget ran out and where the covered
/// interval now stands, so the refusal can name both edges and the point the next call
/// resumes. Events replayed here are counted as cold replays and as store scans, so
/// repair is visible in the ledger without a stopwatch.
fn resume_carrier_plain(
    tree: &mut Carrier,
    loaded: &LoadedPolicy,
    store: &Store,
    steps: &mut Steps,
    rep: &mut Report,
    req: RequiredSpan,
) -> Result<(), (i64, i64)> {
    let entries = store.entries();
    if entries.is_empty() {
        rep.full_builds += 1;
        return Ok(());
    }
    let first = store.first_pos() as i64;
    let (raw_from, raw_through) = tree.covered_span();
    let fresh = raw_from > raw_through;
    let start = if fresh {
        match req.folds {
            // the last `hi` retained positions, chosen from the newest end
            Some(d) => entries.len().saturating_sub(d),
            None => 0,
        }
    } else {
        (raw_through + 1 - first).max(0).min(entries.len() as i64) as usize
    };
    if fresh && start > 0 {
        // The declared span trimmed the store: this build will not look at the older
        // `entries.len() - start` positions at all.
        rep.bounded_builds += 1;
    } else {
        rep.full_builds += 1;
    }
    if !fresh {
        // The published number behind "this build continued rather than restarted" — the same
        // counter on both metered build paths (`resume_carrier_plain` here,
        // `partition::PartitionTable::replay_into` for a key).
        rep.scan_resumes += 1;
    }
    let mut i = start;
    while i < entries.len() {
        let e = &entries[i];
        if (e.pos as i64) <= raw_through {
            // already folded by a commit pass or an earlier scan: re-folding would
            // double-count it in the rings
            i += 1;
            continue;
        }
        if !steps.charge(1) {
            return Err(tree.covered_span());
        }
        tree.commit(e.pos, store.entry_ref(e), &loaded.guards, rep, steps);
        tree.mark_covered(e.pos as i64);
        rep.cold_replay_events += 1;
        rep.commit_store_scans += 1;
        i += 1;
    }
    Ok(())
}

/// The refusal every metered build path returns when the carrier it just built does not cover
/// the span: exhaustion, with **both coverage edges**, the required span and the resume point
/// in the payload, extended to the interval. Gate G28 asserts no definite verdict comes from such a carrier; G29 that this path
/// charged; G34 that the resume advances the interval from the newest end.
///  (tier F, gate G55): the honest refusal when even the exact scan cannot answer.** Every
/// reason maps to the class that names the missing evidence, and no new `UncertifiedWhy` variant is
/// minted (gate G54's taxonomy arm keeps that a checked property). A scan that ran out of steps is
/// `BudgetExhausted` — not `KeyCapExceeded`, which is what the shipped build printed when a fold stopped early
/// the key was not the problem, the budget was.
fn scan_refusal(
    id: &str,
    table: &partition::PartitionTable,
    why: partition::ScanWhy,
    coords: &[Value],
    steps: &Steps,
    budget: usize,
    rep: &mut Report,
) -> Verdict {
    let bound = table.scan_steps_bound();
    let u = match why {
        partition::ScanWhy::Budget => uncert_over(
            id,
            UncertifiedWhy::BudgetExhausted,
            format!(
                "key ({}) is not resident, so the answer is recomputed from the retained store; that \
                 scan is bounded at {} steps (load-declared: probe + fold over at most store_horizon \
                 positions), and this decision's budget was {budget}. {}; no verdict was taken from a \
                 partial scan (the law gate G28 keeps).",
                render_key(coords),
                bound,
                if bound < budget {
                    "Raise Caps::max_fallback_scan_steps_per_rule above that ceiling, or the \
                     per-decision budget to at least it"
                } else {
                    "Raise this decision's budget to at least the declared bound"
                },
            ),
            format!(
                "{} is what bound it: raise {} and the same computation answers",
                if bound < budget {
                    "The rule's declared scan ceiling"
                } else {
                    "This decision's budget"
                },
                if bound < budget {
                    "Caps::max_fallback_scan_steps_per_rule above the ceiling"
                } else {
                    "the per-decision budget to at least the declared bound"
                }
            ),
            format!("scan bound = {bound} steps"),
        ),
        partition::ScanWhy::NotInterned(pos) => uncert_over(
            id,
            UncertifiedWhy::ValueNotInterned,
            format!(
                "retained event {pos} carries an un-interned key value on the route of key ({}), so a \
                 scan of the retained store is not complete; folding past it would answer from a \
                 history that missed an event, which is the under-deny class gate G24 refuses.",
                render_key(coords)
            ),
            format!("scan stopped at position {pos}"),
            "every committed key value must name an interned identity".to_string(),
        ),
        partition::ScanWhy::Copy => uncert_over(
            id,
            UncertifiedWhy::ReplayArenaFull,
            format!(
                "the scan for key ({}) needs a route tuple the declared copy cap \
                 (Caps::max_route_copy_bytes) would not hold; skipping the position would be an \
                 under-deny, so the scan stopped. This is the same refusal the metered-build path \
                 gives (gate G32/G43).",
                render_key(coords)
            ),
            format!("steps used = {}", steps.used),
            format!("scan bound = {bound} steps"),
        ),
        // The scan ran to its bound and the carrier still does not cover the span the rule needs, or
        // the tier was never armed for this call. Either way the refusal class the shipped build gave stands.
        partition::ScanWhy::Truncated => uncert_over(
            id,
            UncertifiedWhy::Truncated,
            format!(
                "key ({}) is not resident and a scan of the retained store reached its oldest \n                 retained position without collecting the own-key feeders rule {id} declares \n                 it needs; retention has dropped positions, so this key's own history may begin \n                 below the floor and an absence verdict from here would be an under-deny (gate G56).",
                render_key(coords),
            ),
            format!(
                "scan probes = {}, folds = {}",
                table.scan_probes(),
                table.scan_folds()
            ),
            format!("scan bound = {bound} steps"),
        ),
        partition::ScanWhy::Short | partition::ScanWhy::Disarmed => uncert_over(
            id,
            UncertifiedWhy::KeyCapExceeded,
            format!(
                "key ({}) is not resident and neither the state directory nor a full scan of the \
                 retained store produced a carrier that covers the span rule {} needs; refusing is \
                 the designed answer rather than a verdict from an incomplete carrier.",
                render_key(coords),
                id
            ),
            format!("scan probes = {}, folds = {}", table.scan_probes(), table.scan_folds()),
            format!("scan bound = {bound} steps"),
        ),
    };
    count_uncertified(rep, u.why);
    Verdict::Uncertified(u)
}

/// The refusal a tier-F scan hands back: the class that names the missing evidence.
fn short_carrier_refusal(
    rule_id: &str,
    what: &str,
    covered_from: i64,
    covered_through: i64,
    req: &RequiredSpan,
    steps_used: usize,
    budget: usize,
) -> Uncertification {
    uncert_over(
        rule_id,
        UncertifiedWhy::BudgetExhausted,
        format!(
            "{what} covers retained history over the interval [{covered_from}, \
             {covered_through}] and must cover [{}, {}] to answer this rule ({} positions of \
             the older edge missing); the answer is exhaustion, not a partial carrier. The \
             build is resumable: its range is bounded at the newest end by the rule's declared \
             span, and the fold resumes above {covered_through} rather than restarting, \
             so repeated small budgets converge to the verdict one large budget gives \
             (budget of {budget} steps, {steps_used} charged).",
            req.from,
            req.through,
            (covered_from - req.from).max(0),
        ),
        format!(
            "covered_from = {covered_from}, covered_through = {covered_through}, required_from \
             = {}, required_through = {}, watermark lag = {} positions, steps used = {steps_used}",
            req.from,
            req.through,
            (req.through - covered_through).max(0),
        ),
        format!("decision budget = {budget} steps"),
    )
}

/// a refusal must charge the work it did. Every exit from a decision whose meter has
/// already started adds `steps.used` to `decision_steps`, so a caller cannot retry its way
/// through an unpriced amount of engine work. `fault-uncounted-refusal` restores the old
/// invisible refusals; gate G29 goes red under it.
fn charge_refusal_steps(rep: &mut Report, steps: &Steps) {
    if fault_uncounted_refusal() {
        return;
    }
    rep.decision_steps += steps.used as u64;
}

/// G28 mutation control: treat a carrier whose watermark is short of the span as if it were
/// complete, i.e. this slice bug on purpose. Off by default; shows G28 going red
/// under it. Nothing else in the crate branches on this feature.
fn fault_partial_carrier() -> bool {
    cfg!(feature = "fault-partial-carrier")
}

/// G29 mutation control: refusal paths stop charging the meter (restored). Off by
/// default; shows G29 going red under it.
fn fault_uncounted_refusal() -> bool {
    cfg!(feature = "fault-uncounted-refusal")
}

/// The refusal, in one place: a keyed question needs tuple buffers that
/// declared `Caps::max_replay_arena_bytes` cannot hold, so the engine refuses rather than grow
/// past a published cap or answer from a carrier that missed events (the shipped class gate G28
/// keeps dead, and the G26 / G32 cap-gap class gate G43 keeps red). The watermark is untouched,
/// so raising the cap and asking again is the same computation a sufficient cap would have run.
fn arena_full_refusal(id: &str, arena: &partition::ReplayArena, need: &str) -> Uncertification {
    uncert_over(
        id,
        UncertifiedWhy::ReplayArenaFull,
        format!(
            "{need}, and the replay arena (cap {} B) cannot hold the {} B of tuples this rule's \
             declared plan needs; the engine refuses rather than grow past a published cap or \
             answer from a carrier that missed events. Raise Caps::max_replay_arena_bytes to at \
             least {} B.",
            arena.cap_bytes(),
            arena.needed_bytes(),
            arena.needed_bytes(),
        ),
        format!(
            "arena needed = {} B, arena cap = {} B, tuple-copy cap = {} B, copies refused = {}",
            arena.needed_bytes(),
            arena.cap_bytes(),
            arena.copies().cap(),
            arena.copies().refused(),
        ),
        format!("max_replay_arena_bytes = {} B", arena.cap_bytes()),
    )
}

/// Fold one cold path's arena ledger into the run's counters: a cold `decide` owns its arena for
/// the length of the call, so `peak` there is that call's residency and `bytes_total` its tally.
fn note_arena_copies(rep: &mut Report, ledger: &partition::CopyLedger) {
    rep.arena_free_bytes += ledger.bytes_total();
    rep.arena_free_peak = rep.arena_free_peak.max(ledger.peak() as u64);
    rep.route_copies_total += ledger.handed_out();
    rep.route_copy_refused += ledger.refused();
}

fn count_uncertified(rep: &mut Report, why: UncertifiedWhy) {
    match why {
        UncertifiedWhy::Truncated => rep.uncertified_truncated += 1,
        UncertifiedWhy::HorizonExceeded => rep.horizon_exceeded += 1,
        UncertifiedWhy::BudgetExhausted => rep.budget_exhausted += 1,
        UncertifiedWhy::RuleNotLoaded => rep.rule_not_loaded += 1,
        UncertifiedWhy::KeyCapExceeded => rep.uncertified_key_cap += 1,
        UncertifiedWhy::ValueNotInterned => rep.uncertified_value_not_interned += 1,
        UncertifiedWhy::ReplayArenaFull => rep.uncertified_arena_full += 1,
        UncertifiedWhy::TextTableIdentity => rep.text_table_mismatch += 1,
        UncertifiedWhy::StoreIdentity => rep.store_mismatch += 1,
    }
}

/// The rule id a whole-policy refusal is attributed to. `admit` uses the same spelling for its
/// policy-level refusals (`TooManyRules`, `MixedLiteralTextTables`), so a reader sees one convention
/// for "this is not about one rule".
const POLICY_SCOPE: &str = "<policy>";

/// The refusal a store mismatch produces. Both store tokens are named, and the remedy is the one that
/// actually works: a fresh `Monitor` for the new store (the carriers are the whole problem), not a
/// re-commit against it.
fn store_identity_uncert(rule_id: &str, (a, b): (u64, u64)) -> Uncertification {
    uncert_over(
        rule_id,
        UncertifiedWhy::StoreIdentity,
        format!(
            "this monitor's maintained state was built from store {a} and this question asks about \
             store {b}. A `Monitor` caches windows, counters and key tables keyed by rule index, with \
             no store in the key, so answering would report the first store's history as the second \
             one's: the failure this prevents is a `forbid` rule denying on an **empty** store because the \
             monitor had been committed against a non-empty one. `revision` cannot tell the two stores \
             apart (it restarts at 0 for every store), so the store's own token is the only honest \
             check. Remedy: one `Monitor` per `Store` — build a fresh monitor for store {b} (its \
             first commit or ask binds it). Re-pointing a monitor at a second store is never safe: the \
             carriers are the whole problem, and re-committing does not rebuild them from a history the \
             first store never contained."
        ),
        format!("stores bound / asked: {a} and {b}"),
        "one store per monitor — a monitor's carriers are a cache of that store's history",
    )
}

/// The two tables that do not agree for this question, if any.
///
/// Three things can hold text identity: the table the policy's literals were minted by
/// (`LoadedPolicy::text_table`), the table the store's retained values came from
/// (`Store::text_table`, plus `Store::text_table_second` when the store itself mixes tables), and the
/// table the candidate's text values came from. Text identity being **in play** at all is the
/// precondition: an int-only policy over an int-only store is not held hostage by this check, and the
/// check costs one pass over at most 8 candidate fields plus three number comparisons — never per
/// atom, never per retained value.
///
/// `fault-symbol-table-ignored` makes this notice nothing, which is the finding as measured: every
/// comparison then runs across tables.
fn text_table_conflict(
    loaded: &LoadedPolicy,
    store: &Store,
    candidate: Option<&Event>,
) -> Option<(u32, u32)> {
    #[cfg(feature = "fault-symbol-table-ignored")]
    {
        let _ = (loaded, store, candidate);
        None
    }
    #[cfg(not(feature = "fault-symbol-table-ignored"))]
    {
        let policy_table = loaded.text_table.unwrap_or(crate::value::NO_TABLE);
        let store_table = store.text_table();
        let store_second = store.text_table_second();
        // The candidate's table, if it carries text at all. `Event`'s fields are at most
        // `MAX_FIELDS_PER_KIND`, so this is a bounded scan, not a history walk.
        let mut cand_table = crate::value::NO_TABLE;
        if let Some(c) = candidate {
            for v in c.fields.iter() {
                if let Value::Text(s) = v {
                    cand_table = s.table();
                    break;
                }
            }
        }
        if policy_table == crate::value::NO_TABLE
            && store_table == crate::value::NO_TABLE
            && cand_table == crate::value::NO_TABLE
        {
            // No text identity anywhere in scope: nothing to alias.
            return None;
        }
        // The store mixes tables: whatever the policy says, its retained values were minted by two
        // tables and cannot be compared to each other, let alone to a literal.
        if store_second != crate::value::NO_TABLE {
            return Some((store_table, store_second));
        }
        if policy_table != crate::value::NO_TABLE && store_table != crate::value::NO_TABLE && policy_table != store_table
        {
            return Some((policy_table, store_table));
        }
        if policy_table != crate::value::NO_TABLE && cand_table != crate::value::NO_TABLE && policy_table != cand_table {
            return Some((policy_table, cand_table));
        }
        if store_table != crate::value::NO_TABLE && cand_table != crate::value::NO_TABLE && store_table != cand_table {
            return Some((store_table, cand_table));
        }
        None
    }
}

/// The refusal this produces. Names both numbers and the remedy, because "uncertified" without the
/// two table ids is not actionable: the caller has to know whether to re-intern its events or reload
/// the policy against the store's table.
fn text_table_uncert(rule_id: &str, (a, b): (u32, u32)) -> Uncertification {
    uncert_over(
        rule_id,
        UncertifiedWhy::TextTableIdentity,
        format!(
            "this question would compare text values minted by two different intern tables \
             (table {a} and table {b}). Text identity is (id, table), and every table mints its ids \
             from 0, so an id from one is not the same spelling as the same id in the other: answering \
             would be a guess about which spelling the policy meant, in one direction a false deny, in \
             the other a rule that quietly stops firing. Remedy: mint the policy's literals, the store's \
             values and the candidate's values in one `TextIntern`; after a policy reload, re-load \
             against the table the retained values came from, or build a fresh store from the new table.",
        ),
        format!("the two tables that do not agree: {a} and {b}"),
        "one text table per (policy, store, candidate) triple",
    )
}

/// The value, if any, that carries its own text instead of an interned identity
/// (`Value::UninternedText`, the bypass path). A key space may not use one.
fn uninterned_coord(coords: &[Value]) -> Option<&Value> {
    coords
        .iter()
        .find(|v| matches!(v, Value::UninternedText(_)))
}

/// The route half of one keyed commit step.
///
/// Returns the `routes` entry this event feeds — the entry whose bound slots the fan-out
/// walks — or `None` when nothing feeds. Two shapes, and the choice between them is
/// published counter rather than a code reader's guess
///
/// * **indexed (shipping):** hash the feed tuple in place out of the event's field vector,
///   probe the flat pool, confirm against the stored coordinates. `Report::route_index_probes`.
///   The un-interned-coordinate test (`partition::feed_has_uninterned`) reads the same
///   fields in place, and it is only run at all when the kind's declared sorts make an
///   un-interned text possible (`KindPlan::feed_can_be_uninterned`) — `Report::feed_text_probes`
///   counts the scans that were required, so "the probe was skipped" is a measurement, not an
///   assumption.
/// * **tuple (fallback):** the earlier shape — materialize the feed tuple into the monitor's
///   reused buffer (or, if the arena could not be reserved, a counted free allocation)
///   binary-search the sorted route table. `Report::route_index_fallbacks`.
///
/// Both shapes end at the same commit-time binding: when nothing resident owns the tuple
/// and the plan proves the tuple **is** a key tuple (`PartitionPlan::feed_determines_key`,
/// checked at load), the event names its own key and the table binds it. That is the only
/// place the steady path still builds a tuple, and it happens once per **key**
/// (`keys_materialized_eagerly`), not once per event.
pub fn route_and_bind(
    plan: &partition::PartitionPlan,
    kp: &partition::KindPlan,
    ev: crate::value::EventRef<'_>,
    table: &mut partition::PartitionTable,
    arena: &mut partition::ReplayArena,
    rep: &mut Report,
    used_arena: &mut bool,
    probe: &mut crate::report::ProbeTally,
) -> Option<usize> {
    if table.route_index_usable() {
        if kp.feed_can_be_uninterned {
            //  ruling rule 3: a feed coordinate the intern pool refused cannot match any
            // bound key (bound coordinates are interned identities). Feeding it to nothing
            // would leave a carrier that silently missed events — the under-deny class gate G24
            // refuses — so the table goes sticky and the counter names it.
            rep.feed_text_probes += 1;
            if partition::feed_has_uninterned(ev.fields, &kp.feed).is_some() {
                table.value_not_interned = true;
                table.intern_refused_feeds += 1;
                return None;
            }
        }
        rep.route_index_probes += 1;
        let mut entry = table.route_lookup_fields(plan, ev.kind, ev.fields, probe);
        if entry.is_none() && table.materialize {
            entry = bind_eager_from_event(plan, ev, table, arena, rep, used_arena, probe);
        }
        return entry;
    }
    // The earlier shape, kept reachable and counted.
    rep.route_index_fallbacks += 1;
    let a = &mut *arena;
    let mut owned: Option<Vec<Value>> = None;
    let fell_back = partition::fault_unbounded_arena() || a.route.capacity() == 0;
    let route = match partition::route_probe(
        plan,
        ev.kind,
        ev.fields,
        &mut a.route,
        &mut owned,
        &mut a.copies,
    ) {
        Some(r) => r,
        None => {
            partition::settle_copy(&mut owned, &mut a.copies);
            return None;
        }
    };
    if fell_back {
        // The arena could not serve this probe (a cap below what the rule's plan needs, or
        // `fault-unbounded-arena` control): the tuple was allocated **through the ledger**, so
        // its bytes are a tally, its peak is a level, and the declared
        // `Caps::max_route_copy_bytes` bounds it.
        rep.arena_fallbacks += 1;
    } else {
        *used_arena = true;
    }
    let mut entry;
    if uninterned_coord(route).is_some() {
        table.value_not_interned = true;
        table.intern_refused_feeds += 1;
        entry = None;
    } else {
        entry = table.route_entry_of(route, probe);
        if entry.is_none() && table.materialize {
            entry = bind_eager_from_route(route, table, probe);
        }
    }
    partition::settle_copy(&mut owned, &mut a.copies);
    entry
}

///  binding from an event the route index could not place: build the tuple once (this is
/// per-key cost, not a per-event one) and hand it to the same `bind_eager` the tuple shape
/// uses, so the two shapes cannot drift in what they bind or in the coverage credit they give.
fn bind_eager_from_event(
    plan: &partition::PartitionPlan,
    ev: crate::value::EventRef<'_>,
    table: &mut partition::PartitionTable,
    arena: &mut partition::ReplayArena,
    rep: &mut Report,
    used_arena: &mut bool,
    probe: &mut crate::report::ProbeTally,
) -> Option<usize> {
    let mut owned: Option<Vec<Value>> = None;
    let a = &mut *arena;
    let fell_back = partition::fault_unbounded_arena() || a.route.capacity() == 0;
    let route = match partition::route_probe(
        plan,
        ev.kind,
        ev.fields,
        &mut a.route,
        &mut owned,
        &mut a.copies,
    ) {
        Some(r) => r,
        None => {
            partition::settle_copy(&mut owned, &mut a.copies);
            return None;
        }
    };
    if fell_back {
        rep.arena_fallbacks += 1;
    } else {
        *used_arena = true;
    }
    let out = bind_eager_from_route(route, table, probe);
    partition::settle_copy(&mut owned, &mut a.copies);
    out
}

fn bind_eager_from_route(
    route: &[Value],
    table: &mut partition::PartitionTable,
    probe: &mut crate::report::ProbeTally,
) -> Option<usize> {
    // Bound, declared, charged: the cap is the already-declared `max_keys_per_rule`, the byte
    // ceiling is `Report::key_table_reserve_bytes` (charged by `admit`), and the new keys are
    // published (`keys_materialized_eagerly` / `keys_eagerly_refused`). A refusal here is
    // same refusal decide would have hit: sticky `over_cap`, and a later decision about
    // non-resident key is `UncertifiedWhy::KeyCapExceeded`.
    if table.bind_eager(route, probe).is_some() {
        table.route_entry_of(route, probe)
    } else {
        None
    }
}

/// Cold path for a partitioned rule: build one carrier for the pinned key and replay only
/// the retained events that feed it. Same semantics as the warm path by construction
/// gate G22 asserts warm == cold on a key-isolating trace, and the `tri` collapse (G23)
/// asserts the keyed verdicts equal the monomorphised ones the differential already pins.
fn decide_keyed_cold(
    rule: &CompiledRule,
    plan: &PartitionPlan,
    loaded: &LoadedPolicy,
    store: &Store,
    candidate: &Event,
    budget: usize,
    rep: &mut Report,
) -> Verdict {
    let mut coords: Vec<Value> = Vec::with_capacity(plan.cand_coords.len());
    for f in plan.cand_coords.iter() {
        coords.push(
            candidate
                .fields
                .get(*f as usize)
                .cloned()
                .expect("key coordinate out of range: admit/schema invariant violated"), // panic-ok: as in `Monitor::decide_keyed`, `admit` + `applicability` prove the index
        );
    }
    if let Some(v) = uninterned_coord(&coords) {
        // The cold arm refuses for the same reason as the warm arm, with the same class
        // routing on an un-interned coordinate matches **no** retained event, so the answer
        // would come from an empty carrier. That is an under-deny, and G22 pins warm == cold.
        rep.uncertified_value_not_interned += 1;
        return Verdict::Uncertified(uncert_over(
            &rule.id,
            UncertifiedWhy::ValueNotInterned,
            format!(
                "the key coordinate `{v}` is a text the intern pool would not admit, so it has no canonical identity; cold replay would route on a tuple no committed event can ever carry. Refusing is the designed answer: raise Caps::max_intern_entries / Caps::max_intern_bytes, or intern this value."
            ),
            format!("key ({})", render_key(&coords)),
            "every key coordinate must name an interned value".to_string(),
        ));
    }
    // The cold arm has no monitor, so it borrows the same reused-buffer machinery for
    // duration of the replay (`partition::ReplayScratch`): the per-event feed tuple and
    // pinned key's route tuple live in buffers reserved once here, not in a `Vec` per event.
    let mut arena =
        partition::ReplayArena::new(loaded.max_replay_arena_bytes, loaded.max_route_copy_bytes);
    //  (gate G43):** this used to be `ReplayArena::new(usize::MAX / 2)` — a cap that bound
    // nothing, and a warm / cold asymmetry no differential arm was looking. The cold arm now
    // carries the same declared caps the monitor carries and refuses with the same class when
    // they are too small for the plan (gate G22 pins warm == cold, refusal included).
    if !arena.reserve(plan.max_route_arity(), plan.cand_coords.len()) {
        rep.uncertified_arena_full += 1;
        note_arena_copies(rep, arena.copies());
        return Verdict::Uncertified(arena_full_refusal(
            &rule.id,
            &arena,
            "cold replay of a partitioned rule needs the tuples of its own plan",
        ));
    }
    let has_route = plan.kind_plan(candidate.kind).is_some();
    if let Some(kp) = plan.kind_plan(candidate.kind) {
        PartitionPlan::key_route_into(kp, &coords, &mut arena.want);
    }
    let mut tree = state::build_state_bounded(
        &rule.tail,
        loaded.store_horizon,
        true,
        loaded.witness_queue_slots(),
        loaded.window_repr,
        // The cold keyed replay builds the carrier the loader priced, so it reads the same posture
        // decision the residency carriers do.
        // the cold tier armed tags from `plan.key_window` alone, so a `within(T)` rule's cold
        // carrier came back untagged and answered `holds()` - the same fail-open as the table's seven sites.
        crate::pattern::position_tags_armed(if plan.key_time_window.is_some() {
            1
        } else {
            plan.key_window
        }),
    );
    let mut steps = Steps::new(budget);
    // the **scan** runs right to left and stops at the rule's declared span — a probe
    // counts this key's feeder events from the newest end until the carrier has enough of them
    // (`req.folds`), and the fold pass then walks that bounded range oldest -> newest, because
    // the carriers are incremental ascending machines. Same rule, same bound and same verdict
    // as the warm key bind it has to agree with (G22 pins warm == cold; G34 pins the direction
    // flip moving no verdict in either arm; G33 pins the event count).
    let entries = store.entries();
    let req = required_span(rule, store);
    //  window posture: the probe, the fold and the completeness law all live inside
    // declared window. With the knob off, win_from is the count-window floor and win_stop is 0,
    // i.e. exactly the walk every existing gate is written.
    // Replace, not clamp (see `PartitionTable::apply_window`): a cold arm that kept the count
    // span while declaring a window answers `allow` from a four-position walk.
    // this is where an absent key actually lands, and it was still branching on
    // `plan.key_window` - so under `within(T)` the probe and the fold walked the whole retained store
    // (62 steps / 61 probes measured) and the completeness law then refused, because the retention tick
    // had cut positions below that range. The floor comes from the time axis, via the one function
    // table uses, so tier F and the table cannot disagree about where the window starts.
    let time_floor = plan.key_time_window.and_then(|t| partition::PartitionTable::time_floor_pos(store, t));
    let win_from: i64 = match time_floor {
        Some(f) => f,
        None if plan.key_window == 0 => req.from,
        None => req.through.saturating_sub(plan.key_window as i64) + 1,
    };
    let win_stop: usize = if time_floor.is_none() && plan.key_window == 0 {
        0
    } else {
        (win_from - store.first_pos() as i64).max(0) as usize
    };
    let mut start = 0usize;
    let mut stopped_at_span = false;
    // the same witness-monotone test the table made at load (one definition
    // `partition::monotone_witness_of`), so cold cannot refuse where tier F answered.
    let witness = partition::monotone_witness_of(&rule.tail);
    let mut witnesses = 0usize;
    let mut proved = false;
    if let Some(d) = req.folds {
        if has_route {
            let mut probe_want: Vec<Value> = match arena.take_copy(plan.cand_coords.len()) {
                Some(v) => v,
                None => {
                    // The declared copy cap would not hold the probe's own copy of the key's
                    // route tuple: refuse the build rather than answer from a scan that stopped
                    // early, which is the same class as the arena refusal above.
                    rep.uncertified_arena_full += 1;
                    note_arena_copies(rep, arena.copies());
                    return Verdict::Uncertified(arena_full_refusal(
                        &rule.id,
                        &arena,
                        "the span-bounded probe needs its own copy of the key's route tuple",
                    ));
                }
            };
            let mut counted = 0usize;
            let mut i = entries.len();
            while i > win_stop {
                i -= 1;
                let e = &entries[i];
                let ep = match plan.kind_plan(e.kind()) {
                    Some(p) => p,
                    None => continue,
                };
                let mut owned: Option<Vec<Value>> = None;
                let eroute = match partition::route_probe(
                    plan,
                    e.kind(),
                    store.fields(e),
                    &mut arena.route,
                    &mut owned,
                    &mut arena.copies,
                ) {
                    Some(r) => r,
                    None => {
                        partition::settle_copy(&mut owned, &mut arena.copies);
                        continue;
                    }
                };
                if uninterned_coord(eroute).is_some() {
                    // The probe sees it too: refusing is the same decision the fold pass makes
                    // (an un-interned feed value cannot be routed, and answering as if it had
                    // been folded would be an under-deny). Leave the boundary at the store's
                    // oldest end so the refusal below is the one that fires.
                    partition::settle_copy(&mut owned, &mut arena.copies);
                    start = 0;
                    break;
                }
                // The probe compares against its **own** copy of the key's route tuple:
                // fold pass below keeps using the candidate-kind tuple it prepared up front,
                // and a probe that overwrote it would change the fold pass.
                PartitionPlan::key_route_into(ep, &coords, &mut probe_want);
                if partition::key_cmp(eroute, &probe_want[..]) != core::cmp::Ordering::Equal {
                    continue;
                }
                counted += 1;
                if counted >= d {
                    start = i;
                    stopped_at_span = true;
                    break;
                }
                if let Some((lo, gid)) = witness {
                    // count witnesses with the tail's own guard, so the probe can stop at
                    // newest one that settles the match instead of at the quota. Same accounting as
                    // the fold's commit pass: the probe step is already charged, the atoms are
                    // tallied into `Report::guard_atoms_evaluated`.
                    let wctx = crate::partition::KeyCtx {
                        coord_of_field: &ep.coord_of_field,
                        values: &coords,
                    };
                    if loaded.guards[gid]
                        .eval_keyed_charged(store.entry_ref(e), Some(&wctx), rep)
                        == Some(true)
                    {
                        witnesses += 1;
                        if witnesses >= lo {
                            start = i;
                            proved = true;
                            break;
                        }
                    }
                }
            }
            arena.release_copy(probe_want.capacity());
        }
    }
    if stopped_at_span {
        rep.bounded_builds += 1;
    } else {
        rep.full_builds += 1;
    }
    // The fold lives inside the window too: clamping only the probe charges a store-length fold
    // and then reports a bound that is not the cost.
    let start = if start < win_stop { win_stop } else { start };
    // A ranged loop, not an index-walk with `continue`s inside: the filter arms below skip
    // entries that are not this key's, and an index walk would spin on them.
    for idx in start..entries.len() {
        let e = &entries[idx];
        if !steps.charge(1) {
            rep.budget_exhausted += 1;
            rep.decision_steps += steps.used as u64;
            // The mutant below is the bug the budget-monotonicity law forbids: the fold ran out of
            // steps, and the code answers from the half-folded carrier as if it had not.
            #[cfg(feature = "fault-budget-settles-partial")]
            break;
            #[cfg(not(feature = "fault-budget-settles-partial"))]
            return Verdict::Uncertified(uncert_over(
                &rule.id,
                UncertifiedWhy::BudgetExhausted,
                format!(
                    "cold replay for key ({}) exhausted its budget after {} events",
                    render_key(&coords),
                    e.pos.saturating_sub(store.first_pos()) + 1
                ),
                format!("steps used = {}", steps.used),
                format!("cold replay budget = {budget} steps"),
            ));
        }
        rep.cold_replay_events += 1;
        if !has_route {
            continue;
        }
        let ep = match plan.kind_plan(e.kind()) {
            Some(p) => p,
            None => continue,
        };
        let mut owned: Option<Vec<Value>> = None;
        let eroute = match partition::route_probe(
            plan,
            e.kind(),
            store.fields(e),
            &mut arena.route,
            &mut owned,
            &mut arena.copies,
        ) {
            Some(r) => r,
            None => {
                partition::settle_copy(&mut owned, &mut arena.copies);
                continue;
            }
        };
        if uninterned_coord(eroute).is_some() {
            // Same sticky refusal as the warm arm, reached the same way: this event should
            // have fed the carrier being replayed, and answering without it is an under-deny.
            rep.uncertified_value_not_interned += 1;
            partition::settle_copy(&mut owned, &mut arena.copies);
            note_arena_copies(rep, arena.copies());
            return Verdict::Uncertified(uncert_over(
                &rule.id,
                UncertifiedWhy::ValueNotInterned,
                format!(
                    "retained event {} carries an un-interned key value, so cold replay for this key is not complete; refusing is the designed answer (gate G22 pins warm == cold, and neither may answer from a missed event)",
                    e.pos
                ),
                format!("replay stopped at position {}", e.pos),
                "every committed key value must name an interned identity".to_string(),
            ));
        }
        if partition::key_cmp(eroute, &arena.want[..]) != core::cmp::Ordering::Equal {
            continue;
        }
        let ctx = crate::partition::KeyCtx {
            coord_of_field: &ep.coord_of_field,
            values: &coords,
        };
        tree.commit_keyed(
            e.pos,
            store.entry_ref(e),
            &loaded.guards,
            Some(&ctx),
            rep,
            &mut steps,
        );
    }
    // **G56: the floor is not evidence about this key.** The probe above counted this key's own
    // feeders from the newest end; if it never collected the rule's declared count of them and
    // store has dropped positions, the window is incomplete — the feeders retention took may be
    // ones the rule needs. Same law tier F now applies (`partition::ScanWhy::Truncated`); without it
    // the cold arm answers `Allow` where the full history says `Deny`.
    // Per posture: under a position window only retention that cuts INTO the window is missing
    // evidence the rule can read; under the count posture the retained floor says nothing about
    // this key at all (gate G56).
    // Dropped positions are `[0, first_pos)`; the window is `[win_from, through]`. They intersect
    // only when `first_pos` is above the window floor — and `win_from` can be negative, in which
    // case the window starts before the store ever began and retention cannot have cut into it.
    let floor_cut_in = if plan.key_window > 0 {
        store.first_pos() as i64 > win_from.max(0)
    } else {
        store.first_pos() > 0
    };
    // ** r77 / r268 / r328, the cold half of the same law as the resident site:** a **bare-word tail**
    // ranges over the whole word, which for a keyed rule is every event this key ever fed. `req.folds` is
    // `None` for such a tail, so the quota probe below cannot see it, and cold replay over the shortened own
    // word certifies the answer the full history denies (cold `Allow` over one retained own event where the
    // key's 102-event own word answers `Deny`). Refusing here is what keeps warm == cold (G22) *and*
    // honest. Control: `fault-keyed-word-reach-blind`.
    let word_reach = !fault_keyed_word_reach_blind()
        && req.folds.is_none()
        && crate::pattern::whole_word_claim(&rule.tail);
    if has_route && word_reach && !stopped_at_span && floor_cut_in && !proved {
        rep.decision_steps += steps.used as u64;
        note_arena_copies(rep, arena.copies());
        let u = uncert_over(
            &rule.id,
            UncertifiedWhy::Truncated,
            format!(
                "cold replay for key ({}) ranges over this key's whole own word: the tail is a bare-word \
                 factor (`Test` / `Epsilon` / `All` / `Seq` / `Star` / `~`), whose match is a property of \
                 the word as a unit, and {} positions have been dropped, so the retained store is not that \
                 word and refusing is the designed answer (the keyed whole-word reach, on top of gate G56). \
                 per-key attestation: a one-shot decide keeps no carrier and no ingest record, so it holds \
                 no observation of what the cut took from this key's history; the resident route answers \
                 that question from the coverage watermark its own commit pass left behind.",
                render_key(&coords),
                store.first_pos(),
            ),
            format!("cold replay events = {}", rep.cold_replay_events),
            format!("oldest retained position = {}", store.first_pos()),
        );
        count_uncertified(rep, u.why);
        return Verdict::Uncertified(u);
    }
    if has_route && req.folds.is_some() && !stopped_at_span && floor_cut_in && !proved {
        rep.decision_steps += steps.used as u64;
        note_arena_copies(rep, arena.copies());
        let u = uncert_over(
            &rule.id,
            UncertifiedWhy::Truncated,
            format!(
                "cold replay for key ({}) walked the retained store to its oldest position without \n                 finding the {} own-key feeders this rule declares it needs; {} positions have \n                 been dropped, so this key's window is not provably complete and refusing is the \n                 designed answer (gate G56).",
                render_key(&coords),
                req.folds.unwrap_or(0),
                store.first_pos(),
            ),
            format!("cold replay events = {}", rep.cold_replay_events),
            format!("oldest retained position = {}", store.first_pos()),
        );
        count_uncertified(rep, u.why);
        return Verdict::Uncertified(u);
    }
    let inside = tree.accepted();
    rep.decision_steps += steps.used as u64;
    note_arena_copies(rep, arena.copies());
    verdict_from(rule, inside, &tree, candidate, loaded, store, rep)
}

/// G6 mutation control. With `--features fault-silent-truncate`, the availability
/// checks are skipped, i.e. the kernel silently re-decides over the shortened history.
/// Off by default; shows the red run.
fn fault_silent_truncate() -> bool {
    cfg!(feature = "fault-silent-truncate")
}

/// ** r77 / r268 / r328, the keyed whole-word-reach mutant** (`tests/fault_retention_polarity`). A tail
/// built from the bare-word factorization nodes (`Test`, `Epsilon`, `All`, `Seq`, `Star`, `~`) is a claim
/// about the **whole word**, and for a keyed rule that word is every event this key ever fed; a position
/// retention dropped cannot be ruled out as one of them. This feature makes both keyed sites blind to that
/// reach — the fold quota alone then decides, and such a tail declares no quota — so the engine answers over
/// whatever own events the store still happens to hold: the same key certifies `Deny` over its 102-event
/// word and `Allow` over the 1-event remainder, with the position the `Deny` cited still retained.
fn fault_keyed_word_reach_blind() -> bool {
    cfg!(feature = "fault-keyed-word-reach-blind")
}

/// #16b's mutation control: the rebuild exemption stops asking the store whether the declared window is
/// still intact end-to-end, so a keyed windowed rule is excused from rebuilding even when the discard
/// reached **inside** its window. Gate:
/// `tests/fault_retention_polarity::a_keyed_window_rule_skips_the_rebuild_when_the_cut_stayed_outside_its_attested_window`.
fn fault_rebuild_exemption_unattested() -> bool {
    cfg!(feature = "fault-rebuild-exemption-unattested")
}

/// Why the retention exemption did **not** apply, in the note's words. Each arm below is one of the
/// conditions the exemption needs, so a refusal names the condition that failed instead of pointing at
/// `Monitor::rebuild` generically.
fn why_not_exempt(loaded: &LoadedPolicy, body: &SlotBody, store: &Store, now: i64) -> String {
    match body {
        SlotBody::Plain(_) => " (this rule's carrier is unpartitioned and carries no position tags, so \
                                its read cannot be filtered to the declared window; refusing is the \
                                honest answer until unkeyed carriers are tagged)".to_string(),
        SlotBody::Keys(t) => why_not_exempt_keyed(loaded, t, store, now),
    }
}

/// The keyed arm of [`why_not_exempt`], reachable from inside `decide_keyed`, where the slot body is
/// already borrowed mutably as the key table and only the table is to hand. One definition of the
/// clause, so the slot-level refusal and the per-key refusal cannot drift in wording.
fn why_not_exempt_keyed(
    loaded: &LoadedPolicy,
    t: &partition::PartitionTable,
    store: &Store,
    now: i64,
) -> String {
    match policy_time_promise(loaded) {
        None => " (some rule in this policy declares no time extent, so no window in it is \
                 attestable)".to_string(),
        Some(widest) => format!(
            " (this keyed rule's carriers are {} and the store attests an intact window of {} against \
             the widest declared extent {})",
            if t.window_resident_exact() { "window-exact" } else { "not window-exact" },
            store.intact_window(now),
            widest,
        ),
    }
}

/// The per-key half of a keyed whole-word refusal, in the note's words — the same discipline as
/// [`why_not_exempt`]: name the condition that failed, with its numbers, instead of pointing at
/// retention generically.
///
/// The question is the one the store cannot answer for itself. `Store::first_pos()` names the oldest
/// position it still holds, so "did this cut take an event of **this** key" is a question about
/// positions that are gone; the answer is the key's own coverage watermark — `covered_from` /
/// `covered_through`, the `bind_scan` commit credit, and the interval they consider — which is exactly
/// what [`PartitionTable::attest_key_history`] reads and what is quoted here.
fn key_history_note(history: partition::KeyHistory, store: &Store) -> String {
    let cut = format!(
        "oldest retained position = {}, dropped = {}, highest discarded = {}",
        store.first_pos(),
        store.dropped(),
        partition::PartitionTable::highest_discarded(store),
    );
    match history {
        partition::KeyHistory::Unobserved { .. } => format!(
            "per-key attestation: this key's carrier has an empty coverage interval, so it has \
             considered nothing of this key's history and cannot attest to any of it ({cut})"
        ),
        partition::KeyHistory::Holed { covered_from, covered_through, bind_scan, .. } => format!(
            "per-key attestation failed at the hole: this key's carrier folded through {covered_through} \
             while its bind floor is {bind_scan}, so the positions between are neither folded nor proved \
             not to feed it (covered_from {covered_from}; {cut})"
        ),
        partition::KeyHistory::Unattested { considered_from, considered_through, .. } => format!(
            "per-key attestation failed at the coverage edges: this key's carrier considered \
             [{considered_from}, {considered_through}], which does not span the store's whole history, so \
             a feed of this key may sit in a range this carrier never saw ({cut}); a monitor minted after \
             the cut, or a carrier built by a span-bounded walk, has no observation below its own lower \
             edge to attest from"
        ),
        partition::KeyHistory::Intact { considered_from, considered_through, .. } => format!(
            "per-key attestation holds: this key's carrier considered [{considered_from}, \
             {considered_through}], which spans every position the store ever held, so the condition that \
             failed is the coverage / fold test quoted above ({cut})"
        ),
    }
}

/// The time promise the availability question may be asked against, or `None` when it has to be asked in
/// positions. Both numbers are already on the policy and cost no per-rule memory — which matters, because
/// `CompiledRule` is priced at 512 B a rule by gate G45 against a 168 B ledger margin, and 16 B a rule is
/// 272 B at the 17-rule cell (`admit`'s own note on [`LoadedPolicy::widest_time_extent`] explains why the
/// extent is held policy-wide rather than per rule).
///
/// The policy-wide number is enough here for a reason worth stating: a narrower `within(T)` claims a
/// **subset** of a wider one's window, so proving the widest declared window intact proves every rule's
/// window intact, for every rule in the policy. What it cannot do is answer for a rule that declared no
/// extent at all — such a rule makes no promise in time, so its reach is a count of stream events and the
/// positional comparison is the honest one. That is also the condition under which the engine's own
/// retention tick acts at all (`rules_without_time_extent > 0` declines the cut, [`Monitor::retain_window`]),
/// so a policy with an unwindowed rule in it has no window cut to be trusted about.
fn policy_time_promise(loaded: &LoadedPolicy) -> Option<i64> {
    if loaded.rules_without_time_extent == 0 {
        loaded.widest_time_extent
    } else {
        None
    }
}

/// Can this store, as retained, answer this rule at all? Checked before any verdict.
///
/// **D6 — one unit per bound.** The bound a rule declares and the bound the store keeps are different
/// quantities, and which one answers the availability question is fixed by the rule, not by what the store
/// happens to have handy:
///
/// | what the rule declares | its reach is | the store must show |
/// |---|---|---|
/// | `within(T)` | the events inside `T` of the candidate | that no event inside `T` was discarded — [`Store::intact_window`] |
/// | no extent (`past[lo..hi]`) | the last `hi` events of its input stream | that `hi` positions are retained — `store.len()` |
///
/// Asking a windowed rule the positional question is a documented limitation, and it is an **over-refusal**: the tick
/// honours the declared window, cuts the stream to it, and the rule's derived position bound (`span.hi`, a
/// cost bound from the declared rate, never the operator's promise) then exceeds what is retained. The law
/// holds, nothing wrong is asserted, and every answer rots into `Uncertified(Truncated)`.
fn availability(
    rule: &CompiledRule,
    store: &Store,
    now: i64,
    extent: Option<i64>,
) -> Option<Uncertification> {
    if fault_silent_truncate() {
        return None;
    }
    if store.horizon() < rule.min_lookback {
        return Some(uncert_over(
            &rule.id,
            UncertifiedWhy::HorizonExceeded,
            format!(
                "rule needs at least {} events of lookback; the store horizon is {}",
                rule.min_lookback,
                store.horizon()
            ),
            format!("lookback needed = {} events", rule.min_lookback),
            format!("store horizon = {} events", store.horizon()),
        ));
    }
    let needed = rule.span.hi.unwrap_or(usize::MAX);
    if store.dropped() == 0 {
        return None;
    }
    // **The time unit.** `Store::intact_window(now)` is the width of the window the store can prove nothing
    // was ever discarded inside: every entry it removed, by any retention route, sits at or below the
    // newest stamp a discard reached. When this rule's declared extent fits inside that width, the claim
    // ranges over content the store can show it still holds, and `store.len()` being short of the *derived*
    // position bound proves nothing about evidence. (The derived bound is a cost bound from the declared
    // rate, never the operator's promise.)
    if let Some(t) = extent {
        if store.intact_window(now) >= t {
            return None;
        }
    }
    if needed > store.len() {
        return Some(uncert_over(
            &rule.id,
            UncertifiedWhy::Truncated,
            format!(
                "{} events were dropped by retention; the rule looks back {} positions and \
                 only {} are retained",
                store.dropped(),
                if needed == usize::MAX {
                    "unboundedly many".to_string()
                } else {
                    needed.to_string()
                },
                store.len()
            ),
            format!(
                "lookback needed = {}, retained = {}",
                if needed == usize::MAX {
                    "inf".to_string()
                } else {
                    needed.to_string()
                },
                store.len()
            ),
            format!("dropped = {} by retention", store.dropped()),
        ));
    }
    None
}

/// Candidate applicability. `Ok(false)` = this rule is not a claim about this
/// candidate kind (the answer is Allow, and that is a *certified* Allow: the rule never
/// applied). `Err` = the candidate itself is unusable.
fn applicability(
    rule: &CompiledRule,
    candidate: &Event,
    schema: &crate::value::Schema,
) -> Result<bool, Uncertification> {
    let bad = |note: String| {
        uncert_over(
            &rule.id,
            UncertifiedWhy::HorizonExceeded,
            note,
            format!("candidate kind = {}", candidate.kind),
            format!("declared event kinds = {}", schema.n_kinds()),
        )
    };
    match rule.applies_to {
        None => Ok(true),
        Some(k) => {
            if let Err(e) = schema.check_event(candidate) {
                return Err(bad(format!("candidate is not a well-formed event: {e}")));
            }
            if candidate.kind == k {
                Ok(true)
            } else {
                Ok(false)
            }
        }
    }
}

/// The duality law, applied once, plus the witness payload.
///
/// `slot_payload` is the rule slot's reused buffer: when nothing else holds it, the reason
/// text and the witness positions are rebuilt **into it** (zero allocations), and the denial
/// hands it back by shared handle. The bytes are exactly what the allocating form produced
/// `fill_payload` is the one implementation of the denial text, shared with the cold path,
/// and gate G31 asserts the whole payload (positions *and* reason text) is byte-identical
/// the pre-diet output on the same corpus.
fn build_verdict(
    slot_payload: &mut Arc<DenialPayload>,
    rule: &CompiledRule,
    inside: bool,
    tree: &NodeState,
    candidate: &Event,
    schema: &crate::value::Schema,
    store: &Store,
    payload_ceiling: usize,
    rep: &mut Report,
) -> Verdict {
    let violated = rule.mode.violated_by(inside);
    if !violated {
        return Verdict::Allow;
    }
    let content_true;
    if let Some(p) = Arc::get_mut(slot_payload) {
        // Nobody but the slot holds this buffer: fill it in place.
        p.reset();
        content_true = fill_payload(p, rule, inside, tree, candidate, schema, store, payload_ceiling, rep);
        rep.payload_reuses += 1;
    } else {
        // A caller still holds the verdict this slot built last time. Rewriting a payload
        // somebody is reading is not an option, so allocate and count it.
        rep.payload_fallbacks += 1;
        let mut p = DenialPayload::blank();
        content_true =
            fill_payload(&mut p, rule, inside, tree, candidate, schema, store, payload_ceiling, rep);
        *slot_payload = Arc::new(p);
    }
    let handed = Arc::clone(slot_payload);
    // The size of the message the caller is handed, published as a tally and a worst case.
    // `payload_bytes_held` is what the monitor keeps; this is what the caller receives, and on a
    // wide window the two are orders of magnitude apart — the ceiling names the buffer, the payload
    // is re-derived from the walk.
    let handed_bytes = handed.bytes() as u64;
    rep.denial_payload_bytes += handed_bytes;
    if handed_bytes > rep.denial_payload_bytes_max {
        rep.denial_payload_bytes_max = handed_bytes;
    }
    // The ceiling is enforced inside `fill_payload`, so what is handed over is inside it by
    // construction and the slot keeps its buffer — the reset this branch used to do is exactly
    // what made an over-cap denial allocate a fresh payload every single time. What the denial
    // left out is published beside the bytes it carried.
    if let Some(true_bytes) = content_true {
        rep.payload_oversize += 1;
        rep.denial_payload_content_true_bytes += true_bytes as u64;
        if true_bytes as u64 > rep.denial_payload_content_true_bytes_max {
            rep.denial_payload_content_true_bytes_max = true_bytes as u64;
        }
    }
    Verdict::Deny(Denial {
        payload: handed,
        author_mode: rule.author_mode,
        compiled_mode: rule.mode,
    })
}

/// Fill one denial payload. The text is the same string the earlier `format!` built; it is
/// written in pieces into a buffer that keeps its capacity, with the load-frozen targets
/// `admit::ReasonTargets` and the reused-buffer writers `render_event_into` /
/// `justification_into` / `witnesses_into`.
fn fill_payload(
    p: &mut DenialPayload,
    rule: &CompiledRule,
    inside: bool,
    tree: &NodeState,
    candidate: &Event,
    schema: &crate::value::Schema,
    store: &Store,
    payload_ceiling: usize,
    rep: &mut Report,
) -> Option<usize> {
    use core::fmt::Write as _;
    // The rule id is caller-chosen text and a denial payload is read by an operator, so both id
    // fields carry the escaped form (audit injection). Written into the reused buffers, so the
    // zero-allocation denial identity is unchanged; for an id the parser produced the escape is
    // the identity, so no stored payload byte moves.
    p.rule_id.clear();
    crate::render::escape_control_into(&mut p.rule_id, &rule.id);
    p.witness.rule_id.clear();
    crate::render::escape_control_into(&mut p.witness.rule_id, &rule.id);
    // `witnesses_into` returns how many constructs had to walk a ring because their
    // bounded witness queue could not name every matched position. Same positions either way
    // (gate G35), so this is a cost counter, not a correctness one. The two flags are whether
    // **any construct named a position at all**, and whether a carrier **holds a match it cannot
    // name a store position for** — see [`NodeState::witnesses_into_named`].
    let (walked, named_any, unnamed_match) = tree.witnesses_into_named(&mut p.witness.positions);
    rep.witness_walks += walked as u64;
    p.witness.overflow = tree.witness_overflow();
    p.witness.read_point = tree.read_point();
    p.witness.epoch = store.revision();
    p.witness.first_retained = store.first_pos();
    // `fault-witness-shifted-disclosure` renumbers the named positions as if they were relative to the retained
    // window instead of absolute: every position moves by exactly the number of events retention dropped. The
    // verdict is untouched, the count of positions is untouched, and each shifted position still resolves inside
    // the store and sits inside the rule's declared span — so a shape check on the disclosure (gate G19) stays
    // green. Only a **content** check catches it: the cited position must name the same event it named when the
    // decision was taken. Gate `tests/fault_witness_positions_after_a_cut` goes red under it, which is the whole
    // argument for checking disclosure by content and not by shape.
    #[cfg(feature = "fault-witness-shifted-disclosure")]
    {
        let shift = store.dropped() as u32;
        for x in p.witness.positions.iter_mut() {
            *x += shift;
        }
    }
    let read_point = p.witness.read_point;
    // **A cited position is a claim the engine must be able to support.** A *match*
    // denial (`inside` is the match flag — `Mode::violated_by` already decided the verdict from it)
    // whose carriers named **nothing** holds no store position for the event that satisfied the
    // rule: every keyed carrier of a bounded construct indexes this key's own stream, so its ring
    // slots are key-local and name no store position (`state::WindowState`, `WindowAggState`,
    // `PrevState`, `SinceAggState::witnesses` — the declared deviation). The only position such a
    // walk can produce is the read point, which is the newest event read and need not satisfy any
    // guard of the rule: telling an operator to look there is a claim the engine cannot support.
    // So the citation is refused and the refusal is disclosed in the same payload. This does not
    // touch the #11 ceiling contract: `Witness::positions_elided` still counts only positions the
    // byte ceiling elided, and the marker and content digest still work, so "no positions" is never
    // mistaken for "the set is complete" or for "the cap cut them".
    //
    // The discriminator is [`NodeState::holds_unnamed_match`], not the mode and not `inside` alone:
    // a denial on `#(g) <= 2` that counted **nothing** also names no position, and there the read
    // point is the honest witness (gate G19's law, and the shape that would otherwise be silently
    // stripped). Only when a carrier holds a match it cannot name a position for does the fallback
    // become an unsupported claim.
    //
    // `fault-keyed-witness-unfiltered` restores the pre-fix behaviour — credit whatever the walk
    // produced, unfiltered — and gate `tests/fault_witness_positions_after_a_cut` goes red under it
    // on both sides of the law.
    #[cfg(feature = "fault-keyed-witness-unfiltered")]
    let _ = (named_any, unnamed_match); // the control ignores both, by construction
    #[cfg(not(feature = "fault-keyed-witness-unfiltered"))]
    let refuse_citation = inside && unnamed_match && !named_any;
    #[cfg(feature = "fault-keyed-witness-unfiltered")]
    let refuse_citation = false;
    if refuse_citation {
        p.witness.positions.clear();
        rep.witness_citations_refused += 1;
    }
    let _ = write!(
        p.reason,
        "{} {} over the retained history; tail `{}` matched={} (span ({}, {})); candidate ",
        rule.author_mode.glyph(),
        rule.reason_targets.pattern_src,
        rule.reason_targets.tail_render,
        inside,
        rule.span.lo,
        rule.reason_targets.span_hi,
    );
    render_event_into(&mut p.reason, candidate, schema);
    let _ = write!(p.reason, "; carrier state: ");
    // -b:** the published count is the count the verdict actually used. A resident carrier that
    // no longer gets rebuilt per decide still holds matches whose feeds left the window; quoting
    // `count` would quote evidence the read below the floor refused to count. The floor is recomputed
    // here from the SAME load-declared numbers the verdict path used (`PartitionPlan::key_window`,
    // frozen at load, and the store's newest retained position) — it is not stored on the carrier
    // and `justification_into_at(i64::MIN)` is the shipped text byte for byte.
    let reason_floor = match rule.partition.as_ref() {
        Some(p) if p.key_window > 0 && tree.window_expiry_ready() => {
            required_through(store).saturating_sub(p.key_window as i64) + 1
        }
        _ => i64::MIN,
    };
    tree.justification_into_at(&mut p.reason, reason_floor);
    let _ = write!(
        p.reason,
        "; read point {read_point} | store epoch {} (first retained {}, {} events)",
        store.revision(),
        store.first_pos(),
        store.len(),
    );
    if refuse_citation {
        // The disclosure of the elision, in the same payload that refuses the citation. Distinct
        // from the ceiling marker below, which stays the only place `positions_elided` is explained.
        let _ = write!(
            p.reason,
            "; witness citation refused: no position this carrier can name satisfies a guard the \
             rule mentions, and read point {read_point} is the newest event read, not a match"
        );
    }
    // Last step, warm and cold alike, so the two paths cannot drift: the content a caller is
    // handed is bounded by the declared ceiling, and what came out of the walk is named.
    // `Some(true_bytes)` when the ceiling bit, which is what the caller-side counters publish.
    cap_payload(p, payload_ceiling)
}

/// Bound the content of a built payload to `Caps::max_denial_payload_bytes`. The mutation control
/// for `tests/fault_denial_payload_content` keeps the pre-fix behaviour compilable: hand the
/// caller the whole thing, and let the slot reset — the per-denial 525 KB of fresh heap.
fn cap_payload(p: &mut DenialPayload, ceiling: usize) -> Option<usize> {
    #[cfg(feature = "fault-denial-payload-content")]
    {
        let _ = ceiling;
        return None;
    }
    #[cfg(not(feature = "fault-denial-payload-content"))]
    cap_payload_bounded(p, ceiling)
}

fn cap_payload_bounded(p: &mut DenialPayload, ceiling: usize) -> Option<usize> {
    let true_bytes = p.bytes();
    if true_bytes <= ceiling {
        return None;
    }
    // Digest what the caller will not get, before anything is cut.
    let mut digest = PROSE_DIGEST_OFFSET;
    prose_fold(&mut digest, &p.rule_id);
    prose_fold(&mut digest, &p.witness.rule_id);
    prose_fold(&mut digest, &p.reason);
    prose_fold_positions(&mut digest, &p.witness.positions);
    let ids = p.rule_id.len() + p.witness.rule_id.len();
    // The marker's own bytes are reserved first, so `bytes() <= ceiling` is a consequence of the
    // arithmetic and not a hope.
    let room = ceiling
        .saturating_sub(PAYLOAD_MARKER_BOUND)
        .saturating_sub(ids);
    let size_of_pos = core::mem::size_of::<u32>();
    let positions_total = p.witness.positions.len();
    // Neither half may starve the other: a denial that says nothing is not a bounded denial, it is
    // a silent one, so the reason keeps half the room (what it needs, if that is less) and the
    // witness keeps the rest.
    let keep_reason = p.reason.len().min(ceiling / 2);
    let pos_room = room.saturating_sub(keep_reason);
    let mut keep_positions = positions_total.min(pos_room / size_of_pos);
    // A cut always costs at least one position, so `positions_elided == 0` can mean "this payload
    // is complete" with no qualification — a reader never has to wonder whether only the text was
    // cut. (A denial always names at least one position: gate G19.)
    if positions_total > 1 {
        keep_positions = keep_positions.min(positions_total - 1);
    }
    // Newest positions survive: a `SpanBounded` carrier is built newest-end-first, so the kept
    // list is the end of the span the rule is about and the elided ones are its oldest edge.
    p.witness.positions.drain(..positions_total - keep_positions);
    let reason_true = p.reason.len();
    truncate_to_bytes(&mut p.reason, keep_reason);
    let marker = format!(
        "; ceiling: {} of {} positions and {} reason bytes elided under {} B; content digest {:016x}",
        positions_total - keep_positions,
        positions_total,
        reason_true - keep_reason,
        ceiling,
        digest,
    );
    // `positions_elided` is the machine-readable half of the contract; this text is the other half.
    // The mutation control `fault-denial-payload-marker` keeps the cut and drops the statement, so
    // the gate that parses the marker back into numbers reddens on a disclosure that went quiet.
    #[cfg(not(feature = "fault-denial-payload-marker"))]
    p.reason.push_str(&marker);
    #[cfg(feature = "fault-denial-payload-marker")]
    {
        let _ = &marker;
    }
    p.witness.positions_elided = (positions_total - keep_positions) as u32;
    Some(true_bytes)
}

/// The witness positions, folded two at a time. The shape matters: one `prose_fold_bytes` call per
/// position (four single-byte rounds each) cost **+181 us per denial** on the 65 536-position shape
/// this ceiling was written for, where two positions per round cost +35 us. Every position still
/// reaches the digest, and the list is sorted and de-duplicated by the walk, so no permutation
/// within a pair can hide a change.
fn prose_fold_positions(digest: &mut u64, positions: &[u32]) {
    let mut i = 0;
    while i + 1 < positions.len() {
        let w = ((positions[i + 1] as u64) << 32) | positions[i] as u64;
        *digest = (*digest ^ w).wrapping_mul(PROSE_DIGEST_PRIME);
        i += 2;
    }
    if i < positions.len() {
        *digest = (*digest ^ positions[i] as u64).wrapping_mul(PROSE_DIGEST_PRIME);
    }
}

/// Shorten a buffer in place to at most `bytes`, never between two bytes of one character (a
/// denial's reason carries rule ids and key text, which may be any text a caller chose).
fn truncate_to_bytes(s: &mut String, bytes: usize) {
    let mut cut = bytes.min(s.len());
    while cut > 0 && !s.is_char_boundary(cut) {
        cut -= 1;
    }
    s.truncate(cut);
}

/// The cold path's denial: no monitor, therefore no reused buffer. Same builder, same bytes.
fn verdict_from(
    rule: &CompiledRule,
    inside: bool,
    tree: &NodeState,
    candidate: &Event,
    loaded: &LoadedPolicy,
    store: &Store,
    rep: &mut Report,
) -> Verdict {
    let violated = rule.mode.violated_by(inside);
    if !violated {
        return Verdict::Allow;
    }
    let mut p = DenialPayload::blank();
    // The cold path has no run ledger to move (it never had: `denial_payload_bytes` is a monitor
    // counter), but the payload itself is capped identically, warm and cold.
    let _ = fill_payload(
        &mut p,
        rule,
        inside,
        tree,
        candidate,
        &loaded.schema,
        store,
        loaded.max_denial_payload_bytes,
        rep,
    );
    Verdict::Deny(Denial {
        payload: Arc::new(p),
        author_mode: rule.author_mode,
        compiled_mode: rule.mode,
    })
}

/// Cold path. Builds the carriers, replays the retained history under the meter, then
/// reads. Used by the differential corpus and by cold callers.
pub fn decide(
    rule: &CompiledRule,
    loaded: &LoadedPolicy,
    store: &Store,
    candidate: &Event,
    budget: usize,
    rep: &mut Report,
) -> Verdict {
    if let Some(u) = availability(rule, store, candidate.time, policy_time_promise(loaded)) {
        count_uncertified(rep, u.why);
        return Verdict::Uncertified(u);
    }
    // The one-shot path has no monitor to latch into, so it re-derives the fact (three comparisons and
    // one bounded scan). Same answer, same counter.
    if let Some(pair) = text_table_conflict(loaded, store, Some(candidate)) {
        let u = text_table_uncert(&rule.id, pair);
        count_uncertified(rep, u.why);
        return Verdict::Uncertified(u);
    }
    match applicability(rule, candidate, &loaded.schema) {
        Err(u) => {
            count_uncertified(rep, u.why);
            return Verdict::Uncertified(u);
        }
        Ok(false) => return Verdict::Allow,
        Ok(true) => {}
    }
    if let Some(plan) = &rule.partition {
        return decide_keyed_cold(rule, plan, loaded, store, candidate, budget, rep);
    }
    let mut tree = state::build_state_bounded(
        &rule.tail,
        loaded.store_horizon,
        false,
        loaded.witness_queue_slots(),
        loaded.window_repr,
        false,
    );
    let mut steps = Steps::new(budget);
    // right-to-left scan, bounded by the declared span. For a whole-store carrier
    // bound is arithmetic — the rule reads at most `build_depth` positions, so the last
    // `build_depth` retained positions are the whole of its lookback and the older part of
    // store is never walked at all (gate G33's `cold_replay_events` ceiling).
    let entries = store.entries();
    let req = required_span(rule, store);
    let start = match req.folds {
        Some(d) => entries.len().saturating_sub(d),
        None => 0,
    };
    if start > 0 {
        rep.bounded_builds += 1;
    } else {
        rep.full_builds += 1;
    }
    for idx in start..entries.len() {
        let e = &entries[idx];
        if !steps.charge(1) {
            rep.budget_exhausted += 1;
            rep.decision_steps += steps.used as u64;
            // See the keyed loop above: the same mutant, the same law, the other cold path.
            #[cfg(feature = "fault-budget-settles-partial")]
            break;
            #[cfg(not(feature = "fault-budget-settles-partial"))]
            return Verdict::Uncertified(uncert_over(
                &rule.id,
                UncertifiedWhy::BudgetExhausted,
                format!(
                    "cold replay budget of {budget} steps exhausted after {} events of {}",
                    e.pos.saturating_sub(store.first_pos()),
                    store.len()
                ),
                format!(
                    "steps used = {}, events replayed = {}",
                    steps.used,
                    e.pos.saturating_sub(store.first_pos()) + 1
                ),
                format!("cold replay budget = {budget} steps"),
            ));
        }
        tree.commit(e.pos, store.entry_ref(e), &loaded.guards, rep, &mut steps);
        tree.mark_covered(e.pos as i64);
        rep.cold_replay_events += 1;
    }
    let inside = tree.accepted();
    rep.decision_steps += steps.used as u64;
    verdict_from(rule, inside, &tree, candidate, loaded, store, rep)
}
