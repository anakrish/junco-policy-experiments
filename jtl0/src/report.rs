// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Counters published with every run: machine-independent counters,
//! "no gate may cite a README number").

use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

///  (gate G62): why a `within(T)` rule was left without a per-key state directory.**
///
/// The byte ceilings (`Caps::max_key_state_bytes_per_rule` and its policy-wide partner
/// `Caps::max_key_state_bytes_total`) govern **arming, never admissibility**, so a rule can load,
/// keep its verdicts, and answer
/// over-cap key by the walk instead of the directory. arms that posture **by default** for
/// time-extent rules, which makes "why is this rule on the slow path" a question an operator can
/// only ask after the fact — so the load states it. One entry per rule the ceilings left unarmed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum KeyStateDisarmReason {
    /// The rule's own worst-case charge exceeded `Caps::max_key_state_bytes_per_rule`.
    PerRuleCap,
    /// The rule fitted its own ceiling; the load's running sum crossed
    /// `Caps::max_key_state_bytes_total`. This is the cause counts separately as
    /// `Report::key_state_total_disarmed_rules`, and the remedy is the total, not the per-rule cap.
    TotalCap,
}

/// **gate G62: the typed disarm explanation for one rule.** The three things the review
/// asked a disarm to name — the reason, the bytes the posture needed, and the rate that would have
/// armed it — plus the two numbers needed to act on them (the ceiling that bound, and the directory
/// capacity that ceiling does afford). Every number is the same arithmetic `admit` charged with;
/// nothing here is re-derived at decide.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct KeyStateDisarm {
    /// The refused rule, by its policy id.
    pub rule_id: String,
    pub reason: KeyStateDisarmReason,
    /// The rule's declared `within(T)`, in the schema's time unit.
    pub time_extent: i64,
    /// The rate the load priced the window with: the schema's declared `max_rate_per_unit`, else
    /// rate `Caps::derive_default_rate` derives (1 per unit).
    pub implied_rate: i64,
    /// Directory positions the rule asked for: `min(implied_rate x T, store_horizon, max_horizon)`.
    pub dir_entries_needed: usize,
    /// Bytes arming those positions would have cost (`admit::key_state_charge_of`).
    pub charge_bytes_needed: u64,
    /// The ceiling that bound: `max_key_state_bytes_per_rule`, or the projected sum for
    /// [`KeyStateDisarmReason::TotalCap`].
    pub cap_bytes: u64,
    /// The largest directory capacity this rule's charge fits under `cap_bytes`.
    pub dir_entries_that_fit: usize,
    /// The largest `max_rate_per_unit` that would have armed it at `cap_bytes`: at rate `r` the rule
    /// needs `r x T` positions. `Some(0)` means **no declared rate arms it at this ceiling**
    /// `within(T)` already needs more positions than the ceiling affords at 1 per unit — and
    /// remedy then is the ceiling (`charge_bytes_needed`) or a narrower window, not a rate.
    pub max_rate_to_arm: Option<i64>,
    /// The one-line remedy, in the same words the load report prints.
    pub note: String,
}

/// Counters accumulated across a run (load + commits + decisions). Every field is
/// *measured* count, never a projection.
///
/// **What is deliberately not here: intern-pool bytes are not part
/// `state_bytes_measured` / `state_bytes_held` / `state_bytes_predicted`.** That triplet is
/// per-rule carrier state, predicted by `admit::reserve` before any event is seen, and G3 /
/// G20 assert `predicted == measured == held` on it exactly. The pool is not per-rule state
/// and cannot be predicted from the rule set — it depends on which candidate values a run
/// feeds — so folding it in would break the equality that makes the state claim checkable.
/// The exclusion is not silence: the pool gets its own caps (`Caps::max_intern_entries` /
/// `max_intern_bytes`, published in the load report) and its own counters (`intern_entries`
/// `intern_bytes` / `intern_evictions` / `intern_bypasses`), and gate G26 asserts
/// caps hold and the counters are non-zero and match the live table.
/// The probe-walk and repair counters of one session, in the one place that owns them.
///
/// These measure what an operation *did*, so they live with the session that performed it — never
/// inside a type that carries policy identity or priced memory. A `Schema` is compared as policy
/// identity (gate G11 / G12 / G14 compare a policy with its render→parse result), and a
/// `PartitionTable`'s footprint is what `admit::reserve` predicts and gate G45 measures against the
/// published ledger; measurement state in either would either change what a policy *is* or add
/// bytes no formula charges. So the index walks take this block by borrow, the session accumulates
/// it, and [`ProbeTally::publish`] is what fills the report fields.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct ProbeTally {
    /// Linear-probe steps of the key-slot index (lookups and placements alike).
    pub slot_index_probe_steps: u64,
    /// Longest key-slot probe chain any one walk took.
    pub slot_index_probe_len_max: u64,
    /// Linear-probe steps of the flat route index.
    pub route_probe_steps: u64,
    /// Longest route-index probe chain any one walk took.
    pub route_probe_len_max: u64,
    /// Kind-name lookups measured over a declared schema's kind index.
    pub kind_name_lookups: u64,
    /// Linear-probe steps those kind-name lookups took.
    pub kind_name_probe_steps: u64,
    /// Longest kind-name probe chain measured.
    pub kind_name_probe_len_max: u64,
    /// Carrier slots a retention repair put back in the arena.
    pub carrier_slots_reset: u64,
    /// Carrier slots a retention repair examined without rebuilding.
    pub carrier_slots_revalidated: u64,
}

impl ProbeTally {
    /// One step of a key-slot walk (`at` is the probe offset reached).
    pub fn note_slot_walk(&mut self, at: usize) {
        self.slot_index_probe_steps += 1;
        let len = (at + 1) as u64;
        if len > self.slot_index_probe_len_max {
            self.slot_index_probe_len_max = len;
        }
    }

    /// One step of a route-index walk.
    pub fn note_route_walk(&mut self, at: usize) {
        self.route_probe_steps += 1;
        let len = (at + 1) as u64;
        if len > self.route_probe_len_max {
            self.route_probe_len_max = len;
        }
    }

    /// One measured kind-name lookup: its walk length in steps and its worst single probe.
    pub fn note_kind_name(&mut self, steps: u64, len_max: u64) {
        self.kind_name_lookups += 1;
        self.kind_name_probe_steps += steps;
        if len_max > self.kind_name_probe_len_max {
            self.kind_name_probe_len_max = len_max;
        }
    }

    /// A retention repair that rebuilt every carrier slot of a table.
    pub fn note_carrier_reset(&mut self, slots: u64) {
        self.carrier_slots_reset += slots;
    }

    /// A retention repair that examined every carrier slot of a table and rebuilt none.
    pub fn note_carrier_revalidated(&mut self, slots: u64) {
        self.carrier_slots_revalidated += slots;
    }

    /// Fold another block in (one per operation, or one per table). Sums are sums; the worst-chain
    /// levels keep the worst.
    pub fn merge(&mut self, other: &ProbeTally) {
        self.slot_index_probe_steps += other.slot_index_probe_steps;
        self.slot_index_probe_len_max = self.slot_index_probe_len_max.max(other.slot_index_probe_len_max);
        self.route_probe_steps += other.route_probe_steps;
        self.route_probe_len_max = self.route_probe_len_max.max(other.route_probe_len_max);
        self.kind_name_lookups += other.kind_name_lookups;
        self.kind_name_probe_steps += other.kind_name_probe_steps;
        self.kind_name_probe_len_max = self.kind_name_probe_len_max.max(other.kind_name_probe_len_max);
        self.carrier_slots_reset += other.carrier_slots_reset;
        self.carrier_slots_revalidated += other.carrier_slots_revalidated;
    }

    /// Publish the session's counters into a run report. Summed levels are assigned, since the
    /// session's block is the cumulative view — the same pairing as every other `*_peak` field.
    pub fn publish(&self, rep: &mut Report) {
        rep.slot_index_probe_steps = self.slot_index_probe_steps;
        rep.slot_index_probe_len_max = self.slot_index_probe_len_max;
        rep.route_probe_steps = self.route_probe_steps;
        rep.route_probe_len_max = self.route_probe_len_max;
        rep.kind_name_lookups = self.kind_name_lookups;
        rep.kind_name_probe_steps = self.kind_name_probe_steps;
        rep.kind_name_probe_len_max = self.kind_name_probe_len_max;
        rep.carrier_slots_reset = self.carrier_slots_reset;
        rep.carrier_slots_revalidated = self.carrier_slots_revalidated;
    }
}

#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub struct Report {
    /// (rule, committed event) pairs the scanner interpreted.
    pub event_visits: u64,
    /// Guard **evaluations** at commit time — one per guard body a carrier interpreted,
    /// not per atom. The atom count is the separate level below; gate G42 uses this one
    /// (`guard_evals == 2 x events` for a two-guard rule) and gate G44 uses the other.
    pub guard_evals: u64,
    /// comparison atoms the flat guard programs actually read. A guard that folded
    /// on its first atom charges one, so the ratio of this counter to `guard_evals` is
    /// short-circuit the load decided, published rather than asserted (gate G44).
    pub guard_atoms_evaluated: u64,
    /// Steps charged by commit-time state maintenance.
    pub commit_steps: u64,
    /// Store entries the commit loop walked over, summed over commit calls. With
    /// per-rule cursors this is `events appended x rules` per call. The pre-fix loop
    /// walked the whole retained store on **every** call, so it grew with
    /// `store.len()` — the rescan this counter exists to catch (gate G17).
    pub commit_store_scans: u64,
    /// Steps charged by decision-time reads (O(1) for maintained rules, more on cold
    /// replay).
    pub decision_steps: u64,
    /// Events replayed to rebuild invalidated state.
    pub cold_replay_events: u64,
    /// Per-rule maintained state bytes, summed over accepted rules (measured at load).
    pub state_bytes_measured: u64,
    /// Bytes actually held by a `Monitor`'s slots. `Monitor::commit` **assigns** this
    /// (it is a level: the rings are fixed at load, so committing cannot grow it), while
    /// `merge` sums it across policies the way every other field does. G20 asserts it
    /// equals `state_bytes_measured` for a load-then-commit run: if the loader's number
    /// and the running engine's number disagree, one of them is a guess.
    pub state_bytes_held: u64,
    /// Per-rule state-bytes reserve predicted at load, summed over accepted rules.
    pub state_bytes_predicted: u64,
    /// Load-time refusals.
    pub refusals: u64,
    /// Refusal rewrites that did not re-admit, so were withheld from the payload
    /// (: printing an uncompilable fix is a lie).
    pub suggestions_withheld: u64,
    /// Retention truncations applied to a store.
    pub truncations: u64,
    /// Decisions that came back `Uncertified(HorizonExceeded)`.
    pub horizon_exceeded: u64,
    /// Decisions that came back `Uncertified(Truncated)`.
    pub uncertified_truncated: u64,
    /// Decisions that came back `Uncertified(BudgetExhausted)`.
    pub budget_exhausted: u64,
    /// Decisions that asked for a rule id the loaded policy does not contain — refused
    /// at load, or never declared. Gate G18: this must never be counted as a horizon
    /// problem, because no history or budget makes it decidable.
    pub rule_not_loaded: u64,
    /// Patterns with finite span upper bound.
    pub span_bounded_rules: u64,
    /// Patterns reported span-unbounded at load.
    pub span_unbounded_rules: u64,
    /// rules admitted with a **fold quota** — a metered build of this rule may stop at
    /// the declared span instead of walking the retained store (`CompiledRule::build_depth`,
    /// `pattern::suffix_local_bounded`). A level published beside `span_bounded_rules`, which
    /// is the weaker claim: a pattern can be span-bounded and still not be suffix-local (
    /// regex subtree runs the whole retained word). Gates G33 / G34.
    pub reverse_build_rules: u64,
    /// Root-level `~` eliminated into the rule mode by law L1.
    pub polarity_flips_applied: u64,
    /// Pattern nodes across accepted rules.
    pub pattern_nodes: u64,
    /// Guard atoms across accepted rules.
    pub guard_atoms: u64,
    /// Guards refused by the resolvability side condition.
    pub scoping_refusals: u64,

    // ---- Tier 1.5 partition counters (gate G25) ----
    /// Keys currently resident across all partitioned slots. `Monitor::commit`
    /// `Monitor::decide` **assign** this (a level, like `state_bytes_held`).
    pub keys_live: u64,
    /// Bytes held by the key tables themselves (coordinates + route index + slot
    /// bookkeeping), separate from the carriers they index.
    pub key_table_bytes: u64,
    /// Keys interned (bound to a slot) across the run.
    pub key_interns: u64,
    ///  (gate G36): keys made resident by a **commit** rather than by a decision
    /// `Caps::key_materialization = OnCommit`. This is the counter that makes "first touch was
    /// cheap because the key was already there" non-vacuous: an eager run that materialized
    /// nothing is just a lazy run with extra ceremony.
    pub keys_materialized_eagerly: u64,
    ///  (gate G37): the **peak number of commit-made keys resident at once**, across
    /// loaded tables. `keys_materialized_eagerly` is cumulative and can exceed the cap by orders
    /// of magnitude over a churn run; this is the residency number, published beside it so
    /// tally cannot be misread as memory held. A level (assigned by `Monitor::publish_keys`,
    /// summed across tables since separate tables hold separate keys).
    pub keys_eagerly_peak: u64,
    ///  (gate G37): commit-time materializations refused at `max_keys_per_rule`. The posture
    /// consequence of eager mode lives here: eager binding spends key slots on keys nobody may
    /// ever query, so it changes **which** keys hit the cap. A refusal in this counter produces
    /// the same verdict class as a lazy refusal (`UncertifiedWhy::KeyCapExceeded`), not
    /// different or degraded answer.
    pub keys_eagerly_refused: u64,
    /// the declared byte ceiling on the key tables of an eagerly materialized policy
    /// (`state::reserve_eager_key_table_bytes`, summed over rules), published beside the measured
    /// `key_table_bytes`. Deliberately **not** folded into `state_bytes_predicted`: that triplet is
    /// an exact equality about carrier state, and eager mode adds no carrier state (every key
    /// carrier is allocated at load in both modes). 0 for a lazy policy.
    pub key_table_reserve_bytes: u64,
    ///  (gate G54): the per-key state a partitioned rule keeps, priced at load.** It is
    /// sum of three load-computed terms: the key table's own structure at the declared cap
    /// (`state::reserve_eager_key_table_bytes`, allocated by `Monitor::new` in **both**
    /// materialization postures), the fixed-stride **state directory** that lets a non-resident key
    /// be answered from its own posted feed positions
    /// (`partition::key_state_dir_bytes`, armed only for a rule whose carrier is bounded by its own
    /// declaration and whose routing is exact), and one scratch carrier built from the same
    /// `per_key_reserve` the residency carriers were charged with. Held bytes are inside it by
    /// construction: every term is measured from live capacities by `key_table_bytes` (which
    /// includes `PartitionTable::key_state_bytes`). Distinct
    /// [`Report::key_table_reserve_bytes`], which keeps its meaning — the **eager residency**
    /// ceiling a `KeyMaterialization::OnCommit` load declares — and stays 0 for a lazy load
    /// (`tests/g36_eager_first_touch.rs`, `tests/g37_eager_mode_bounds.rs`).
    pub key_state_reserve_bytes: u64,
    /// the directory's held bytes** — the measured twin of the load prediction, the same
    /// term that sits inside `key_table_bytes` / `key_table_bytes_walk` (so the three are one
    /// number, the `store.rs` `predicted == measured == held` idiom applied to this structure).
    /// Predicted by `admit::key_state_charge_of`'s directory term
    /// (`partition::key_state_dir_bytes`), measured from live capacities by
    /// `PartitionTable::key_state_bytes`, published by `Monitor::publish_keys`.
    pub key_state_bytes: u64,
    /// how many rules in the policy were directory-armed** — the eligibility line
    /// (`feed_determines_key` ∧ `build_depth = Some(d)` ∧ every per-key representation bounded ∧
    /// the `Lazy` posture) published as a number, from the load report.
    pub key_state_rules: u64,
    /// how many admitted rules passed the eligibility line but were left unarmed by the byte
    /// cap** (`key_state_charge_of(rule) > Caps::max_key_state_bytes_per_rule`). The cap governs
    /// arming, not admissibility: such a rule is loaded, allocates no directory (`key_state_bytes`
    /// stays 0 and contributes 0 to `key_state_reserve_bytes`), and answers about a key over
    /// residency cap with `UncertifiedWhy::KeyCapExceeded` — the shipped refusal — whose note names
    /// charge and the cap. It is the count that makes "this policy is carrying the shipped refusal for
    /// its wide rules" readable from the report instead of inferred.
    pub key_state_disarmed_rules: u64,
    /// ** of the rules left unarmed, how many were bound by the **policy-wide** ceiling
    /// `Caps::max_key_state_bytes_total` rather than by their own per-rule charge. The remedy
    /// differs, so the count is separate.
    pub key_state_total_disarmed_rules: u64,
    /// the directory's own telemetry.** `key_state_dir_probes` counts route probes (one per
    /// committed event on an armed rule, plus one per decision about a non-resident key),
    /// `key_state_dir_inserts` the distinct routes it recorded, `key_state_dir_refusals`
    /// decisions the directory could **not** support exactly (so the answer rate it bought is
    /// readable beside the rate it refused), and `key_state_dir_full` is 1 once a directory stopped
    /// being able to account for every route — after which every directory answer is a refusal.
    pub key_state_dir_probes: u64,
    pub key_state_dir_inserts: u64,
    pub key_state_dir_refusals: u64,
    pub key_state_dir_full: u64,
    /// the directory's retention cost.** Positions re-posted into the per-key state directory
    /// by `Monitor::rebuild` after a retention cleared it. Under
    /// window posture the bound is `min(W, retained)` **per retention**, never per ask; without
    /// re-post the directory stops answering absence after a small-batch truncation and every absent
    /// key pays the walk instead (G57's `the_directory_answers_absence_again_after_a_retention`).
    pub key_state_dir_reposts: u64,
    ///  (gate G62): the per-rule reason a `within(T)` rule was left unarmed**, in load order.
    /// Only time-extent rules are described: a rule with no time extent under a per-rule ceiling
    /// left at its default is the posture chose, and it is priced and allocated exactly as
    ///  measured it (no entry, no allocation — G24 / G38 / G45 / G54 / G55's byte pins stay where they
    /// are). The counts above stay the totals; this is the explanation, never a second counter.
    pub key_state_disarms: Vec<KeyStateDisarm>,
    ///  (tier F, gate G55): the exact-scan fallback, priced and counted.** The reserve is what
    /// the load paid for one scan carrier per armed keyed rule (`partition::scan_charge_of`),
    /// armed / disarmed pair says how many keyed rules can answer a key the residency table cannot
    /// hold at all, `fallback_scan_charge_refused` is the widest carrier a cap would not pay,
    /// `fallback_scan_worst_case_steps` is the declared bound on one scan (`2 × store_horizon`, or
    /// smaller `Caps::max_fallback_scan_steps_per_rule`). Held bytes are measured by
    /// `PartitionTable::scan_bytes`, the same predicted / measured pair the directory publishes.
    pub fallback_scan_reserve_bytes: u64,
    pub fallback_scan_bytes: u64,
    pub fallback_rules_armed: u64,
    pub fallback_rules_disarmed: u64,
    pub fallback_scan_charge_refused: u64,
    pub fallback_scan_worst_case_steps: u64,
    /// the tier's own telemetry**, so "the answer came from a scan" is a number rather than
    /// an adjective. `fallback_scans` counts scans run, `fallback_answers` the decisions the scan
    /// settled, and the refusal split names why the rest did not. `fallback_scan_probes` is
    /// half of the walk the cold arm leaves un-metered (`replay_feeds`: "Probe only — no fold, no
    /// meter charge"), which is why this tier's step count is larger than cold's for the same walk.
    pub fallback_scans: u64,
    pub fallback_scan_probes: u64,
    pub fallback_scan_folds: u64,
    pub fallback_answers: u64,
    pub fallback_refusals_budget: u64,
    pub fallback_refusals_short: u64,
    pub fallback_refusals_not_interned: u64,
    pub fallback_refusals_copy: u64,
    /// the key-materialization mode as enforced — 1 = keys materialize at commit, 0 = lazy
    /// binding. A level published beside its counters the way the caps are, so a report says which
    /// engine it came.
    pub key_materialization_on_commit: u64,
    /// Keys that could not be made resident because the table was at `MAX_KEYS`.
    pub keys_over_cap: u64,
    /// Decisions refused because the key they asked about is not resident and the table
    /// is over cap (`UncertifiedWhy::KeyCapExceeded`).
    pub uncertified_key_cap: u64,
    /// Feed-tuple lookups performed at commit (one per committed event per partitioned
    /// rule that can read that kind).
    pub route_probes: u64,
    ///  (gate G42): commit route lookups served by the **flat route pool** — the feed tuple
    /// was hashed in place out of the event's own field vector and no tuple was materialized.
    /// This is the counter that makes "the commit path builds no route tuple per event"
    /// falsifiable: `route_index_probes == route_probes` on a covered run.
    pub route_index_probes: u64,
    /// commit route lookups that took the earlier **tuple** shape instead — a table whose
    /// index the load could not size, or the `fault-tuple-routing` control. The published slow
    /// path, counted (`route_index_probes + route_index_fallbacks == route_probes`).
    pub route_index_fallbacks: u64,
    /// bytes held by the flat route pool across the loaded tables (a **level**, assigned
    /// by `Monitor::publish_keys` like `key_table_bytes`). Predicted by
    /// `partition::route_index_bytes(key_cap)` and bounded by the declared
    /// `Caps::max_keys_per_rule` — the G26 rule for every table a fix adds.
    pub route_index_bytes: u64,
    // ---- probe LENGTH, not probe COUNT, for the three open-addressed indexes ----
    // Every index here publishes a lookup count (`slot_index_probes`, `route_probes`, and the
    // kind-name index's `kind_index_bytes` as its size). A count per lookup is 1 no matter how far
    // the probe chain walked, so an input that clusters the table is invisible: the published
    // numbers are byte-identical while the wall time moves by two orders of magnitude. These are
    // the steps each linear-probe walk actually took — total and worst chain — so "the cap bounds
    // the table, and nothing bounds the chain" stops being a sentence and becomes a number pair:
    // `probe_steps / probes` is the average chain length and `_len_max` is the worst one.
    /// Linear-probe steps taken by the key-slot index, summed over every lookup **and** every
    /// placement (`PartitionTable::slot_of`, `place_slot`, `remove_slot`). Its pair is
    /// `slot_index_probes`, which counts lookups only: `slot_index_probe_steps == slot_index_probes`
    /// means every lookup stopped on its first probe.
    pub slot_index_probe_steps: u64,
    /// The longest key-slot probe chain one lookup or placement walked in this run. A level: the
    /// worst seen, because the worst chain is the one a caller cannot plan around.
    pub slot_index_probe_len_max: u64,
    /// Linear-probe steps taken by the flat route index (`route_lookup_fields`, `place_route`),
    /// summed. Its pair is `route_probes` (lookups) — the equality is the flat case.
    pub route_probe_steps: u64,
    /// The longest route-index probe chain walked in this run.
    pub route_probe_len_max: u64,
    /// Kind-name lookups measured over the declared schema (`Schema::measure_name_probes` walks
    /// each declared name's lookup chain once, at load). The name half of the pair: it counts the
    /// declarations, not the events, because the counter is about the **declared** table.
    pub kind_name_lookups: u64,
    /// Linear-probe steps those measured kind-name lookups took, summed. Its pair is
    /// `kind_name_lookups`: the ratio is the average chain length of the declared kind table. The
    /// cap that bounds that table (`max_event_kinds`) bounds its **size**, never its chain, and the
    /// names being clustered is an input the policy author supplies.
    pub kind_name_probe_steps: u64,
    /// The longest kind-name probe chain walked in this run — the number that says whether the
    /// declared kind table is being read or fought.
    pub kind_name_probe_len_max: u64,

    // ---- what a retention repair touches, in slots ----
    // The repair half of a retention is charged through `commit_store_scans`, which is
    // `rules x store.len()`. That is the wrong unit: the work is proportional to the table's
    // declared key cap, not to how much evidence is retained, and the two move independently. A
    // carrier rebuild is one construction per slot; the carry path rebuilds nothing but still
    // scans every slot of the table. Both are counted here, in slots, so a tick's cost is readable
    // without a stopwatch and both repair shapes are visible.
    /// Carrier slots **rebuilt** by retention repairs across the run (the whole-table reset,
    /// `PartitionTable::reset`). A tally, in slots — `rules x key_cap` per retention when every
    /// keyed rule has to be reset.
    pub carrier_slots_reset: u64,
    /// Carrier slots **examined** by the carry path (`PartitionTable::reset_keep_resident`), which
    /// rebuilds nothing but still walks the table twice: once to account for the bindings it keeps
    /// and once to re-validate the maintained level state for each of them. A tally, in slots.
    /// Its pair is `resident_carriers_kept` — carriers preserved rather than rebuilt — and the two
    /// together say what a tick cost and what it spared.
    pub carrier_slots_revalidated: u64,

    // ---- the denial message a caller is handed, in bytes ----
    // `payload_bytes_held` is what the monitor keeps (the reused slot buffers) and
    // `payload_oversize` says the content ceiling bit. Since  the handed message is
    // itself bounded by `max_denial_payload_bytes`, so the pair that used to say "the ceiling
    // bounds the buffer but not the message" is now the pair that says how much had to be left
    // out of it: `denial_payload_bytes` (handed) against `denial_payload_content_true_bytes`
    // (what the walk produced).
    /// Bytes of denial payload **handed to callers** across the run (a tally: reason text + rule
    /// ids + witness positions, summed over denials). `payload_bytes_held` stays the residency
    /// number; this is the cost the caller pays, and it never exceeds
    /// `max_denial_payload_bytes` per denial.
    pub denial_payload_bytes: u64,
    /// The largest single denial payload handed over in this run (a level). Beside
    /// `max_denial_payload_bytes` it is the pair that says whether the ceiling bounds the message
    /// or only the buffer.
    pub denial_payload_bytes_max: u64,
    /// Bytes the denials in this run **would have** carried with no content ceiling: the same
    /// `DenialPayload::bytes` formula applied before the cut (a tally). The gap between this and
    /// `denial_payload_bytes` is what the ceiling left out, and each denial's own share is on
    /// each denial's own share is the `under {C} B` number in its ceiling marker
    /// ([`eval::Witness::positions_elided`] is the signal that one exists).
    pub denial_payload_content_true_bytes: u64,
    /// The largest such payload in the run (a level): the message the walk wanted to send.
    pub denial_payload_content_true_bytes_max: u64,

    ///  (O2, gate G51): the key-slot index.** `slot_index_bytes` is the held bytes, predicted
    /// by `partition::slot_index_bytes(key_cap)` from the declared (and -narrowed) key cap.
    /// `slot_index_probes` counts lookups served by the index, `slot_scan_probes` the times
    /// audit scan ran (it should only run when a gate asks it to), `slot_index_rebuilds` the whole
    /// clears (`reset`), `slot_index_fallbacks` the lookups that fell back to the scan because
    /// probe chain ran off the array, and `slot_index_refusals` the placements the bounded array
    /// refused rather than grow. `slot_index_entries` is the level of entries held, which must equal
    /// `keys_live` — the differential publishes both.
    pub slot_index_bytes: u64,
    pub slot_index_probes: u64,
    pub slot_index_rebuilds: u64,
    pub slot_index_fallbacks: u64,
    pub slot_index_refusals: u64,
    pub slot_scan_probes: u64,
    pub slot_index_entries: u64,
    ///  (O3, gate G52): the route index's work.** `route_entries_placed` counts the route
    /// entries born into the append-only pool and placed into the index one at a time (one per new
    /// route); `route_index_rebuilds` counts the whole re-stamps, which since the change only a removal
    /// (a rebind under `fault-key-truncate`) or a `reset` can force. A new-key ingest with
    /// `route_index_rebuilds == route_entries_placed` is the quadratic shape G52 was written for.
    pub route_entries_placed: u64,
    pub route_index_rebuilds: u64,
    /// per-event feed-tuple scans for an un-interned coordinate that were **required**,
    /// i.e. run for a kind whose declared feed sorts include a `Text` field (ruling rule 3).
    /// A kind that declares no `Text` feed field never reaches the scan
    /// (`KindPlan::feed_can_be_uninterned` is the load-time fact), so this number being 0 while
    /// `route_probes` is large is a measured skip, and `intern_refused_feeds > 0` with
    /// `feed_text_probes > 0` proves the scan still fires where it must.
    pub feed_text_probes: u64,
    /// (key, event) carrier updates performed at commit: `route_probes` fanned out over
    /// the keys each event feeds.
    pub key_commits: u64,
    /// Keys whose carrier was rebuilt by replaying the retained history for its route
    /// (`partition::PartitionTable::replay_into`).
    pub partition_rebuilds: u64,
    /// Store entries those rebuilds scanned.
    pub rebuild_events: u64,
    /// metered carrier builds that **stopped at the rule's declared span**
    /// scan walked in from the newest end and the carrier's rings already held everything
    /// rule can read, so it left the rest of the store unread. This is the counter that makes
    /// "first touch is bounded by the span, not by the store" falsifiable without a stopwatch
    /// (gate G33); its pair `full_builds` counts the builds that had no span to stop.
    pub bounded_builds: u64,
    /// Metered carrier builds that had to consider the **whole retained store**: the rule's
    /// carriers are not suffix-local (a `#` counter, a regex subtree, an open window), or
    /// declared span is wider than what the key has actually produced. Published so
    /// `bounded_builds` cannot be a fluke of a corpus that never needed a full build.
    pub full_builds: u64,
    /// keyed carriers that had to be **built again** rather than resumed: the carrier was
    /// flush with the newest event, still short of the rule's fold quota, and the positions
    /// below its covered edge had never been considered — feeding those into a carrier that
    /// already absorbed newer ones would splice a hole into its rings, so the bounded build
    /// runs again. Rare, and priced as a number rather than absorbed into `rebuild_events`.
    pub bounded_rebuilds: u64,
    /// metered carrier scans that **resumed from a watermark** instead
    /// restarting from the oldest retained event. This is the counter that makes resumable
    /// builds falsifiable: convergence under a small per-call budget is only honest if
    /// work is being continued (`scan_resumes > 0`) rather than restarted and refused.
    pub scan_resumes: u64,

    // ---- hot-ask cost attribution: the four numbers a per-decide step count splits into ----
    // They exist so a charged step count can be **attributed** instead of quoted. The arithmetic
    // they are meant to close is
    //   decision_steps = 1                       (the decide probe, `eval::decide`)
    //                  + replay_own_events        (1 step each: `PartitionTable::replay_step`)
    //                  + directory_postings_used  (1 step each: `PartitionTable::fold_into_scratch`)
    //                  + fold_charges             (what the carrier fold functions billed)
    // and the quantity a step count does **not** currently pay for is
    // `replay_positions_examined`: positions the keyed replay walked, ruled out and marked
    // covered without a charge. If that number grows with traffic the key does not own, the
    // meter under-reports the hot ask and the cost is hidden, not absent.
    /// Store positions [`crate::partition::PartitionTable::replay_into`] looked at, charged or
    /// not: every probe of its right-to-left span bound **plus** every position of its
    /// oldest→newest fold pass. A position that is not this key's own is marked covered there
    /// without a step charge, so this is the counter that says whether a keyed decide is paying
    /// for a walk the step meter does not see.
    pub replay_positions_examined: u64,
    /// Own-key events a keyed replay folded: the positions `replay_into` matched against the
    /// replaying key's route, each costing one step in `PartitionTable::replay_step`
    /// plus whatever that key's carrier fold bills (`fold_charges`). An event the meter ran out on
    /// before it could be charged is still counted here: it was examined.
    pub replay_own_events: u64,
    /// Step charges billed **inside the carrier fold functions** (`state::NodeState`'s commit
    /// arms: 1 for a bit ring, threshold or counter, 2 for the two-guard `since` shapes, 1 per
    /// labeled edge plus 1 per accepting closure step for a regex subtree). Every fold path bills
    /// them the same way — commit-time, replay, the directory scratch carrier, the fallback scan
    /// — so this is the second half of "one replayed own event costs more than one step".
    pub fold_charges: u64,
    /// Directory postings a decide consumed **instead of walking the store**: the newest-`depth`
    /// positions [`crate::partition::PartitionTable::post`] kept for a route, gathered and folded
    /// by `PartitionTable::fold_into_scratch`. Each costs one step at the
    /// gather site, so this is that tier's replay count — and the number that says a keyed answer
    /// came from the posted index rather than from a store walk.
    pub directory_postings_used: u64,
    /// Resident key carriers that **survived a retention** instead of being rebuilt by the next
    /// decide (`PartitionTable::reset_keep_resident`, taken only when
    /// [`PartitionTable::retention_may_keep_resident`] holds). Its pair is `partition_rebuilds`: a
    /// retention that kept N resident carriers removed N post-retention store walks from the
    /// decide path, and the carry is only legal because those carriers expire on their own
    /// position tags.
    pub resident_carriers_kept: u64,
    /// carriers whose coverage watermark is short of the span they must cover,
    /// counted against the newest store position the monitor has seen. A **level** like
    /// `keys_live`: the number of keys currently being answered from incomplete history.
    /// Before this number existed but was invisible, and an incomplete carrier answered
    /// `Allow`.
    ///  (gate G51): the published coverage levels are maintained, not re-walked.** These
    /// counters say so with numbers: publishes served by the O(changed slots) delta path, publishes
    /// that had to fall back to a walk of the live keys, the cumulative slots those walks visited,
    /// and the peaks of the two bounded scratch sets (levels, published beside the cumulative
    /// counts). `level_state_bytes` is the held bytes of that machinery, predicted by
    /// `partition::level_state_bytes(key_cap)` from the declared `max_keys_per_rule`.
    pub level_publishes: u64,
    pub level_delta_publishes: u64,
    pub level_full_walks: u64,
    pub level_slots_walked: u64,
    pub level_failing_peak: u64,
    pub level_dirty_peak: u64,
    pub level_state_bytes: u64,
    ///  (gate G51): who walked the byte levels.** `key_table_walks` counts
    /// `key_table_bytes` walks that actually ran (a memo miss), `copy_measured_walks`
    /// `copy_bytes_measured` walks over `bound` + `routes`, `carrier_walks`
    /// `carrier_bytes` walks and `carrier_slots_measured` the carriers those walks visited (
    /// carrier tree walk per bound **and** free slot, so this is the number that prices
    /// post-commit publish at O(declared key cap)). Each is attributed to the publish that asked
    /// for it, so "publishing is O(changed keys)" is a measurement, not an assertion. Before
    ///  these are publish-path work; after it they count audit-twin walks only.
    pub key_table_walks: u64,
    pub copy_measured_walks: u64,
    pub carrier_walks: u64,
    pub carrier_slots_measured: u64,
    pub partial_carrier_keys: u64,
    /// worst watermark lag over all carriers, in store positions — how far behind
    /// the newest retained event the least-covered carrier sits. A level; `merge` keeps
    /// worst, because a run that was once 900 positions behind was once 900 positions
    /// behind.
    pub watermark_lag_max: i64,
    /// Distinct keys counted by an audit sweep, saturating at the sweep's threshold.
    pub distinct_keys: u64,

    // ---- candidate-value intern pool (/, gates G26 / G27) ----
    /// Entries in the caller's `value::TextIntern` right now. A **level**: assigned by
    /// `TextIntern::publish`, summed by `merge`, and bounded by `Caps::max_intern_entries`.
    /// G26's green arm asserts `intern_entries <= max_intern_entries` with
    /// `intern_entries > 0`, so a run that churns candidate values cannot report a blank.
    pub intern_entries: u64,
    /// Bytes **held** by that pool — both string copies plus container overhead
    /// (`value::interned_entry_bytes`). Bounded by `Caps::max_intern_bytes`.
    pub intern_bytes: u64,
    /// Entries the pool evicted. **0 by ruling**: an interned `Symbol` escapes into
    /// values the caller keeps, so freeing its text would orphan it and an orphan compared
    /// against a bypassed value is a wrong answer. Published anyway, because a future
    /// eviction policy must make a published number move rather than a comment change.
    pub intern_evictions: u64,
    /// Candidate values that took the slow path: the pool was at its cap, so the value kept
    /// its own text and comparisons against a `Symbol` are content-resolved at build time
    /// (`Value::UninternedText`). This is the counter that prices the slow path; G27 proves
    /// it changes no verdict, `examples/intern_growth_churn.rs` prices its ns / allocs.
    pub intern_bypasses: u64,
    /// Decisions refused because a **partitioned** rule was handed a candidate whose key
    /// coordinate was not interned (`UncertifiedWhy::ValueNotInterned`). Key identity *is*
    /// interned identity here, so the alternative — binding it as a fresh key — is
    /// under-deny class gate G24 refuses.
    pub uncertified_value_not_interned: u64,
    /// Committed events a partitioned rule refused to feed because their feed tuple contained
    /// an un-interned value (ruling rule 3). A **level**, like `keys_over_cap`: the table
    /// that refused one is sticky, so this number is why later keyed decisions are refused.
    pub intern_refused_feeds: u64,

    /// The two intern caps **as enforced**, written by `admit::load` from the `Caps` it was
    /// given. These are the exception to "every field is a measured count": a cap is
    /// bound, published next to its counters the way `Steps::limit` sits beside
    /// `Steps::used`, so that "retention is bounded" is checkable from one report line
    /// (`intern_bytes <= max_intern_bytes`) instead of from a source read. `merge` takes
    /// larger pair rather than summing them; a report that merged runs with different caps
    /// says so here by showing the loosest bound.
    /// 3' /.6 (G60): decisions that failed closed because their window could not be placed** -
    /// no time basis in the store, no timestamp on the candidate, or a capacity refusal sitting inside
    /// the window. Published so "we refused instead of guessing" is a number, not a claim.
    pub window_fail_closed: usize,
    /// ** (G60): candidates refused because they predate the store's evidence mark.** Split out
    /// from `window_fail_closed` so "the clock went backwards" is distinguishable from "the window could
    /// not be placed"; both are fail-closed, only one is a caller bug.
    pub backdated_candidates: usize,
    /// 2: positions removed by the retention tick** (`Monitor::retain_window`), summed
    /// across ticks. Pairs with `Store::time_dropped` so "memory left because the policy can no longer
    /// see it" is published at both the store and the monitor level.
    pub time_dropped_total: usize,
    /// **:** retention ticks after which the carriers could NOT be rebuilt from what remains
    /// (the cut went below a rule's positional lookback - `rebuild`'s own G56 law). Counted rather than
    /// swallowed: the cut still happens, and the affected decides return `Uncertified(Truncated)`.
    pub retain_rebuild_refusals: usize,
    /// ** (G60): retention ticks that declined because the policy contains a rule with no time
    /// extent.** Such a rule reads the whole history, so cutting to the widest `within(T)` would remove
    /// evidence it still needs. Published so an operator can see *why* memory is not falling, instead
    /// watching an unwindowed rule silently degrade to `Uncertified(Truncated)`. The mandatory extent
    /// across keyed and unkeyed rules is what drives this to zero.
    pub retain_skipped_unbounded: usize,
    /// How many rules this load admitted **without** a time extent: the policy-shaped reason beside
    /// `retain_skipped_unbounded`. While it is non-zero the tick declines, and the counter beside it
    /// counts how often that cost the run a cut. A level, incremented at the one site that admits
    /// a rule (so a refused rule is never counted and an admitted one is never missed) and refreshed
    /// by every retention tick, which is the only place the decline is visible to a host.
    pub rules_without_time_extent: u64,
    pub max_intern_entries: usize,
    pub max_intern_bytes: usize,

    // ---- denial-payload reuse (gates G30 / G31) ----
    /// Denials whose reason text and witness positions were rebuilt **into the slot's reused
    /// payload buffers** (no allocation on the decision path). This is the counter that makes
    /// "0 allocations on the warm denial path" non-vacuous: it counts the denials that
    /// actually took the reuse path.
    pub payload_reuses: u64,
    /// Denials that could **not** reuse the slot's buffer because the caller still holds
    /// verdict built from it, so a fresh payload was allocated. The published slow path for
    /// "a verdict is a value the caller owns"; a run that keeps every verdict pays it, and it
    /// is counted rather than hidden.
    pub payload_fallbacks: u64,
    /// Denials whose content exceeded `Caps::max_denial_payload_bytes`, and so arrived
    /// **truncated and labelled**: `eval::Witness::positions_elided` is non-zero, the payload's
    /// `reason` carries the accounting (positions elided of total, reason bytes elided, the ceiling
    /// and a digest of the whole content), and the run totals are
    /// `denial_payload_content_true_bytes` / `_max`. Before, these denials were handed over whole
    /// and the slot's buffer was thrown away and reallocated — the ceiling priced the buffer while
    /// the message grew with the horizon, at 525 198 B of fresh heap per denial on a measured
    /// wide-window shape, and `payload_bytes_held` read ~0 on exactly those runs.
    pub payload_oversize: u64,
    /// Bytes held by the reused payload buffers (capacity-based, measured). A **level**,
    /// assigned like `state_bytes_held`.
    pub payload_bytes_held: u64,
    /// The reuse ceiling **as enforced** (`Caps::max_denial_payload_bytes`), published beside
    /// its counters the way the intern caps are.
    pub max_denial_payload_bytes: usize,

    // ---- replay arena (gate G32) ----
    /// Bytes **held** by the monitor's replay arena (measured from buffer capacities). Since
    /// this is the arena's own buffers only, and they are hard capped: a caller can no longer grow
    /// one past the ceiling by writing into it (gate G43's red arm). Gate G32 asserts this never
    /// exceeds `max_replay_arena_bytes`. A **level**.
    pub arena_bytes: u64,
    /// What the loaded plans **declare** the arena needs (`ReplayArena::needed_bytes`):
    /// prediction `Report::arena_bytes` is measured against (gate G43).
    pub arena_needed_bytes: u64,
    /// Times the arena grew one of its own buffers (`needed_bytes` predicts the bytes; the counter
    /// makes the prediction checkable, and it is what the G43 allocation table charges for
    /// arena's two or three blocks)..
    pub arena_buffer_grows: u64,
    /// Metered carrier builds that ran **in the arena** (their tuples went into the monitor's
    /// reused buffers). Gate G32 requires this to be non-zero, so the arena claim cannot be
    /// vacuous on a run that built nothing.
    pub arena_reuses: u64,
    /// Probes that could not use the arena — a cap too small for the rule, or
    /// `fault-unbounded-arena` control — and allocated instead. The published slow path,
    /// counted; the arena never grows quietly past its cap.
    pub arena_fallbacks: u64,
    /// Bytes handed out by that fallback path (**cumulative** — a tally, not residency).
    pub arena_free_bytes: u64,
    /// The largest number of slow-path tuple bytes that were live **at once** (a level; gate
    /// G43). Published beside `arena_free_bytes` for the reason published
    /// `keys_eagerly_peak`: a tally next to a cap gets read as memory held, and is not.
    pub arena_free_peak: u64,
    /// Decisions refused because the arena could not hold the build the rule needs
    /// (`UncertifiedWhy::ReplayArenaFull`). A refusal, never an answer from a carrier that
    /// missed events (the shipped class gate G28 keeps dead).
    pub uncertified_arena_full: u64,
    /// ** Asks refused because the question would have compared text values minted by two different
    /// intern tables** (`UncertifiedWhy::TextTableIdentity`). One tally for the whole class
    /// — a store whose values came from another table than the policy's literals (the reload case, which
    /// the monitor latches on its first `commit`), a candidate minted in a third table, and a store that
    /// itself mixes tables all refuse the same way. The note on each refusal names both table ids, so
    /// the tally says how often it happened and the note says which pair.
    pub text_table_mismatch: u64,
    /// ** Surfaces where this process refused to engage a `Store` a `Monitor` had not been built
    /// from** (`UncertifiedWhy::StoreIdentity`). One tally across the three surfaces that
    /// can meet the mismatch: a `commit` that folded nothing, a `rebuild` that repaired nothing, and
    /// every ask that answered `Uncertified(StoreIdentity)`. Counting the commit and the rebuild is
    /// deliberate: the original fault was not only the wrong verdict but that **nothing was
    /// published and no counter moved**, and a refusal that only shows up if the caller happens to ask
    /// is not a published refusal. Each refusal names both store tokens, so the tally says how often
    /// and the note says which pair.
    pub store_mismatch: u64,
    /// The arena ceiling **as enforced** (`Caps::max_replay_arena_bytes`).
    pub max_replay_arena_bytes: usize,

    // ---- route / key-coordinate tuple ledger (gate G43) ----
    /// The byte ceiling on the route and key-coordinate **tuples** the engine holds
    /// (`Caps::max_route_copy_bytes`), published as enforced.
    pub max_route_copy_bytes: usize,
    /// What the loaded plans will need of it, computed at load
    /// (`partition::route_copy_reserve_bytes` summed over partitioned rules) — the prediction half
    /// of `predicted == held`.
    pub route_copy_reserve_bytes: u64,
    /// Tuple bytes **retained right now** by the key tables (the ledger's level).
    pub route_copy_bytes_held: u64,
    /// The same bytes measured from the live vectors' capacities. Gate G43 asserts the two are
    /// equal: if a retained tuple is ever born outside the ledger, they stop being.
    pub route_copy_bytes_measured: u64,
    /// Peak tuple bytes retained at once (a level — the number to compare against the cap).
    pub route_copy_peak: u64,
    /// Tuple blocks retained right now (a level).
    pub route_copies_held: u64,
    /// Tuple blocks ever allocated (a **tally**: a bind may allocate two blocks and retain one).
    pub route_copies_total: u64,
    /// Tuple bytes ever allocated (a tally).
    pub route_copy_bytes_total: u64,
    /// Tuples the cap refused, at which point the table goes over-cap and every later decision
    /// about a non-resident key refuses (the counted fallback G32 established for the arena).
    pub route_copy_refused: u64,

    // ---- the key ceiling `admit` validated (gate G50) ----
    ///  (gate G50): the key ceiling the loader validated, in keys.** A declared
    /// `Caps::max_keys_per_rule` is only a bound if the runtime honours it, so the load publishes
    /// the ceiling it derived from the same arithmetic the tables enforce
    /// ([`crate::admit::key_capacity`]) beside the number the caller declared. A load whose
    /// declared count exceeds it is **refused**, never admitted and truncated at run time.
    pub key_ceiling_declared: usize,
    /// The largest key count the **effective** caps can hold — the minimum over the partitioned
    /// rules of `min(by_route_copy, by_state_bytes)`. For an admitted policy this is at least
    /// declared cap, which is what makes `keys_over_cap == 0` a runtime invariant.
    pub key_ceiling_effective: usize,
    /// The route-copy term of that ceiling: `max_route_copy_bytes / ((feed + key arity) x
    /// size_of:<Value> )`. At the 1 MiB default and one feed plus one key coordinate this is
    /// **16 384 keys**, and that is the number the frame measured.
    pub key_ceiling_by_route_copy: usize,
    /// The state-byte term of that ceiling: the largest key count whose carrier reserve plus eager
    /// key-table charge fits `Caps::max_state_bytes_per_rule`.
    pub key_ceiling_by_state_bytes: usize,

    // ---- witness queue (/, gate G35) ----
    /// Witness-queue bytes the loaded carriers reserve: `u32` positions held so a denial names
    /// its witnesses instead of walking a ring. This is a **component**
    /// `state_bytes_measured`, published separately so the queue's cost is a number that can be
    /// asserted against a cap (G35) rather than a term inside the total. Keyed carriers hold no
    /// queue, so a partitioned rule's line is 0 — that is the answer to the question.
    pub witness_queue_bytes: u64,
    /// The witness-queue ceiling **as enforced** (`Caps::max_witness_queue_bytes`), per
    /// construct.
    pub max_witness_queue_bytes: usize,
    /// Denial witnesses that were **re-derived by walking a ring** because the bounded queue
    /// could not name every matched position. Same positions, same order, same verdict as
    /// queue path (G35 asserts equality); only the cost differs. This is the published price
    /// the cap, the counterpart of `payload_fallbacks` for the payload buffers.
    pub witness_walks: u64,
    /// Denials that **refused to cite a position** because the carriers could name none that the
    /// rule's own match supports. A keyed carrier of a bounded construct indexes
    /// this key's stream, so its ring slots name no store position; before this counter existed the
    /// read point was credited as if it were the match, and an operator who looked it up read an
    /// event that satisfies no guard of the rule. A non-zero count is honest disclosure, not a
    /// failure: it means the payload said "I cannot name the evidence" instead of naming the wrong
    /// evidence. Gate `tests/fault_witness_positions_after_a_cut` moves it in both directions.
    pub witness_citations_refused: u64,

    // ---- state representation (gates G38 / G39) ----
    /// The representation choice this run loaded with: 1 = `WindowRepr::Aggregate` (classify per
    /// construct, the shipping default), 0 = `WindowRepr::Ring` (the earlier per-position shape,
    /// the control arm). A level, like `key_materialization_on_commit`: a reader must be able
    /// tell which representation produced the bytes it is looking.
    pub window_repr_aggregate: u64,
    /// Carriers this load built in a **window-independent** representation (threshold ring,
    /// anchor delay line, counter), counted per key: a partitioned rule's line is its key cap
    /// times its construct count. This is the claim as a number.
    pub aggregate_carriers: u64,
    /// Carriers this load built in a **window-proportional** representation (a bit ring sized by
    /// the construct's own declared window, or a regex subtree's horizon-sized witness ring).
    /// Publishing the residue is the point: the aggregate win is a coverage statement, not
    /// claim that all state is O(1).
    pub ring_carriers: u64,
    /// Summary slots held across the loaded carriers (threshold positions + anchor-delay slots),
    /// per key cap. Charged in `state_bytes_predicted` like every other term, and capped by
    /// `max_summary_slots_per_key` (a rule needing more is refused, `WindowOverflow`).
    pub summary_slots_held: u64,
    /// The summary-slot ceiling as enforced (`Caps::max_summary_slots_per_key`).
    pub max_summary_slots_per_key: usize,
    /// event kinds declared in the loaded schema. The kind-name index is a table, so it
    /// gets the G26 / G32 treatment: a cap (`max_event_kinds`), a published size
    /// (`kind_index_bytes`), and a refusal (`RefusalKind::TooManyKinds`) instead of growth.
    pub event_kinds: u64,
    /// bytes held by the schema's kind-name index (a power-of-two `u32` array sized
    /// `2 x kinds`; `value::kind_index_bytes` is the arithmetic, gate G41 the assertion).
    pub kind_index_bytes: u64,
    /// the kind cap as enforced (`Caps::max_event_kinds`).
    pub max_event_kinds: usize,
    /// capacity of a store's entry array, in entries (a **level**, assigned by
    /// `Monitor::commit` like `state_bytes_held`, never accumulated).
    pub store_entries_capacity: u64,
    /// bytes reserved for the entry array (`capacity x store::ENTRY_BYTES`). Predicted
    /// from the declared reservation, measured from the live vector — the ratio gate G41
    /// publishes is `measured / predicted`, and it is 1.000 by construction, which is the point.
    pub store_reserved_bytes: u64,
    /// the field-pool cap as enforced (`Caps::max_field_pool_bytes`), published at load so
    /// store's bound can be checked against the load that authorized it.
    pub max_field_pool_bytes: usize,
    /// the per-value content ceiling as enforced (`Caps::max_value_bytes`), published at load beside
    /// `max_field_pool_bytes` so the two numbers that bound retained evidence are read together. The
    /// measured twins are `store_value_bytes` (held), `store_value_bytes_max` (the widest value seen)
    /// and `store_value_refusals` (what the ceiling refused).
    pub max_value_bytes: usize,
    /// bytes the retained events' **field pool** holds, measured from the pool's live
    /// capacity (`capacity x store::FIELD_POOL_SLOT_BYTES`). The pool replaced the per-event field
    /// vector: there is no longer one block per event, so this is a level of one declared
    /// reservation, not a tally of blocks.
    pub store_field_pool_reserved_bytes: u64,
    /// the pool's **declared** byte bound (`Store::with_pool`, `Caps::max_field_pool_bytes`).
    /// Gate G41 asserts `predicted == declared == reserved` on raw bytes.
    pub store_field_pool_cap_bytes: u64,
    /// pool bytes in use by retained events (`field_pool_len x slot`). A level.
    pub store_field_pool_bytes: u64,
    /// pool slots in use by retained events. A level.
    pub store_field_pool_len: u64,
    /// the byte ceiling on a key table's own structure (`Caps::max_key_table_bytes`), published as
    /// enforced the way the intern, arena, payload and guard-program caps are. The measured twin is
    /// the existing `key_table_bytes` line, which is the content-aware walk (`coordinates + routes
    /// + index`, strings charged at their length). **Charged now**: a bind whose own coordinate would
    /// take a table past this is refused at `partition::PartitionTable::bind_at` (counted by
    /// `keys_over_key_table_bytes`), and a policy whose reachable key population cannot fit inside it
    /// is refused at load (`RefusalKind::KeyTableCeilingIncoherent`). It used to be published only —
    /// a ceiling that is published but not charged is not a bound.
    pub max_key_table_bytes: usize,
    /// (content-priced key coordinates): the per-key coordinate content ceiling this run
    /// declared (`Caps::max_key_bytes`), published beside the measured `key_content_held`.
    pub max_key_bytes: u64,
    /// (policy-wide key totals): the policy-wide live-key ceiling declared
    /// (`Caps::max_keys_total`).
    pub max_keys_total: u64,
    /// the policy-wide key-content ceiling declared (`Caps::max_key_bytes_total`).
    pub max_key_bytes_total: u64,
    /// the widest live-key population this load can reach, summed over its keyed rules
    /// from the per-rule ceilings (`min(declared key cap, what `max_route_copy_bytes` holds at that
    /// rule's tuple shape)`). `max_keys_total` is compared to this number.
    pub keys_total_predicted: u64,
    /// the same population priced in content bytes (`keys x max_key_bytes`), which is
    /// what `max_key_bytes_total` is compared to.
    pub key_bytes_total_predicted: u64,
    /// how many of the loaded rules are keyed — the multiplier the per-rule caps face.
    pub keyed_rules: u64,
    /// Content bytes the retained keys and routes hold right now, summed over keyed rules, in
    /// `key_table_bytes`' unit. The pair of `route_copy_bytes_held`, which counts tuple **blocks**;
    /// the gap between the two is the amplification the slot price used to hide.
    pub key_content_held: u64,
    /// Binds refused because one key's coordinates were past `max_key_bytes` (a tally).
    pub keys_over_key_bytes: u64,
    /// Binds refused because the key table's content budget (`max_key_table_bytes`) was
    /// full (a tally).
    pub keys_over_key_table_bytes: u64,
    /// Binds refused because placing the key's probe key would have extended a probe chain past
    /// `Caps::max_probe_chain` (a tally). Read it beside `probe_chain_max` and `keys_live`: ceiling
    /// reached, level sitting at the ceiling, and residency short of `max_keys_per_rule` is the
    /// signature of a refused chain, and every decide about a declined key is `Uncertified` /
    /// `KeyCapExceeded`, never a flipped allow or deny. This is the refusal that carries the load when the policy
    /// runs on the public default seed: at that seed the hashing is not secrecy, so the bound on the
    /// chain is what stops a caller who chooses hash inputs from making lookups walk.
    pub keys_over_probe_chain: u64,
    /// Longest probe chain any keyed table has built at insert (a level, over the key-slot, route
    /// and directory indexes of one table — the number a lookup in the worst table can be made to
    /// pay). Insert-maintained, never inferred from a lookup's walk. The walk-based tallies
    /// (`slot_index_probe_len_max`, `route_probe_len_max`) say what a walk found; this says what is
    /// there.
    pub probe_chain_max: u64,
    /// Longest chain the schema's kind-name index has built at insert (same kind of level, on the
    /// other hostile input surface: kind names come from the policy text).
    pub kind_probe_chain_max: u64,
    /// The seed every probe key in this run was computed with (`Caps::hash_seed`).
    pub hash_seed: u64,
    /// `1` when that seed is the **public constant** `value::DEFAULT_HASH_SEED`, i.e. the operator
    /// supplied no entropy. At that value the keyed hashing is not protection against a caller who
    /// read the source — the remedy is to supply entropy through `Caps::hash_seed`, and the bound
    /// that does the work at the default is `max_probe_chain` beside this number.
    pub hash_seed_is_default: u64,
    /// The declared chain ceiling (`Caps::max_probe_chain`); `0` = structural bound only.
    pub max_probe_chain: u64,
    /// Times a publish measured a key table holding more than `max_key_table_bytes` (a tally).
    ///
    /// **A diagnostic, not a bound, since the key-content work.** The ceiling is enforced at the bind
    /// funnel: a key whose own coordinate would take the table past it is never bound, and
    /// `keys_over_key_table_bytes` counts that instead. So this counter can only move from growth the
    /// bind-time projection does not price — a shared route entry's slot vector widening past what the
    /// last bind projected, or route-index / level structures moving after it. It can no longer be
    /// non-zero because a run chose to keep an over-ceiling table, and no arm may read a zero here as
    /// evidence that a ceiling was honoured: read `keys_over_key_table_bytes` beside it.
    pub key_table_bytes_over_ceiling: u64,
    /// The largest key table measured in this run (a level), so the ceiling can be read against the
    /// worst table rather than the last one.
    pub key_table_bytes_peak: u64,
    /// high-water mark of the pool in bytes — **peak beside cumulative**, the rule.
    pub store_field_pool_peak_bytes: u64,
    // ---- charged bytes vs bytes actually held by the retained events ----
    // The store prices a retained value as one pool slot (`FIELD_POOL_SLOT_BYTES`). A value that
    // carries a `String` also carries that string, and while nothing in the caps bounded its length,
    // `charged << real` was the tell for the text shapes — and not a tell at all, because the real
    // number was computed (`Store::approx_bytes`) and thrown away. These are the published levels; the
    // ceiling on the content itself is `max_value_bytes`, enforced by refusal at the append boundary
    // (`store_value_refusals`), so `charged << content` is now a red signal rather than a property of
    // the input. Published beside the pool bytes, on the same report line.
    /// Bytes the retained events **actually** hold: pool slots plus the out-of-line payload of any
    /// string-bearing value (`Store::approx_bytes`). A level, published beside
    /// `store_field_pool_bytes` (the charged half), so `charged << content` is a visible signal
    /// rather than an invisible one.
    pub store_content_bytes: u64,
    // ---- the content charge, and what the declared caps entitle the store to hold ----
    // `store_field_pool_bytes` prices a retained value as one 32 B slot whatever it carries; that is
    // the unit the pool cap is declared in, and on its own it is not a bound on memory. These are the
    // numbers that make it one: the content held, the content-honest price of the retained evidence,
    // and the ceiling the two declared caps (`max_field_pool_bytes`, `max_value_bytes`) afford. The
    // invariant they exist to make checkable is `store_charged_bytes >= store_content_bytes` — the
    // amplification measured at 1 025x is only falsifiable if the report carries a number
    // that is not allowed to fall below what the store holds.
    /// The out-of-line content the retained values hold (`Store::value_bytes`, maintained on the
    /// store's own mutation paths and graded against `Store::value_bytes_walk`). A level.
    pub store_value_bytes: u64,
    /// High-water mark of `store_value_bytes` — peak beside the level, the rule every retained level
    /// follows.
    pub store_value_bytes_peak: u64,
    /// The widest single retained value the run held, in content bytes: the level that says how much
    /// of the per-value ceiling (`max_value_bytes`) the traffic actually used.
    pub store_value_bytes_max: u64,
    /// What the retained evidence costs in the unit it is held in: pool slots **plus** value content
    /// (`Store::charged_bytes`). Published beside `store_content_bytes` so the pair can be compared
    /// without a second walk: charged may exceed held, it may never fall below it.
    pub store_charged_bytes: u64,
    /// The most retained content these store's declared caps **entitle** it to hold —
    /// `Store::charged_ceiling_bytes`: the pool bound plus `max_value_bytes` times the slots that
    /// bound can address. This is the number a measured footprint is graded against; a run holding
    /// less than it is bounded by declaration, and a run holding more than the caps imply is a bug in
    /// the enforcement rather than a property of the input.
    pub store_charged_ceiling_bytes: u64,
    /// Appends refused because one value's content was past `Caps::max_value_bytes` — the refusal that
    /// keeps `store_value_bytes` inside the ceiling above. Each one is also counted in the store's
    /// capacity refusals, because the evidence is known-missing rather than absent.
    pub store_value_refusals: u64,
    // ---- capacity that survives a trim ----
    // Every `*_peak` counter says how high a structure once grew; none says what is being held
    // right now. A trim lowers `len` and leaves `capacity` where it was, and the difference is
    // memory the operator is paying for and the engine is not using.
    /// Bytes the store's three arrays **hold** right now — entry array + field pool + time index,
    /// each measured from live capacity. Published at the trim, not only at commit: after a
    /// retention cut this is the reservation the store kept, beside `store_content_bytes` (what it
    /// is being used for).
    pub store_capacity_retained_bytes: u64,
    /// Bytes the store's time index holds (`times: Vec<i64>`, measured from capacity). It is a
    /// per-event array like the field pool, and it is not covered by `max_field_pool_bytes`, so it
    /// gets its own number beside `store_capacity_retained_bytes`.
    pub store_time_index_bytes: u64,
    /// Bytes of array capacity the retention cuts handed back to the allocator, summed over the run
    /// (`Store::capacity_released_bytes`). The counterpart of `store_capacity_retained_bytes`: that is
    /// what the store is paying for at this moment, this is what the cuts gave back. Retained capacity
    /// high **and** released zero is a store still paying for a high-water mark nothing reads.
    pub store_capacity_released_bytes: u64,
    /// How many of the store's three arrays a cut shrank (`Store::capacity_releases`). The hysteresis
    /// pair `store::CAPACITY_RELEASE_TRIGGER` / `CAPACITY_RELEASE_SLACK` is what keeps this small: a
    /// rolling window that drops one event per append releases nothing.
    pub store_capacity_releases: u64,
    /// cumulative pool slots written since construction (retention does not subtract):
    /// work tally, published next to the level and the peak.
    pub store_field_pool_appended: u64,
    /// reallocations of the pool past its declared reservation (still inside the cap)
    /// same published slow path `store_regrowths` is for the entry array.
    pub store_field_pool_regrowths: u64,
    /// appends refused because the pool's declared bound would not hold them — the refusal
    /// that replaces the growth the earlier shape absorbed silently (G26 rule).
    pub store_field_pool_refusals: u64,
    /// appends that went through an owned `Event` (`Store::append` / `append_owned`) rather
    /// than the pool API. Such a caller allocated its own field vector; publishing the count is
    /// what keeps the "0.000 allocations per event" claim scoped to the API that earns it.
    pub store_compat_appends: u64,
    /// reallocations of the entry array past the declared reservation — the published
    /// slow path, the role `arena_fallbacks` plays for the replay arena.
    pub store_regrowths: u64,
    /// events copied into the store by `Store::append` (the zero-copy form is
    /// `Store::append_owned`; G41 asserts the ingest path clones nothing on the pool path).
    pub store_event_clones: u64,
    /// the ceiling on the flat per-kind guard programs as enforced
    /// (`Caps::max_guard_program_bytes`).
    pub max_guard_program_bytes: usize,
    /// bytes the guard programs were **predicted** to need, from the declared bodies
    /// (`guard::program_reserve_bytes` summed over the guard table) — the prediction half of
    /// pair gate G44 asserts equal.
    pub guard_program_reserve_bytes: u64,
    /// bytes the guard programs **hold**, measured from live table capacities
    /// (`CompiledGuard::bytes_held`). A level, assigned at load like `kind_index_bytes`.
    pub guard_program_bytes_held: u64,
    /// ** ((rule, kind) plans): the ceiling on the per-kind routing plans of the keyed
    /// rules, as enforced (`Caps::max_kind_plan_bytes`).** Published so a run can say what the
    /// `kind_plan_bytes_*` pair was measured against; it used to be that no number in the report
    /// named this table at all.
    pub max_kind_plan_bytes: u64,
    /// How many keyed rules contribute to the plan table. With `max_event_kinds` this is the
    /// product the ceiling prices: the slot array is `kind_plan_rules x kinds`.
    pub kind_plan_rules: u64,
    /// How many (rule, kind) pairs actually route — the `Some` entries. The gap between
    /// `kind_plan_rules x event_kinds` and this number is the price of kinds that cannot feed a
    /// keyed rule: they still occupy a slot.
    pub kind_plans_built: u64,
    /// Bytes the routing plans were **predicted** to need, derived from the authored declaration
    /// (`admit::kind_plan_reserve_of`: kind count x slot + one block per kind per kept plan).
    pub kind_plan_bytes_predicted: u64,
    /// Bytes the routing plans **hold**, read off the live vectors
    /// (`partition::PartitionPlan::kind_plan_bytes`). A level, assigned at load; the plans are
    /// load-frozen, so this cannot drift during a run, and the gate asserts it equals the
    /// predicted half exactly rather than approximately.
    pub kind_plan_bytes_held: u64,
    /// ** (feed-subset fanout): the widest route bucket one committed event ever folded
    /// into** — the number of carriers one event touched **for one rule**. A rule whose kind feeds
    /// every partition coordinate has a bucket of exactly 1 (the feed tuple *is* the route); a rule
    /// whose kind feeds a subset of them has a bucket of every bound key sharing the value of the
    /// coordinates it does feed, because the unfed coordinate is `NO_COORD` and matches anything.
    /// Measured at the one place that knows (`Monitor::commit`, around the fold loop), never
    /// inferred from `commit_steps / events`. A level: `merge` takes the max, and the invariant the
    /// gate holds is `commit_fanout_max <= Report::key_ceiling_effective`.
    pub commit_fanout_max: u64,
    /// How many rules that worst event touched at once: the sum over partitioned rules of each
    /// rule's worst bucket **within one commit call**, maximised over calls. This is the policy-wide
    /// per-event fan-out, and it is the number the adversarial multiplication produces — 16 keyed rules
    /// at a 1 024-key cap is 16 x 1 024, not 1 024. Compared against
    /// `commit_fanout_ceiling`, never averaged.
    pub commit_fanout_work_max: u64,
    /// The **declared** bound on that work, carried from the load that admitted the policy:
    /// `Σ over partitioned rules of PartitionPlan::key_cap` plus one carrier per unpartitioned
    /// rule. The key cap is what bounds a route bucket — a key that cannot be bound is refused
    /// (`keys_over_cap`), so it can never sit in a bucket and be folded. Publishing the bound
    /// beside the measurement is the whole point: `commit_steps` used to be a tally with no ceiling
    /// any caller could compare it to.
    pub commit_fanout_ceiling: u64,
    /// How many rules contribute the keyed half of `commit_fanout_ceiling`.
    pub commit_fanout_keyed_rules: u64,
    /// Steps charged by the worst single (rule, committed event) pair. This is the per-event cost
    /// the finding says was never published: the tally `commit_steps` divides by events is an
    /// average over a stream, and a stream where every event feeds one value is not an average.
    pub commit_steps_per_event_max: u64,
    /// The **declared** bound on that charge: `Σ over rules of (fan-out bound x fold-step bound) +
    /// per-event overhead`, where the fold-step bound is `pattern::node_count` of the rule's own
    /// tail times [`partition::COMMIT_FOLD_STEP_BOUND_PER_NODE`] and the overhead is
    /// [`partition::COMMIT_EVENT_STEP_BOUND`] (both measured by the gate against
    /// `commit_fold_charge_max` / the measured worst event, and printed with the looseness).
    pub commit_steps_ceiling_per_event: u64,
    /// The ceiling enforced on that charge (`Caps::max_commit_steps_per_event`), published so a run
    /// says what its per-event commit cost was measured against.
    pub max_commit_steps_per_event: u64,
    /// The worst step charge of a **single fold** seen this run. The declared step ceiling
    /// multiplies the fan-out by a per-fold bound; this is the measurement of that constant, so the
    /// ceiling is graded against reality rather than asserted (gate `tests/fault_feed_fanout`).
    pub commit_fold_charge_max: u64,
}

/// The minimum of two published levels where `0` means "not published" (no partitioned rule,
/// no load), so a zero line can never win a policy-wide minimum. (gate G50).
fn min_nonzero(a: usize, b: usize) -> usize {
    match (a, b) {
        (0, y) => y,
        (x, 0) => x,
        (x, y) => x.min(y),
    }
}

impl Report {
    pub fn new() -> Report {
        Report::default()
    }

    /// Publish the key ceiling `admit` derived for one partitioned rule (gate G50). Across
    /// rules the policy-wide effective ceiling is the **minimum**; `0` means "no partitioned rule",
    /// so it never wins a minimum.
    pub fn note_key_capacity(
        &mut self,
        declared: usize,
        effective: usize,
        by_route_copy: usize,
        by_state_bytes: usize,
    ) {
        self.key_ceiling_declared = min_nonzero(self.key_ceiling_declared, declared);
        self.key_ceiling_effective = min_nonzero(self.key_ceiling_effective, effective);
        self.key_ceiling_by_route_copy = min_nonzero(self.key_ceiling_by_route_copy, by_route_copy);
        self.key_ceiling_by_state_bytes =
            min_nonzero(self.key_ceiling_by_state_bytes, by_state_bytes);
    }

    /// Worst ratio measured / predicted over the whole run — G3's quantity.
    pub fn reserve_ratio(&self) -> f64 {
        if self.state_bytes_predicted == 0 {
            return 1.0;
        }
        self.state_bytes_measured as f64 / self.state_bytes_predicted as f64
    }

    pub fn merge(&mut self, other: &Report) {
        let s = self;
        let o = other;
        s.event_visits += o.event_visits;
        s.guard_evals += o.guard_evals;
        s.guard_atoms_evaluated += o.guard_atoms_evaluated;
        s.commit_steps += o.commit_steps;
        s.commit_store_scans += o.commit_store_scans;
        s.decision_steps += o.decision_steps;
        s.cold_replay_events += o.cold_replay_events;
        s.state_bytes_measured += o.state_bytes_measured;
        s.state_bytes_held += o.state_bytes_held;
        s.state_bytes_predicted += o.state_bytes_predicted;
        s.refusals += o.refusals;
        s.suggestions_withheld += o.suggestions_withheld;
        s.truncations += o.truncations;
        s.horizon_exceeded += o.horizon_exceeded;
        s.uncertified_truncated += o.uncertified_truncated;
        s.budget_exhausted += o.budget_exhausted;
        s.rule_not_loaded += o.rule_not_loaded;
        s.span_bounded_rules += o.span_bounded_rules;
        s.span_unbounded_rules += o.span_unbounded_rules;
        s.reverse_build_rules += o.reverse_build_rules;
        s.polarity_flips_applied += o.polarity_flips_applied;
        s.pattern_nodes += o.pattern_nodes;
        s.guard_atoms += o.guard_atoms;
        s.scoping_refusals += o.scoping_refusals;
        s.keys_live += o.keys_live;
        s.key_table_bytes += o.key_table_bytes;
        s.max_key_table_bytes = s.max_key_table_bytes.max(o.max_key_table_bytes);
        s.max_key_bytes = s.max_key_bytes.max(o.max_key_bytes);
        s.max_keys_total = s.max_keys_total.max(o.max_keys_total);
        s.max_key_bytes_total = s.max_key_bytes_total.max(o.max_key_bytes_total);
        s.keys_total_predicted = s.keys_total_predicted.max(o.keys_total_predicted);
        s.key_bytes_total_predicted = s.key_bytes_total_predicted.max(o.key_bytes_total_predicted);
        s.keyed_rules = s.keyed_rules.max(o.keyed_rules);
        s.rules_without_time_extent = s.rules_without_time_extent.max(o.rules_without_time_extent);
        s.key_content_held = s.key_content_held.max(o.key_content_held);
        s.keys_over_key_bytes += o.keys_over_key_bytes;
        s.keys_over_key_table_bytes += o.keys_over_key_table_bytes;
        s.keys_over_probe_chain += o.keys_over_probe_chain;
        s.probe_chain_max = s.probe_chain_max.max(o.probe_chain_max);
        s.kind_probe_chain_max = s.kind_probe_chain_max.max(o.kind_probe_chain_max);
        if o.hash_seed != 0 {
            s.hash_seed = o.hash_seed;
            s.hash_seed_is_default = o.hash_seed_is_default;
        }
        s.max_probe_chain = s.max_probe_chain.max(o.max_probe_chain);
        s.key_table_bytes_over_ceiling += o.key_table_bytes_over_ceiling;
        s.key_table_bytes_peak = s.key_table_bytes_peak.max(o.key_table_bytes_peak);
        s.key_interns += o.key_interns;
        s.keys_materialized_eagerly += o.keys_materialized_eagerly;
        s.keys_eagerly_refused += o.keys_eagerly_refused;
        s.keys_eagerly_peak += o.keys_eagerly_peak;
        s.key_table_reserve_bytes += o.key_table_reserve_bytes;
        s.key_state_reserve_bytes += o.key_state_reserve_bytes;
        s.key_state_bytes += o.key_state_bytes;
        s.key_state_rules += o.key_state_rules;
        s.key_state_disarmed_rules += o.key_state_disarmed_rules;
        s.key_state_total_disarmed_rules += o.key_state_total_disarmed_rules;
        s.key_state_dir_probes += o.key_state_dir_probes;
        s.key_state_dir_inserts += o.key_state_dir_inserts;
        s.key_state_dir_refusals += o.key_state_dir_refusals;
        s.key_state_dir_reposts += o.key_state_dir_reposts;
        s.key_state_dir_full = s.key_state_dir_full.max(o.key_state_dir_full);
        //  (tier F):** the scan tier's reserve is a load number, its bytes a measured level,
        // the latch-style levels are maxed rather than summed for the same reason the directory's are.
        s.fallback_scan_reserve_bytes += o.fallback_scan_reserve_bytes;
        s.fallback_scan_bytes += o.fallback_scan_bytes;
        s.fallback_rules_armed += o.fallback_rules_armed;
        s.fallback_rules_disarmed += o.fallback_rules_disarmed;
        s.fallback_scan_charge_refused =
            s.fallback_scan_charge_refused.max(o.fallback_scan_charge_refused);
        s.fallback_scan_worst_case_steps =
            s.fallback_scan_worst_case_steps.max(o.fallback_scan_worst_case_steps);
        s.fallback_scans += o.fallback_scans;
        s.fallback_scan_probes += o.fallback_scan_probes;
        s.fallback_scan_folds += o.fallback_scan_folds;
        s.fallback_answers += o.fallback_answers;
        s.fallback_refusals_budget += o.fallback_refusals_budget;
        s.fallback_refusals_short += o.fallback_refusals_short;
        s.fallback_refusals_not_interned += o.fallback_refusals_not_interned;
        s.fallback_refusals_copy += o.fallback_refusals_copy;
        s.key_materialization_on_commit = s
            .key_materialization_on_commit
            .max(o.key_materialization_on_commit);
        s.keys_over_cap += o.keys_over_cap;
        s.uncertified_key_cap += o.uncertified_key_cap;
        s.route_probes += o.route_probes;
        s.route_index_probes += o.route_index_probes;
        s.route_index_fallbacks += o.route_index_fallbacks;
        s.feed_text_probes += o.feed_text_probes;
        s.route_index_bytes = s.route_index_bytes.max(o.route_index_bytes);
        s.slot_index_bytes = s.slot_index_bytes.max(o.slot_index_bytes);
        s.slot_index_probes += o.slot_index_probes;
        s.slot_index_rebuilds += o.slot_index_rebuilds;
        s.slot_index_fallbacks += o.slot_index_fallbacks;
        s.slot_index_refusals += o.slot_index_refusals;
        s.slot_scan_probes += o.slot_scan_probes;
        // probe LENGTH: steps are a tally, the chain length is a worst case.
        s.slot_index_probe_steps += o.slot_index_probe_steps;
        s.slot_index_probe_len_max = s.slot_index_probe_len_max.max(o.slot_index_probe_len_max);
        s.route_probe_steps += o.route_probe_steps;
        s.route_probe_len_max = s.route_probe_len_max.max(o.route_probe_len_max);
        s.kind_name_probe_steps += o.kind_name_probe_steps;
        s.kind_name_lookups += o.kind_name_lookups;
        s.kind_name_probe_len_max = s.kind_name_probe_len_max.max(o.kind_name_probe_len_max);
        s.carrier_slots_reset += o.carrier_slots_reset;
        s.carrier_slots_revalidated += o.carrier_slots_revalidated;
        s.slot_index_entries = s.slot_index_entries.max(o.slot_index_entries);
        s.route_entries_placed += o.route_entries_placed;
        s.route_index_rebuilds += o.route_index_rebuilds;
        s.key_commits += o.key_commits;
        s.partition_rebuilds += o.partition_rebuilds;
        s.rebuild_events += o.rebuild_events;
        s.bounded_builds += o.bounded_builds;
        s.full_builds += o.full_builds;
        s.bounded_rebuilds += o.bounded_rebuilds;
        s.scan_resumes += o.scan_resumes;
        s.replay_positions_examined += o.replay_positions_examined;
        s.replay_own_events += o.replay_own_events;
        s.fold_charges += o.fold_charges;
        s.directory_postings_used += o.directory_postings_used;
        s.resident_carriers_kept += o.resident_carriers_kept;
        s.level_publishes += o.level_publishes;
        s.level_delta_publishes += o.level_delta_publishes;
        s.level_full_walks += o.level_full_walks;
        s.level_slots_walked += o.level_slots_walked;
        s.level_failing_peak = s.level_failing_peak.max(o.level_failing_peak);
        s.level_dirty_peak = s.level_dirty_peak.max(o.level_dirty_peak);
        s.level_state_bytes = s.level_state_bytes.max(o.level_state_bytes);
        s.key_table_walks += o.key_table_walks;
        s.copy_measured_walks += o.copy_measured_walks;
        s.carrier_walks += o.carrier_walks;
        s.carrier_slots_measured += o.carrier_slots_measured;
        s.partial_carrier_keys += o.partial_carrier_keys;
        s.watermark_lag_max = s.watermark_lag_max.max(o.watermark_lag_max);
        s.distinct_keys += o.distinct_keys;
        s.intern_entries += o.intern_entries;
        s.intern_bytes += o.intern_bytes;
        s.intern_evictions += o.intern_evictions;
        s.intern_bypasses += o.intern_bypasses;
        s.uncertified_value_not_interned += o.uncertified_value_not_interned;
        s.intern_refused_feeds += o.intern_refused_feeds;
        s.max_intern_entries = s.max_intern_entries.max(o.max_intern_entries);
        s.max_intern_bytes = s.max_intern_bytes.max(o.max_intern_bytes);
        s.payload_reuses += o.payload_reuses;
        s.payload_fallbacks += o.payload_fallbacks;
        s.payload_oversize += o.payload_oversize;
        s.denial_payload_bytes += o.denial_payload_bytes;
        s.denial_payload_bytes_max = s.denial_payload_bytes_max.max(o.denial_payload_bytes_max);
        s.payload_bytes_held += o.payload_bytes_held;
        s.max_denial_payload_bytes = s.max_denial_payload_bytes.max(o.max_denial_payload_bytes);
        s.denial_payload_content_true_bytes += o.denial_payload_content_true_bytes;
        s.denial_payload_content_true_bytes_max = s
            .denial_payload_content_true_bytes_max
            .max(o.denial_payload_content_true_bytes_max);
        s.arena_bytes += o.arena_bytes;
        s.arena_reuses += o.arena_reuses;
        s.arena_fallbacks += o.arena_fallbacks;
        s.arena_free_bytes += o.arena_free_bytes;
        s.arena_free_peak += o.arena_free_peak;
        s.arena_buffer_grows += o.arena_buffer_grows;
        s.arena_needed_bytes += o.arena_needed_bytes;
        s.uncertified_arena_full += o.uncertified_arena_full;
        s.text_table_mismatch += o.text_table_mismatch;
        s.store_mismatch += o.store_mismatch;
        s.max_replay_arena_bytes = s.max_replay_arena_bytes.max(o.max_replay_arena_bytes);
        // the tuple ledger. Levels are **summed** across merged policies the way
        // `keys_eagerly_peak` is (independent policies hold independent tables), and
        // published line says so.
        s.max_route_copy_bytes = s.max_route_copy_bytes.max(o.max_route_copy_bytes);
        s.max_guard_program_bytes = s.max_guard_program_bytes.max(o.max_guard_program_bytes);
        s.guard_program_reserve_bytes += o.guard_program_reserve_bytes;
        s.guard_program_bytes_held += o.guard_program_bytes_held;
        // ((rule, kind) plans): levels summed like the guard-program pair they sit beside.
        s.max_kind_plan_bytes += o.max_kind_plan_bytes;
        s.kind_plan_rules += o.kind_plan_rules;
        s.kind_plans_built += o.kind_plans_built;
        s.kind_plan_bytes_predicted += o.kind_plan_bytes_predicted;
        s.kind_plan_bytes_held += o.kind_plan_bytes_held;
        // (feed-subset fanout): maxima. A policy-wide "worst event" is the worst of the two
        // runs, not their sum, and a declared ceiling merged by summing would invent a bound
        // neither load declared.
        s.commit_fanout_max = s.commit_fanout_max.max(o.commit_fanout_max);
        s.commit_fanout_work_max = s.commit_fanout_work_max.max(o.commit_fanout_work_max);
        s.commit_fanout_ceiling = s.commit_fanout_ceiling.max(o.commit_fanout_ceiling);
        s.commit_fanout_keyed_rules = s.commit_fanout_keyed_rules.max(o.commit_fanout_keyed_rules);
        s.commit_steps_per_event_max = s.commit_steps_per_event_max.max(o.commit_steps_per_event_max);
        s.commit_steps_ceiling_per_event =
            s.commit_steps_ceiling_per_event.max(o.commit_steps_ceiling_per_event);
        s.max_commit_steps_per_event = s.max_commit_steps_per_event.max(o.max_commit_steps_per_event);
        s.commit_fold_charge_max = s.commit_fold_charge_max.max(o.commit_fold_charge_max);
        s.route_copy_reserve_bytes += o.route_copy_reserve_bytes;
        s.route_copy_bytes_held += o.route_copy_bytes_held;
        s.route_copy_bytes_measured += o.route_copy_bytes_measured;
        s.route_copy_peak += o.route_copy_peak;
        s.route_copies_held += o.route_copies_held;
        s.route_copies_total += o.route_copies_total;
        s.route_copy_bytes_total += o.route_copy_bytes_total;
        s.route_copy_refused += o.route_copy_refused;
        s.key_ceiling_declared = min_nonzero(s.key_ceiling_declared, o.key_ceiling_declared);
        s.key_ceiling_effective = min_nonzero(s.key_ceiling_effective, o.key_ceiling_effective);
        s.key_ceiling_by_route_copy =
            min_nonzero(s.key_ceiling_by_route_copy, o.key_ceiling_by_route_copy);
        s.key_ceiling_by_state_bytes =
            min_nonzero(s.key_ceiling_by_state_bytes, o.key_ceiling_by_state_bytes);
        s.witness_queue_bytes += o.witness_queue_bytes;
        s.witness_walks += o.witness_walks;
        s.witness_citations_refused += o.witness_citations_refused;
        s.max_witness_queue_bytes = s.max_witness_queue_bytes.max(o.max_witness_queue_bytes);
        s.aggregate_carriers += o.aggregate_carriers;
        s.ring_carriers += o.ring_carriers;
        s.summary_slots_held += o.summary_slots_held;
        s.window_repr_aggregate = s.window_repr_aggregate.max(o.window_repr_aggregate);
        s.max_summary_slots_per_key = s.max_summary_slots_per_key.max(o.max_summary_slots_per_key);
        // kinds and store capacity are levels of one schema / store, not tallies.
        s.event_kinds = s.event_kinds.max(o.event_kinds);
        s.kind_index_bytes = s.kind_index_bytes.max(o.kind_index_bytes);
        s.max_event_kinds = s.max_event_kinds.max(o.max_event_kinds);
        s.store_entries_capacity = s.store_entries_capacity.max(o.store_entries_capacity);
        s.store_reserved_bytes = s.store_reserved_bytes.max(o.store_reserved_bytes);
        s.store_field_pool_reserved_bytes = s
            .store_field_pool_reserved_bytes
            .max(o.store_field_pool_reserved_bytes);
        s.store_field_pool_cap_bytes = s
            .store_field_pool_cap_bytes
            .max(o.store_field_pool_cap_bytes);
        s.max_field_pool_bytes = s.max_field_pool_bytes.max(o.max_field_pool_bytes);
        s.max_value_bytes = s.max_value_bytes.max(o.max_value_bytes);
        s.store_field_pool_bytes = s.store_field_pool_bytes.max(o.store_field_pool_bytes);
        s.store_field_pool_len = s.store_field_pool_len.max(o.store_field_pool_len);
        s.store_field_pool_peak_bytes = s
            .store_field_pool_peak_bytes
            .max(o.store_field_pool_peak_bytes);
        s.store_content_bytes = s.store_content_bytes.max(o.store_content_bytes);
        s.store_value_bytes = s.store_value_bytes.max(o.store_value_bytes);
        s.store_value_bytes_peak = s.store_value_bytes_peak.max(o.store_value_bytes_peak);
        s.store_value_bytes_max = s.store_value_bytes_max.max(o.store_value_bytes_max);
        s.store_charged_bytes = s.store_charged_bytes.max(o.store_charged_bytes);
        s.store_charged_ceiling_bytes = s
            .store_charged_ceiling_bytes
            .max(o.store_charged_ceiling_bytes);
        s.store_capacity_retained_bytes = s
            .store_capacity_retained_bytes
            .max(o.store_capacity_retained_bytes);
        s.store_time_index_bytes = s.store_time_index_bytes.max(o.store_time_index_bytes);
        s.store_capacity_released_bytes += o.store_capacity_released_bytes;
        s.store_capacity_releases += o.store_capacity_releases;
        s.store_field_pool_appended += o.store_field_pool_appended;
        s.store_field_pool_refusals += o.store_field_pool_refusals;
        s.store_value_refusals += o.store_value_refusals;
        s.store_field_pool_regrowths = s
            .store_field_pool_regrowths
            .max(o.store_field_pool_regrowths);
        s.store_regrowths = s.store_regrowths.max(o.store_regrowths);
        s.store_event_clones += o.store_event_clones;
        s.store_compat_appends += o.store_compat_appends;
    }
}

impl fmt::Display for Report {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "--- jtl0 report ---")?;
        writeln!(f, "event_visits          = {}", self.event_visits)?;
        writeln!(f, "guard_evals           = {}", self.guard_evals)?;
        writeln!(f, "guard_atoms_evaluated = {}", self.guard_atoms_evaluated)?;
        writeln!(f, "commit_steps          = {}", self.commit_steps)?;
        writeln!(f, "commit_store_scans    = {}", self.commit_store_scans)?;
        writeln!(f, "decision_steps        = {}", self.decision_steps)?;
        writeln!(f, "cold_replay_events    = {}", self.cold_replay_events)?;
        writeln!(
            f,
            "state_bytes_measured  = {} (predicted {}, ratio {:.3})",
            self.state_bytes_measured,
            self.state_bytes_predicted,
            self.reserve_ratio()
        )?;
        writeln!(f, "state_bytes_held      = {}", self.state_bytes_held)?;
        writeln!(f, "refusals              = {}", self.refusals)?;
        writeln!(f, "suggestions_withheld  = {}", self.suggestions_withheld)?;
        writeln!(f, "truncations           = {}", self.truncations)?;
        writeln!(f, "horizon_exceeded      = {}", self.horizon_exceeded)?;
        writeln!(f, "uncertified_truncated = {}", self.uncertified_truncated)?;
        writeln!(f, "budget_exhausted      = {}", self.budget_exhausted)?;
        writeln!(f, "rule_not_loaded       = {}", self.rule_not_loaded)?;
        writeln!(f, "span_bounded_rules    = {}", self.span_bounded_rules)?;
        writeln!(f, "span_unbounded_rules  = {}", self.span_unbounded_rules)?;
        writeln!(f, "reverse_build_rules   = {}", self.reverse_build_rules)?;
        writeln!(f, "polarity_flips_applied= {}", self.polarity_flips_applied)?;
        writeln!(f, "pattern_nodes         = {}", self.pattern_nodes)?;
        writeln!(f, "guard_atoms           = {}", self.guard_atoms)?;
        writeln!(f, "scoping_refusals      = {}", self.scoping_refusals)?;
        writeln!(f, "keys_live             = {}", self.keys_live)?;
        writeln!(f, "key content            = {} B held (per-key ceiling {} B, per-table ceiling {} B, \
                    over per-key: {}, over per-table: {}); policy totals: {} keys predicted vs {} \
                    declared, {} B predicted vs {} declared, {} keyed rules)",
                    self.key_content_held, self.max_key_bytes, self.max_key_table_bytes,
                    self.keys_over_key_bytes, self.keys_over_key_table_bytes,
                    self.keys_total_predicted, self.max_keys_total,
                    self.key_bytes_total_predicted, self.max_key_bytes_total, self.keyed_rules)?;
        writeln!(f, "probe keys             = seed {:#018x} (default/public seed: {}; at the default the keyed hashing is NOT protection against a caller with the source — supply entropy via Caps::hash_seed. Chain ceiling {} steps (`Caps::max_probe_chain`), longest chain built {} at insert, longest kind-name chain {}, binds refused past the ceiling: {})",
                    self.hash_seed, self.hash_seed_is_default, self.max_probe_chain,
                    self.probe_chain_max, self.kind_probe_chain_max, self.keys_over_probe_chain)?;
        writeln!(f, "key_table_bytes       = {} (worst table {}; over the declared {} B ceiling: {} publishes — diagnostic, binds past the ceiling are refused: {})", self.key_table_bytes, self.key_table_bytes_peak, self.max_key_table_bytes, self.key_table_bytes_over_ceiling, self.keys_over_key_table_bytes)?;
        writeln!(f, "key_interns           = {}", self.key_interns)?;
        writeln!(f, "keys_materialized     = {} cumulative (peak live {}; eagerly refused {}; cap-held residency is keys_live {})", self.keys_materialized_eagerly, self.keys_eagerly_peak, self.keys_eagerly_refused, self.keys_live)?;
        writeln!(
            f,
            "key_materialization   = {} (0 = lazy bind at decide, 1 = materialize at commit)",
            self.key_materialization_on_commit
        )?;
        writeln!(
            f,
            "key_table_reserve     = {} B (declared ceiling; measured key_table_bytes above)",
            self.key_table_reserve_bytes
        )?;
        writeln!(f, "key_state_reserve     = {} B (load-declared per-key state actually paid; 0 for a rule the cap left unarmed)", self.key_state_reserve_bytes)?;        writeln!(
            f,
            "key_state_bytes       = {} B (state directory held; a term of key_table_bytes)",
            self.key_state_bytes
        )?;
        writeln!(
            f,
            "key_state_rules       = {} armed, {} disarmed ({} by max_key_state_bytes_per_rule, {} by              max_key_state_bytes_total) (load numbers: armed = eligibility line met and the charge              fits both ceilings; the default per-rule ceiling is 0, so this family is opt-in)"
            ,
            self.key_state_rules,
            self.key_state_disarmed_rules,
            self.key_state_disarmed_rules.saturating_sub(self.key_state_total_disarmed_rules),
            self.key_state_total_disarmed_rules
        )?;
        writeln!(
            f,
            "key_state_dir         = probes {} / inserts {} / refusals {} / full {} / reposts {}",
            self.key_state_dir_probes,
            self.key_state_dir_inserts,
            self.key_state_dir_refusals,
            self.key_state_dir_full,
            self.key_state_dir_reposts
        )?;
        // (gate G62): a disarm that is the default posture's consequence is said, not counted
        // alone.** One line per `within(T)` rule the byte ceilings left unarmed.
        //
        // This is one line per counter in the operator's status output, so the rule id — which is
        // caller-chosen text, and whose field stays verbatim for programmatic use — is escaped here
        // at the rendering boundary: an id carrying a newline otherwise splits this line and forges
        // an extra one (audit injection).
        for d in &self.key_state_disarms {
            writeln!(
                f,
                "key_state_disarm      = {} within({}) -> {}",
                crate::render::escape_control(&d.rule_id),
                d.time_extent,
                crate::render::escape_control(&d.note)
            )?;
        }
        //  (tier F, gate G55): the exact-scan fallback, printed beside the tiers it backs up.**
        writeln!(
            f,
            "fallback_tier         = {} armed / {} disarmed (reserve {} B held {} B; widest charge a cap would not pay {} B) (load numbers: one scan carrier per keyed rule; the default per-rule ceiling is 4 096 B, so this tier is armed by default)"
            ,
            self.fallback_rules_armed,
            self.fallback_rules_disarmed,
            self.fallback_scan_reserve_bytes,
            self.fallback_scan_bytes,
            self.fallback_scan_charge_refused
        )?;
        writeln!(
            f,
            "fallback_scan         = scans {} / probes {} / folds {} / answers {} / refusals budget {} short {} not-interned {} copy {} (worst-case bound {} steps per decision, load-declared)",
            self.fallback_scans,
            self.fallback_scan_probes,
            self.fallback_scan_folds,
            self.fallback_answers,
            self.fallback_refusals_budget,
            self.fallback_refusals_short,
            self.fallback_refusals_not_interned,
            self.fallback_refusals_copy,
            self.fallback_scan_worst_case_steps
        )?;
        writeln!(
            f,
            "key_ceiling           = declared {} / effective {} (route-copy term {} keys, state-byte term {} keys)",
            self.key_ceiling_declared,
            self.key_ceiling_effective,
            self.key_ceiling_by_route_copy,
            self.key_ceiling_by_state_bytes
        )?;
        writeln!(f, "keys_over_cap         = {}", self.keys_over_cap)?;
        writeln!(f, "uncertified_key_cap   = {}", self.uncertified_key_cap)?;
        writeln!(f, "route_probes          = {} (indexed {}, tuple fallback {}; index {} B, feed-text probes {})", self.route_probes, self.route_index_probes, self.route_index_fallbacks, self.route_index_bytes, self.feed_text_probes)?;
        writeln!(
            f,
            "route tuples          = {} B held (measured {} B, peak {} B, {} blocks held) | tally {} blocks / {} B, refused {} | cap {} B, reserve {} B",
            self.route_copy_bytes_held,
            self.route_copy_bytes_measured,
            self.route_copy_peak,
            self.route_copies_held,
            self.route_copies_total,
            self.route_copy_bytes_total,
            self.route_copy_refused,
            self.max_route_copy_bytes,
            self.route_copy_reserve_bytes
        )?;
        writeln!(f, "key_commits           = {}", self.key_commits)?;
        writeln!(
            f,
            "commit fan-out        = {} carriers max for one event (policy-wide {} against a \
             declared {} over {} keyed rules) | worst event {} steps against a declared {} and an \
             enforced {}, worst fold {} steps",
            self.commit_fanout_max,
            self.commit_fanout_work_max,
            self.commit_fanout_ceiling,
            self.commit_fanout_keyed_rules,
            self.commit_steps_per_event_max,
            self.commit_steps_ceiling_per_event,
            self.max_commit_steps_per_event,
            self.commit_fold_charge_max,
        )?;
        writeln!(
            f,
            "kind plans            = {} B held (predicted {} B, cap {} B) | {} B/rule, {} kinds x {} rules, {} plans that route",
            self.kind_plan_bytes_held,
            self.kind_plan_bytes_predicted,
            self.max_kind_plan_bytes,
            if self.kind_plan_rules == 0 {
                0
            } else {
                self.kind_plan_bytes_held / self.kind_plan_rules
            },
            self.event_kinds,
            self.kind_plan_rules,
            self.kind_plans_built,
        )?;
        writeln!(
            f,
            "guard programs        = {} B held (predicted {} B, cap {} B) | atoms read {}",
            self.guard_program_bytes_held,
            self.guard_program_reserve_bytes,
            self.max_guard_program_bytes,
            self.guard_atoms_evaluated
        )?;
        writeln!(f, "partition_rebuilds    = {}", self.partition_rebuilds)?;
        writeln!(f, "rebuild_events        = {}", self.rebuild_events)?;
        writeln!(
            f,
            "builds                = {} span-bounded (stopped at the declared span), {} full-store",
            self.bounded_builds, self.full_builds
        )?;
        writeln!(f, "bounded_rebuilds      = {}", self.bounded_rebuilds)?;
        writeln!(f, "scan_resumes          = {}", self.scan_resumes)?;
        writeln!(
            f,
            "hot-ask attribution   = replay positions examined {} / own events replayed {} / fold charges {} / directory postings used {}",
            self.replay_positions_examined,
            self.replay_own_events,
            self.fold_charges,
            self.directory_postings_used,
        )?;
        writeln!(
            f,
            "resident_carriers_kept= {} (retentions that kept a resident carrier instead of rebuilding it at the next decide)",
            self.resident_carriers_kept,
        )?;
        writeln!(
            f,
            "carrier repair        = {} carrier slots rebuilt + {} examined by a retention repair (the charge beside it, commit_store_scans, is rules x store.len() — a different unit)",
            self.carrier_slots_reset, self.carrier_slots_revalidated
        )?;
        writeln!(
            f,
            "retention tick        = {} positions dropped; ticks declined for want of an extent {} (rules this load admitted with no extent: {}); rebuilds refused after a cut {}",
            self.time_dropped_total,
            self.retain_skipped_unbounded,
            self.rules_without_time_extent,
            self.retain_rebuild_refusals
        )?;
        writeln!(f, "partial_carrier_keys  = {}", self.partial_carrier_keys)?;
        writeln!(
            f,
            "level_maintenance     = publishes {} (delta {}, walks {} over {} slots) peaks failing {} dirty {} | level state {} B",
            self.level_publishes,
            self.level_delta_publishes,
            self.level_full_walks,
            self.level_slots_walked,
            self.level_failing_peak,
            self.level_dirty_peak,
            self.level_state_bytes
        )?;
        writeln!(
            f,
            "watermark_lag_max     = {} positions",
            self.watermark_lag_max
        )?;
        writeln!(
            f,
            "slot index            = {} B held (probes {} scan-only {} rebuilds {} fallbacks {} refusals {}) entries {} | probe steps {} worst chain {}",
            self.slot_index_bytes,
            self.slot_index_probes,
            self.slot_scan_probes,
            self.slot_index_rebuilds,
            self.slot_index_fallbacks,
            self.slot_index_refusals,
            self.slot_index_entries,
            self.slot_index_probe_steps,
            self.slot_index_probe_len_max,
        )?;
        writeln!(
            f,
            "route probe length    = steps {} over {} lookups, worst chain {}",
            self.route_probe_steps, self.route_probes, self.route_probe_len_max
        )?;
        writeln!(
            f,
            "kind-name probe length = lookups {} / steps {} / worst chain {} (kind index {} B, {} kinds)",
            self.kind_name_lookups,
            self.kind_name_probe_steps,
            self.kind_name_probe_len_max,
            self.kind_index_bytes,
            self.event_kinds
        )?;
        writeln!(
            f,
            "route index work      = entries placed {} whole rebuilds {}",
            self.route_entries_placed, self.route_index_rebuilds
        )?;
        writeln!(
            f,
            "byte_level_walks      = key_table {} copy_measured {} carrier {} (carriers visited {})",
            self.key_table_walks,
            self.copy_measured_walks,
            self.carrier_walks,
            self.carrier_slots_measured
        )?;
        writeln!(f, "distinct_keys         = {}", self.distinct_keys)?;
        writeln!(f, "intern_entries        = {}", self.intern_entries)?;
        writeln!(f, "intern_bytes          = {}", self.intern_bytes)?;
        writeln!(f, "intern_evictions      = {}", self.intern_evictions)?;
        writeln!(f, "intern_bypasses       = {}", self.intern_bypasses)?;
        writeln!(
            f,
            "intern caps           = max_intern_entries {} / max_intern_bytes {} B",
            self.max_intern_entries, self.max_intern_bytes
        )?;
        writeln!(
            f,
            "uncertified_value_not_interned = {}",
            self.uncertified_value_not_interned
        )?;
        writeln!(f, "intern_refused_feeds  = {}", self.intern_refused_feeds)?;
        writeln!(
            f,
            "payload_reuses        = {} (fallbacks {}, oversize {}; {} B held, ceiling {} B)",
            self.payload_reuses,
            self.payload_fallbacks,
            self.payload_oversize,
            self.payload_bytes_held,
            self.max_denial_payload_bytes
        )?;
        writeln!(
            f,
            "denial payload bytes  = {} B handed to callers ({} denials; largest {} B, the content ceiling is {} B, {} denials truncated to it: true content {} B, largest {} B)",
            self.denial_payload_bytes,
            self.payload_reuses + self.payload_fallbacks,
            self.denial_payload_bytes_max,
            self.max_denial_payload_bytes,
            self.payload_oversize,
            self.denial_payload_content_true_bytes,
            self.denial_payload_content_true_bytes_max
        )?;
        writeln!(
            f,
            "arena_reuses          = {} (fallbacks {}, refused {}; {} B held, cap {} B; slow-path tally {} B, peak {} B, declared {} B, buffer grows {})",
            self.arena_reuses,
            self.arena_fallbacks,
            self.uncertified_arena_full,
            self.arena_bytes,
            self.max_replay_arena_bytes,
            self.arena_free_bytes,
            self.arena_free_peak,
            self.arena_needed_bytes,
            self.arena_buffer_grows
        )?;
        writeln!(
            f,
            "text_table_mismatch   = {} (asks refused because the policy, the store and the candidate did not share one intern table; text identity is (id, table) and every table mints ids from 0)",
            self.text_table_mismatch
        )?;
        writeln!(
            f,
            "store_mismatch        = {} (surfaces that refused to engage a store a monitor had not been built from: a commit that folded nothing, a rebuild that repaired nothing, and every ask answered Uncertified(StoreIdentity); one monitor per store)",
            self.store_mismatch
        )?;
        writeln!(
            f,
            "witness_queue         = {} B held (walks {}, cap {} B per construct)",
            self.witness_queue_bytes, self.witness_walks, self.max_witness_queue_bytes
        )?;
        writeln!(
            f,
            "witness_citation      = refused {} (a denial that could name no position satisfying a guard cited none and said so in the payload)",
            self.witness_citations_refused
        )?;
        writeln!(
            f,
            "state_repr            = {} (1 = aggregate carriers per construct, 0 = per-position rings)",
            self.window_repr_aggregate
        )?;
        writeln!(
            f,
            "carriers              = {} window-independent, {} window-proportional (summary {} slots, cap {}/key)",
            self.aggregate_carriers,
            self.ring_carriers,
            self.summary_slots_held,
            self.max_summary_slots_per_key
        )?;
        writeln!(
            f,
            "store bytes           = charged {} B ({} pool slots, cap {} B, peak {} B) vs content {} B | capacity retained {} B (time index {} B) | released {} B in {} shrinks",
            self.store_field_pool_bytes,
            self.store_field_pool_len,
            self.store_field_pool_cap_bytes,
            self.store_field_pool_peak_bytes,
            self.store_content_bytes,
            self.store_capacity_retained_bytes,
            self.store_time_index_bytes,
            self.store_capacity_released_bytes,
            self.store_capacity_releases,
        )?;
        writeln!(
            f,
            "value content         = {} B held (peak {} B, widest value {} B) | charged {} B | ceiling {} B (cap {} B/value, refusals {})",
            self.store_value_bytes,
            self.store_value_bytes_peak,
            self.store_value_bytes_max,
            self.store_charged_bytes,
            self.store_charged_ceiling_bytes,
            self.max_value_bytes,
            self.store_value_refusals
        )
    }
}

/// A per-decision (or per-commit) step meter. The API has no `Unmetered` variant:
/// budget must be supplied. Exhaustion yields
/// `Uncertified(BudgetExhausted)`, never a silent allow / deny.
#[derive(Clone, Debug)]
pub struct Steps {
    pub limit: usize,
    pub used: usize,
    pub exhausted: bool,
}

impl Steps {
    pub fn new(limit: usize) -> Self {
        Self {
            limit,
            used: 0,
            exhausted: false,
        }
    }

    /// Charge `n` steps. Returns `false` once the limit is passed; the meter is
    /// sticky so a caller cannot "un-exhaust" by stopping work.
    pub fn charge(&mut self, n: usize) -> bool {
        self.used = self.used.saturating_add(n);
        if self.used > self.limit {
            self.exhausted = true;
            false
        } else {
            true
        }
    }
}
