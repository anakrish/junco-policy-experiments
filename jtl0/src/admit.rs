// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Load-time admission: compute each rule's **state-bytes reserve** from its declared
//! parameters, check it against policy-wide caps, and refuse with a structured
//! `Refusal`. Refuse at load; never degrade at decide — that is the kernel's first rule.

use crate::guard::{self, CompiledGuard, Guard, GuardError};
use crate::pattern::{self, CountCmp, Pattern, ShapeError, Span};
use crate::report::{KeyStateDisarm, KeyStateDisarmReason, Report};
use crate::state;
use crate::value::Schema;
use alloc::boxed::Box;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use core::fmt;

/// Policy-wide caps. Defaults are
/// actually honour; the ones it cannot are named.
#[derive(Clone, Debug)]
pub struct Caps {
    /// 3′ (G60): the widest `within(T)` any rule may declare, in the schema's declared time
    /// unit.** `None` = no load-time bound. It exists because a time extent is a *retention* promise
    /// the store must be able to hold `max_rate × T` of evidence, so an unbounded T is an unbounded
    /// memory promise (the derived default rate is what bounds it).
    pub max_time_window: Option<i64>,
    /// The teeth of the promise, available now (gate G60). When true, a partitioned rule with no extent at all is
    /// load refusal (`ExtentRequired`) instead of inheriting `Caps::key_state_window`. Off by default
    /// so the count posture still compiles; flips it and deletes that posture.
    pub require_time_extent: bool,
    /// 4, assume a rate when the schema declares none — now ON by default.** A
    /// `within(T)` promise needs a rate to be checkable at all; with no rate declared the promise is
    /// simply unchecked. The derived rate is one event per timestamp unit, and that is not a guess:
    /// stream's stamps are strictly increasing integers (`Store::append` refuses an out-of-order or
    /// equal stamp), so no window of `T` whole units can hold more than `T` events however fast
    /// caller claims to be — the derived number is the bound the schema cannot rule out, and it is
    /// what makes `within(T)` arithmetic instead of a wish. It prices and arms the time-extent
    /// posture (`dir_entries = min(rate x T, horizon)`) and, unlike a DECLARED rate, it never
    /// disqualifies a policy: `rate x T` over the loaded horizon means the *horizon* is smaller than
    /// the window's worst case, not that the operator contradicted themselves, so the load keeps
    /// the horizon-pricing rule pricing for that rule and the byte ceiling arms or disarms it (`KeyStateDisarm`). A
    /// DECLARED rate inconsistent with the horizon is still a load refusal — that is the operator's
    /// own numbers, and G61's arms hold it.
    pub derive_default_rate: bool,
    pub max_rules: usize,
    pub max_pattern_nodes: usize,
    pub max_depth: usize,
    pub max_state_bytes_per_rule: usize,
    pub max_state_bytes_total: usize,
    pub max_guard_atoms_per_rule: usize,
    /// Largest window / prev / anchor parameter a rule may declare.
    pub max_window: usize,
    /// Largest store horizon this policy may be loaded against.
    pub max_horizon: usize,
    /// Distinct keys a partitioned rule may hold (`partition::PartitionTable`). The rule's
    /// state reserve is `max_keys_per_rule × per-key`, so this cap is a byte cap
    /// disguise and is charged as one.
    pub max_keys_per_rule: usize,
    /// How many distinct texts the candidate-value intern pool (`value::TextIntern`) may
    /// hold. Declared here so the bound exists before any candidate is seen; carried into
    /// the table by `TextIntern::with_caps`, published by `Report:{intern_entries,
    /// max_intern_entries}` and enforced by gate G26.
    ///
    /// Default [`value::DEFAULT_MAX_INTERN_ENTRIES`] = 4 096: one interned candidate per
    /// retained store position at `max_horizon`, and ~2× the most text literals a policy can
    /// carry under `max_rules` × `max_guard_atoms_per_rule` × 2 operands. `0` is legal
    /// means "everything takes the bypass path" — it is the cap G27 runs to prove the slow
    /// path changes no verdict, not a refusal.
    pub max_intern_entries: usize,
    /// Bytes that pool may hold, charging **both** string copies it keeps plus container
    /// overhead (`value::interned_entry_bytes`). Default
    /// [`value::DEFAULT_MAX_INTERN_BYTES`] = 1 MiB — the bound gate G26's red arm published
    /// for a bounded table, and ~8× `max_state_bytes_total`, so a candidate cache may not
    /// outgrow the state the policy is allowed to hold by more than that.
    pub max_intern_bytes: usize,
    /// the largest **denial payload** a caller may be handed (reason bytes + witness positions +
    /// rule ids), and the ceiling on rule slot's reused payload buffer — the same number
    /// for both, which is the point: a cap that priced only the buffer let the message grow with
    /// the horizon (a 65 536-position denial measured **262 427 B against this 8 192 B ceiling**,
    /// and 525 198 B of fresh heap per denial because the over-cap payload evicted the buffer).
    /// Past it, a denial **names what it left out** rather than hiding it:
    /// [`eval::Witness::positions_elided`] is the machine-readable signal (non-zero exactly when the
    /// ceiling bit), the payload's own `reason` carries the accounting
    /// (`"; ceiling: N of M positions and R reason bytes elided under C B; content digest <16 hex>"`),
    /// and `Report::payload_oversize` / `denial_payload_content_true_bytes` count and size it. Omitting a witness *silently*
    /// ("witnesses omitted from a denial in order to look fast") remains out of bounds; omitting
    /// the oldest positions of an unrepresentably large one, and saying which, is what fits the
    /// declared number. The bound is in `Caps`, published in every load report.
    pub max_denial_payload_bytes: usize,
    /// the byte ceiling on the **replay arena** — the monitor-owned buffers a metered
    /// carrier build writes its feed tuples, key tuples and route tuples into. The bound is
    /// derived from what the loaded rules declare (widest feed tuple × 2 + widest key tuple,
    /// in `value::Value` units), so it is a number in `Caps` before any event is seen; a build
    /// that would need more takes the published slow path at commit
    /// (`Report::arena_fallbacks`) or, at decide time, is **refused** rather than allowed
    /// grow a carrier that missed events (`UncertifiedWhy::ReplayArenaFull`, gate G32).
    pub max_replay_arena_bytes: usize,
    /// the byte ceiling on **one construct's witness queue**
    /// (`state::WindowState::match_positions`, `state::SinceState::anchor_positions`) — one
    /// `u32` per matched position, carried only by an unpartitioned carrier. sized it
    /// the declared window, which made a wide-window unpartitioned carrier cost 5 bytes per
    /// ring slot instead of 1 (measured **327 733 B per carrier at window
    /// 65 536** against 65 569 B earlier). Sized at load, charged in the reserve, published
    /// (`Report::{max_witness_queue_bytes, witness_queue_bytes}`) and asserted by gate G35.
    /// `0` is legal: every denial then re-derives its positions by walking the ring (
    /// earlier shape), which is the arm G35 runs to prove the queue changes no witness set.
    /// Default [`state::DEFAULT_MAX_WITNESS_QUEUE_BYTES`] = [`DEFAULT_MAX_WITNESS_QUEUE_BYTES`].
    pub max_witness_queue_bytes: usize,
    /// **how a metered carrier build walks the retained store**, declared at load
    /// frozen into every rule (`CompiledRule::build_depth`) — never chosen per call, so
    /// verdict cannot depend on who asked.
    ///
    /// * [`BuildDirection::SpanBounded`] (the default): for a rule whose carriers are
    ///   suffix-local (`pattern::suffix_local_bounded`), a cold read, a first-touch key bind
    ///   and a `Monitor::rebuild` enter at the **newest** retained position and stop once
    ///   carrier has folded the rule's declared span. Sound because the carriers' rings hold
    ///   nothing older, and legal because `admit` already refused any wider span
    ///   (`WindowParams`, `HorizonCap`). The commit path is unaffected: it still folds
    ///   oldest→newest from its cursor.
    /// * [`BuildDirection::FullForward`]: the earlier walk — oldest→newest, whole retained
    ///   store, for every rule. This is the **control arm** gate G34 runs against the default
    ///   to prove the direction flip moves no verdict, and the arm `--features
    ///   fault-forward-build` forces in a build that does not get to choose.
    pub build_direction: BuildDirection,
    /// **when a partitioned rule's key carriers get their key table**. Declared at load
    /// and frozen into every rule's plan (`PartitionPlan::materialize_on_commit`), never chosen
    /// per call, so which keys are resident cannot depend on who asked.
    ///
    /// * [`KeyMaterialization::Lazy`] (the default, and every earlier build): a key becomes
    ///   resident when a **decision** asks about it, and pays a metered replay of its own
    ///   history at that moment (`partition_rebuilds`, `rebuild_events`). That is the first-touch
    ///   cost key.
    /// * [`KeyMaterialization::OnCommit`]: every committed event routes itself and, if its key
    ///   is not resident yet, **creates that key's carrier at commit** and folds itself into it.
    ///   A key the store has already seen is then answered in O(1) at decide: the work moved
    ///   decide to commit, it did not disappear. Legal only when the feed tuple **determines
    ///   key** (exact routing: `feed` = all key coordinates, in order), because the commit path
    ///   has only the event's own fields to name a key with; a feed-subset rule (`fed by path`
    ///   while the key is `(agent, path)`) is **refused** under this mode
    ///   (`RefusalKind::MaterializeScope`) rather than silently left lazy. The new resident keys
    ///   are bounded by the already-declared `max_keys_per_rule` and charged at load
    ///   (`Report::key_table_reserve_bytes`); the posture consequence (slots consumed by keys that
    ///   may never be queried) is published by gate G37.
    pub key_materialization: KeyMaterialization,
    /// **how a construct's per-carrier state is chosen** (`pattern::StateRepr`), declared
    /// at load and frozen into every rule, exactly like `build_direction`
    /// `key_materialization` — so which representation a rule got cannot depend on who asked,
    /// and the reserve can be arithmetic about it.
    ///
    /// * [`pattern::WindowRepr::Aggregate`] (the default): classify each construct from its own
    ///   declaration and build the smallest **exact** carrier that classification admits
    ///   threshold ring for a keyed `past[lo..hi]`, an anchor delay line for a keyed
    ///   `since[lo..hi]`, a counter for `#` open windows, `R` slots for the rest.
    /// * [`pattern::WindowRepr::Ring`]: every windowed construct keeps its per-position bit
    ///   ring, keyed or not — the earlier shape (`window + 49` B per key carrier at window
    ///   65 536). This is the **control arm** gates G38 / G39 run their red baseline and their
    ///   representation-invariance differential against; it is never the shipping default.
    pub window_repr: crate::pattern::WindowRepr,
    /// the ceiling on the **summary state one keyed carrier may hold**, in slots
    /// threshold ring of `lo` positions and an anchor delay line of `lo + 1` slots are both
    /// charged here (`pattern::StateRepr::summary_slots`). It is the cap that makes "O(1) per
    /// key" a bound instead of a hope: a pattern whose declared `lo` exceeds it is refused at
    /// load (`RefusalKind::WindowOverflow`, payload names measured / cap / the rewrite that
    /// would fit), never answered from a truncated window. Default
    /// [`DEFAULT_MAX_SUMMARY_SLOTS`] = 512 slots, i.e. ≤ 2 048 B of summary state per key per
    /// construct, charged in the reserve and published (`Report:{summary_slots_held,
    /// max_summary_slots_per_key}`).
    pub max_summary_slots_per_key: usize,
    /// how many **event kinds** a schema may declare (`value::DEFAULT_MAX_EVENT_KINDS`
    /// = 1 024). The schema resolves a kind name per ingested event, so its name index is
    /// table, and every table in this kernel carries the same three things: a number in `Caps`,
    /// a counter in `Report` (`event_kinds` / `kind_index_bytes` / `max_event_kinds`), and
    /// refusal on overflow (`RefusalKind::TooManyKinds`, and `Schema::add_kind` refusing past
    /// its own published ceiling). The index itself is `2 x kinds` `u32` slots — bounded by
    /// same number, never rehashed into a bigger one by traffic.
    pub max_event_kinds: usize,
    ///  (gate G43): the byte ceiling on the route / key-coordinate tuples the engine
    /// holds.** A partitioned rule retains one coordinate tuple per bound key and one route tuple
    /// per distinct route, so the demand is `max_keys_per_rule x (feed arity + key arity) x
    /// size_of:<Value> ` — a number `admit` computes and publishes
    /// (`Report::route_copy_reserve_bytes`) before any event is seen, and which the table measures
    /// back (`Report::route_copy_bytes_held` / `_measured` / `_peak`, tallies separate).
    ///
    ///  (gate G50): this cap is also a key ceiling.** It is enforced at every bind
    /// (`partition::CopyLedger::take`), so the largest key count the tables can hold is
    /// `max_route_copy_bytes / ((feed arity + key arity) x size_of::<Value>())` — **16 384 keys** at
    /// this default with one feed and one key coordinate. `admit` now prices the **retained** half
    /// as well as the transient half and refuses a declaration above it (`RefusalKind::TooManyKeys`,
    /// payload naming declared / predicted / cap and the raise that fits), publishing the ceiling as
    /// `Report:{key_ceiling_declared, key_ceiling_effective, key_ceiling_by_route_copy,
    /// key_ceiling_by_state_bytes}`. Before only the transient half was priced, so a policy
    /// declaring 65 649 keys loaded and then saturated at 16 384 mid-run.
    ///
    /// Why a separate cap next to `max_replay_arena_bytes`: before the change the arena's cap was
    /// only one on these tuples, and it did not bound them — the decide path grew an unsubscribed
    /// arena buffer and retained 256 B against a cap of 8 (closing note). That
    /// is the G26 (intern pool) and G32 (arena) defect class a third time, so the tuples now
    /// have a cap of their own, counted refusals (`Report::route_copy_refused`), and a load-time
    /// refusal when a rule's own scan would not fit its tuples inside it
    /// (`RefusalKind::RouteCopyCap`).
    ///
    /// Default [`DEFAULT_MAX_ROUTE_COPY_BYTES`] = 1 MiB: 32 768 `Value` slots, which admits
    /// widest policy the other caps allow (`max_keys_per_rule = 5 096` at the maximum 2-coordinate
    /// key and 2-slot feed: `5 096 x 4 x 32 B = 652 288 B`) with slack.
    pub max_route_copy_bytes: usize,
    /// the byte ceiling on a [`crate::store::Store`]'s **field pool** — the flat `Vec<Value>`
    /// holding the field values of every retained event, which replaced the per-event `Vec<Value>`
    /// that the ingest allocation exception used to name. It is a table, so it gets the same three
    /// things every other table here has: this declared number, published counters
    /// (`Report:{store_field_pool_bytes, store_field_pool_len, store_field_pool_peak_bytes,
    /// store_field_pool_appended, store_field_pool_refusals}` — level, peak and cumulative
    /// together), and a **refusal** instead of a growth (`StoreError::FieldPoolExceeded`, gate
    /// G41).
    ///
    /// The declared arithmetic a caller is expected to use is
    /// [`crate::store::field_pool_bytes_for`] = `horizon x widest declared arity x
    /// size_of:<Value> `. The default is that formula at the default horizon and the widest kind
    /// the schema rules allow (4 096 x 8 x 32 B = 1 MiB); a caller that knows its arity declares
    /// the tighter number.
    pub max_field_pool_bytes: usize,
    /// The byte ceiling on the retained content of **one committed value** — the bytes a `Value`
    /// carries beside its 32 B pool slot (`Entity` / `UninternedText` text, plus the fixed charge
    /// every sort carries; [`crate::store::value_retained_bytes`] is the one formula).
    ///
    /// Why this sits beside `max_field_pool_bytes` rather than inside it: that cap prices a retained
    /// value as **one slot** whatever the value holds, so a run could sit exactly at its declared pool
    /// bound and retain a thousand times what the operator priced — a measured run held 512 values of
    /// 65 536 B retaining **33 554 432 B** of payload charged as **32 768 B** of slots. The two
    /// declared numbers together are the whole bound on retained evidence: `max_field_pool_bytes`
    /// bounds the slots, this bounds what is inside each one, and the store publishes the product they
    /// afford (`Store::charged_ceiling_bytes`, `Report::store_charged_ceiling_bytes`) beside the
    /// content it actually holds (`Report::store_value_bytes`) and the content-honest price of what it
    /// holds (`Report::store_charged_bytes`). Gate `tests/fault_value_content_uncapped`; the control
    /// that restores the unbounded shape is `--features fault-uncapped-value-content`.
    ///
    /// Enforced at the ingest boundary by **refusal**, never by truncation: an oversized value does not
    /// enter the history (`StoreError::ValueContentExceeded`, counted by
    /// `Report::store_value_refusals`). Because the store declined to hold that evidence rather than
    /// finding it malformed, the refusal is a **capacity** refusal: it advances
    /// `Store::evidence_high_water`, so every later window that would have covered that moment answers
    /// `Uncertified(Truncated)` instead of counting a history with a hole in it. `0` is legal and
    /// refuses every text-bearing value — the arm that shows the mechanism is live rather than a
    /// comment.
    ///
    /// Default [`crate::store::DEFAULT_MAX_VALUE_BYTES`] = 8 192 B, the same figure as
    /// [`DEFAULT_MAX_DENIAL_PAYLOAD_BYTES`]: the engine will not retain more text in one value than it
    /// is willing to hand back in one denial about it.
    pub max_value_bytes: usize,
    ///  (gate G44): the byte ceiling on the **flat per-kind guard programs**
    /// load-decided instruction tables the commit path interprets instead of walking
    /// `CGuardNode` tree. It is a table (`max_event_kinds` programs per guard, one per declared
    /// kind), so it gets the same treatment the intern pool (G26), the kind index (G41) and
    /// route pool (G42) got: a cap in `Caps`, a reserve `admit` computes from the declared body
    /// before any event is seen (`Report::guard_program_reserve_bytes`), the holding measured
    /// from live capacities (`Report::guard_program_bytes_held`), and a refusal
    /// (`RefusalKind::GuardProgramBytes`) rather than growth.
    ///
    /// Why it is not folded into `max_state_bytes_total`: that triplet is an equality about
    /// *carrier* state (`predicted == measured == held`), and a guard program is shared policy
    /// state — one table per guard, not one per key or per rule. The exclusion is the same one
    /// documented for the intern pool at the top of `report.rs`, and it is not silence:
    /// numbers are published per load and gate G44 asserts `predicted == held` in raw bytes.
    ///
    /// Default [`DEFAULT_MAX_GUARD_PROGRAM_BYTES`] = 1 MiB: the widest body the other caps allow
    /// is `max_guard_atoms_per_rule = 8` atoms, whose program is `(2 + 8) x size_of:<Instr> +
    /// 8 x size_of:<FlatAtom> + 8 x size_of:<Value> ` plus three table headers per kind, so
    /// 1 MiB admits one such body at the full `max_event_kinds = 1 024` kind table and refuses
    /// the second.
    pub max_guard_program_bytes: usize,
    /// ** ((rule, kind) plans): the byte ceiling on the per-kind **routing plans** of the
    /// partitioned rules** (`partition::PartitionPlan::per_kind`, one entry per declared event kind
    /// per keyed rule).
    ///
    /// Why this sits beside `max_guard_program_bytes` rather than inside it: that cap prices the
    /// compiled guard table, one program per kind per **guard**; a routing plan is one per kind per
    /// **rule**, and no number in `Caps`, `Report` or any gate priced it. `Schema::add_kind` caps
    /// the kind table at 1 024 and `max_rules` is an operator knob, so the ceiling was
    /// `max_rules x 1 024` plans of a slot plus up to three heap blocks each — measured by the
    /// audit at **23.7 MB of RSS for 128 keyed rules over a 1 024-kind schema** (9.6 ms of load),
    /// against a `measured_state_bytes` of 81 920 B and a `guard_program_bytes_held` of 124 928 B:
    /// the whole cost sat in the one table no cap named.
    ///
    /// Like every other table here it ships as a set: this declared number, a **predicted** half
    /// computed from the authored declaration (`Report::kind_plan_bytes_predicted`), a **held**
    /// half read off the live vectors (`Report::kind_plan_bytes_held`,
    /// `partition::PartitionPlan::kind_plan_bytes`), a typed refusal (`RefusalKind::KindPlanBytes`)
    /// and the gate `tests/fault_kind_plan_uncounted`. The plans are **load-frozen**, so the
    /// refusal can only be a load refusal — there is no bind-time or decide-time growth path to
    /// refuse on, which is also why no allow<->deny flip is reachable across this ceiling: the
    /// refused load hands back no `LoadedPolicy` at all. The unit is the **bytes requested from the
    /// allocator**, the unit this repo's own heap instruments measure (G45's live-byte probe,
    /// G10 / G41 / G43's counting allocator, and G45's existing `plan-metadata = 80 B / rule` budget
    /// line). What the allocator takes is larger at this shape — three 1-to-8-byte vectors per plan,
    /// so its header and granularity dominate: the `kindplan 128 1024` probe row measures
    /// **23 793 664 B of RSS at load against 11 010 048 B priced, a factor of 2.16**, printed
    /// beside the published counters rather than hidden inside the price.
    ///
    /// Default [`DEFAULT_MAX_KIND_PLAN_BYTES`] = 1 MiB, the same figure
    /// `max_guard_program_bytes` / `max_route_copy_bytes` / `max_key_table_bytes` carry: one keyed
    /// rule over the full 1 024-kind table costs `1 024 x 80` B of slot array plus `1 024 x 4` B of
    /// body = **86 016 B** for a one-coordinate key over two-field kinds, so 1 MiB admits **twelve**
    /// such rules and refuses the thirteenth, and a 128 x 1 024 grid is priced at
    /// 11 010 048 B and refused by a factor of ten.
    pub max_kind_plan_bytes: usize,
    /// ** (feed-subset fanout): the ceiling on the commit work ONE accepted event may
    /// demand from this policy, in steps.** A partitioned rule whose kind feeds only some of the
    /// partition coordinates routes on a partial tuple: the coordinate the kind does not feed is
    /// [`crate::partition::NO_COORD`], matches anything, and the event is folded into **every bound
    /// key sharing the value it does feed**. That work is bounded — by `max_keys_per_rule`, because a
    /// key the cap refused cannot sit in a route bucket — but until now it was neither published as a
    /// bound nor compared to one: `commit_steps` was a tally, and `commit_steps / events` is an
    /// average over a stream in which every event may feed the same value.
    ///
    /// The load derives the worst case from the declaration alone: `Σ over rules of
    /// (fan-out bound x fold-step bound) + per-event overhead`, where the fan-out bound is the rule's
    /// `PartitionPlan::key_cap` (1 for an unpartitioned rule), the fold bound is
    /// `pattern::node_count(tail) x partition::COMMIT_FOLD_STEP_BOUND_PER_NODE`, and the overhead is
    /// `partition::COMMIT_EVENT_STEP_BOUND`. A load over it is refused
    /// (`RefusalKind::CommitFanout`) rather than built and then noticed, and the refusal names the
    /// rule whose cap dominates, the fan-out product, and the two rewrites that fit: cut that rule's
    /// `max_keys_per_rule`, or feed every coordinate so the bucket is one key.
    ///
    /// Default [`DEFAULT_MAX_COMMIT_STEPS_PER_EVENT`] = 16 384 steps per event. At the ~14 ns per
    /// fold-charged step the `fanout` probe measures at a 1 024-key bucket, that is ≈ 230 µs of commit
    /// work per accepted event: the headline adversarial shape (one keyed rule, a 1 024-key cap, every
    /// event feeding one value = 1 025 steps/event, 14.8 µs/event) is admitted by it, and the shape
    /// that multiplies — the same fixture across 16 keyed rules, measured at **15 875 steps/event**
    /// against a declared 32 832 — is refused. The default is a bound a caller can lower, and the
    /// gate measures both sides of it.
    pub max_commit_steps_per_event: usize,
    ///  (gate G54): the byte ceiling on the per-key state a partitioned rule may keep**
    /// the residency table's own structure at the declared cap, the fixed-stride state directory
    /// that answers keys the cap could not hold, and its one scratch carrier
    /// (`admit::key_state_charge_of`, measured back by `Report::key_state_bytes`). It is published
    /// per load (`Report:{key_state_reserve_bytes, key_state_bytes, key_state_rules,
    /// key_state_disarmed_rules}`) and it **governs arming, not admissibility**: a rule whose
    /// directory would exceed it is left unarmed, holds `key_state_bytes == 0`, and answers about
    /// key the residency table could not hold exactly as it did before the change
    /// `UncertifiedWhy::KeyCapExceeded`, whose note then names the two numbers (the charge and this
    /// cap) so the refusal says what would have armed the directory. The cap never turns an admitted
    /// policy into a refusal: the ceiling on *admissibility* stays
    /// `max_state_bytes_per_rule` / `max_state_bytes_total` / `max_keys_per_rule`, which is what
    /// published corpus of loads is priced against.
    ///
    /// The width arithmetic, plainly: one directory entry is
    /// `4 B count + 4 B x depth positions + 8 B probe key = 12 + 4 x depth` bytes, plus
    /// `8 B/entry` of open-addressed index, plus the key table at `key_cap` and one scratch carrier.
    /// So at the default `max_horizon = 4 096`, an arm of **196 608 B** covers the arena alone up
    /// depth 9 (`4 096 x 48 = 196 608`), and with the index and the scratch carrier charged it arms
    /// through depth 6 and disarms from depth 7 up (measured on a keyed `past[1..d]` at horizon
    /// 4 096: depth 6 = 186 446 B armed, depth 7 = 202 835 B disarmed). The consequence is
    /// product boundary, not a defect: a keyed `past[1..1024]` is never armed at that ceiling (its
    /// charge is 16 869 452 B at that horizon), keeps the shipped `KeyCapExceeded` refusal for an over-cap
    /// key, and its carrier state is still priced by `max_state_bytes_per_rule` as before. Raise this
    /// cap to arm a wider rule, and `Report::key_state_bytes` says what that costs — bounded above by
    /// [`Self::max_key_state_bytes_total`], which is what a whole load may arm.
    ///
    /// ** the shipped default stays 0 — an unwindowed rule's posture is the horizon-pricing rule priced
    /// made that default a purchase, not a gift, which is what gate G54 pins. The non-zero default
    /// that arms the time-window fast path lives in [`Self::max_key_state_bytes_per_timed_rule`].
    /// For a rule carrying `within(T)` the binding ceiling is the **wider** of this field and
    /// [`Self::max_key_state_bytes_per_timed_rule`], so lowering this one does **not** tighten a timed
    /// rule: an operator who wants a timed rule disarmed must name
    /// `max_key_state_bytes_per_timed_rule: 0`.
    pub max_key_state_bytes_per_rule: usize,
    ///  (gate G62): the same ceiling, for the posture that can afford it by
    /// default.** A rule carrying `within(T)` is sized by `min(max_rate x T, horizon)`, so its
    /// worst case is the window's bound rather than the store's,
    /// [`DEFAULT_MAX_KEY_STATE_BYTES_PER_TIMED_RULE`] = 196 608 B arms that shape out of the box
    /// (a `within(128)` rule at store horizon 8,001: 11 148 B). Rules with no time extent never read
    /// this field — they keep [`Self::max_key_state_bytes_per_rule`], default 0, so
    /// position / count / unwindowed postures and the G24 / G38 / G45 / G54 / G55 byte pins do not move. The split
    /// is not decoration: G54 pins, in the same file, that `Caps::default()` arms **nothing** for an
    /// unwindowed rule and that naming `max_key_state_bytes_per_rule = 196_608` arms **153 996 B** for
    /// it; with one field those two `Caps` are the same value, so no reading of it can express both.
    ///
    /// **A ceiling named here is a global budget statement**: it is the *wider* of the two ceilings
    /// for a time-window rule, so an operator who names a per-rule ceiling (any value, including 0 as
    /// an explicit opt-out) and wants that number to bound the timed posture too must name it here as
    /// well. Gates that pin a disarmed time-window posture say so by setting both to 0.
    pub max_key_state_bytes_per_timed_rule: usize,
    /// the policy-wide ceiling on armed per-key state** — the sum
    /// [`Self::max_key_state_bytes_per_rule`]-sized charges that a single load may arm. Governs
    /// arming, not admissibility; see [`DEFAULT_MAX_KEY_STATE_BYTES_TOTAL`] for the number and why.
    pub max_key_state_bytes_total: usize,
    /// the byte ceiling on **one rule's key table itself**: the coordinates, the route pool, the
    /// key-slot index and the cached probe keys, charged at what they hold (`key_table_bytes`, the
    /// content-aware walk — a key whose coordinates carry text is charged for that text, not for a
    /// `size_of::<Value>()` slot).
    ///
    /// Why a ceiling next to `max_keys_per_rule` and `max_route_copy_bytes`: those two bound the key
    /// table in **counts and slots**, so a table can sit exactly at its declared cap and still hold
    /// far more than the operator priced, because the unit charged is a slot rather than the bytes
    /// inside it. This is the same ceiling measured in the unit that is actually held.
    ///
    /// **Charged at bind since the key-content work: a key whose coordinate would push the table
    /// past this is never bound** (`PartitionTable::bind_at` refuses through the same sticky over-cap
    /// path a key-count overflow uses, and `Report::keys_over_key_table_bytes` counts it). The unit
    /// is `PartitionTable::key_table_bytes()` — the same quantity the run report compares against
    /// this ceiling — so the ceiling cannot mean one thing at the bind and another in the report. It
    /// used to be published only: the load published it beside the measured `key_table_bytes`, and
    /// `Report::key_table_bytes_over_ceiling` counted every publish where a table was measured over
    /// it, so a run could discover its key table was over the ceiling *after* holding it and keep
    /// answering from it.
    ///
    /// Default [`DEFAULT_MAX_KEY_TABLE_BYTES`] = 1 MiB per rule, the same figure
    /// `max_route_copy_bytes` and `max_guard_program_bytes` carry: enough for the widest key table
    /// the other caps afford at their defaults, and the number a caller raises or lowers on purpose.
    pub max_key_table_bytes: usize,
    /// (content-priced key coordinates): what **one bound key's coordinates** may cost
    /// the key table, in `PartitionTable::key_table_bytes`' unit — the values' retained content plus
    /// the 16 B header of the key that owns them (`partition::coordinate_charge_bytes`). A text or
    /// entity coordinate retains its string; this ceiling prices it. Enforced at the single bind funnel: a key
    /// whose coordinates are wider than this is never bound, and every later decision about it is the
    /// same sticky over-cap refusal a key-count overflow already gives. `0` turns the ceiling off.
    ///
    /// The key-cap family bounded the **count** of keys (`max_keys_per_rule`), the **tuple blocks**
    /// they hold (`max_route_copy_bytes`: `arity x size_of::<Value>()` per tuple) and the **carrier
    /// state** per key (`max_state_bytes_per_rule`) — and priced no text at all. So a table at its
    /// declared cap held `keys x (arity x 32 + text)` while being charged `keys x arity x 32`, a
    /// ratio unbounded in the text length: the adversarial shape (64 rules x 4 096 keys of 4 KiB
    /// coordinates = 262 144 keys, 1 073 741 824 B held, every gate green) is that fact.
    pub max_key_bytes: usize,
    /// (policy-wide key totals): the widest **total live keys across all keyed rules** a
    /// policy may hold. Before this the widest key population was `max_rules x max_keys_per_rule` and
    /// no number named it: `max_rules = 64` with `max_keys_per_rule = 4 096` could hold 262 144 keys,
    /// which no cap mentioned. Enforced at load as arithmetic on the per-rule ceilings the loader
    /// already publishes — the same shape G50 used to make the route-copy key cap a load refusal
    /// rather than a mid-run discovery.
    pub max_keys_total: usize,
    /// the widest **total retained key content** (coordinate blocks plus route tuples,
    /// content-priced) across all keyed rules. The per-table twin is `max_key_table_bytes`, now
    /// enforced at bind; this is the policy-wide twin, charged at load as the sum over keyed rules of
    /// that rule's effective key ceiling times `max_key_bytes`.
    pub max_key_bytes_total: usize,
    /// The seed every probe key in this policy is computed with — the key-slot
    /// index, the route index, the key-state directory, and the schema's kind-name index. `None`
    /// means [`value::DEFAULT_HASH_SEED`], a **public constant**, and at that seed the keyed hashing
    /// is not protection against a caller who read the source: it buys reproducibility, not secrecy.
    /// `Some(seed)` is the entropy path — it moves every probe cell, so a collision corpus built
    /// against the public constant stops landing, and it changes no verdict (a probe key only selects
    /// a cell; identity is settled by comparing the stored coordinate or name).
    ///
    /// One policy, one seed. A `Schema` hashes kind names at `add_kind` time, before any `Caps`
    /// exist, so the caller builds it with `Schema::with_hash_seed(seed)`; a schema whose seed is not
    /// the one this load declares is refused (`RefusalKind::SchemaSeedMismatch`) rather than left
    /// half-keyed — tables hashed with the operator's entropy and the kind index hashed with the
    /// public constant, with the report claiming the seeded side.
    pub hash_seed: Option<u64>,
    /// **The longest probe chain a keyed table may build.** The indexes are
    /// open-addressed with linear probing, so their cost is not the array size but the run of
    /// occupied cells a lookup has to cross — and a caller who can choose hash inputs can choose
    /// that run. `0` leaves only the structural bound (the array is 2x the entry count, so a chain
    /// cannot pass the mask). Non-zero is enforced at the one place a key is retained
    /// (`PartitionTable::bind_at`), through the same sticky over-cap refusal the key-count and
    /// key-content ceilings use, so no allow<->deny flip is reachable across it.
    ///
    /// **What it refuses, and what the operator sees.** At the shipped default seed the hashing is
    /// keyed with a public constant, so this ceiling — not the hash — is the mitigation that carries
    /// the load against a caller who can choose key coordinates. The site is the bind funnel: a key
    /// whose probe key would extend a run past the ceiling never becomes resident, once, and the
    /// table's over-cap latch routes every later bind the same way. What shows up in the run report
    /// is `keys_over_probe_chain > 0` with `keys_live` below `max_keys_per_rule` while
    /// `probe_chain_max` sits at the ceiling (a bounded chain that never grew past it); what shows up
    /// in decisions is `Uncertified` with `why = KeyCapExceeded` for the keys that were declined —
    /// the same refusal shape the count cap gives, and the note names the ceiling and the chain. An
    /// operator who sees this counter move has either an input that aims at buckets (raise the seed:
    /// `Caps::hash_seed` with entropy) or a ceiling set below what an honest population builds
    /// (measured: ~10 at 512 keys in a 1 024-slot index, load factor 1/2).
    pub max_probe_chain: usize,
    ///  (tier F, gate G55): the byte ceiling on the exact-scan fallback for one keyed rule.**
    /// The tier holds exactly one scan carrier per keyed rule (`partition::scan_charge_of`), so this
    /// is a small number: at the shipped default every rule whose carrier is bounded by its own
    /// declaration is armed, and a rule whose carrier is horizon-sized (an unbounded-span regex / NFA
    /// subtree) is left **unarmed** — it keeps the `KeyCapExceeded` refusal with the price named,
    /// nothing else about it changes. Like the caps this governs **arming, never
    /// admissibility**.
    pub max_fallback_scan_bytes_per_rule: usize,
    /// the policy-wide ceiling on armed scan carriers.** A loser is unarmed with the binding
    /// total named in its refusal, never degraded silently.
    pub max_fallback_scan_bytes_total: usize,
    /// an optional ceiling on the work of one scan, in steps.** `0` (the default) means "
    /// structural bound", which is `2 × store_horizon` (probe + fold over the retained store,
    /// `Store::append` refuses past the horizon, so the retained store cannot exceed it). A smaller
    /// number caps the tier: the scan then refuses `BudgetExhausted` at the declared number instead
    /// of walking to the store's oldest end, and `Report` says which bound bound it.
    pub max_fallback_scan_steps_per_rule: usize,

    /// The keyed-window posture, in **store positions**. 0 (the shipped default) is
    /// count-window posture every existing gate is written in: a keyed window counts the key's
    /// own newest events, which never expire, so the table's span floor is the retained store
    /// and a key whose feeds were dropped cannot be distinguished from one that never existed.
    /// A non-zero `W` declares that every keyed rule's window is the last `W` store positions
    /// the walk, the cold arm and the coverage proof are all bounded by `W`, the per-key state
    /// horizon is `W`, and a key with no feed inside the window is back in its initial state.
    ///
    /// The two are different languages, so this is a load-declared, load-priced posture, never
    /// discovered at decide time. While `W > 0` the resident carrier is NOT consulted:
    /// carrier folds the key's newest N own events wherever they sit and holds no per-feed
    /// position, so reading it would mix the postures inside one rule. Windowed rules answer
    /// from the bounded walk; O(1) residency for windowed rules needs position-bounded state.
    pub key_state_window: usize,
}

impl Default for Caps {
    fn default() -> Self {
        Caps {
            max_time_window: None,
            require_time_extent: false,
            max_rules: 128,
            max_pattern_nodes: 64,
            max_depth: 32,
            max_state_bytes_per_rule: 4096,
            max_state_bytes_total: 131_072,
            max_guard_atoms_per_rule: 8,
            max_window: 1024,
            max_horizon: 4096,
            max_keys_per_rule: 16,
            max_intern_entries: crate::value::DEFAULT_MAX_INTERN_ENTRIES,
            max_intern_bytes: crate::value::DEFAULT_MAX_INTERN_BYTES,
            max_denial_payload_bytes: DEFAULT_MAX_DENIAL_PAYLOAD_BYTES,
            max_replay_arena_bytes: DEFAULT_MAX_REPLAY_ARENA_BYTES,
            max_witness_queue_bytes: state::DEFAULT_MAX_WITNESS_QUEUE_BYTES,
            build_direction: BuildDirection::SpanBounded,
            key_materialization: KeyMaterialization::Lazy,
            window_repr: crate::pattern::WindowRepr::Aggregate,
            max_summary_slots_per_key: DEFAULT_MAX_SUMMARY_SLOTS,
            max_event_kinds: crate::value::DEFAULT_MAX_EVENT_KINDS,
            max_route_copy_bytes: DEFAULT_MAX_ROUTE_COPY_BYTES,
            max_field_pool_bytes: crate::store::DEFAULT_STORE_FIELD_POOL_BYTES,
            max_value_bytes: crate::store::DEFAULT_MAX_VALUE_BYTES,
            max_guard_program_bytes: DEFAULT_MAX_GUARD_PROGRAM_BYTES,
            max_kind_plan_bytes: DEFAULT_MAX_KIND_PLAN_BYTES,
            max_commit_steps_per_event: DEFAULT_MAX_COMMIT_STEPS_PER_EVENT,
            max_key_state_bytes_per_rule: DEFAULT_MAX_KEY_STATE_BYTES_PER_RULE,
            max_key_state_bytes_per_timed_rule: DEFAULT_MAX_KEY_STATE_BYTES_PER_TIMED_RULE,
            max_key_state_bytes_total: DEFAULT_MAX_KEY_STATE_BYTES_TOTAL,
            max_key_table_bytes: DEFAULT_MAX_KEY_TABLE_BYTES,
            max_key_bytes: DEFAULT_MAX_KEY_BYTES,
            max_keys_total: DEFAULT_MAX_KEYS_TOTAL,
            max_key_bytes_total: DEFAULT_MAX_KEY_BYTES_TOTAL,
            hash_seed: None,
            max_probe_chain: DEFAULT_MAX_PROBE_CHAIN,
            max_fallback_scan_bytes_per_rule: DEFAULT_MAX_FALLBACK_SCAN_BYTES_PER_RULE,
            max_fallback_scan_bytes_total: DEFAULT_MAX_FALLBACK_SCAN_BYTES_TOTAL,
            derive_default_rate: true,
            key_state_window: 0,
            max_fallback_scan_steps_per_rule: DEFAULT_MAX_FALLBACK_SCAN_STEPS_PER_RULE,
        }
    }
}

/// When a partitioned rule's keys become resident (`Caps::key_materialization`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum KeyMaterialization {
    /// A key is bound at decide, and its first decision pays its replay (the earlier shape).
    Lazy,
    /// A key is bound by the first committed event that feeds it (gate G36).
    OnCommit,
}

/// Which way a metered carrier build walks the store (`Caps::build_direction`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BuildDirection {
    /// Newest end first, at most the rule's declared span (the default; gate G33).
    SpanBounded,
    /// Oldest end first, the whole retained store (the earlier shape; G34's control arm).
    FullForward,
}

/// Default [`Caps::max_denial_payload_bytes`]: 8 KiB, on the payload **as handed to the caller**
/// as well as the slot buffer that builds it. The G1-corpus denial the G10 table publishes uses
/// ~700 B, and the window-spanning denials in the measurement lanes sit inside 8 KiB — the
/// default only bites on a window of more than ~2 000 matched positions, where the alternative was
/// a quarter-megabyte message per denial.
pub const DEFAULT_MAX_DENIAL_PAYLOAD_BYTES: usize = 8_192;

/// Default [`Caps::max_replay_arena_bytes`]: 512 B per monitor. What the rules actually need
/// is computed at `Monitor::new` from the declared arities — the lock corpus (feed arity 1,
/// key arity 2) needs 4 `Value`s — so the default is a few times the widest plan this slice
/// can build (partition arity is capped at 2, so feed × 2 + key ≤ 6 values), not a magic
/// pool size.
pub const DEFAULT_MAX_REPLAY_ARENA_BYTES: usize = 512;

/// Default [`Caps::max_route_copy_bytes`] — see the field's doc for the derivation.
pub const DEFAULT_MAX_ROUTE_COPY_BYTES: usize = 1_048_576;

/// Default [`Caps::max_guard_program_bytes`] — see the field's doc for the derivation.
pub const DEFAULT_MAX_GUARD_PROGRAM_BYTES: usize = 1_048_576;

/// Default [`Caps::max_kind_plan_bytes`]: **1 MiB**, the same figure the other policy-compile
/// tables carry. The arithmetic, in the unit the engine asks the allocator for
/// (`partition::PartitionPlan::kind_plan_bytes`): one keyed rule over the full 1 024-kind ceiling
/// costs a slot array of `1 024 x KIND_PLAN_SLOT_BYTES` (the option sits in `KindPlan`'s bool
/// niche, so a slot is 80 B and the plan adds no inline byte) plus a body per kind of
/// `2 x feed_arity + declared_fields` — **86 016 B** for a one-coordinate key over two-field kinds.
/// So 1 MiB arms twelve such rules and refuses the thirteenth, and a 128 x 1 024 grid is
/// priced at 11 010 048 B where the probe measures 23 793 664 B of RSS (factor 2.16, published
/// by the `kindplan` row and re-measured by the gate's last arm at 1.22 for a 64-kind grid).
///
/// It is deliberately a **binding** default, not a ceiling nothing reaches: a declared cap that
/// never binds is the `max_key_table_bytes` mistake (published, never enforced), which this track
/// already had to correct. An operator whose policy really does fan every keyed rule across a
/// 1 024-kind schema names the number — the refusal prints the exact bytes this load needs.
pub const DEFAULT_MAX_KIND_PLAN_BYTES: usize = 1_048_576;

/// Default [`Caps::max_commit_steps_per_event`]: **16 384 steps for one accepted event** =
/// `4 x DEFAULT_MAX_KEYS_PER_RULE` (4 096). The shipped per-rule key cap bounds one table's route
/// bucket; this bounds the **product across rules**, which is what the per-event cost actually is:
/// one keyed rule at the shipped cap, folding into every resident key, charges 4 096 folds — inside
/// the default. Sixteen such rules charge 65 536 — refused until the caller says otherwise. The
/// adversarial multiplied shape (16 keyed rules at a 1 024-key cap, every event feeding one value:
/// **measured 15 875 steps/event, 14.8 µs/event at one rule**, ~230 µs/event multiplied) is priced at
/// 32 832 by this derivation and refused at the default, while its single-rule row (1 025 steps) is
/// admitted. At the ~14 ns per fold-charged step the `fanout` probe measures, 16 384 steps is
/// ≈ 230 µs of commit work per accepted event — a number a caller can decide about.
pub const DEFAULT_MAX_COMMIT_STEPS_PER_EVENT: usize = 16_384;

/// The keyed rule whose declared fan-out dominates a load's per-event commit bound: the refusal has
/// to name a rule and a number for the rewrite to be actionable, and re-walking the policy to find
/// the tail again would be a second derivation of the same quantity.
struct FanoutWorst {
    rule: String,
    key_cap: usize,
    /// This rule's share of `commit_steps_ceiling`.
    share: usize,
    /// Steps one fold of this rule's tail may charge: `node_count(tail) x 2`.
    fold_bound: usize,
}

/// Default [`Caps::max_key_bytes`]: **8 192 B** of coordinate charge for one bound key (retained
/// content plus the 16 B key header, the unit `key_table_bytes` charges).
/// It sits far above the widest key the repo's fixtures build (the widest adversarial shape measured uses 4 096 B
/// coordinates) and far below an adversarial one (a 1 MiB string is refused), which is what makes the
/// ceiling safe to turn on by default: it refuses the adversarial shape without moving any
/// verdict the suite publishes today. A caller with genuinely wide keys raises it and the load reports
/// the total it then charges.
pub const DEFAULT_MAX_KEY_BYTES: usize = 8_192;
/// Default [`Caps::max_keys_total`]: **131 072 keys** across the policy =
/// `DEFAULT_MAX_KEYS_PER_RULE` (4 096) x 32 keyed rules, the widest keyed fan-out the shipped default
/// `Caps` admits with no caller naming one.
pub const DEFAULT_MAX_KEYS_TOTAL: usize = 131_072;
/// Default [`Caps::max_key_bytes_total`]: **1 GiB = `DEFAULT_MAX_KEYS_TOTAL x DEFAULT_MAX_KEY_BYTES`**
/// (131 072 x 8 192). Derived from the two ceilings above rather than a third unrelated number, so a
/// caller who moves one sees the other's consequence instead of two caps disagreeing in the dark.
pub const DEFAULT_MAX_KEY_BYTES_TOTAL: usize = 1_073_741_824;

/// Default [`Caps::max_probe_chain`]: **64 steps.** The load factor is 1/2 (the arrays are sized
/// `2 x` the entry bound), so with probe keys that spread, the longest chain at 65 536 entries is
/// single-digit expected with a tail that does not reach 25; 64 is above that tail by more than 2x
/// and still far below the structural bound (the mask of a 131 072-entry array is 262 143), so an
/// honest workload never meets it and a caller trying to build a chain meets it at a bind instead of
/// in a lookup. `tests/fault_hash_chain_unbounded.rs` asserts the flat side (the level stays under the ceiling under a spread
/// population) and the refusing side (a crafted population is refused, not walked).
pub const DEFAULT_MAX_PROBE_CHAIN: usize = 64;

/// Default [`Caps::max_key_table_bytes`] — see the field's doc for the derivation. 1 MiB per
/// keyed rule, measured in the unit `PartitionTable::key_table_bytes` reports (live capacities,
/// strings at their length). At the shipped `max_keys_per_rule = 16` a key table is a few hundred
/// bytes, so this default is a ceiling a caller names on purpose, not a posture any existing load
/// crosses.
pub const DEFAULT_MAX_KEY_TABLE_BYTES: usize = 1_048_576;

/// Default [`Caps::max_key_state_bytes_per_rule`] (**tightened at): **0**, i.e.
/// per-key state directory is **opt-in** and an upgrade to this release costs nothing by default
/// a keyed rule holds exactly what it held before the change (measured: `key_table_bytes = 3 216 B` for
/// the G54 fixture, identical to before the change; armed, the same fixture holds 151 108 B).
///
///  this default stays 0, and a second, posture-named ceiling carries
/// non-zero default.** The shipped default must arm the fast path for rules that carry `within(T)`
/// while an unwindowed rule's default posture stays disarmed, and gate G54 pins **both** facts about
/// this one field at once — `Caps::default()` arms nothing (`key_state_rules = 0`,
/// `key_table_bytes = 3 216 B`, 16 of 40 answers) and `max_key_state_bytes_per_rule: 196_608` names
/// purchase that arms 153 996 B at horizon 4 096. Both `Caps` then hold the identical number, so no
/// value-based reading of this field can tell "left at its default" from "named 196_608"; the default
/// therefore gets its own field, named for the posture it buys
/// [`Caps::max_key_state_bytes_per_timed_rule`] / [`DEFAULT_MAX_KEY_STATE_BYTES_PER_TIMED_RULE`].
/// Moving *this* field's default is a deliberate decision, not a tuning knob (it would re-pin G54).
/// The published price of the family is the same pair either way: `key_state_reserve_bytes`,
/// `key_state_bytes`, `key_state_rules`, `key_state_disarmed_rules`,
/// `key_state_total_disarmed_rules`, and for a rule the ceiling left unarmed the typed
/// `report::KeyStateDisarm` entry (reason, bytes needed, and the `max_rate` that would arm it).
pub const DEFAULT_MAX_KEY_STATE_BYTES_PER_RULE: usize = 0;

/// Default [`Caps::max_key_state_bytes_per_timed_rule`] (gate G62**): **196 608 B**
/// number the queue cites, chosen so the per-key state directory that answers a never-seen key
/// O(1) exists out of the box for the posture that can actually afford it.
///
/// Why this number, and why only for `within(T)` rules: sizes the directory by
/// `min(max_rate x T, horizon)` — the positions a decide can read, never below the rule's floor — so
/// a time-window rule's worst case is the **window's** bound, not the store's, and 196 608 B covers
/// fold depth <= 6 at the default horizon (measured on a keyed `past[1..d]` at horizon 4 096: depth 6
/// = 186 446 B armed, depth 7 = 202 835 B disarmed; `2_400_000` is what G54's horizon-65 536 fixture
/// charges at 2 365 508 B). An **unwindowed** rule is sized by the store horizon instead (the horizon-pricing rule: 153
/// 996 B for one rule at horizon 4 096, more than `max_state_bytes_total` declares for a whole
/// policy), which is the earlier reason this family's default is 0 — so it keeps 0, and a directory for
/// that posture is still a purchase an operator names.
///
/// With no rate declared the window's rate is derived at 1 per timestamp unit, and that is a bound,
/// not a guess: `Store::append` requires strictly increasing integer stamps, so a window of `T` whole
/// units **cannot contain more than `T` events** however bursty the stream is. A derived rate prices
/// and arms; it never disqualifies a policy (see the rate check in [`load`]). A window whose worst
/// case the ceiling will not pay is left unarmed — and says so, with the bytes it needed and
/// `max_rate` that would arm it (`report::KeyStateDisarm`), which is what keeps from being
/// silent slow path: `within(24h)` in ms needs 86 400 000 positions = 3 492 948 364 B and disarms at
/// this default, reporting exactly that.
pub const DEFAULT_MAX_KEY_STATE_BYTES_PER_TIMED_RULE: usize = 196_608;

/// Default [`Caps::max_key_state_bytes_total`]: the **policy-wide** ceiling on the sum of
/// per-key state directories a load arms. It exists because the per-rule cap is per rule: N eligible
/// keyed rules multiply the charge, and `max_state_bytes_total` deliberately does not price this
/// state (it is an equality about carrier state — the same exclusion the guard-program cap and
/// intern pool document). `1 MiB` is the widest opt-in the shipped per-rule default could ever use
/// (`196_608 B` x 5 rules + change) and it refuses, by *disarming*, before a policy can hold
/// multi-megabyte directories unasked. Like the per-rule cap it governs **arming, never
/// admissibility**: a rule that would cross it is left unarmed, holds `key_state_bytes == 0`,
/// answers about an over-cap key exactly as it did before the change, with the total and the projected sum
/// named in the refusal note.
pub const DEFAULT_MAX_KEY_STATE_BYTES_TOTAL: usize = 1_048_576;

/// Default [`Caps::max_fallback_scan_bytes_per_rule`] (gate G55): **4 096 B, armed by
/// default.** This is the cap that makes "every keyed query gets the correct answer whenever
/// retained store supports one" true out of the box, so unlike the directory it is not opt-.
/// The number is the widest carrier a policy can be expected to hold per rule without asking:
/// keyed `Threshold`/`Slots`/`Counter` carrier is tens of bytes (measured 36 B for the G54 fixture's
/// `past[1..4]`), while an unbounded-span NFA carrier is horizon-sized (`4 B` per position its span
/// can read) and is therefore left unarmed with the price disclosed. The whole guarantee costs
/// `per_key_reserve + 2 × key_arity × VALUE_BYTES + bookkeeping` **per keyed rule**, and its time is
/// bounded structurally at `2 × store_horizon` steps per decision — measured price of a sparse-key
/// walk at a 4 096-position store: 4 007 events and ~140 µs on a loaded box (shape, not price).
pub const DEFAULT_MAX_FALLBACK_SCAN_BYTES_PER_RULE: usize = 4_096;

/// Default [`Caps::max_fallback_scan_bytes_total`]: `131 072 B`, deliberately the same number
/// as `DEFAULT_MAX_STATE_BYTES_TOTAL`, because the tier holds one carrier per keyed rule and a load
/// that arms more scan state than it arms carrier state has already declared more keys than it means
/// to answer.
pub const DEFAULT_MAX_FALLBACK_SCAN_BYTES_TOTAL: usize = 131_072;

/// Default [`Caps::max_fallback_scan_steps_per_rule`]: **0 = the structural bound**
/// (`2 × store_horizon`). The caller's per-decision budget still applies on top of it, so a small
/// budget is an honest `BudgetExhausted` rather than a silent unbounded walk (gate G22 pins warm ==
/// cold on small budgets).
pub const DEFAULT_MAX_FALLBACK_SCAN_STEPS_PER_RULE: usize = 0;

/// Default [`Caps::max_summary_slots_per_key`] — the budget, stated in slots rather than
/// bytes. asks for **≤ 1 KB per rule per key** for aggregatable predicates at any window
/// length. A threshold ring is 4 B per slot, so 512 slots is 2 048 B, and it is the *widest*
/// single summary the corpus and the binding-churn fixtures declare (`lo` in 1…2, an anchor
/// delay of 1 slot); a rule wanting a wider threshold is refused with the number that would fit
/// printed in the payload. Deliberately larger than the sum of what the fixtures need, so
/// refusal arm is a real choice and not an accident of the fixture.
pub const DEFAULT_MAX_SUMMARY_SLOTS: usize = 512;

/// Rule polarity, as a mode.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    /// The tail must match; a non-match is the violation.
    Require,
    /// The tail must not match; a match is the violation.
    Forbid,
}

impl Mode {
    /// `violated_by(mode, inside)` — the duality law, one line
    /// `violated_by(Require, x) = !x`, `violated_by(Forbid, x) = x`.
    pub fn violated_by(&self, inside: bool) -> bool {
        match self {
            Mode::Require => !inside,
            Mode::Forbid => inside,
        }
    }
    pub fn flip(&self) -> Mode {
        match self {
            Mode::Require => Mode::Forbid,
            Mode::Forbid => Mode::Require,
        }
    }
    pub fn glyph(&self) -> &'static str {
        match self {
            Mode::Require => "require",
            Mode::Forbid => "forbid",
        }
    }
}

/// An authored rule (typed AST; `parse` produces exactly this shape).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Rule {
    pub id: String,
    pub mode: Mode,
    pub tail: Pattern,
    /// Candidate-kind filter: the rule is a claim about candidates of this kind only.
    /// Cross-event value correlation (`$x`) is not in this slice .
    pub applies_to: Option<u32>,
    /// Author-declared lookback bound. A rule whose span exceeds it is refused rather
    /// than quietly widened.
    pub horizon_declared: Option<usize>,
    /// Tier 1.5: the key this rule's state is partitioned by (`partition by …`), and
    /// subset of those coordinates an event is routed on (`fed by …`; default: all
    /// them, i.e. exact routing). `None` = one claim, one carrier, as in this slice.
    pub partition: Option<PartitionDecl>,
    /// 3′: the rule's time extent `within(T)`**, in the schema's declared unit. `None` = no time
    /// extent (today's posture). Load refuses it without a declared unit, and the decide path takes its
    /// floor from `Store::time_window(now = candidate stamp, T)`.
    pub time_extent: Option<i64>,
}

impl Rule {
    pub fn new(id: &str, mode: Mode, tail: Pattern) -> Self {
        Self {
            id: id.to_string(),
            mode,
            tail,
            applies_to: None,
            horizon_declared: None,
            partition: None,
            time_extent: None,
        }
    }

    /// `within T` (the time-posture form): the rule's window is a **time** window `[now - T, now]`, `now` being
    /// candidate's own stamp and `T` in the schema's declared unit. Requires the schema to declare that
    /// unit, and `T <= Caps::max_time_window` when one is set.
    pub fn within(mut self, t: i64) -> Self {
        self.time_extent = Some(t);
        self
    }
    pub fn with_horizon(mut self, h: usize) -> Self {
        self.horizon_declared = Some(h);
        self
    }
    pub fn on_kind(mut self, kind: u32) -> Self {
        self.applies_to = Some(kind);
        self
    }
    /// `partition by keys fed by feeds` (`feeds` empty = exact routing).
    pub fn partitioned(mut self, keys: &[&str], feeds: &[&str]) -> Self {
        self.partition = Some(PartitionDecl {
            keys: keys.iter().map(|s| s.to_string()).collect(),
            feeds: feeds.iter().map(|s| s.to_string()).collect(),
        });
        self
    }
}

/// A rule's partition clause as the author wrote it (field *names*; `admit` resolves
/// them into [`crate::partition::PartitionPlan`] indices or refuses).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PartitionDecl {
    pub keys: Vec<String>,
    pub feeds: Vec<String>,
}

/// A policy: the schema, the guard table (dense `GuardId`s), and the rules.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Policy {
    pub schema: Schema,
    pub guards: Vec<Guard>,
    pub rules: Vec<Rule>,
}

impl Policy {
    pub fn new(schema: Schema) -> Self {
        Self {
            schema,
            guards: Vec::new(),
            rules: Vec::new(),
        }
    }

    /// Register a guard; its `GuardId` is its index in the table.
    pub fn add_guard(&mut self, name: &str, root: crate::guard::GuardNode) -> u32 {
        let id = self.guards.len() as u32;
        self.guards.push(Guard::new(id, name, root));
        id
    }

    pub fn add_rule(&mut self, rule: Rule) {
        self.rules.push(rule);
    }
}

/// Structured refusal. `expected` names what the rule had to satisfy, `measured` and
/// `cap` are computed at load, and `candidate_rewrites` is either verified
/// by re-admitting the candidate rule or honestly empty.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Refusal {
    pub rule_id: String,
    pub kind: RefusalKind,
    /// What was measured, rendered with units (never empty).
    pub measured: String,
    /// Which cap(s) bind, by name (never empty).
    pub cap: String,
    pub note: String,
    /// Complete rules that were re-admitted by the checker. May be empty — and
    /// `note` then says so explicitly.
    pub candidate_rewrites: Vec<String>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RefusalKind {
    TooManyRules,
    /// ** two rules declare the same rule id.** `LoadedPolicy::rule(id)`, every ask
    /// (`rules.iter().position(|r| r.id == rule_id)`) and every denial payload are keyed by rule
    /// id, so a second rule with an id is unreachable by it and the ask answers the first. When
    /// the shadowed rule is a `forbid`, the policy the engine enforces is weaker than the policy
    /// text — a hidden false allow — and policy text is in the threat model, so the collision can
    /// be deliberate. The parser refuses the authored shape with the offending span; the AST *can*
    /// represent the collision, so by this loader's own tier law (`admit` refuses what the AST can
    /// represent) `load` refuses it too. That is also the only layer that sees a policy assembled
    /// through the Rust builders.
    DuplicateRuleId,
    /// ** one policy's guard literals were minted by more than one text table.** Text identity is
    /// `(id, table)`, and every comparison this policy makes is against its own literals, so a policy
    /// holding literals from two tables is undrivable: half its guards compare one table's ids and half
    /// another's, and the ask-side check (`UncertifiedWhy::TextTableIdentity`) would refuse every
    /// decision it is asked to make. Refusing at load is the same stance as every other thing the AST
    /// can represent: never answer a policy that cannot be answered honestly.
    MixedLiteralTextTables,
    PatternNodes,
    Depth,
    StateBytesRule,
    StateBytesTotal,
    GuardAtoms,
    /// The resolvability side condition fired.
    UnresolvedField,
    GuardTyping,
    /// Mid-stream `~` or any `&`, or a temporal node
    /// nested where its anchored state cannot serve.
    MidStreamBoolean,
    NestedTemporal,
    /// Author declared a horizon; span analysis says `∞`.
    UnboundedSpan,
    /// Span exceeds the author's declared horizon.
    HorizonInsufficient,
    /// Span exceeds what the store can retain.
    HorizonCap,
    /// Degenerate window parameters (`lo > hi`, `past[..0]`).
    WindowParams,
    /// 3′ (G60): `within(T)` against a schema that never declared a time unit.** The floor cannot
    /// be computed without a basis, and falling back to positions would be a *different rule* than
    /// one the author wrote - so this is a load refusal, never a runtime fallback.
    TimeBasisRequired,
    /// 3′ (G60): `within(T)` wider than `Caps::max_time_window`.**
    TimeWindowTooWide,
    ///  (G60 proves it is live):** a keyed rule with no extent - neither a position window nor
    /// `within(T)` - while `Caps::require_time_extent` is set.
    ExtentRequired,
    /// Construct whose carrier is not in this slice.
    UnsupportedCarrier,
    /// Tier 1.5: a rule asked for more distinct keys than the table may hold, or
    /// key factor blew the per-rule state reserve.
    ///
    ///  (gate G50) added a third reason:** the declared key count exceeds what
    /// `Caps::max_route_copy_bytes` can hold once the tuples the tables **retain** are priced
    /// (`key_cap x (feed arity + key arity) x size_of::<Value>()`), which is the ceiling the runtime
    /// enforces at every bind. The payload names declared vs effective and the exact raise that fits.
    TooManyKeys,
    /// Tier 1.5: `partition by` with no key, or with more than 2 key coordinates
    /// (`cap^d` instances; `d >= 3`).
    PartitionArity,
    /// Tier 1.5: a partitioned rule whose key / feed fields cannot be resolved — no
    /// candidate kind, a field the kind does not declare, or a feed coordinate that is
    /// not a key coordinate.
    PartitionScope,
    /// Tier 1.5: a `key.<field>` guard atom outside a partitioned rule, or naming
    /// field that is not one of this rule's key coordinates.
    KeyRefScope,
    /// `key_materialization = OnCommit` was asked for, but the rule's **feed** does not
    /// determine its key (a `fed by` subset), so the commit path could not name the key
    /// event belongs to. Refused rather than quietly lazy: the author chose a mode whose cost
    /// and posture consequences are different, and a rule that silently answered in the other
    /// mode would make the published counters a description of a policy nobody loaded.
    MaterializeScope,
    /// the pattern declares a **summary** wider than `Caps::max_summary_slots_per_key`
    /// `past[lo..hi]` whose threshold ring would need more than the declared per-key slot budget,
    /// or a `since[lo..hi]` whose anchor delay line would. Refused at load rather than answered
    /// from a truncated window or a silently shrunk ring: the payload names the declared `lo`,
    /// the cap, and the largest `lo` this policy would admit.
    WindowOverflow,
    /// the schema declares more event kinds than `Caps::max_event_kinds`. The kind-name
    /// index is a table (`Report::{event_kinds, kind_index_bytes}`), so under the same rule that
    /// caps the intern pool (G26) and the replay arena (G32) it is refused at load, never
    /// grown by traffic and never partially reachable.
    TooManyKinds,
    /// the rule's own carrier build needs more route / coordinate tuple bytes at once than
    /// `Caps::max_route_copy_bytes` allows. Refused at load, never discovered mid-scan: a probe
    /// that runs out halfway through a build would leave a carrier that missed events (this slice
    /// class gate G28 keeps dead), which is a worse answer than a refusal.
    RouteCopyCap,
    /// the flat guard programs of the declared guard table exceed
    /// `Caps::max_guard_program_bytes`. A load-time refusal, like every other table cap:
    /// engine does not quietly keep a fatter interpreter than the policy declared room for.
    GuardProgramBytes,
    /// ** the per-(rule, kind) routing plans of the keyed rules exceed
    /// `Caps::max_kind_plan_bytes`.** A load refusal, like every other table cap here: the plans
    /// are built at load and never grow, so refusing is the only answer that leaves nothing
    /// half-built. The payload names the measured bytes, the predicted bytes, the cap, and the
    /// derivation (`kinds x slot + kinds x 3 blocks`) so the operator can see which of the two
    /// knobs — rules or kinds — is the one paying.
    KindPlanBytes,
    /// ** one accepted event can charge more commit work than
    /// `Caps::max_commit_steps_per_event`.** The bound is derived at load from the declaration: each
    /// keyed rule can fold one accepted event into up to `PartitionPlan::key_cap` carriers, because a
    /// kind that feeds only a subset of the partition coordinates routes on a partial tuple
    /// (`NO_COORD` matches anything) and every bound key sharing the fed value is in the bucket. The
    /// payload names the product, the rule whose cap dominates, the measured worst case
    /// took (15 875 steps/event for 16 keyed rules at a 1 024-key cap), and the two rewrites that fit
    /// — cut that rule's `max_keys_per_rule`, or feed every coordinate so the bucket is one key.
    CommitFanout,
    /// the keyed rules this load compiled can reach more live keys than
    /// `Caps::max_keys_total`. The per-rule caps (`max_keys_per_rule`, `max_route_copy_bytes`) bound
    /// one table each; keyed rules multiply that into a policy-wide population — `max_rules x
    /// max_keys_per_rule` — and before this ceiling nothing compared that product to anything.
    KeysTotalExceeded,
    /// the same key population, priced at the declared per-key content ceiling
    /// (`Caps::max_key_bytes`), exceeds `Caps::max_key_bytes_total`. The content-priced twin of the
    /// key total: the slot price (`keys x arity x 32 B`) priced the tuple block and no text, so a
    /// policy sitting exactly at its declared caps could hold a multiple of what it was charged,
    /// unbounded in the coordinate length.
    KeyBytesTotalExceeded,
    /// a keyed rule's reachable key population, priced by the loader's own eager
    /// key-table arithmetic (`state::reserve_eager_key_table_bytes`), exceeds
    /// `Caps::max_key_table_bytes` for that one table. The two numbers are the same promise written
    /// twice: the load charges `key_cap x per-key key-table price` and the ceiling says what one
    /// table may hold. Left unreconciled, the runtime discovers the contradiction mid-run — the
    /// original measurement: 65 536 keys priced at 19 538 808 B against a 1 048 576 B ceiling, so the
    /// tables stopped binding at 13 797 keys and every later key about the remaining 51 739 answered
    /// the over-cap path. Refused at load, naming both derivations.
    KeyTableCeilingIncoherent,
    /// The seed `Caps::hash_seed` declares is not the seed the loaded `Schema`'s
    /// kind-name index was built with. The kind index hashes kind names at `add_kind` time, before
    /// any `Caps` exist, so the only way one policy can have one seed is for the schema to be built
    /// with it (`Schema::with_hash_seed`). Loading a schema built on the public constant under a
    /// policy that declares entropy — or the reverse — would publish one seed while two indexes
    /// hashed two different ways, which is the "half-keyed policy" this refusal exists to prevent.
    SchemaSeedMismatch,
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "[{:?}] rule `{}`: measured {} | cap {} | {}",
            self.kind, self.rule_id, self.measured, self.cap, self.note
        )?;
        if !self.candidate_rewrites.is_empty() {
            write!(f, " | rewrites: {}", self.candidate_rewrites.join(" ; "))?;
        }
        Ok(())
    }
}

/// A rule that survived admission: frozen plan + the numbers load-time decided.
#[derive(Clone, Debug)]
pub struct CompiledRule {
    pub id: String,
    /// Author's mode as written (rendered in explanations).
    pub author_mode: Mode,
    /// Mode after law L1 (root-level `~` lifted into the mode).
    pub mode: Mode,
    /// Normalized tail (L1 applied).
    pub tail: Pattern,
    pub applies_to: Option<u32>,
    pub span: Span,
    /// Minimum events the rule must be able to look back over.
    pub min_lookback: usize,
    /// the **fold quota** of a metered build of this rule — how many positions of
    /// stream the carrier reads it must have folded before the carrier may answer, derived
    /// at load from the rule's declared span (`Some(span.hi)` when the carriers are
    /// suffix-local, `None` when the only sound completion is "considered the whole retained
    /// store"). Gates G33 / G34.
    pub build_depth: Option<usize>,
    /// Reserve predicted at load. For a partitioned rule this is
    /// `partition key_cap × per-key reserve`, because every key holds a carrier.
    pub state_reserve: usize,
    /// Tier 1.5 plan: keys, routing, and the per-key reserve. `None` = unpartitioned.
    pub partition: Option<crate::partition::PartitionPlan>,
    pub span_bounded: bool,
    /// the frozen key-materialization mode of this rule (`Caps::key_materialization`),
    /// mirrored into `PartitionPlan::materialize_on_commit` for partitioned rules so the plan
    /// the runtime reads states its own mode.
    pub key_materialization: KeyMaterialization,
    /// the representation every construct of this rule got, in the pre-order
    /// `state::build_tree` walks the tail (`pattern::state_repr_tree`). Computed **at load**,
    /// the declared pattern plus whether the rule is partitioned — never from a value, a history
    /// length, or who is asking. Published so a reader can see the choice next to the bytes it
    /// predicts (gate G38 asserts the classification and the measured bytes agree).
    pub state_reprs: Vec<crate::pattern::StateRepr>,
    /// the widest summary carrier this rule declares, in slots (0 = none). Charged against
    /// `Caps::max_summary_slots_per_key`; a rule over it is refused (`WindowOverflow`).
    pub summary_slots: usize,
    pub warnings: Vec<String>,
    /// the **load-frozen targets of a denial payload** — the pieces of the reason
    /// text that do not depend on the candidate or the history, resolved once here so
    /// denial formats them instead of re-rendering the pattern, plus the witness bound that
    /// sizes the reused witness buffer. This is the flattening the cost ledger asked for
    /// "make the denial payload flat"). The ledger also
    /// showed guard evaluation at decide is exactly zero (`guard_evals/decide = 0.00` at
    /// 1 / 4 / 9 atoms), so *guards* stay as the load-frozen per-kind trees `guard::compile`
    /// already produces: "do not spend on guard flattening for the decide
    /// path"), and spends its budget on the two costs that were measured.
    pub reason_targets: ReasonTargets,
}

/// The reason-text pieces a rule can fix at load, plus the witness-position bound. Every
/// field is exactly what `eval::verdict_from` used to recompute per denial.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ReasonTargets {
    /// `"tail"` or `"mode-flipped tail (law L1)"` — the law-L1 wording, decided at load.
    pub pattern_src: &'static str,
    /// `pattern::render(&tail)`, rendered once.
    pub tail_render: String,
    /// The span upper bound as text (the infinity glyph for unbounded).
    pub span_hi: String,
    /// Maximum witness positions this rule's carriers can ever name
    /// (`state::witness_position_bound`).
    pub witness_bound: usize,
}

/// Result of a load.
#[derive(Clone, Debug)]
pub struct LoadedPolicy {
    pub rules: Vec<CompiledRule>,
    pub guards: Vec<CompiledGuard>,
    pub schema: Schema,
    /// The horizon this policy was admitted against.
    pub store_horizon: usize,
    /// the events this policy will hold as evidence** — `max over rules
    /// `min(max_rate x T, horizon)` at the declared rate, or `None` when the policy implies no such
    /// promise (no rate, or no rule declares an extent). Stored, not derived: it is the max over the
    /// per-rule rates the load resolved, and the load that checked the promise is where those live.
    pub evidence_floor_events: Option<usize>,
    /// The denial-payload reuse ceiling this policy was admitted with
    /// (`Caps::max_denial_payload_bytes`), carried so the warm path can enforce it without
    /// holding the caps.
    pub max_denial_payload_bytes: usize,
    /// The replay-arena ceiling this policy was admitted with
    /// (`Caps::max_replay_arena_bytes`), carried so `Monitor::new` sizes its arena from
    /// load-time number (`Report::{arena_bytes, arena_reuses, arena_fallbacks}`).
    pub max_replay_arena_bytes: usize,
    ///  (gate G43):** the route / coordinate tuple ceiling this policy was admitted with
    /// (`Caps::max_route_copy_bytes`), carried so `Monitor::new` gives every key table and every
    /// cold-path arena the same declared bound the loader charged.
    pub max_route_copy_bytes: usize,
    /// the per-key coordinate content ceiling (`Caps::max_key_bytes`) this policy was
    /// admitted with, carried so every key table enforces it at its single bind funnel.
    pub max_key_bytes: usize,
    /// The probe seed this load resolved — `Caps::hash_seed` or
    /// [`value::DEFAULT_HASH_SEED`] — carried so every key table hashes with the number the report
    /// publishes. Verified against the schema's own seed at load (`SchemaSeedMismatch`).
    pub hash_seed: u64,
    /// The chain ceiling this policy was admitted with
    /// (`Caps::max_probe_chain`), carried to the bind funnel that enforces it.
    pub max_probe_chain: usize,
    /// the key-table byte ceiling this policy was admitted with
    /// (`Caps::max_key_table_bytes`), carried so the run report can publish the measured
    /// `key_table_bytes` against the same declared number the load stated.
    pub max_key_table_bytes: usize,
    /// the per-value content ceiling this policy was admitted with (`Caps::max_value_bytes`), carried
    /// so a host builds its `Store` with the number the load published (`Store::with_value_ceiling`)
    /// instead of declaring the same bound somewhere the load report cannot see.
    pub max_value_bytes: usize,
    /// the witness-queue ceiling this policy was admitted with
    /// (`Caps::max_witness_queue_bytes`), carried so `Monitor::new`, the key table and every
    /// carrier rebuild size their queues from the same load-time number the reserve used.
    pub max_witness_queue_bytes: usize,
    /// the key-materialization mode this policy was admitted with. `Monitor::new` builds
    /// every key table from this number, so a table cannot materialize at commit in one call
    /// and bind lazily in the next.
    pub key_materialization: KeyMaterialization,
    /// the representation choice this policy was admitted with. Every carrier build
    /// `Monitor::new`, a key table, a metered rebuild, a cold read — sizes itself from this
    /// number through the same `pattern::state_repr` call the reserve used, so a rule cannot be
    /// carried in one representation by `decide` and another by `commit`.
    pub window_repr: crate::pattern::WindowRepr,
    /// the summary-slot ceiling this policy was admitted with
    /// (`Caps::max_summary_slots_per_key`), carried for the same reason.
    pub max_summary_slots_per_key: usize,
    /// ** the per-event commit-work ceiling this policy was admitted with
    /// (`Caps::max_commit_steps_per_event`), carried so `Monitor::commit` publishes the measured
    /// worst event against the number the load enforced rather than a fresh one.
    pub max_commit_steps_per_event: usize,
    /// ** the declared bound on how many carriers one accepted event may fold into, across the
    /// whole policy: `Σ over partitioned rules of PartitionPlan::key_cap` plus one carrier per
    /// unpartitioned rule. The runtime counter `Report::commit_fanout_work_max` is graded against it.
    pub commit_fanout_ceiling: usize,
    /// ** how many partitioned rules contribute that bound, carried for the same reason
    /// (`Report::commit_fanout_keyed_rules`).
    pub commit_fanout_keyed_rules: usize,
    /// ** the declared bound on the steps one accepted event may charge in one rule, derived from
    /// the same declaration (`Σ over rules of key_cap x fold-step bound + per-event overhead`).
    pub commit_steps_ceiling_per_event: usize,
    /// The widest `within(T)` this policy's rules declare, in the schema's declared unit; `None`
    /// when no rule declares one. This is what sizes the retention tick's cut
    /// (`Monitor::retain_window`), and it is read off the **rules** (`Rule::time_extent`), keyed and
    /// unpartitioned alike: the plan's `key_time_window` carries the same number for a partitioned
    /// rule but does not exist at all for an unpartitioned one, and an extent a rule declared is an
    /// operator promise either way. Held as one policy-wide number rather than one per rule because
    /// the only reader wants the max, and `CompiledRule` is 512 B a rule - 16 B per rule is 512 B of
    /// heap at the 17-rule cell gate G45 measures, against a 168 B ledger margin.
    pub widest_time_extent: Option<i64>,
    /// How many loaded rules declare **no** time extent. Non-zero means the retention tick declines:
    /// a rule that reads the whole history would lose evidence the cut it asks for. Counted in the
    /// same walk that admits each rule, published as `Report::rules_without_time_extent`.
    pub rules_without_time_extent: usize,
    /// ** Which text table this policy's guard literals were minted by; `None` when the policy has no
    /// text literal.** The ask side needs it and cannot recover it cheaply: `Monitor::decide` holds a
    /// `LoadedPolicy`, a `Store` and a candidate, and text identity is `(id, table)`, so the only way to
    /// know whether a decision would compare values from two tables is to know the table this policy's
    /// own literals came from. One number rather than a set because a policy holding
    /// literals from two tables is refused at load (`RefusalKind::MixedLiteralTextTables`).
    ///
    /// It is **not** mirrored on `Policy`, and that is a decision, not an oversight: `Policy` derives
    /// `PartialEq`, and `Symbol`'s derived equality already carries the table, so the token *does*
    /// participate in policy equality — transitively, through the values it compares. Adding a separate
    /// token field to `Policy` would add nothing to that answer and would put a second place for the
    /// same fact to drift. What the token in equality means in practice is stated once, on `Symbol`: two
    /// policies whose literals came from different tables are not the same policy, because they cannot
    /// be driven against the same store — which is the fact that was previously missing.
    pub text_table: Option<u32>,
    pub warnings: Vec<String>,
}

impl LoadedPolicy {
    /// the widest `within(T)` this loaded policy can honour**, at the schema's declared rate
    /// the horizon the policy was actually loaded with: `horizon / max_rate`. `None` when no rate is
    /// declared - the honest answer, since nothing in the policy then implies a bound. Published so
    /// operator sees the number instead of only a refusal.
    pub fn honoured_window(&self) -> Option<i64> {
        self.schema.honoured_window(self.store_horizon as i64)
    }

    pub fn rule(&self, id: &str) -> Option<&CompiledRule> {
        self.rules.iter().find(|r| r.id == id)
    }

    /// The witness-queue cap in **positions** (the unit the queue and the reserve use).
    pub fn witness_queue_slots(&self) -> usize {
        state::witness_queue_slots(self.max_witness_queue_bytes)
    }
}

/// Outcome of `load`: accepted rules plus structured refusals. A refusal is
/// **rejection of the rule**, never a downgrade of what is accepted.
#[derive(Clone, Debug)]
pub struct LoadOutcome {
    pub loaded: LoadedPolicy,
    pub refusals: Vec<Refusal>,
    pub report: Report,
}

impl LoadOutcome {
    pub fn accepted(&self) -> bool {
        self.refusals.is_empty()
    }
}

pub fn load(policy: &Policy, caps: &Caps, store_horizon: usize) -> LoadOutcome {
    let mut rep = Report::new();
    // The intern caps are published in every load report, accepted or refused, so a run can
    // be checked for bounded retention without reading the source (admissibility
    // test 1: "the bound is a number in `Caps`").
    rep.max_intern_entries = caps.max_intern_entries;
    rep.max_intern_bytes = caps.max_intern_bytes;
    rep.max_denial_payload_bytes = caps.max_denial_payload_bytes;
    rep.max_replay_arena_bytes = caps.max_replay_arena_bytes;
    rep.max_route_copy_bytes = caps.max_route_copy_bytes;
    rep.max_field_pool_bytes = caps.max_field_pool_bytes;
    rep.max_guard_program_bytes = caps.max_guard_program_bytes;
    rep.max_key_table_bytes = caps.max_key_table_bytes;
    rep.max_key_bytes = caps.max_key_bytes as u64;
    rep.max_keys_total = caps.max_keys_total as u64;
    rep.max_key_bytes_total = caps.max_key_bytes_total as u64;
    rep.max_value_bytes = caps.max_value_bytes;
    // the schema's kind table is bounded and published like every other table.
    rep.max_event_kinds = caps.max_event_kinds;
    rep.event_kinds = policy.schema.n_kinds() as u64;
    rep.kind_index_bytes = policy.schema.kind_index_bytes() as u64;
    // The kind-name index's probe length, published from the schema the policy declared: a set of
    // clustered **kind names** is a property of the policy text, so it is visible in the load report
    // (the placements `add_kind` made) before a single event resolves a name.
    // The kind index's probe LENGTH, measured by walking each declared name's lookup chain once.
    // Counted into a local block and published, never stored on the schema: a `Schema` is compared
    // as policy identity (G11 / G12 / G14), and the schema's footprint is already published by
    // `kind_index_bytes` against the `max_event_kinds` cap.
    {
        let mut probe = crate::report::ProbeTally::default();
        policy.schema.measure_name_probes(&mut probe);
        rep.kind_name_lookups = probe.kind_name_lookups;
        rep.kind_name_probe_steps = probe.kind_name_probe_steps;
        rep.kind_name_probe_len_max = probe.kind_name_probe_len_max;
    }
    let mut refusals: Vec<Refusal> = Vec::new();
    let mut loaded_rules: Vec<CompiledRule> = Vec::new();
    let mut evidence_floor: Option<usize> = None;

    // 4: the rate promise, checked against the horizon THIS load actually got.** A
    // `within(T)` extent is a retention promise: honouring it means the store can hold `max_rate x T`
    // evidence. The first slice of this law checked against `Caps::max_horizon`, the ceiling the horizon
    // may reach, which let a policy pass the check and then be loaded at a horizon that could not keep
    // the promise - the operator found out only from `honoured_window()`. One law, one number:
    // horizon on the table.
    let default_rate = if caps.derive_default_rate { Some(1) } else { None };
    let rate_for = || policy.schema.max_rate_per_unit().or(default_rate);
    if let Some(_) = policy.schema.max_rate_per_unit().or(default_rate) {
        for rule in policy.rules.iter() {
            if let Some(t) = rule.time_extent {
                let rate = rate_for().unwrap_or(1);
                let need = rate.saturating_mul(t);
                let honoured = need.min(store_horizon as i64);
                evidence_floor = Some(evidence_floor.map_or(honoured as usize, |w| w.max(honoured as usize)));
                // (the rate is **schema-wide**, not per-rule: the schema's declared rate wins, else
                // the derived default — the language has no per-rule rate to look up)
                // only a DECLARED rate can disqualify a policy.** A rate the schema carries is
                // the operator's own number, and `rate x T` over the loaded horizon is their
                // inconsistency — refuse, and name the bound the store can honour (the horizon law,
                // G61's arms). A rate `derive_default_rate` supplies is not the operator's claim and it
                // is never a lie: strictly increasing integer stamps bound a window of `T` whole units
                // to at most `T` events, so what is too small is the **horizon**, not the rate. That
                // rule keeps its old pricing, and the byte ceilings arm or disarm it with the typed
                // `report::KeyStateDisarm` explanation - which is what keeps the default flip
                // turning policies that load today into load refusals (the earlier admissibility law).
                let declared = policy.schema.max_rate_per_unit().is_some();
                if declared && need > store_horizon as i64 {
                    refusals.push(Refusal {
                        rule_id: crate::render::escape_control(&rule.id),
                        kind: RefusalKind::TimeWindowTooWide,
                        measured: format!("declared rate {rate} x within({t}) = {need} events"),
                        cap: format!("store_horizon={store_horizon} events"),
                        candidate_rewrites: Vec::new(),
                        note: format!(
                            "at this rate the loaded horizon covers {} units of evidence; narrow \
                             within({t}) to that, or load a horizon of at least {need}",
                            (store_horizon as i64) / rate
                        ),
                    });
                }
            }
        }
    }


    if store_horizon > caps.max_horizon {
        refusals.push(Refusal {
            rule_id: "<policy>".to_string(),
            kind: RefusalKind::HorizonCap,
            measured: format!("store_horizon={store_horizon} events"),
            cap: format!("max_horizon={} events", caps.max_horizon),
            note: "the declared history horizon exceeds the policy-wide cap; raise the cap \
                   deliberately (it multiplies every open-window rule's reserve)"
                .to_string(),
            candidate_rewrites: Vec::new(),
        });
    }

    // Compile the guard table once. A guard that fails resolvability against any
    // declared kind refuses every rule that references it.
    let mut guards: Vec<CompiledGuard> = Vec::new();
    let mut guard_errors: Vec<(u32, GuardError)> = Vec::new();
    for g in &policy.guards {
        match guard::compile(g, &policy.schema) {
            Ok(cg) => guards.push(cg),
            Err(e) => guard_errors.push((g.id, e)),
        }
    }

    // ---- (gate G44): the flat guard programs are a table, so they are declared, ----
    // ---- predicted, measured and capped like every other table in this loader. ----
    // `program_reserve_bytes` is computed from the **author** body's atom and literal counts
    // times the declared kind count — the same inputs the compiler sizes its tables from
    // `bytes_held` is the measured half, read off the live vectors' capacities. G44 asserts
    // pair is equal in raw bytes, which is what stops a future flattening from growing an
    // unaccounted interpreter.
    let program_reserve: usize = guards.iter().map(|g| g.program_reserve_bytes).sum();
    let program_held: usize = guards.iter().map(|g| g.bytes_held()).sum();
    rep.guard_program_reserve_bytes = program_reserve as u64;
    rep.guard_program_bytes_held = program_held as u64;
    if program_held > caps.max_guard_program_bytes {
        refusals.push(Refusal {
            rule_id: "<policy>".to_string(),
            kind: RefusalKind::GuardProgramBytes,
            measured: format!(
                "guard_program_bytes={program_held} B (predicted {program_reserve} B)"
            ),
            cap: format!("max_guard_program_bytes={} B", caps.max_guard_program_bytes),
            note: "the load-decided guard programs of this guard table exceed the declared \
                   ceiling; the policy is refused rather than the interpreter grown quietly"
                .to_string(),
            candidate_rewrites: Vec::new(),
        });
    }

    if policy.schema.n_kinds() > caps.max_event_kinds {
        refusals.push(Refusal {
            rule_id: "<policy>".to_string(),
            kind: RefusalKind::TooManyKinds,
            measured: format!(
                "event_kinds={} index_bytes={}",
                policy.schema.n_kinds(),
                policy.schema.kind_index_bytes()
            ),
            cap: format!("max_event_kinds={}", caps.max_event_kinds),
            note: "the schema's kind-name index is a table, so it is capped and published; the \
                   policy is refused rather than the index grown or some kinds made unreachable"
                .to_string(),
            candidate_rewrites: Vec::new(),
        });
    }

    if policy.rules.len() > caps.max_rules {
        refusals.push(Refusal {
            rule_id: "<policy>".to_string(),
            kind: RefusalKind::TooManyRules,
            measured: format!("rules={}", policy.rules.len()),
            cap: format!("MAX_RULES={}", caps.max_rules),
            note: "post-expansion rule count cap; rules are never dropped to fit".to_string(),
            candidate_rewrites: Vec::new(),
        });
    }

    // ** rule identity: two rules with one id are one claim to every caller.** Every route to
    // a rule goes through its id — `LoadedPolicy::rule(id)`, the ask path in `Monitor::decide`
    // (`rules.iter().position(|r| r.id == rule_id)`, and the same shape in `rebuild` / `sweep`),
    // and the `rule_id` field of every denial and uncertification. So the later rule is not
    // merely shadowed, it is unreachable: the engine answers the first match and the report shows
    // nothing. If the shadowed rule is a `forbid`, the enforced policy is weaker than the policy
    // text — a hidden false allow, which is the one failure this engine does not fail closed on,
    // and a hostile policy can construct it deliberately. `parse` refuses the authored shape with
    // the offending span; the AST can represent the collision, so `load` refuses it here too,
    // which is also the only layer that sees a policy built through the Rust builders.
    //
    // One refusal per colliding id, reported from the *first* declaration, naming every position
    // and both rules' mode and rendered tail: an operator has to be able to tell which two rules
    // collided without re-reading the policy.
    #[cfg(not(feature = "fault-duplicate-rule-id"))]
    for (first, r) in policy.rules.iter().enumerate() {
        // Reported once, from the first occurrence of the id.
        if policy.rules[..first].iter().any(|o| o.id == r.id) {
            continue;
        }
        let shadowed: Vec<usize> = policy
            .rules
            .iter()
            .enumerate()
            .skip(first + 1)
            .filter(|(_, o)| o.id == r.id)
            .map(|(k, _)| k)
            .collect();
        if shadowed.is_empty() {
            continue;
        }
        let declared = core::iter::once(first)
            .chain(shadowed.iter().copied())
            .map(|k| {
                let o = &policy.rules[k];
                format!(
                    "rules[{k}] {} `{}`",
                    o.mode.glyph(),
                    pattern::render(&o.tail)
                )
            })
            .collect::<Vec<_>>()
            .join("; ");
        refusals.push(Refusal {
            rule_id: crate::render::escape_control(&r.id),
            kind: RefusalKind::DuplicateRuleId,
            measured: format!(
                "id `{}` declared {} times: {}",
                crate::render::escape_control(&r.id),
                shadowed.len() + 1,
                declared
            ),
            cap: "rule ids: every id once (ask routing, `LoadedPolicy::rule(id)` and every \
                  denial are keyed by id)"
                .to_string(),
            note: "the later declaration is unreachable: an ask for this id resolves to the first \
                   match, and the report shows nothing. A shadowed `forbid` or `require` makes the \
                   policy the engine enforces weaker than the policy text, which is a false allow \
                   no counter reports. Give each rule its own id; `parse` refuses the same shape \
                   with the offending span, and this refusal is the layer that catches a policy \
                   assembled through the Rust builders."
                .to_string(),
            candidate_rewrites: Vec::new(),
        });
    }

    // ** one policy, one text table (class D1 — identity).** A policy's guard literals
    // are minted by a `TextIntern` the caller owns, and text identity is `(id, table)`. If a host
    // assembled one policy from two pools, every comparison it makes would be against a different
    // table's ids, and the ask side would have to refuse every decision — so `load` refuses the shape
    // instead. This is also the only place the policy's own table is settled: the ask side needs one
    // number to compare a store and a candidate against (`LoadedPolicy::text_table`), and recovering
    // it per ask would mean walking every literal.
    let mut literal_tables: Vec<(u32, usize)> = Vec::new();
    fn walk_literals(node: &crate::guard::GuardNode, seen: &mut Vec<(u32, usize)>) {
        match node {
            crate::guard::GuardNode::True | crate::guard::GuardNode::False => {}
            crate::guard::GuardNode::Atom(a) => {
                for o in [&a.lhs, &a.rhs] {
                    if let crate::guard::Operand::Lit(crate::value::Value::Text(s)) = o {
                        match seen.iter_mut().find(|(t, _)| *t == s.table()) {
                            Some((_, n)) => *n += 1,
                            None => seen.push((s.table(), 1)),
                        }
                    }
                }
            }
            crate::guard::GuardNode::And(a, b) | crate::guard::GuardNode::Or(a, b) => {
                walk_literals(a, seen);
                walk_literals(b, seen);
            }
            crate::guard::GuardNode::Not(a) => walk_literals(a, seen),
        }
    }
    for g in &policy.guards {
        walk_literals(&g.root, &mut literal_tables);
    }
    let literal_text_table: Option<u32> = match literal_tables.len() {
        0 => None,
        1 => Some(literal_tables[0].0),
        _ => {
            #[cfg(not(feature = "fault-symbol-table-ignored"))]
            refusals.push(Refusal {
                rule_id: "<policy>".to_string(),
                kind: RefusalKind::MixedLiteralTextTables,
                measured: format!(
                    "guard literals minted by {} text tables: {}",
                    literal_tables.len(),
                    literal_tables
                        .iter()
                        .map(|(t, n)| format!("table {t} ({n} literal(s))"))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                cap: "one text table per policy: every comparison this policy makes is against its \
                      own literals, and text identity is (id, table)"
                    .to_string(),
                note: "a policy whose own literals come from two tables cannot be answered at all: \
                       one guard's `==` compares one table's ids and another guard's compares a \
                       different table's, and the ask side would refuse every decision over them. \
                       Mint every literal in one `TextIntern` — the parser and the Rust builders both \
                       take a single pool for exactly this reason. A policy loaded against a store \
                       whose values came from a different table is the other half of this finding, \
                       and is reported at the ask (`UncertifiedWhy::TextTableIdentity`)."
                    .to_string(),
                candidate_rewrites: Vec::new(),
            });
            None
        }
    };

    let mut total_reserve: usize = 0usize;
    // The retention tick's two facts about this policy, accumulated in the walk that admits each
    // rule: the widest declared extent, and how many rules declare none. The extent is read from the
    // authored rule, not from the compiled routing plan - see `rule_time_extent`.
    let mut widest_extent: Option<i64> = None;
    let mut unwindowed_rules: usize = 0;
    // ** the running sum of the per-key state this load has actually armed, so
    // `Caps::max_key_state_bytes_total` can bound it. Rules are walked in load order, so which rule
    // keeps its directory is deterministic; the one that would cross the ceiling is unarmed.
    let mut armed_key_state_total: usize = 0usize;
    // ** the running sum of armed scan carriers, so `max_fallback_scan_bytes_total` can bound
    // what one load arms. Rules are walked in load order, so which rule keeps its tier is
    // deterministic and the loser is disclosed, not degraded.
    let mut armed_scan_total: usize = 0usize;
    // ** ((rule, kind) plans): the running price of the routing tables.** Predicted from the
    // authored declaration, held from the plan that was just built: the pair is the guard-program
    // pattern (gate G44's `predicted == held`), and the ceiling is compared against the held half.
    let mut kind_plan_predicted: usize = 0usize;
    let mut kind_plan_held: usize = 0usize;
    let mut kind_plans_built: usize = 0usize;
    let mut kind_plan_rules: usize = 0usize;
    // ** (feed-subset fanout): the per-event commit work this policy can demand, derived from
    // the declaration before any event is seen.** The fan-out half is the sum of the keyed rules'
    // route-bucket bounds (each one its own `key_cap`) plus one carrier per unpartitioned rule; the
    // step half prices each carrier at the rule's own compiled tail. `fanout_worst` keeps the rule
    // whose cap dominates, because the rewrite has to name a rule to be actionable.
    let mut commit_fanout_ceiling: usize = 0usize;
    let mut commit_fanout_keyed_rules: usize = 0usize;
    let mut commit_steps_ceiling: usize = 0usize;
    let mut fanout_worst: Option<FanoutWorst> = None;
    for rule in &policy.rules {
        match admit_rule(policy, rule, &guard_errors, caps, store_horizon, &mut rep) {
            Ok(mut cr) => {
                // (rule, kind) plans, priced in the unit they occupy. A refused rule contributes
                // nothing to either half, because a refused rule builds no plan.
                if cr.partition.is_some() {
                    kind_plan_rules += 1;
                    kind_plan_predicted =
                        kind_plan_predicted.saturating_add(kind_plan_reserve_of(policy, rule));
                    if let Some(p) = cr.partition.as_ref() {
                        kind_plan_held = kind_plan_held.saturating_add(p.kind_plan_bytes());
                        kind_plans_built = kind_plans_built.saturating_add(p.kind_plan_count());
                        // The route bucket of one accepted event in this rule can hold every bound
                        // key sharing the fed value, so its bound is the rule's own key cap.
                        let fold_bound = pattern::node_count(&rule.tail)
                            * crate::partition::COMMIT_FOLD_STEP_BOUND_PER_NODE;
                        commit_fanout_keyed_rules += 1;
                        // The bucket bound is the rule's own key cap, unless this is the mutation
                        // control that writes the bound as if routing were exact: then it is 1, and
                        // the published ceiling is a number the engine exceeds by the cap factor.
                        let bucket_bound = if FAULT_FEED_FANOUT_UNDERBOUND {
                            1
                        } else {
                            p.key_cap
                        };
                        commit_fanout_ceiling = commit_fanout_ceiling.saturating_add(bucket_bound);
                        let here = bucket_bound
                            .saturating_mul(fold_bound)
                            .saturating_add(crate::partition::COMMIT_EVENT_STEP_BOUND);
                        commit_steps_ceiling = commit_steps_ceiling.saturating_add(here);
                        if fanout_worst.as_ref().map_or(true, |w| here > w.share) {
                            fanout_worst = Some(FanoutWorst {
                                rule: rule.id.clone(),
                                key_cap: p.key_cap,
                                share: here,
                                fold_bound,
                            });
                        }
                    }
                } else {
                    // An unpartitioned rule folds one event into one carrier — the control half of
                    // the same arithmetic, and the reason the ceiling is not just `rules x key_cap`.
                    let fold_bound = pattern::node_count(&rule.tail)
                        * crate::partition::COMMIT_FOLD_STEP_BOUND_PER_NODE;
                    commit_fanout_ceiling = commit_fanout_ceiling.saturating_add(1);
                    let here =
                        fold_bound.saturating_add(crate::partition::COMMIT_EVENT_STEP_BOUND);
                    commit_steps_ceiling = commit_steps_ceiling.saturating_add(here);
                }
                // How far this rule may be cut away from, and whether it may be cut at all, decided
                // from the rule's own extent. Counted at the one site that admits a rule: a refused
                // rule is never counted, and an admitted one is never missed (gate:
                // `tests/fault_retention_defeated_by_shape`).
                match rule_time_extent(rule, &cr) {
                    Some(t) => widest_extent = Some(widest_extent.map_or(t, |w| w.max(t))),
                    None => unwindowed_rules += 1,
                }
                // The same number, published for the run report beside the tick's decline count.
                rep.rules_without_time_extent = unwindowed_rules as u64;
                //  (gate G54): size the per-key state directory from numbers the loader can
                // ** The store's own bound is the honest one (the `Store::with_pool_reserved`
                // idiom in `store.rs`): a distinct route needs a feed event inside the retained
                // store, so `min(store_horizon, caps.max_horizon)` entries is a bound stated before
                // any event is seen, not a number discovered when a new key arrives. Depth is
                // rule's declared fold quota, never the history.
                // The rate this rule is priced with: declared on the schema, else the rate
                // `Caps::derive_default_rate` derives (: on by default). Hoisted above the sizing
                // block because the disarm disclosure reports it too.
                let implied_rate = policy
                    .schema
                    .max_rate_per_unit()
                    .or(if caps.derive_default_rate { Some(1) } else { None });
                if let Some(p) = cr.partition.as_mut() {
                    p.dir_depth = cr.build_depth.unwrap_or(0);
                    p.dir_arity = p.max_route_arity();
                    // **The eligibility line, in one place.** A rule gets a state directory only
                    // when all four hold: routing is exact (`feed_determines_key` — an event's feed
                    // tuple *is* its route, so a per-route posting is a per-key posting); the rule
                    // has a declared fold quota (`build_depth = Some(d)`, so the newest `d`
                    // positions of a stream are the whole per-key minimum); every construct's
                    // per-key representation is bounded by its own declaration (`StateRepr:{
                    // Counter, Threshold, AnchorDelay, Slots(R)}` — the only unbounded one is `Nfa`,
                    // whose witness ring is horizon-sized, which is the term and is priced,
                    // never shrunk); and the posture is `Lazy` (under `OnCommit` the commit pass
                    // binds every route it sees up to the cap, so the residency table *is*
                    // directory). Everything else keeps the shipped behaviour exactly: a refusal, never
                    // a truncation — the law gate G24 pins.
                    let reprs_bounded = cr
                        .state_reprs
                        .iter()
                        .all(|s| !matches!(s, crate::pattern::StateRepr::Nfa));
                    // Speed first: in the time posture, size and price the directory by what
                    // decide can actually read - `min(max_rate x T, horizon)` - not by the whole store
                    // horizon. Pricing the directory by horizon is what disarms the fast path on a wide
                    // store: the shipped cap covers horizon 4,096, so at a store of 8,001 the armed
                    // posture that answers a never-seen key in 1.00 steps does not exist at all, and a
                    // never-seen key then costs several times a hot ask. A `within(T)` rule never reads below
                    // its floor, so it never needs slots for positions it cannot read.
                    //
                    // `entries` is a hash-table capacity (`dir_hash` / `dir_count` / `dir_ring` at stride
                    // `entries x depth`), not a position index, so shrinking it is a capacity decision
                    // not an indexing constraint. When no rate is implied (no declaration
                    // `derive_default_rate` off) the bound is unknowable and the rule keeps the horizon-pricing rule pricing
                    // a guessed capacity would disarm silently.
                    let dir_positions = match (rule.time_extent, implied_rate) {
                        (Some(t), Some(r)) => (r.saturating_mul(t))
                            .max(1)
                            .min(store_horizon as i64)
                            .min(caps.max_horizon as i64) as usize,
                        _ => store_horizon.min(caps.max_horizon),
                    };
                    p.dir_entries = if p.dir_depth > 0
                        && p.feed_determines_key
                        && reprs_bounded
                        && cr.key_materialization != KeyMaterialization::OnCommit
                        && store_horizon <= u32::MAX as usize
                    {
                        dir_positions
                    } else {
                        0
                    };
                }
                // What the rule asked the ceiling for, kept for the disarm disclosure: the ceiling
                // below zeroes `dir_entries` when it declines to arm.
                let wanted_dir_entries = cr.partition.as_ref().map_or(0, |p| p.dir_entries);
                // the cap governs *arming*, not admissibility.** A rule whose directory
                // would cost more than `max_key_state_bytes_per_rule` is left unarmed: no directory
                // is allocated (`Monitor::new` calls `with_key_state_dir(0, ..)`, which returns
                // before allocating, so the table holds `key_state_bytes == 0`), the published
                // reserve for it is 0 (`key_state_charge_of` reads `dir_entries`, which stays 0),
                // and every decision about a key the residency table could not hold is the refusal
                // the shipped build gave — `UncertifiedWhy::KeyCapExceeded`, with this rule's charge and the cap
                // appended to its note so the number is findable at the point of the refusal.
                // It is not a load refusal, because the ceiling on admissibility is the carrier
                // triplet and `max_keys_per_rule`; turning twelve files of already-admitted
                // policies into refusals to buy a louder number is an admissibility regression
                // (measured the charges: 218 KB to 29.9 GB).
                let key_state_charge = key_state_charge_of(&cr);
                // a second disarm cause — the policy-wide ceiling.** The per-rule cap says
                // what one rule may claim; this says what the load may arm in total. Rules are
                // considered in load order, so which rule keeps its directory is deterministic
                // reproducible, and the loser is disclosed rather than silent: it holds 0 bytes
                // its refusal note names the projected sum and the total. In the plan,
                // `dir_cap_bytes` carries **the binding number** (the per-rule cap for the first
                // cause, the projected total for this one) and `dir_total_cap_bytes` is non-zero
                // only for this cause, which is how `decide_keyed` picks the wording.
                //  the ceiling is chosen by the rule's posture, not by one
                // number.** A rule carrying `within(T)` is bound by
                // `max_key_state_bytes_per_timed_rule` (shipped default 196_608 B) widened to whatever
                // the per-rule ceiling names, so `Caps::default()` arms the fast path made
                // affordable — `min(max_rate x T, horizon)` positions, priced at the rate the schema
                // declares or the 1 / unit rate the monotone stamps bound. A rule with no time extent
                // reads only the per-rule ceiling (default 0), which is the posture measured
                // G54 pins, so the position / count / unwindowed postures and the G24 / G38 / G45 / G54 / G55 byte
                // pins are untouched. Naming either ceiling means what it always meant: a purchase.
                let cap_for_rule = if rule.time_extent.is_some() {
                    caps.max_key_state_bytes_per_timed_rule
                        .max(caps.max_key_state_bytes_per_rule)
                } else {
                    caps.max_key_state_bytes_per_rule
                };
                // Which ceiling bound it, in the words an operator greps for. The runtime refusal
                // note (partition's `KeyCapExceeded`) still names the per-rule field and its number;
                // the load-report entry names the posture ceiling that actually decided this.
                let cap_label = if rule.time_extent.is_some()
                    && caps.max_key_state_bytes_per_timed_rule >= caps.max_key_state_bytes_per_rule
                {
                    "max_key_state_bytes_per_timed_rule"
                } else {
                    "max_key_state_bytes_per_rule"
                };
                if key_state_charge > cap_for_rule {
                    if let Some(p) = cr.partition.as_mut() {
                        p.dir_entries = 0;
                        p.dir_charge_refused = key_state_charge;
                        p.dir_cap_bytes = cap_for_rule;
                    }
                    if let Some(t) = rule.time_extent {
                        rep.key_state_disarms.push(key_state_disarm(
                            &cr,
                            t,
                            implied_rate,
                            wanted_dir_entries,
                            key_state_charge,
                            cap_for_rule,
                            cap_for_rule,
                            key_state_charge,
                            cap_label,
                            KeyStateDisarmReason::PerRuleCap,
                        ));
                    }
                } else if key_state_charge > 0
                    && (armed_key_state_total + key_state_charge > caps.max_key_state_bytes_total)
                {
                    if let Some(p) = cr.partition.as_mut() {
                        p.dir_entries = 0;
                        p.dir_charge_refused = key_state_charge;
                        p.dir_cap_bytes = armed_key_state_total + key_state_charge;
                        p.dir_total_cap_bytes = caps.max_key_state_bytes_total;
                    }
                    if let Some(t) = rule.time_extent {
                        rep.key_state_disarms.push(key_state_disarm(
                            &cr,
                            t,
                            implied_rate,
                            wanted_dir_entries,
                            key_state_charge,
                            armed_key_state_total + key_state_charge,
                            caps.max_key_state_bytes_total.saturating_sub(armed_key_state_total),
                            armed_key_state_total + key_state_charge,
                            "max_key_state_bytes_total",
                            KeyStateDisarmReason::TotalCap,
                        ));
                    }
                } else {
                    armed_key_state_total += key_state_charge;
                }
                //  (tier F, gate G55): arm the exact-scan fallback.** One carrier per keyed
                // rule, priced from numbers the loader already has (`per_key_reserve`, the key
                // arity), and armed **by default** — this is the tier that makes an over-cap key
                // verdict instead of an `Uncertified` for every posture, at a cost of O(retained)
                // steps rather than O(1). A rule whose carrier is too wide for the declared byte cap
                // is unarmed (never a load refusal) and keeps the shipped `KeyCapExceeded` with the price
                // named, exactly as the caps do.
                if let Some(p) = cr.partition.as_mut() {
                    let scan_charge =
                        crate::partition::scan_charge_of(p.per_key_reserve, p.keys.len());
                    p.scan_charge = scan_charge;
                    p.scan_steps_bound = if caps.max_fallback_scan_steps_per_rule > 0 {
                        caps.max_fallback_scan_steps_per_rule
                            .min(2usize.saturating_mul(store_horizon))
                    } else {
                        2usize.saturating_mul(store_horizon)
                    };
                    if scan_charge > caps.max_fallback_scan_bytes_per_rule {
                        p.scan_charge_refused = scan_charge;
                        p.scan_cap_bytes = caps.max_fallback_scan_bytes_per_rule;
                    } else if armed_scan_total + scan_charge > caps.max_fallback_scan_bytes_total {
                        p.scan_charge_refused = scan_charge;
                        p.scan_cap_bytes = armed_scan_total + scan_charge;
                        p.scan_total_cap_bytes = caps.max_fallback_scan_bytes_total;
                    } else {
                        armed_scan_total += scan_charge;
                        p.scan_armed = 1;
                    }
                }
                let r = cr.state_reserve;
                // the policy-wide cap is checked against carriers **plus** the declared
                // eager key-table ceiling, while `state_bytes_predicted` stays the carrier
                // reserve alone (the triplet `predicted == measured == held` is an equality
                // about carrier state, and eager mode does not change it — every key carrier is
                // allocated at load either way). The eager ceiling travels beside it as
                // `key_table_reserve_bytes`.
                let eager = eager_charge_of(&cr);
                if total_reserve + r + eager > caps.max_state_bytes_total {
                    refusals.push(Refusal {
                        rule_id: crate::render::escape_control(&rule.id),
                        kind: RefusalKind::StateBytesTotal,
                        measured: format!(
                            "reserve={r} B (+ eager key-table {eager} B), running_total={}",
                            total_reserve + r + eager
                        ),
                        cap: format!("MAX_STATE_BYTES_TOTAL={} B", caps.max_state_bytes_total),
                        note: "policy-wide maintained-state cap; the rule is refused, the \
                              others are not degraded"
                            .to_string(),
                        candidate_rewrites: Vec::new(),
                    });
                    continue;
                }
                total_reserve += r;
                loaded_rules.push(cr);
            }
            Err(r) => {
                refusals.push(r);
                rep.refusals += 1;
            }
        }
    }

    // (policy-wide key totals): the per-rule key caps bound one table; these
    // bound the **policy**. A keyed rule's reachable key count is `min(its declared cap, the count
    // holds at its tuple shape)` — the same arithmetic G50 made a load refusal — so the sum is the
    // widest key population this load can reach, and the content total prices that population at the
    // ceiling the bind funnel refuses at rather than at a slot. Refusing here is the point: the
    // alternative is the adversarial shape (64 keyed rules x 4 096 keys of 4 KiB coordinates =
    // 1 073 741 824 B held, every gate green).
    let mut keys_total_predicted: usize = 0usize;
    let mut key_bytes_total_predicted: usize = 0usize;
    let mut keyed_rules: usize = 0usize;
    for cr in loaded_rules.iter() {
        let Some(p) = cr.partition.as_ref() else { continue };
        keyed_rules += 1;
        let tuple_bytes = (p.max_route_arity() + p.keys.len()) * crate::partition::VALUE_BYTES;
        let by_route_copy = if tuple_bytes == 0 {
            usize::MAX
        } else {
            caps.max_route_copy_bytes / tuple_bytes
        };
        let keys = p.key_cap.min(by_route_copy);
        keys_total_predicted = keys_total_predicted.saturating_add(keys);
        key_bytes_total_predicted =
            key_bytes_total_predicted.saturating_add(keys.saturating_mul(caps.max_key_bytes));
    }
    // ** ((rule, kind) plans): publish the pair, then refuse the grid the cap cannot pay.**
    // Published before the check, so a refused load still reports what its plans cost: the gate
    // reads these numbers off a refused load's report as well as an accepted one.
    rep.kind_plan_rules = kind_plan_rules as u64;
    rep.kind_plans_built = kind_plans_built as u64;
    rep.kind_plan_bytes_predicted = kind_plan_predicted as u64;
    rep.kind_plan_bytes_held = kind_plan_held as u64;
    rep.max_kind_plan_bytes = caps.max_kind_plan_bytes as u64;
    if FAULT_KIND_PLAN_UNCOUNTED {
        // The mutation control for `tests/fault_kind_plan_uncounted`, and the finding in its
        // original form: the routing tables are neither measured nor capped, so a 128 x 1 024 grid
        // loads at 23.7 MB with every published number under 130 KB. Only the disclosure and the
        // refusal are removed - the plans are still built, because nothing here can refuse a shape
        // it has already decided to keep.
        rep.kind_plan_bytes_predicted = 0;
        rep.kind_plan_bytes_held = 0;
        rep.kind_plans_built = 0;
        rep.kind_plan_rules = 0;
    } else if kind_plan_held > caps.max_kind_plan_bytes {
        let slot_array = kind_plan_rules * policy.schema.kinds().len() * crate::partition::KIND_PLAN_SLOT_BYTES;
        refusals.push(Refusal {
            rule_id: "<policy>".to_string(),
            kind: RefusalKind::KindPlanBytes,
            measured: format!(
                "kind_plan_bytes={kind_plan_held} B (predicted {kind_plan_predicted} B) over \
                 {kind_plan_rules} keyed rules and {kind_plans_built} routing plans; the slot \
                 arrays alone are {slot_array} B ({} kinds x {} B a slot, once per keyed rule)",
                policy.schema.kinds().len(),
                crate::partition::KIND_PLAN_SLOT_BYTES,
            ),
            cap: format!("max_kind_plan_bytes={} B", caps.max_kind_plan_bytes),
            note: "a partitioned rule carries one routing plan slot per **declared kind**, so the \
                   routing tables cost rules x kinds and no other cap prices that product: \
                   max_event_kinds bounds the kind index, max_guard_program_bytes bounds the guard \
                   programs, max_state_bytes bounds carrier state, and this table sat outside all \
                   three (the shape this refusal exists for: 128 keyed rules over a 1 024-kind \
                   schema = 23.7 MB at load, 9.6 ms, with every other published number under \
                   130 KB). Refused at load rather than built and then noticed: the plans are \
                   load-frozen, so any later refusal would leave a policy half-loaded"
                .to_string(),
            candidate_rewrites: vec![format!(
                "max_kind_plan_bytes = {kind_plan_held} B (the total this load needs), or cut the \
                 product: this load is {kind_plan_rules} keyed rules x {} kinds",
                policy.schema.kinds().len()
            )],
        });
    }

    rep.keys_total_predicted = keys_total_predicted as u64;
    // ** (feed-subset fanout): publish the declared per-event bound, then refuse the policies whose
    // declaration cannot meet it.** Published before the check, so a refused load still reports what
    // its rules cost. The bound is not a measurement of some events: it is what the declaration
    // licenses, and the runtime counter `Report::commit_fanout_work_max` is graded against it.
    rep.commit_fanout_ceiling = commit_fanout_ceiling as u64;
    rep.commit_fanout_keyed_rules = commit_fanout_keyed_rules as u64;
    rep.commit_steps_ceiling_per_event = commit_steps_ceiling as u64;
    rep.max_commit_steps_per_event = caps.max_commit_steps_per_event as u64;
    let (fanout_ceiling_pub, fanout_keyed_pub, fanout_steps_ceiling_pub, fanout_budget_pub) =
        if FAULT_FEED_FANOUT_UNBOUND {
            // The policy itself stops carrying the bound, not just the load report: `Monitor::commit`
            // publishes these numbers from the `LoadedPolicy` on every call, so a control that only
            // zeroed the load report would still show a bound in every run report — a half-removed
            // mutant is a mutant that lies about its own coverage.
            (0usize, 0usize, 0usize, usize::MAX)
        } else {
            (
                commit_fanout_ceiling,
                commit_fanout_keyed_rules,
                commit_steps_ceiling,
                caps.max_commit_steps_per_event,
            )
        };
    if FAULT_FEED_FANOUT_UNBOUND {
        // The mutation control for `tests/fault_feed_fanout`: the per-event bound stops being
        // derived, published and enforced. Nothing about a route, a carrier or a verdict moves — the
        // fan-out still happens, into exactly the same buckets — which is what makes the gate a
        // measurement of the bound rather than of the answer.
        rep.commit_fanout_ceiling = 0;
        rep.commit_fanout_keyed_rules = 0;
        rep.commit_steps_ceiling_per_event = 0;
        rep.max_commit_steps_per_event = 0;
    } else if commit_steps_ceiling > caps.max_commit_steps_per_event {
        let worst = fanout_worst.unwrap_or(FanoutWorst {
            rule: "<policy>".to_string(),
            key_cap: caps.max_keys_per_rule,
            share: commit_steps_ceiling,
            fold_bound: crate::partition::COMMIT_FOLD_STEP_BOUND_PER_NODE,
        });
        // What the dominating rule's cap would have to come down to for this load to fit, holding
        // every other rule's contribution fixed - arithmetic the operator can check, not prose.
        let others = commit_steps_ceiling.saturating_sub(worst.share);
        let room = caps
            .max_commit_steps_per_event
            .saturating_sub(others)
            .saturating_sub(crate::partition::COMMIT_EVENT_STEP_BOUND);
        let fits_cap = room / worst.fold_bound.max(1);
        refusals.push(Refusal {
            rule_id: crate::render::escape_control(&worst.rule),
            kind: RefusalKind::CommitFanout,
            measured: {
                let (worst_rule, worst_cap, share, fold) =
                    (worst.rule.as_str(), worst.key_cap, worst.share, worst.fold_bound);
                format!(
                    "commit_steps_per_event<={share} derived for {commit_fanout_keyed_rules} keyed \
                     rules; one accepted event may fold into at most {commit_fanout_ceiling} \
                     carriers ({worst_cap} of them `{worst_rule}`'s own key cap, the rest one \
                     carrier per unpartitioned rule); `{worst_rule}` alone accounts for {share} = \
                     {worst_cap} carriers x {fold} steps a fold of its tail may charge, plus \
                     {over} steps of per-event overhead",
                    over = crate::partition::COMMIT_EVENT_STEP_BOUND,
                )
            },
            cap: format!(
                "max_commit_steps_per_event={} steps per accepted event",
                caps.max_commit_steps_per_event
            ),
            note: "a kind that feeds only a subset of a rule's partition coordinates routes on a \
                   partial tuple - the unfed coordinate is NO_COORD and matches anything - so one \
                   accepted event is folded into every bound key sharing the value it does feed. \
                   That is bounded work (the bound is the rule's own key cap: a key the cap refused \
                   cannot sit in a bucket and be folded), but nothing compared it to a number the \
                   caller chose: `commit_steps` was a tally, and `commit_steps / events` is an \
                   average over a stream that may feed one value the whole way. Measured: \
                   one keyed rule over a 1 024-key cap charges 2 steps/event at 1 bound key, 17 at \
                   16, 257 at 256, 1 025 at 1 024 (0.11 -> 14.8 us/event), and 16 such rules \
                   measured 15 875 steps/event. Refused at load, not per event: the caps are \
                   declared here, and a run-time refusal would be a verdict on a policy the caller \
                   already accepted"
                .to_string(),
            candidate_rewrites: vec![
                format!(
                    "max_keys_per_rule = {fits_cap} for `{}`: {room} steps of room are left for it \
                     once the other rules' {others} are charged, and its folds cost {} each",
                    worst.rule, worst.fold_bound
                ),
                "feed every partition coordinate from the kind, so the route is exact and one \
                 accepted event folds one carrier: this rule partitions by coordinates its kinds do \
                 not all feed, and that subset is the product being charged"
                    .to_string(),
                format!(
                    "max_commit_steps_per_event = {commit_steps_ceiling} (the bound this declaration \
                     implies) - at the ~14 ns a fold-charged step measures at a 1 024-key bucket, \
                     ~{:.2} ms of commit work per accepted event",
                    commit_steps_ceiling as f64 * 14.0 / 1e6
                ),
            ],
        });
    }
    // One policy, one probe seed, published — with the disclosure of whether it is
    // the public constant. The disclosure is the load's own answer to "is keyed hashing protecting
    // me here?": at the default it is not, and the chain ceiling named beside it is what refuses.
    let hash_seed = caps.hash_seed.unwrap_or(crate::value::DEFAULT_HASH_SEED);
    rep.hash_seed = hash_seed;
    rep.hash_seed_is_default = if hash_seed == crate::value::DEFAULT_HASH_SEED { 1 } else { 0 };
    rep.max_probe_chain = caps.max_probe_chain as u64;
    rep.kind_probe_chain_max = policy.schema.kind_probe_chain_max() as u64;
    if policy.schema.hash_seed() != hash_seed {
        refusals.push(Refusal {
            rule_id: "<policy>".to_string(),
            kind: RefusalKind::SchemaSeedMismatch,
            measured: format!(
                "schema kind index built with seed {:#018x}; Caps::hash_seed declares {:#018x}",
                policy.schema.hash_seed(),
                hash_seed
            ),
            cap: "one policy, one probe seed".to_string(),
            note: "kind names are hashed at `Schema::add_kind`, before any `Caps` exist, so a policy \
                   whose tables and kind index hash with different seeds is two policies: the report \
                   would publish one seed while two indexes used two. Build the schema with \
                   `Schema::with_hash_seed(seed)`, or leave `Caps::hash_seed` unset for the public \
                   default (in which case `Report::hash_seed_is_default = 1` says the keyed hashing \
                   is not protection, and `Caps::max_probe_chain` is what refuses)".to_string(),
            candidate_rewrites: vec![format!("Schema::with_hash_seed({:#018x})", hash_seed)],
        });
    }
    rep.key_bytes_total_predicted = key_bytes_total_predicted as u64;
    rep.keyed_rules = keyed_rules as u64;
    if keys_total_predicted > caps.max_keys_total {
        refusals.push(Refusal {
            rule_id: "<policy>".to_string(),
            kind: RefusalKind::KeysTotalExceeded,
            measured: format!(
                "keys_total = {keys_total_predicted} live keys across {keyed_rules} keyed rules (a \
                 rule's reachable count is its declared key cap bounded by what MAX_ROUTE_COPY_BYTES \
                 = {} B holds at that rule's tuple shape)",
                caps.max_route_copy_bytes
            ),
            cap: format!("MAX_KEYS_TOTAL = {} keys", caps.max_keys_total),
            note: "the per-rule caps bound one table; this bounds the policy. Keyed rules multiply a \
                   per-rule number into a policy-wide one, and before this ceiling nothing named that \
                   product: MAX_RULES x MAX_KEYS_PER_RULE was the widest population a load could \
                   reach and it was compared to nothing"
                .to_string(),
            candidate_rewrites: vec![format!(
                "MAX_KEYS_TOTAL = {keys_total_predicted} keys (the total this load needs)"
            )],
        });
    }
    if key_bytes_total_predicted > caps.max_key_bytes_total {
        refusals.push(Refusal {
            rule_id: "<policy>".to_string(),
            kind: RefusalKind::KeyBytesTotalExceeded,
            measured: format!(
                "key_bytes_total = {key_bytes_total_predicted} B of key-table content across \
                 {keyed_rules} keyed rules ({keys_total_predicted} keys priced at MAX_KEY_BYTES = \
                 {} B each)",
                caps.max_key_bytes
            ),
            cap: format!("MAX_KEY_BYTES_TOTAL = {} B", caps.max_key_bytes_total),
            note: "the content-priced twin of the key total: the slot price (keys x arity x 32 B) \
                   priced the tuple block and no text, so a policy at its declared caps could hold a \
                   multiple of what it was charged, unbounded in the coordinate length. Refused at \
                   load, so a population whose content no ceiling covered cannot reach run time"
                .to_string(),
            candidate_rewrites: vec![format!(
                "MAX_KEY_BYTES_TOTAL = {key_bytes_total_predicted} B (the total this load needs)"
            )],
        });
    }

    rep.state_bytes_predicted = total_reserve as u64;
    rep.max_witness_queue_bytes = caps.max_witness_queue_bytes;
    // the mode itself is a published level (1 = keys materialize at commit), and so is
    // ceiling its key tables may reach. Neither is part of the carrier triplet above, by design
    // a key table's bytes depend on the interned values a run actually carries, so the ceiling is
    // declared and the holding is measured (`key_table_bytes`), and G37 asserts the measured
    // number never exceeds the declared one.
    rep.key_materialization_on_commit = if caps.key_materialization == KeyMaterialization::OnCommit
    {
        1
    } else {
        0
    };
    rep.key_table_reserve_bytes = loaded_rules.iter().map(|r| eager_charge_of(r) as u64).sum();
    //  (gate G54):** the per-key state a rule keeps, priced where it is knowable
    // published as what was *paid*: a rule the byte cap left unarmed contributes 0 here, because
    // `key_state_charge_of` reads `dir_entries` and that stays 0. Held bytes sit inside the total by
    // construction: `PartitionTable::key_state_bytes` measures the same terms from live capacities,
    // and they are terms of `key_table_bytes`.
    rep.key_state_reserve_bytes = loaded_rules
        .iter()
        .map(|r| key_state_charge_of(r) as u64)
        .sum();
    // The eligibility line as a number: how many of the admitted rules were armed with one.
    rep.key_state_rules = loaded_rules
        .iter()
        .filter(|r| {
            r.partition
                .as_ref()
                .map(|p| p.dir_entries > 0)
                .unwrap_or(false)
        })
        .count() as u64;
    // …and how many passed the eligibility line but were **left unarmed by the byte cap**. They are
    // admitted, they allocate nothing for the directory, and their over-cap refusals say so.
    rep.key_state_disarmed_rules = loaded_rules
        .iter()
        .filter(|r| {
            r.partition
                .as_ref()
                .map(|p| p.dir_charge_refused > 0)
                .unwrap_or(false)
        })
        .count() as u64;
    //  splits the disarm count by cause, because the two remedies differ: the first asks for
    // bigger per-rule ceiling, the second says the policy as a whole already opted into as much
    // per-key state as `max_key_state_bytes_total` allows.
    rep.key_state_total_disarmed_rules = loaded_rules
        .iter()
        .filter(|r| {
            r.partition
                .as_ref()
                .map(|p| p.dir_total_cap_bytes > 0)
                .unwrap_or(false)
        })
        .count() as u64;
    //  (tier F, gate G55): the exact-scan fallback as published numbers.** The reserve is what
    // was paid (`scan_tier_charge_of` reads `scan_armed`), the armed / disarmed counts name how many
    // keyed rules can answer an over-cap key at all, and the worst-case step figure is printed at
    // load so an operator learns the price of the guarantee before hitting a refusal rather than
    // after. `fallback_scan_charge_refused` is the widest carrier the cap would not pay, so
    // refusal note can name the number to raise.
    rep.fallback_scan_reserve_bytes = loaded_rules
        .iter()
        .map(|r| scan_tier_charge_of(r) as u64)
        .sum();
    rep.fallback_rules_armed = loaded_rules
        .iter()
        .filter(|r| r.partition.as_ref().map(|p| p.scan_armed > 0).unwrap_or(false))
        .count() as u64;
    rep.fallback_rules_disarmed = loaded_rules
        .iter()
        .filter(|r| {
            r.partition
                .as_ref()
                .map(|p| p.scan_charge_refused > 0)
                .unwrap_or(false)
        })
        .count() as u64;
    rep.fallback_scan_charge_refused = loaded_rules
        .iter()
        .filter_map(|r| r.partition.as_ref().map(|p| p.scan_charge_refused as u64))
        .max()
        .unwrap_or(0);
    rep.fallback_scan_worst_case_steps = loaded_rules
        .iter()
        .filter_map(|r| r.partition.as_ref().map(|p| p.scan_steps_bound as u64))
        .max()
        .unwrap_or(0);
    rep.window_repr_aggregate = if caps.window_repr == crate::pattern::WindowRepr::Aggregate {
        1
    } else {
        0
    };
    rep.max_summary_slots_per_key = caps.max_summary_slots_per_key;
    rep.summary_slots_held = loaded_rules
        .iter()
        .map(|r| {
            let one = r.summary_slots as u64;
            match &r.partition {
                Some(p) => one.saturating_mul(p.key_cap as u64),
                None => one,
            }
        })
        .sum();
    rep.aggregate_carriers = loaded_rules
        .iter()
        .map(|r| {
            let one = r
                .state_reprs
                .iter()
                .filter(|s| s.window_independent())
                .count() as u64;
            let keys = match &r.partition {
                Some(p) => p.key_cap as u64,
                None => 1,
            };
            one.saturating_mul(keys)
        })
        .sum();
    rep.ring_carriers = loaded_rules
        .iter()
        .map(|r| {
            let one = r
                .state_reprs
                .iter()
                .filter(|s| !s.window_independent())
                .count() as u64;
            let keys = match &r.partition {
                Some(p) => p.key_cap as u64,
                None => 1,
            };
            one.saturating_mul(keys)
        })
        .sum();
    rep.witness_queue_bytes = loaded_rules
        .iter()
        .map(|r| {
            // The queue half of the same reserve, published as its own counter so
            // witness queue is a number a gate can assert against rather than a term buried
            // `state_bytes_measured` (G35 asserts it under the cap, and that it is exactly
            // difference between the keyed and unkeyed reserve of a windowed rule).
            let slots = state::witness_queue_slots(caps.max_witness_queue_bytes);
            let one =
                state::witness_queue_bytes_total(&r.tail, r.partition.is_some(), slots) as u64;
            match &r.partition {
                Some(p) => one.saturating_mul(p.key_cap as u64),
                None => one,
            }
        })
        .sum();
    rep.state_bytes_measured = loaded_rules
        .iter()
        .map(|r| {
            // Measure the carrier **in the shape the monitor will allocate**: a partitioned
            // rule holds one keyed carrier per key cap (`Monitor::new` allocates exactly that
            // many), and a keyed carrier differs from a whole-store one in more than the ring
            // arithmetic since the change — it carries no witness-position queue, because a keyed
            // ring is key-local and names no store position. `reserve_state_bytes_keyed` makes
            // the same distinction, so the two numbers are the same machine read twice.
            let one = state::build_state_bounded(
                &r.tail,
                store_horizon,
                r.partition.is_some(),
                state::witness_queue_slots(caps.max_witness_queue_bytes),
                caps.window_repr,
                // Read the posture off the plan the loader built, exactly as the monitor does, so
                // this measurement cannot price a shape the monitor will not allocate.
                r.partition
                    .as_ref()
                    .map(|p| crate::pattern::position_tags_armed(p.key_window))
                    .unwrap_or(false),
            )
            .bytes_measured() as u64;
            // A partitioned rule holds one carrier per key cap and `Monitor::new`
            // allocates exactly that many, so prediction and measurement carry the same
            // key factor (G25 keeps the ratio at 1.000).
            match &r.partition {
                Some(p) => one.saturating_mul(p.key_cap as u64),
                None => one,
            }
        })
        .sum();

    LoadOutcome {
        loaded: LoadedPolicy {
            rules: loaded_rules,
            guards,
            schema: policy.schema.clone(),
            store_horizon,
            evidence_floor_events: evidence_floor,
            max_denial_payload_bytes: caps.max_denial_payload_bytes,
            max_replay_arena_bytes: caps.max_replay_arena_bytes,
            max_route_copy_bytes: caps.max_route_copy_bytes,
            max_key_table_bytes: caps.max_key_table_bytes,
            max_key_bytes: caps.max_key_bytes,
            hash_seed,
            max_probe_chain: caps.max_probe_chain,
            max_value_bytes: caps.max_value_bytes,
            max_witness_queue_bytes: caps.max_witness_queue_bytes,
            key_materialization: caps.key_materialization,
            window_repr: caps.window_repr,
            max_summary_slots_per_key: caps.max_summary_slots_per_key,
            max_commit_steps_per_event: fanout_budget_pub,
            commit_fanout_ceiling: fanout_ceiling_pub,
            commit_fanout_keyed_rules: fanout_keyed_pub,
            commit_steps_ceiling_per_event: fanout_steps_ceiling_pub,
            widest_time_extent: widest_extent,
            rules_without_time_extent: unwindowed_rules,
            text_table: literal_text_table,
            warnings: Vec::new(),
        },
        refusals,
        report: rep,
    }
}

/// The declared eager key-table ceiling of one admitted rule: `state
/// reserve_eager_key_table_bytes` applied to the same numbers `admit_rule` charged it with, so
/// the per-rule charge and the policy-wide sum cannot drift.
/// **G50's mutation control (`fault-declared-capacity`): the loader prices only the *transient*
/// half of `Caps::max_route_copy_bytes` — the earlier shape — while `partition::CopyLedger::take`
/// keeps enforcing the **retained** half at every bind.** The loader then validates a declared
/// `max_keys_per_rule` the tables cannot hold, and the runtime discovers the difference
/// (`keys_over_cap`, `route_copy_refused`, `UncertifiedWhy::KeyCapExceeded`). Verdicts, witnesses
/// the published ceilings are unchanged; only the refusal disappears, which is what makes G50's red
/// a measurement of the refusal rather than of a verdict. `default = []`;
#[cfg(feature = "fault-declared-capacity")]
const FAULT_DECLARED_CAPACITY: bool = true;
#[cfg(not(feature = "fault-declared-capacity"))]
const FAULT_DECLARED_CAPACITY: bool = false;

/// (gate `fault_key_content_uncapped`): the load-time coherence check between a
/// keyed rule's reachable key population and `Caps::max_key_table_bytes` is removed, restoring the
/// shape where the two numbers could contradict each other and only the runtime noticed.
#[cfg(feature = "fault-key-table-coherence-unchecked")]
const FAULT_KEY_TABLE_COHERENCE_UNCHECKED: bool = true;
#[cfg(not(feature = "fault-key-table-coherence-unchecked"))]
const FAULT_KEY_TABLE_COHERENCE_UNCHECKED: bool = false;

///  (gate G50): the key ceiling a partitioned rule can actually honour, derived at load
/// the same numbers the runtime enforces.**
///
/// The defect this closes: `admit` priced a declared `max_keys_per_rule` against the carrier
/// reserve (`per_key_reserve x keys`) and the eager key-table charge, and priced
/// `Caps::max_route_copy_bytes` only against the **transient** tuple demand of one carrier build.
/// `CopyLedger::take` enforces the **retained** half at every bind, so the runtime stopped binding
/// keys at `max_route_copy_bytes / ((feed arity + key arity) x VALUE_BYTES)` — **16 384** keys at
/// the 1 MiB default with one feed and one key coordinate — while the loader had validated
/// 65 649: `keys_materialized_eagerly = 16 384`,
/// `keys_over_cap = 49 217`, `uncertified_key_cap = 32`). Every term here is arithmetic one
/// those two enforcement sites already performs, so the loader cannot know a number the tables
/// disagree with.
#[derive(Clone, Copy, Debug)]
pub struct KeyCapacity {
    /// What the caller declared (`Caps::max_keys_per_rule`).
    pub declared: usize,
    /// Largest key count `Caps::max_route_copy_bytes` can hold once the tuples the tables **keep**
    /// are counted (`partition::route_copy_reserve_bytes`, the exact worst case `CopyLedger`
    /// charges: one coordinate tuple per bound key plus one route tuple per distinct route).
    pub by_route_copy: usize,
    /// Largest key count `Caps::max_state_bytes_per_rule` can hold — carriers plus the eager
    /// key-table charge, the same predicate the per-rule `TooManyKeys` refusal uses.
    pub by_state_bytes: usize,
    /// The ceiling the engine will honour: `min(declared, by_route_copy, by_state_bytes)`.
    pub effective: usize,
    /// Retained route / coordinate tuple bytes at the **declared** key count (raw bytes).
    pub retained_route_copy_bytes: usize,
    /// The term that binds, for the refusal text and the class table.
    pub binding: &'static str,
}

/// Derive [`KeyCapacity`] for one partitioned rule. `per_key_reserve` is the carrier reserve
/// loader already charged, `key_arity` / `feed_arity` the declared coordinates, `eager` whether
/// `KeyMaterialization::OnCommit` is in play (the posture that adds the key-table charge).
pub fn key_capacity(
    declared: usize,
    per_key_reserve: usize,
    key_arity: usize,
    feed_arity: usize,
    eager: bool,
    caps: &Caps,
) -> KeyCapacity {
    let tuple_bytes = (feed_arity + key_arity) * crate::partition::VALUE_BYTES;
    let by_route_copy = if tuple_bytes == 0 {
        declared
    } else {
        caps.max_route_copy_bytes / tuple_bytes
    };
    // The same predicate as the per-rule state refusal, so `by_state_bytes` cannot drift from
    // number that refusal prints.
    let fits = |k: usize| -> bool {
        let reserve = k.saturating_mul(per_key_reserve);
        let charge = if eager {
            state::reserve_eager_key_table_bytes(k, key_arity)
        } else {
            0
        };
        reserve.saturating_add(charge) <= caps.max_state_bytes_per_rule
    };
    // Monotone in `k`, so a bounded probe-then-bisect finds the exact maximum; there is no closed
    // form because the eager charge contains the route index's power-of-two term.
    let mut hi = declared.max(1);
    let mut probes = 0usize;
    while fits(hi) && probes < 64 && hi < (1usize << 40) {
        hi *= 2;
        probes += 1;
    }
    let mut lo = 0usize;
    while lo + 1 < hi {
        let mid = lo + (hi - lo) / 2;
        if fits(mid) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    let by_state_bytes = lo;
    let effective = declared.min(by_route_copy).min(by_state_bytes);
    let binding = if by_route_copy < declared && by_route_copy <= by_state_bytes {
        "max_route_copy_bytes (the route/coordinate tuples the tables retain)"
    } else if by_state_bytes < declared {
        "max_state_bytes_per_rule (carriers plus the eager key-table charge)"
    } else {
        "max_keys_per_rule (the declared cap is the binding one)"
    };
    KeyCapacity {
        retained_route_copy_bytes: declared.saturating_mul(tuple_bytes),
        declared,
        by_route_copy,
        by_state_bytes,
        effective,
        binding,
    }
}

///  (gate G54): the declared per-key state reserve of one admitted rule.** Three terms, each
/// the same arithmetic another site already performs: the key table's own structure at the declared
/// cap (`state::reserve_eager_key_table_bytes`, which `Monitor::new` allocates in **both**
/// materialization postures — the residency carriers, the route and slot indexes, the level state),
/// the state directory (`partition::key_state_dir_bytes`, armed only when `dir_entries > 0`), and one
/// scratch carrier at the `per_key_reserve` the residency carriers were charged with. Deliberately
/// separate from [`eager_charge_of`], which keeps its meaning (the **eager residency** ceiling,
/// 0 for a lazy load, as gates G36 and G37 pin).
fn key_state_charge_of(cr: &CompiledRule) -> usize {
    match &cr.partition {
        Some(p) if p.dir_entries > 0 => key_state_charge_at(cr, p.dir_entries),
        _ => 0,
    }
}

/// [`key_state_charge_of`] for a **hypothetical** directory capacity, so a disarm can name
/// capacity its ceiling does afford without allocating one. Same three terms, read off the same
/// declarations (`dir_depth` / `dir_arity` survive the zeroing that `dir_entries` gets).
fn key_state_charge_at(cr: &CompiledRule, entries: usize) -> usize {
    match &cr.partition {
        Some(p) if entries > 0 => {
            state::reserve_eager_key_table_bytes(p.key_cap, p.keys.len())
                + crate::partition::key_state_dir_bytes(entries, p.dir_depth, p.dir_arity)
                + p.per_key_reserve
        }
        _ => 0,
    }
}

/// The largest directory capacity this rule fits under `cap_bytes`, by bisection on
/// [`key_state_charge_at`] (monotone in `entries`). `0` means the ceiling does not afford
/// directory for this rule at all — the key table and scratch carrier alone are over it.
fn dir_capacity_that_fits(cr: &CompiledRule, cap_bytes: usize) -> usize {
    let mut lo = 0usize;
    let mut hi = cap_bytes.saturating_add(1);
    while lo + 1 < hi {
        let mid = lo + (hi - lo) / 2;
        if key_state_charge_at(cr, mid) <= cap_bytes {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}

///  (gate G62): the typed explanation for a `within(T)` rule the byte ceilings left unarmed.**
/// No silent slow path: the reason, the bytes the posture needed, and the `max_rate` that would have
/// armed it — computed from the charge the load just made, so the recommendation is the same
/// arithmetic that bound the decision. When no positive rate fits (`within(T)` already needs more
/// positions than the ceiling affords at 1 per unit), the entry says so and names the two remedies
/// that do exist: a narrower window, or the ceiling this window needs.
fn key_state_disarm(
    cr: &CompiledRule,
    time_extent: i64,
    implied_rate: Option<i64>,
    dir_entries_needed: usize,
    charge_bytes_needed: usize,
    cap_bytes: usize,
    budget_bytes: usize,
    raise_to_bytes: usize,
    cap_label: &str,
    reason: KeyStateDisarmReason,
) -> KeyStateDisarm {
    let rate = implied_rate.unwrap_or(1).max(1);
    // The capacity and the rate are computed against what this rule may STILL claim - its own ceiling
    // for the first cause, what `max_key_state_bytes_total` leaves after the rules already armed for
    // the second - while `cap_bytes` stays the number that bound the decision (the earlier disclosure).
    let fits = dir_capacity_that_fits(cr, budget_bytes);
    let max_rate_to_arm = if time_extent > 0 {
        Some((fits / time_extent.max(1) as usize).min(i64::MAX as usize) as i64)
    } else {
        Some(0)
    };
    let which = match reason {
        KeyStateDisarmReason::TotalCap => "max_key_state_bytes_total",
        KeyStateDisarmReason::PerRuleCap => cap_label,
    };
    let remedy = match max_rate_to_arm {
        Some(n) if n >= 1 => format!(
            "declare max_rate <= {n}/unit to arm it, or raise {which} to {raise_to_bytes} B"
        ),
        _ => format!(
            "no declared max_rate arms it at this ceiling (1/unit is already {dir_entries_needed}): \
             narrow within({time_extent}) to {fits} positions, or raise {which} to {raise_to_bytes} B"
        ),
    };
    let note = format!(
        "within({time_extent}) at {rate}/unit needs {dir_entries_needed} positions = \
         {charge_bytes_needed} B > {cap_bytes} B ({which}); {remedy}"
    );
    KeyStateDisarm {
        rule_id: cr.id.clone(),
        reason,
        time_extent,
        implied_rate: rate,
        dir_entries_needed,
        charge_bytes_needed: charge_bytes_needed as u64,
        cap_bytes: cap_bytes as u64,
        dir_entries_that_fit: fits,
        max_rate_to_arm,
        note,
    }
}

///  (tier F, gate G55): the scan carrier a rule was actually armed with.** Reads `scan_armed`,
/// so a rule the byte cap left unarmed contributes 0 to the published reserve, exactly the way
/// [`key_state_charge_of`] reports only what was paid.
fn scan_tier_charge_of(cr: &CompiledRule) -> usize {
    match &cr.partition {
        Some(p) if p.scan_armed > 0 => {
            crate::partition::scan_charge_of(p.per_key_reserve, p.keys.len())
        }
        _ => 0,
    }
}

fn eager_charge_of(cr: &CompiledRule) -> usize {
    match &cr.partition {
        Some(p) if cr.key_materialization == KeyMaterialization::OnCommit && p.key_cap > 0 => {
            state::reserve_eager_key_table_bytes(p.key_cap, p.keys.len())
        }
        _ => 0,
    }
}

/// The extent a loaded rule promises, read from the **rule**.
///
/// For a partitioned rule this is the same number its routing plan carries
/// (`PartitionPlan::key_time_window`, assigned from `Rule::time_extent` in `partition_plan`); for an
/// unpartitioned rule there is no plan, and the extent is still the operator's retention promise. The
/// old read went through the plan, so every unpartitioned `within(T)` rule looked unwindowed and the
/// retention tick declined for the whole policy.
#[cfg(not(feature = "fault-retention-shape-blind"))]
fn rule_time_extent(rule: &Rule, _compiled: &CompiledRule) -> Option<i64> {
    rule.time_extent
}

/// Mutation control: the extent is looked up on the compiled routing plan, which only a partitioned
/// rule has. Gate `tests/fault_retention_defeated_by_shape` goes red under it.
#[cfg(feature = "fault-retention-shape-blind")]
fn rule_time_extent(_rule: &Rule, compiled: &CompiledRule) -> Option<i64> {
    compiled
        .partition
        .as_ref()
        .and_then(|p| p.key_time_window)
}

fn admit_rule(
    policy: &Policy,
    rule: &Rule,
    guard_errors: &[(u32, GuardError)],
    caps: &Caps,
    store_horizon: usize,
    rep: &mut Report,
) -> Result<CompiledRule, Refusal> {
    let mut warnings: Vec<String> = Vec::new();
    let nodes = pattern::node_count(&rule.tail);
    let depth = pattern::depth(&rule.tail);

    if nodes > caps.max_pattern_nodes {
        return Err(Refusal {
            rule_id: crate::render::escape_control(&rule.id),
            kind: RefusalKind::PatternNodes,
            measured: format!("pattern_nodes={nodes}"),
            cap: format!("MAX_PATTERN_NODES={}", caps.max_pattern_nodes),
            note: "pattern size cap; a bigger pattern means a bigger position set".to_string(),
            candidate_rewrites: Vec::new(),
        });
    }
    if depth > caps.max_depth {
        return Err(Refusal {
            rule_id: crate::render::escape_control(&rule.id),
            kind: RefusalKind::Depth,
            measured: format!("depth={depth}"),
            cap: format!("MAX_DEPTH={}", caps.max_depth),
            note: "nesting cap".to_string(),
            candidate_rewrites: Vec::new(),
        });
    }

    // ---- certified shape first: mid-stream `~`/`&`, nested temporal nodes ----
    // Checked on the AUTHOR tail, before law L1, so that `~~P` cannot survive
    // single root unwrapping below and reach a carrier as a compiled `Not`.
    if let Some(se) = pattern::shape_error(&rule.tail) {
        let (kind, cap, note, rewrites) =
            refusal_for_shape(policy, rule, &rule.tail, se, caps, store_horizon, rep);
        return Err(Refusal {
            rule_id: crate::render::escape_control(&rule.id),
            kind,
            measured: format!("tail = {}", pattern::render(&rule.tail)),
            cap,
            note,
            candidate_rewrites: rewrites,
        });
    }

    // ---- law L1: a root-level `~` is eliminated into the mode, never the reverse ----
    let mut tail = rule.tail.clone();
    let mut mode = rule.mode;
    let mut flipped = false;
    if let Pattern::Not(inner) = &tail {
        tail = (**inner).clone();
        mode = mode.flip();
        flipped = true;
    }
    debug_assert!(
        !matches!(tail, Pattern::Not(_) | Pattern::Intersect(..)),
        "shape_error must have refused every remaining `~`/`&` before normalization"
    );

    // ---- window parameters ----
    if let Some((m, c, n)) = window_param_error(&tail, caps) {
        return Err(Refusal {
            rule_id: crate::render::escape_control(&rule.id),
            kind: RefusalKind::WindowParams,
            measured: m,
            cap: c,
            note: n,
            candidate_rewrites: Vec::new(),
        });
    }

    // ---- resolvability / guard typing ----
    let mut ids: Vec<u32> = Vec::new();
    pattern::guard_ids(&tail, &mut ids);
    for (gid, err) in guard_errors {
        if ids.contains(gid) {
            rep.scoping_refusals += 1;
            let kind = match err {
                GuardError::UnresolvedField { .. } => RefusalKind::UnresolvedField,
                _ => RefusalKind::GuardTyping,
            };
            return Err(Refusal {
                rule_id: crate::render::escape_control(&rule.id),
                kind,
                measured: format!("tail = {} | guard {}", pattern::render(&tail), err),
                cap: "every guard must resolve against every declared event kind \
                      (the guard-resolvability side condition)"
                    .to_string(),
                note: "refused rather than evaluated as a silently-false atom: that \
                       conversion is the under-deny bug class"
                    .to_string(),
                candidate_rewrites: Vec::new(),
            });
        }
    }
    // A pattern may only reference a declared guard. Checked before anything reads
    // table: a dangling id is a load refusal, never a panic and never a missing atom.
    for id in &ids {
        if *id as usize >= policy.guards.len() {
            return Err(Refusal {
                rule_id: crate::render::escape_control(&rule.id),
                kind: RefusalKind::GuardTyping,
                measured: format!(
                    "guard id {id} referenced by tail `{}`",
                    pattern::render(&tail)
                ),
                cap: format!("guards declared = {}", policy.guards.len()),
                note: "every guard referenced by a tail must be declared in the policy's                        guard table; refused at load rather than crashing or evaluating as                        an absent atom".to_string(),
                candidate_rewrites: Vec::new(),
            });
        }
    }
    let atoms: usize = ids
        .iter()
        .map(|g| guard::count_atoms(&policy.guards[*g as usize].root))
        .sum();
    if atoms > caps.max_guard_atoms_per_rule {
        return Err(Refusal {
            rule_id: crate::render::escape_control(&rule.id),
            kind: RefusalKind::GuardAtoms,
            measured: format!("guard_atoms_total={atoms}"),
            cap: format!("GUARD_ATOMS_TOTAL={}", caps.max_guard_atoms_per_rule),
            note: "the 2^atoms wall is the real cost wall for this guard surface"
                .to_string(),
            candidate_rewrites: Vec::new(),
        });
    }

    // 3′: the time extent is resolved at load, or the rule is refused.** Three reasons, all
    // load-time (a runtime fallback to positions would silently evaluate a different rule):
    // no declared unit -> `TimeBasisRequired`; non-positive T -> `WindowParams`; T wider than the
    // cap -> `TimeWindowTooWide`. And with `Caps::require_time_extent`, a keyed rule with NO extent
    // is `ExtentRequired` - the mandatory-extent rule, gated today so the flag is known-live.
    //
    // This runs for **every** rule, keyed or not. The extent is not only the decide path's floor: it
    // is also the promise the retention tick sizes its cut from (`Monitor::retain_window`), so an
    // unpartitioned `within(T)` is load-bearing too - a `within(0)` there would ask the tick to drop
    // the whole retained history, and an extent wider than the cap is the same retention promise in
    // either posture.
    check_time_extent(policy, rule, caps)?;

    // ---- partition plan (Tier 1.5) ----
    // Resolved before span / reserve arithmetic, because a partitioned rule's reserve
    // carries a key factor and a mis-scoped `key.<field>` atom must never reach a carrier
    // (where it would read the wrong coordinate, or none).
    let mut partition = match &rule.partition {
        Some(decl) => match partition_plan(policy, rule, decl, &ids, caps) {
            Ok(p) => Some(p),
            Err(r) => return Err(r),
        },
        None => {
            let mut refs: Vec<String> = Vec::new();
            for g in &ids {
                if let Some(gd) = policy.guards.get(*g as usize) {
                    guard::key_refs(&gd.root, &mut refs);
                }
            }
            if !refs.is_empty() {
                return Err(Refusal {
                    rule_id: crate::render::escape_control(&rule.id),
                    kind: RefusalKind::KeyRefScope,
                    measured: format!(
                        "guards reference {} on a rule with no `partition by`",
                        refs.iter()
                            .map(|r| format!("key.{}", crate::render::escape_control(r)))
                            .collect::<Vec<String>>()
                            .join(", ")
                    ),
                    cap: "a `key.<field>` atom requires a partitioned rule whose key tuple \
                          names <field>"
                        .to_string(),
                    note: "refused rather than read as an absent coordinate: an unresolved \
                           coordinate evaluating to false is the under-deny bug class \
                           (`guard.rs` header). Add `partition by <field>` to this rule."
                        .to_string(),
                    candidate_rewrites: Vec::new(),
                });
            }
            None
        }
    };

    // ---- span analysis + horizon ----
    let sp = pattern::span(&tail);
    pattern::nullable_star_warning(&tail, &mut warnings);
    if sp.unsatisfiable {
        warnings.push("pattern is unsatisfiable (an `Empty` leaf dominates)".to_string());
    }
    let span_bounded = sp.is_bounded();
    if span_bounded {
        rep.span_bounded_rules += 1;
    } else {
        rep.span_unbounded_rules += 1;
    }
    if let Some(h) = rule.horizon_declared {
        if !span_bounded {
            return Err(Refusal {
                rule_id: crate::render::escape_control(&rule.id),
                kind: RefusalKind::UnboundedSpan,
                measured: format!(
                    "span = ({}, {}) for `{}`",
                    sp.lo,
                    sp.hi.map(|x| x.to_string()).unwrap_or("∞".to_string()),
                    pattern::render(&tail)
                ),
                cap: format!("declared horizon = {h} events"),
                note: "the rule declares a bounded lookback but its span is unbounded; the \
                       trap arms (nullable Star, open window, `all` inside a sequence, \
                       counts) are exactly this shape. Refused, not silently widened."
                    .to_string(),
                candidate_rewrites: Vec::new(),
            });
        }
        if let Some(hi) = sp.hi {
            if hi > h {
                return Err(Refusal {
                    rule_id: crate::render::escape_control(&rule.id),
                    kind: RefusalKind::HorizonInsufficient,
                    measured: format!("span_hi = {hi} events"),
                    cap: format!("declared horizon = {h} events"),
                    note: "the rule needs more lookback than it declares".to_string(),
                    candidate_rewrites: vec![format!(
                        "{} {} ; // declare horizon {}",
                        mode.glyph(),
                        pattern::render(&tail),
                        hi
                    )],
                });
            }
        }
    }
    let min_lookback = sp.lo;
    if let Some(hi) = sp.hi {
        if hi > store_horizon {
            return Err(Refusal {
                rule_id: crate::render::escape_control(&rule.id),
                kind: RefusalKind::HorizonCap,
                measured: format!("span_hi = {hi} events"),
                cap: format!("store horizon = {store_horizon} events"),
                note: "the store cannot retain enough history to decide this rule".to_string(),
                candidate_rewrites: Vec::new(),
            });
        }
    }
    if min_lookback > store_horizon {
        return Err(Refusal {
            rule_id: crate::render::escape_control(&rule.id),
            kind: RefusalKind::HorizonCap,
            measured: format!("span_lo = {min_lookback} events"),
            cap: format!("store horizon = {store_horizon} events"),
            note: "the rule requires more events than the store can ever hold".to_string(),
            candidate_rewrites: Vec::new(),
        });
    }

    // ---- reserve arithmetic ----
    // For a partitioned rule the reserve is per key times the key cap: `Monitor::new`
    // allocates one carrier per key up front, so the key cap is a byte cap and is charged
    // as one (gate G24 refuses at load; it never discovers the cost at decide).
    let per_key_reserve = if partition.is_some() {
        // A keyed carrier names no store positions, so it carries no witness queue;
        // two reserves differ by exactly that array (`state::reserve_state_bytes_bounded` with
        // `keyed = true`, and the same slots the monitor will build with).
        state::reserve_state_bytes_bounded(
            &tail,
            store_horizon,
            true,
            state::witness_queue_slots(caps.max_witness_queue_bytes),
            caps.window_repr,
            // ** one decision, read from the declared posture, prices the keyed carrier's
            // position-tag ring here and allocates it in `state::build_tree`.
            crate::pattern::position_tags_armed(caps.key_state_window),
        )
    } else {
        state::reserve_state_bytes_bounded(
            &tail,
            store_horizon,
            false,
            state::witness_queue_slots(caps.max_witness_queue_bytes),
            caps.window_repr,
            false,
        )
    };
    if let Some(p) = partition.as_mut() {
        p.per_key_reserve = per_key_reserve;
    }
    // ---- (gate G43): the tuple ledger, published and capped at load ----
    // Two demands on the same declared cap, both derived before any event is seen
    //   * **retained** — one coordinate tuple per bound key plus one route tuple per distinct
    //     route, i.e. `key_cap x (feed arity + key arity) x Value`. Published as the prediction
    //     the table's `route_copy_bytes_measured` has to match (gate G43's `predicted == held`).
    //   * **transient** — the slots one scan holds at once (`2 x feed arity + key arity`,
    //     arena's own `needed_bytes` formula). A rule whose scan cannot fit its tuples inside
    //     cap is refused here rather than caught mid-scan.
    let (route_copy_reserve, copy_transient) = match &partition {
        Some(p) => (
            crate::partition::route_copy_reserve_bytes(
                p.key_cap,
                p.max_route_arity(),
                p.cand_coords.len(),
            ),
            crate::partition::tuple_block_bytes(2 * p.max_route_arity() + p.cand_coords.len()),
        ),
        None => (0, 0),
    };
    rep.route_copy_reserve_bytes += route_copy_reserve as u64;
    if copy_transient > caps.max_route_copy_bytes {
        return Err(Refusal {
            rule_id: crate::render::escape_control(&rule.id),
            kind: RefusalKind::RouteCopyCap,
            measured: format!(
                "a carrier build needs {copy_transient} B of route/key tuples at once (feed arity {}, key arity {})",
                partition.as_ref().map(|p| p.max_route_arity()).unwrap_or(0),
                partition.as_ref().map(|p| p.cand_coords.len()).unwrap_or(0),
            ),
            cap: format!("max_route_copy_bytes={} B", caps.max_route_copy_bytes),
            note: format!(
                "a build that runs out of tuple budget halfway through would leave a carrier \
                 that missed events, so the rule is refused at load; the retained half of the \
                 same cap ({route_copy_reserve} B predicted for this rule) is measured and \
                 refused per bind instead"
            ),
            candidate_rewrites: vec![format!(
                "MAX_ROUTE_COPY_BYTES = {} B (this rule's build needs {copy_transient} B, its \
                 retained reserve is {route_copy_reserve} B)",
                copy_transient.max(route_copy_reserve)
            )],
        });
    }
    let key_cap = match &partition {
        Some(p) => p.key_cap,
        None => 0,
    };
    let keyed = partition.is_some();
    // ----: the state representation, classified from the DECLARED pattern ----
    // The one place the classification is read for a rule, so the published plan, the reserve
    // and the refusal all speak the same numbers. Inputs: the tail, whether the rule is
    // partitioned, and `Caps::window_repr` — no history, no value, no caller.
    let state_reprs = pattern::state_repr_tree(&tail, keyed, caps.window_repr);
    let summary_slots = pattern::summary_slots_needed(&tail, keyed, caps.window_repr).unwrap_or(0);
    // A summary wider than the declared per-key budget is a **load refusal**, never a truncated
    // window and never a shrunk ring: the verdict would change, and a carrier that forgot
    // oldest matches of its own window is the under-deny bug class (`KeyRefScope`, G24).
    if summary_slots > caps.max_summary_slots_per_key {
        let needed = summary_slots;
        let mut raised = caps.clone();
        raised.max_summary_slots_per_key = needed;
        let rewrite = match admit_rule(policy, rule, guard_errors, &raised, store_horizon, &mut Report::new()) {
            Ok(_) => vec![format!(
                "MAX_SUMMARY_SLOTS_PER_KEY = {needed} ({} B of summary state per key carrier, {} B\n                   for this rule at {} keys) — re-admitted by this checker",
                needed * 4,
                needed * 4 * key_cap.max(1),
                key_cap.max(1)
            )],
            Err(_) => {
                rep.suggestions_withheld += 1;
                Vec::new()
            }
        };
        return Err(Refusal {
            rule_id: crate::render::escape_control(&rule.id),
            kind: RefusalKind::WindowOverflow,
            measured: format!(
                "summary state needs {needed} slots/key (`{}` declares a threshold or anchor delay \
                 wider than the budget)",
                pattern::render(&tail)
            ),
            cap: format!(
                "MAX_SUMMARY_SLOTS_PER_KEY = {} slots ({} B per key carrier)",
                caps.max_summary_slots_per_key,
                caps.max_summary_slots_per_key * 4
            ),
            note: if rewrite.is_empty() {
                "the threshold ring and the anchor delay line are bounded by a declared per-key \
                 budget; this rule's declared parameters exceed it and no cap raise makes \
                 them fit, so the rule is refused. The engine will not answer a window it cannot \
                 count exactly."
                    .to_string()
            } else {
                "refused at the declared budget; the printed raise was **re-admitted by this \
                 checker** before being printed, so the price of a wider summary is a number, not \
                 a guess. A windowed answer is never produced from a truncated ring."
                    .to_string()
            },
            candidate_rewrites: rewrite,
        });
    }
    let key_mat = caps.key_materialization;
    // ----: eager key materialization is a load-time decision, and it is charged here ----
    // `feed_determines_key` is the load-time fact that makes the commit path legal at all:
    // event being committed can only name a key from its own feed tuple, so eager binding needs
    // `feed` to be the whole key tuple, in declared order. When it is not, the mode is refused
    // (the alternative is a rule that silently runs in the mode nobody declared).
    if let Some(p) = partition.as_mut() {
        p.materialize_on_commit = key_mat == KeyMaterialization::OnCommit;
        p.feed_determines_key = p.per_kind.iter().flatten().all(|kp| {
            kp.route_slots.len() == p.keys.len()
                && kp
                    .route_slots
                    .iter()
                    .enumerate()
                    .all(|(j, s)| *s as usize == j)
        });
    }
    let eager_keys = key_mat == KeyMaterialization::OnCommit && key_cap > 0;
    if eager_keys
        && !partition
            .as_ref()
            .map(|p| p.feed_determines_key)
            .unwrap_or(true)
    {
        let feeds = partition
            .as_ref()
            .map(|p| p.feeds.join(", "))
            .unwrap_or_default();
        let keys = partition
            .as_ref()
            .map(|p| p.keys.join(", "))
            .unwrap_or_default();
        return Err(Refusal {
            rule_id: crate::render::escape_control(&rule.id),
            kind: RefusalKind::MaterializeScope,
            measured: format!("feed ({feeds}) is narrower than key ({keys})"),
            cap: "key_materialization = OnCommit needs feed == key, in declared order".to_string(),
            note: "commit-time key materialization names a key from the event's own feed tuple; \
                   with a feed subset the event cannot say which key it belongs to, so the \
                   engine refuses the mode rather than binding a carrier for the wrong claim or \
                   quietly reverting to lazy binding. Drop the `fed by` clause, add the missing \
                   coordinates to `fed by`, or load with key_materialization = Lazy."
                .to_string(),
            candidate_rewrites: Vec::new(),
        });
    }
    // The memory consequence of eager mode is **key-table** memory (one coordinate tuple plus
    // one route tuple per materialized key), not carrier memory: every key carrier is already
    // allocated at `Monitor::new` (gate G25), which is why `state_bytes_predicted ==
    // state_bytes_measured == state_bytes_held` stays exactly 1.000 in both modes. The key-table
    // half is charged here as its own declared ceiling (`Report::key_table_reserve_bytes`,
    // measured at run time as `Report::key_table_bytes`) and is checked against the same
    // per-rule cap, so an eager policy that cannot fit is refused at load.
    let eager_charge = if eager_keys {
        let arity = match &partition {
            Some(p) => p.keys.len(),
            None => 0,
        };
        state::reserve_eager_key_table_bytes(key_cap, arity)
    } else {
        0
    };
    let reserve = if key_cap > 0 {
        per_key_reserve.saturating_mul(key_cap)
    } else {
        per_key_reserve
    };
    // The witness term, named before the refusal that quotes it: the regex witness ring is one `u32`
    // per position an unbounded-span subtree can read, i.e. `4 B x horizon`.
    let regex_witness = state::regex_witness_bytes_total(&tail, store_horizon);
    let reserve_breakdown = format!(
        "regex witness ring {regex_witness} B of a {reserve} B total = 4 B x min(horizon \
         {store_horizon}, declared span upper bound)"
    );
    if reserve.saturating_add(eager_charge) > caps.max_state_bytes_per_rule {
        return Err(Refusal {
            rule_id: crate::render::escape_control(&rule.id),
            kind: if key_cap > 0 {
                RefusalKind::TooManyKeys
            } else {
                RefusalKind::StateBytesRule
            },
            measured: if key_cap > 0 {
                format!("keys={key_cap} x per-key state {per_key_reserve} B = {reserve} B")
            } else {
                // priced rather than hidden: the reserve is broken into the term that binds
                // it, so a refusal says *why* the rule is big and not merely that it is.
                format!("state_reserve = {reserve} B ({reserve_breakdown})")
            },
            cap: if key_cap > 0 {
                format!(
                    "MAX_STATE_BYTES_PER_RULE = {} B at MAX_KEYS_PER_RULE = {} (eager key-table charge {eager_charge} B)",
                    caps.max_state_bytes_per_rule,
                    caps.max_keys_per_rule
                )
            } else {
                format!(
                    "MAX_STATE_BYTES_PER_RULE = {} B",
                    caps.max_state_bytes_per_rule
                )
            },
            note: "reserve is computed from the declared window/prev/star parameters and \
                   the key cap (`state::reserve_state_bytes` x keys); refusing is the whole \
                   point, because a partitioned rule must not discover its memory cost at \
                   run time"
                .to_string(),
            candidate_rewrites: if key_cap > 0 && per_key_reserve > 0 {
                vec![format!(
                    "MAX_KEYS_PER_RULE = {} for this rule ({} B per key carrier)",
                    caps.max_state_bytes_per_rule / per_key_reserve,
                    per_key_reserve
                )]
            } else if key_cap == 0 {
                // an unbounded-span regex subtree (`x*`) reserves one
                // `u32` per retained position — `4 B x store_horizon` — because its witness ring
                // must be able to name every position a fired edge touched inside a span that has
                // no upper bound. Shrinking that ring would drop witnesses, which is out
                // bounds, so the answer here is a refusal whose payload names the term and
                // horizon that would fit. The horizon rewrite is **verified**: the checker
                // re-admits the same rule against it before printing it.
                summary_worthy_horizon_rewrite(policy, rule, guard_errors, caps, store_horizon, rep)
            } else {
                Vec::new()
            },
        });
    }

    // ---- (gate G50): price the **retained** half of `max_route_copy_bytes` here, too ----
    // `partition::CopyLedger::take` refuses a bind once the tuples the tables keep would cross
    // `Caps::max_route_copy_bytes`, so that cap is a **key ceiling** whether the posture is Lazy or
    // OnCommit: `route_copy_reserve_bytes(key_cap, feed, key)` is the exact worst case it charges.
    // Before the loader priced only the *transient* half of the same cap (one build's tuples),
    // so it validated `max_keys_per_rule = 65 649` while the tables stopped binding at 16 384
    // every later key answered `Uncertified(KeyCapExceeded)` — the engine discovering a bound
    // loader had never priced. Publish the ceiling in every accepted
    // load, and refuse when the declaration exceeds it.
    let (feed_arity, key_arity) = match &partition {
        Some(p) => (p.max_route_arity(), p.keys.len()),
        None => (0, 0),
    };
    let capacity = key_capacity(
        key_cap,
        per_key_reserve,
        key_arity,
        feed_arity,
        eager_keys,
        caps,
    );
    rep.note_key_capacity(
        capacity.declared,
        capacity.effective,
        capacity.by_route_copy,
        capacity.by_state_bytes,
    );
    if key_cap > capacity.by_route_copy && !FAULT_DECLARED_CAPACITY {
        // The rewrite is **measured, not guessed**: the byte number that would make this rule fit,
        // re-admitted by this checker before it is printed (the `WindowOverflow` pattern), plus
        // key count the declared cap actually buys.
        let needed = route_copy_reserve;
        let mut raised = caps.clone();
        raised.max_route_copy_bytes = needed;
        let priced = match admit_rule(policy, rule, guard_errors, &raised, store_horizon, &mut Report::new()) {
            Ok(_) => vec![format!(
                "MAX_ROUTE_COPY_BYTES = {needed} B ({key_cap} keys x ({feed_arity} feed + {key_arity} \
                 key) coordinate tuples x {} B each, the amount this rule's tables retain; \
                 re-admitted by this checker)",
                crate::partition::VALUE_BYTES
            )],
            Err(_) => {
                rep.suggestions_withheld += 1;
                Vec::new()
            },
        };
        let mut rewrites = priced;
        rewrites.push(format!(
            "MAX_KEYS_PER_RULE = {} at MAX_ROUTE_COPY_BYTES = {} B ({} B per key at this shape)",
            capacity.by_route_copy,
            caps.max_route_copy_bytes,
            (feed_arity + key_arity) * crate::partition::VALUE_BYTES
        ));
        return Err(Refusal {
            rule_id: crate::render::escape_control(&rule.id),
            kind: RefusalKind::TooManyKeys,
            measured: format!(
                "max_keys_per_rule = {key_cap} keys retain {route_copy_reserve} B of route/key \
                 tuples ({} B per key: {feed_arity} feed + {key_arity} key coordinates x {} B)",
                (feed_arity + key_arity) * crate::partition::VALUE_BYTES,
                crate::partition::VALUE_BYTES
            ),
            cap: format!(
                "MAX_ROUTE_COPY_BYTES = {} B, which holds at most {} keys at this shape \
                 (effective key ceiling: declared {}, by route-copy {}, by state bytes {})",
                caps.max_route_copy_bytes,
                capacity.by_route_copy,
                capacity.declared,
                capacity.by_route_copy,
                capacity.by_state_bytes
            ),
            note: format!(
                "the runtime enforces this cap at every bind (`partition::CopyLedger::take`), so a \
                 larger declaration would have been truncated mid-run: refusing here is the whole \
                 point, because a bound the loader validated and the tables do not honour is not a \
                 bound. Binding term: {}. The carrier reserve and the eager key-table ceiling fit \
                 ({reserve} B + {eager_charge} B against {} B), which is why this rule loaded \
                 rather than being refused here.",
                capacity.binding,
                caps.max_state_bytes_per_rule
            ),
            candidate_rewrites: rewrites,
        });
    }

    // (load-time coherence between the key cap and the key-content ceiling): the
    // block above reconciles the declared key cap with `max_route_copy_bytes`; this one reconciles
    // the population that survives with `max_key_table_bytes`, the ceiling that is now *enforced* at
    // the bind funnel. Both numbers describe the same table: the loader charges
    // `reserve_eager_key_table_bytes(keys, key arity)` for it, and the ceiling states what one table
    // may hold. When the first exceeds the second, the policy declares a key population its own
    // per-table ceiling cannot hold, and the discovery happens at run time as refused binds and
    // over-cap verdicts. Measured before this check existed: that shape binds
    // 13 797 of its 65 536 keys, publishes `keys_over_cap = 51 739`, and turns 32 definite denials
    // into nothing. Refusing is the only honest answer, and the payload names both derivations.
    if !FAULT_KEY_TABLE_COHERENCE_UNCHECKED && capacity.effective > 0 && key_arity > 0 {
        let effective = capacity.effective;
        let priced = state::reserve_eager_key_table_bytes(effective, key_arity);
        if priced > caps.max_key_table_bytes {
            let per_key = priced / effective;
            let mut raised = caps.clone();
            raised.max_key_table_bytes = priced;
            let priced_rewrite = match admit_rule(
                policy,
                rule,
                guard_errors,
                &raised,
                store_horizon,
                &mut Report::new(),
            ) {
                Ok(_) => vec![format!(
                    "MAX_KEY_TABLE_BYTES = {priced} B for this rule ({effective} reachable                      keys x {per_key} B per key, the loader's own eager key-table price; re-admitted                      by this checker)"
                )],
                Err(_) => {
                    rep.suggestions_withheld += 1;
                    Vec::new()
                },
            };
            let mut rewrites = priced_rewrite;
            rewrites.push(format!(
                "MAX_KEYS_PER_RULE = {} at MAX_KEY_TABLE_BYTES = {} B ({} B per key at key arity                  {key_arity})",
                caps.max_key_table_bytes / per_key,
                caps.max_key_table_bytes,
                per_key
            ));
            return Err(Refusal {
                rule_id: crate::render::escape_control(&rule.id),
                kind: RefusalKind::KeyTableCeilingIncoherent,
                measured: format!(
                    "reachable keys = {} (declared {key_cap}, bounded by MAX_ROUTE_COPY_BYTES) priced                      by the loader's eager key-table arithmetic at {} B per key = {priced} B for one                      table",
                    capacity.effective, per_key
                ),
                cap: format!(
                    "MAX_KEY_TABLE_BYTES = {} B per keyed rule",
                    caps.max_key_table_bytes
                ),
                note: "the same table is described by both numbers: the load charges the first as                        `key_table_reserve_bytes`, the ceiling bounds what the runtime may hold in one                        key table and refuses a bind that would cross it. A policy that declares the                        first above the second does not fail to load - it loads and then stops binding                        keys mid-run, answering every later decision about a key that never became                        resident from the over-cap path"
                    .to_string(),
                candidate_rewrites: rewrites,
            });
        }
    }

    if flipped {
        rep.polarity_flips_applied += 1;
        warnings.push(
            "law L1 (polarity lifting): root-level `~` eliminated into the rule mode \
             (`{}` -> `{}`); verdict-preserving, certificate-size-affecting"
                .to_string(),
        );
    }
    rep.pattern_nodes += nodes as u64;
    rep.guard_atoms += atoms as u64;

    // The load-frozen denial-payload targets, computed while the tail is still borrowable.
    let tail_render = pattern::render(&tail);
    let witness_bound = state::witness_position_bound(&tail, store_horizon);

    // ----: may a metered build of this rule stop at the declared span? ----
    // Two independent conditions, both load-time facts
    //   * the pattern is **suffix-local** (`pattern::suffix_local_bounded`): its carriers are
    //     declared-length rings, so folding the newest `span.hi` positions of the stream
    //     carrier reads leaves the carrier in the same state as folding all of it. A regex
    //     subtree is not: its NFA runs the whole retained word;
    //   * the direction is `SpanBounded`. `FullForward` is G34's control arm
    //     `fault-forward-build` forces it, which is how G33 is shown to be able to go red.
    // `build_depth` is the fold quota: the carrier must fold this many positions of
    // stream it reads (store positions for a whole-store carrier, this key's own events for
    // a keyed one) before it may answer. It is a *declared span*, never a remembered history
    // endpoint.
    let build_depth = match caps.build_direction {
        BuildDirection::FullForward => None,
        BuildDirection::SpanBounded if fault_forward_build() => None,
        BuildDirection::SpanBounded => match sp.hi {
            Some(hi) if pattern::suffix_local_bounded(&tail) => Some(hi),
            _ => None,
        },
    };
    if build_depth.is_some() {
        rep.reverse_build_rules += 1;
    }

    Ok(CompiledRule {
        id: rule.id.clone(),
        author_mode: rule.mode,
        mode,
        tail,
        applies_to: rule.applies_to,
        span: sp,
        min_lookback,
        build_depth,
        state_reserve: reserve,
        partition,
        span_bounded,
        key_materialization: key_mat,
        state_reprs,
        summary_slots,
        warnings,
        reason_targets: ReasonTargets {
            pattern_src: if rule.mode == mode {
                "tail"
            } else {
                "mode-flipped tail (law L1)"
            },
            tail_render,
            span_hi: sp
                .hi
                .map(|h| h.to_string())
                .unwrap_or("\u{221e}".to_string()),
            witness_bound,
        },
    })
}

/// Mutation control (gate G6): every rule is admitted as if `Caps::build_direction`
/// were `FullForward`, i.e. metered carrier builds walk the whole retained store
/// oldest→newest again — the earlier shape, `rebuild_events = bindings x store length`
/// gate G33 goes red under it, which is
/// the proof that the store-length cut is the declared span doing the work and not
/// fixture being small.
fn fault_forward_build() -> bool {
    cfg!(feature = "fault-forward-build")
}

/// The extent checks, in one place, for **every** rule (see the call site in `admit_rule`).
/// `Caps::require_time_extent` stays keyed-only: an unpartitioned rule with no extent is the shipped
/// whole-history posture, and making it mandatory is a posture decision, not a cost fix.
fn check_time_extent(policy: &Policy, rule: &Rule, caps: &Caps) -> Result<(), Refusal> {
    let refuse = |kind: RefusalKind, measured: String, cap: String, note: String| Refusal {
        rule_id: crate::render::escape_control(&rule.id),
        kind,
        measured,
        cap,
        note,
        candidate_rewrites: Vec::new(),
    };
    if let Some(t) = rule.time_extent {
        if policy.schema.time_unit().is_none() {
            return Err(refuse(
                RefusalKind::TimeBasisRequired,
                format!("within({t}) on a schema with no declared TimeUnit"),
                "schema must declare TimeUnit::Seconds|Millis|Micros|Nanos".to_string(),
                "the floor of a time window cannot be computed without a basis, and falling back to                  positions would evaluate a different rule than the one the author wrote"
                    .to_string(),
            ));
        }
        if t <= 0 {
            return Err(refuse(
                RefusalKind::WindowParams,
                format!("within({t})"),
                "T must be > 0".to_string(),
                "a non-positive time extent is a degenerate window".to_string(),
            ));
        }
        if let Some(max) = caps.max_time_window {
            if t > max {
                return Err(refuse(
                    RefusalKind::TimeWindowTooWide,
                    format!("within({t})"),
                    format!("Caps::max_time_window = {max}"),
                    "the store would have to retain max_rate x T of evidence to honour it".to_string(),
                ));
            }
        }
    } else if caps.require_time_extent && rule.partition.is_some() {
        return Err(refuse(
            RefusalKind::ExtentRequired,
            format!(
                "rule `{}` is partitioned with no extent",
                crate::render::escape_control(&rule.id)
            ),
            "within(T) required by Caps::require_time_extent".to_string(),
            "this cap is what makes the extent mandatory; without an extent a keyed rule \
             inherits a whole-history posture"
                .to_string(),
        ));
    }
    Ok(())
}

/// Resolve and check a rule's partition clause. Everything here is a **load** decision
/// the key space, the routing, and the key-cap reserve are fixed before any event is seen
/// (: "the same construct, different plan … never a silent
/// choice").
/// ** ((rule, kind) plans): one keyed rule's routing table, priced from the authored
/// declaration before any plan is built.**
///
/// This is the **predicted** half of the pair that `PartitionPlan::kind_plan_bytes` answers on the
/// live vectors. The two derivations share no code path: this one reads the schema's kind list and
/// the rule's declared feed names, the other reads the `Vec` capacities the build produced. Gate
/// `tests/fault_kind_plan_uncounted` asserts they are equal in raw bytes for a grid of rule and
/// kind counts, which is what stops the ceiling from being arithmetic about a table nobody built.
fn kind_plan_reserve_of(policy: &Policy, rule: &Rule) -> usize {
    use crate::partition::{kind_plan_body_bytes, KIND_PLAN_SLOT_BYTES};
    let Some(decl) = rule.partition.as_ref() else {
        return 0;
    };
    // The same defaulting `partition_plan` applies: `partition by a, b` with no `fed by` feeds on
    // the whole key tuple.
    let feeds: &[String] = if decl.feeds.is_empty() {
        &decl.keys
    } else {
        &decl.feeds
    };
    let kinds = policy.schema.kinds();
    // The slot array exists whatever the kinds do. A kind that cannot feed the rule gets a `None`,
    // and a `None` is the same slot: that is the whole reason this table is `rules x kinds` and not
    // `rules x kinds-that-feed`.
    let array = kinds.len() * KIND_PLAN_SLOT_BYTES;
    // The bodies only for kinds the build keeps a plan for: `partition_plan` drops the plan of a
    // kind missing any feed field, so those three vectors are allocated and immediately freed.
    let bodies: usize = kinds
        .iter()
        .filter(|k| feeds.iter().all(|f| k.field_index(f).is_some()))
        .map(|k| kind_plan_body_bytes(feeds.len(), k.fields.len()))
        .sum();
    array + bodies
}

/// ** the (rule, kind) plan table stops being measured or capped**, restoring the
/// shape the finding was written about: 128 keyed rules over a 1 024-kind schema load 23.7 MB of
/// routing plans while every published number stays under 130 KB. `tests/fault_kind_plan_uncounted`
/// is the gate, and it goes red on the accounting arms (the published numbers read 0) and on the
/// refusal arm (the grid loads).
#[cfg(feature = "fault-kind-plan-uncounted")]
const FAULT_KIND_PLAN_UNCOUNTED: bool = true;
#[cfg(not(feature = "fault-kind-plan-uncounted"))]
const FAULT_KIND_PLAN_UNCOUNTED: bool = false;

#[cfg(feature = "fault-feed-fanout-unbound")]
const FAULT_FEED_FANOUT_UNBOUND: bool = true;
#[cfg(not(feature = "fault-feed-fanout-unbound"))]
const FAULT_FEED_FANOUT_UNBOUND: bool = false;

#[cfg(feature = "fault-feed-fanout-underbound")]
const FAULT_FEED_FANOUT_UNDERBOUND: bool = true;
#[cfg(not(feature = "fault-feed-fanout-underbound"))]
const FAULT_FEED_FANOUT_UNDERBOUND: bool = false;

fn partition_plan(
    policy: &Policy,
    rule: &Rule,
    decl: &PartitionDecl,
    ids: &[u32],
    caps: &Caps,
) -> Result<crate::partition::PartitionPlan, Refusal> {
    use crate::partition::{KindPlan, PartitionPlan, NO_COORD};
    let refuse = |kind: RefusalKind, measured: String, cap: String, note: String| Refusal {
        rule_id: crate::render::escape_control(&rule.id),
        kind,
        measured,
        cap,
        note,
        candidate_rewrites: Vec::new(),
    };

    if decl.keys.is_empty() {
        return Err(refuse(
            RefusalKind::PartitionArity,
            "partition keys = 0".to_string(),
            "1 <= keys <= 2".to_string(),
            "`partition by` with no key is one claim wearing a key clause; write the rule \
             without it"
                .to_string(),
        ));
    }
    if decl.keys.len() > 2 {
        return Err(refuse(
            RefusalKind::PartitionArity,
            format!("partition keys = {}", decl.keys.len()),
            "MAX_PARTITION_ARITY = 2".to_string(),
            "a join over d open domains is keys^d instances; split into two rules partitioned \
             on the coarser coordinate (three or more key coordinates are refused with \
             exactly this hint)"
                .to_string(),
        ));
    }
    let kind =
        match rule.applies_to {
            Some(k) => k,
            None => return Err(refuse(
                RefusalKind::PartitionScope,
                "no `on KIND` clause, so the candidate cannot pin a key".to_string(),
                "a partitioned rule must name its candidate kind".to_string(),
                "the decision path selects the instance from the candidate's values, so the key \
                 fields must resolve against the candidate's kind; refusing rather than \
                 answering a keyed claim from an unkeyed request"
                    .to_string(),
            )),
        };
    let cand = match policy.schema.kind(kind) {
        Some(k) => k,
        None => {
            return Err(refuse(
                RefusalKind::PartitionScope,
                format!("candidate kind {kind} is not declared"),
                format!("kinds declared = {}", policy.schema.n_kinds()),
                "a kind id with no declaration has no fields to key on".to_string(),
            ))
        }
    };
    let mut cand_coords: Vec<u8> = Vec::with_capacity(decl.keys.len());
    for name in decl.keys.iter() {
        match cand.field_index(name) {
            Some(i) => cand_coords.push(i as u8),
            None => {
                return Err(refuse(
                    RefusalKind::PartitionScope,
                    format!(
                        "key field `{}` is not declared on candidate kind `{}`",
                        crate::render::escape_control(name),
                        crate::render::escape_control(&cand.name)
                    ),
                    format!(
                        "fields of `{}`: {}",
                        crate::render::escape_control(&cand.name),
                        cand.fields
                            .iter()
                            .map(|f| crate::render::escape_control(&f.name))
                            .collect::<Vec<String>>()
                            .join(", ")
                    ),
                    "the key must be a field of the thing being decided about; refusing rather \
                     than keying on an absent field (the unresolved-atom bug class)"
                        .to_string(),
                ))
            }
        }
    }
    let feeds: Vec<String> = if decl.feeds.is_empty() {
        decl.keys.clone()
    } else {
        decl.feeds.clone()
    };
    for f in feeds.iter() {
        if !decl.keys.contains(f) {
            return Err(refuse(
                RefusalKind::PartitionScope,
                format!(
                    "feed field `{}` is not one of the key coordinates",
                    crate::render::escape_control(f)
                ),
                format!(
                    "key coordinates: {}",
                    decl.keys
                        .iter()
                        .map(|k| crate::render::escape_control(k))
                        .collect::<Vec<String>>()
                        .join(", ")
                ),
                "an event routes a key by a coordinate that key actually has; anything else is a \
                 second, undeclared key space"
                    .to_string(),
            ));
        }
    }
    if feeds.is_empty() {
        return Err(refuse(
            RefusalKind::PartitionScope,
            "fed by () with no feed coordinates".to_string(),
            "1 <= feeds".to_string(),
            "an event that routes nothing keeps the key table forever empty; the claim would be \
             unverifiable by construction"
                .to_string(),
        ));
    }
    // Every `key.<field>` the rule's guards read must be one of this rule's coordinates.
    let mut refs: Vec<String> = Vec::new();
    for g in ids {
        if let Some(gd) = policy.guards.get(*g as usize) {
            guard::key_refs(&gd.root, &mut refs);
        }
    }
    for r in refs.iter() {
        if !decl.keys.contains(r) {
            return Err(refuse(
                RefusalKind::KeyRefScope,
                format!("guard atom `key.{}`", crate::render::escape_control(r)),
                format!(
                    "key coordinates of rule `{}`: {}",
                    crate::render::escape_control(&rule.id),
                    decl.keys
                        .iter()
                        .map(|k| crate::render::escape_control(k))
                        .collect::<Vec<String>>()
                        .join(", ")
                ),
                "a `key.<field>` atom names a coordinate of THIS rule's key tuple; refusing \
                 rather than reading a coordinate the author did not declare"
                    .to_string(),
            ));
        }
    }
    if caps.max_keys_per_rule == 0 {
        return Err(refuse(
            RefusalKind::TooManyKeys,
            format!("MAX_KEYS_PER_RULE = {}", caps.max_keys_per_rule),
            "1 <= MAX_KEYS_PER_RULE for a partitioned rule".to_string(),
            "a key table with room for no keys answers nothing; a rule that needs no state per \
             key should not declare a key"
                .to_string(),
        ));
    }
    // Per-kind routing: which of this kind's fields feed the table, and which are key
    // coordinates a `key.<field>` atom may read.
    let mut per_kind: Vec<Option<KindPlan>> = Vec::with_capacity(policy.schema.kinds().len());
    for k in policy.schema.kinds() {
        let mut coord_of_field = vec![NO_COORD; k.fields.len()];
        for (slot, name) in decl.keys.iter().enumerate() {
            if let Some(i) = k.field_index(name) {
                coord_of_field[i] = slot as u8;
            }
        }
        let mut feed: Vec<u8> = Vec::with_capacity(feeds.len());
        let mut route_slots: Vec<u8> = Vec::with_capacity(feeds.len());
        let mut ok = true;
        for f in feeds.iter() {
            match k.field_index(f) {
                Some(i) => {
                    feed.push(i as u8);
                    route_slots.push(match decl.keys.iter().position(|n| n == f) {
                        Some(s) => s as u8,
                        None => {
                            ok = false;
                            0
                        }
                    });
                }
                None => {
                    ok = false;
                    break;
                }
            }
        }
        per_kind.push(if ok {
            // a load-time fact about this kind's **declared sorts**. `Store::append_owned`
            // rejects a value whose sort differs from the field's declared sort
            // (`Schema::check_event`), and `Value::UninternedText` has `Sort::Text`, so a kind
            // that declares no Text feed field can never hand the table an un-interned
            // coordinate. That is what lets the commit pass skip the per-event feed-text probe;
            // a kind that does declare one still pays it, and `Report::feed_text_probes` keeps
            // the two cases distinguishable (gate G42).
            let feed_can_be_uninterned = feed
                .iter()
                .any(|i| k.fields[*i as usize].sort == crate::value::Sort::Text);
            Some(KindPlan {
                feed,
                route_slots,
                coord_of_field,
                feed_can_be_uninterned,
            })
        } else {
            // This kind declares no feed coordinate, so it can never feed this rule;
            // commit path skips it, and `admit` has already proved every guard still
            // resolves against it (the L4 side condition is unchanged).
            None
        });
    }
    Ok(PartitionPlan {
        key_window: caps.key_state_window,
        key_time_window: rule.time_extent,
        keys: decl.keys.clone(),
        feeds,
        cand_coords,
        per_kind,
        key_cap: caps.max_keys_per_rule,
        materialize_on_commit: false, // `admit_rule` freezes the mode next to the reserve
        feed_determines_key: false,   // same place: it is a property of the resolved routing
        per_key_reserve: 0,           // filled in just below, next to the reserve arithmetic
        dir_entries: 0,               // filled next to the reserve arithmetic, in `load`
        dir_depth: 0,
        dir_arity: 0,
        dir_charge_refused: 0, // the disarm disclosure, same place
        dir_cap_bytes: 0,
        dir_total_cap_bytes: 0, // non-zero only when the policy total is what bound this rule
        //  (tier F): filled next to the same arithmetic, in `load`.
        scan_armed: 0,
        scan_charge: 0,
        scan_charge_refused: 0,
        scan_cap_bytes: 0,
        scan_total_cap_bytes: 0,
        scan_steps_bound: 0,
    })
}

///  priced, in the payload.** For a rule refused by the per-rule byte cap with no key
/// factor, the binding term is usually a regex subtree's witness ring (`4 B` per position its
/// span can read, and an unbounded span means `4 B x horizon`). Rather than assert that, find
/// **largest store horizon at which this same rule admits** by bisection — re-admitting the rule
/// at each probe — and print it as the rewrite. If no horizon admits it, print nothing and count
/// the withheld suggestion (`Report::suggestions_withheld`): an unverified "fix" is a lie
///  `candidate_rewrites` is allowed to be empty.
fn summary_worthy_horizon_rewrite(
    policy: &Policy,
    rule: &Rule,
    guard_errors: &[(u32, GuardError)],
    caps: &Caps,
    store_horizon: usize,
    rep: &mut Report,
) -> Vec<String> {
    let fits = match largest_fitting_horizon(policy, rule, guard_errors, caps, store_horizon) {
        Some(h) => h,
        None => {
            rep.suggestions_withheld += 1;
            return Vec::new();
        }
    };
    vec![format!(
        "load this rule against a store horizon of at most {fits} positions (re-admitted by this \
         checker at {fits}, refused at {store_horizon}) \u{2014} or raise MAX_STATE_BYTES_PER_RULE, \
         which is what the {} B witness ring of an unbounded-span subtree is asking for",
        state::regex_witness_bytes_total(&rule.tail, store_horizon)
    )]
}

/// The bisection behind the payload above. `admits_at` is monotone for the shape — a smaller
/// store horizon can only shrink a horizon-proportional reserve — so the largest fitting horizon
/// is between a horizon that admits and the store's own, which is the point that refused.
fn largest_fitting_horizon(
    policy: &Policy,
    rule: &Rule,
    guard_errors: &[(u32, GuardError)],
    caps: &Caps,
    store_horizon: usize,
) -> Option<usize> {
    let admits_at = |h: usize| {
        let mut scratch = Report::new();
        admit_rule(policy, rule, guard_errors, caps, h, &mut scratch).is_ok()
    };
    if store_horizon < 2 || !admits_at(1) {
        // Not horizon-shaped: even a 1-position store is refused (some other cap binds), so
        // printing a horizon would send the author to the wrong knob.
        return None;
    }
    let (mut lo, mut hi) = (1usize, store_horizon); // `lo` admits, `hi` refuses
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if admits_at(mid) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    Some(lo)
}

/// Degenerate or oversized window parameters.
fn window_param_error(p: &Pattern, caps: &Caps) -> Option<(String, String, String)> {
    fn walk(p: &Pattern, caps: &Caps) -> Option<(String, String, String)> {
        match p {
            Pattern::Past { lo, hi, .. } => {
                let h = hi.unwrap_or(usize::MAX);
                if hi.is_some() && h == 0 {
                    return Some((
                        "past window hi = 0".to_string(),
                        "1 <= hi".to_string(),
                        "an empty lookback window can only be satisfied by lo == 0, i.e. the \
                         construct is just `true`; refusing the degenerate form rather than \
                         special-casing it"
                            .to_string(),
                    ));
                }
                if hi.is_some() && h > caps.max_window {
                    return Some((
                        format!("past window hi = {h} positions"),
                        format!("hi <= MAX_WINDOW={}", caps.max_window),
                        "a Window carrier is a bit ring of `hi` slots, so the author's window \
                         parameter is a direct byte claim on the rule's reserve"
                            .to_string(),
                    ));
                }
                if hi.is_some() && *lo > h {
                    return Some((
                        format!("past lo = {lo} > hi = {h}"),
                        "lo <= hi".to_string(),
                        "an empty window with a non-zero minimum count is unsatisfiable; \
                         the author almost certainly meant an open window"
                            .to_string(),
                    ));
                }
                None
            }
            Pattern::Prev { k, .. } => {
                if *k > caps.max_window {
                    return Some((
                        format!("prev k = {k}"),
                        format!("k <= MAX_WINDOW={}", caps.max_window),
                        "prev[k] carries a k+1 slot ring".to_string(),
                    ));
                }
                None
            }
            Pattern::Since { lo, hi, .. } => {
                let h = hi.unwrap_or(usize::MAX);
                if hi.is_some() && *lo > h {
                    return Some((
                        format!("since lo = {lo} > hi = {h}"),
                        "lo <= hi".to_string(),
                        "no anchor distance is legal; the pattern is unsatisfiable".to_string(),
                    ));
                }
                if hi.is_some() && h > caps.max_window {
                    return Some((
                        format!("since window hi = {h}"),
                        format!("hi <= MAX_WINDOW={}", caps.max_window),
                        "since carries an hi+1 slot anchor ring".to_string(),
                    ));
                }
                None
            }
            Pattern::Count {
                cmp,
                k,
                anchor,
                guard,
                ..
            } => {
                if anchor.is_some() && *cmp == CountCmp::Eq && *k == 0 {
                    // legal, but flag-worthy shape; not refused
                    let _ = (cmp, k, anchor, guard);
                }
                None
            }
            Pattern::Seq(a, b) | Pattern::Union(a, b) | Pattern::Intersect(a, b) => {
                walk(a, caps).or_else(|| walk(b, caps))
            }
            Pattern::Star(a) | Pattern::Not(a) => walk(a, caps),
            _ => None,
        }
    }
    walk(p, caps)
}

/// Refusal payload for a shape violation, including machine-checked rewrites where one
/// exists.
fn refusal_for_shape(
    policy: &Policy,
    rule: &Rule,
    tail: &Pattern,
    se: ShapeError,
    caps: &Caps,
    store_horizon: usize,
    rep: &mut Report,
) -> (RefusalKind, String, String, Vec<String>) {
    match se {
        ShapeError::MidStreamNot { path } => {
            // Law L5 covers exactly one shape: the complemented operand is a single
            // event test. Rewrite `~Test(g)` into `Star(Test(!g))` and *re-admit it*;
            // if the candidate does not admit, withhold it: printing an uncompilable
            // "fix" is a lie.
            let mut rewrites: Vec<String> = Vec::new();
            if let Some(g) = single_complement_operand(tail) {
                if let Some(c) = try_l5_rewrite(policy, rule, tail, g, caps, store_horizon, rep) {
                    rewrites.push(c);
                }
            }
            let cap = "this slice admits `~` only at the tail root; mid-stream complement needs the span-bounded determinized table, which a later tier would own".to_string();
            let note = if rewrites.is_empty() {
                format!("complement at `{path}` is below the tail root and its operand is not a single event test, so no law in this slice eliminates it: `~(P;Q)` is not `(~P);(~Q)` (falsifier w=[A,B] with P=Test(A), Q=Test(B), split at the empty prefix). candidate_rewrites is empty because no verdict-preserving rewrite exists for this shape here; law L5 absorbs only a single-event operand.")
            } else {
                format!("complement at `{path}` is below the tail root; the single-event operand is absorbed by law L5 (`~X` becomes `Star(Test ¬X)`), and the printed rewrite was re-admitted by this checker before being printed.")
            };
            (RefusalKind::MidStreamBoolean, cap, note, rewrites)
        }
        ShapeError::MidStreamIntersect { path } => (
            RefusalKind::MidStreamBoolean,
            "this slice admits no `&` at any depth: even at the tail root it needs the position product over active-position sets".to_string(),
            format!("intersection at `{path}` needs the position product, which this slice does not buy. Splitting into two rules is decision-preserving but not RuleId-preserving, so it is not offered as a rewrite here; candidate_rewrites is empty."),
            Vec::new(),
        ),
        ShapeError::NestedTemporal { path } => (
            RefusalKind::NestedTemporal,
            "a temporal construct may sit only at the tail root or under a root-level `|` (pattern::shape_error)".to_string(),
            format!("temporal construct at `{path}` is nested inside a sequence/star, where its read-point-anchored carrier does not apply: one state instance per split point would be needed. candidate_rewrites is empty because the rewrite that would compile asks a different question."),
            Vec::new(),
        ),
        ShapeError::NotOperandNotRoot { path } => (
            RefusalKind::MidStreamBoolean,
            "at most one complement, at the tail root, is eliminable into the mode".to_string(),
            format!("a second complement at `{path}`: law L2 (`~~P = P`) is not implemented in this slice, so the shape is refused rather than normalized. candidate_rewrites is empty."),
            Vec::new(),
        ),
    }
}

/// If `tail` contains exactly one `~Test(g)` below the root, return `g`.
fn single_complement_operand(tail: &Pattern) -> Option<u32> {
    fn find(p: &Pattern) -> Option<u32> {
        match p {
            Pattern::Not(inner) => match **inner {
                Pattern::Test(g) => Some(g),
                _ => None,
            },
            Pattern::Seq(a, b) | Pattern::Union(a, b) | Pattern::Intersect(a, b) => {
                match (find(a), find(b)) {
                    (None, None) => None,
                    (Some(g), None) | (None, Some(g)) => Some(g),
                    // two complements: the L5 rewrite is offered per-operand only when
                    // the shape is unambiguous, so refuse instead of guessing
                    _ => None,
                }
            }
            Pattern::Star(a) => find(a),
            _ => None,
        }
    }
    find(tail)
}

/// Build the L5 candidate (`~Test(g)` -> `Star(Test(!g))`), then **re-admit it** with
/// the same caps. Only a candidate that survives admission is printed.
fn try_l5_rewrite(
    policy: &Policy,
    rule: &Rule,
    tail: &Pattern,
    g: u32,
    caps: &Caps,
    store_horizon: usize,
    rep: &mut Report,
) -> Option<String> {
    let mut tmp = policy.clone();
    let neg = tmp.add_guard(
        &format!("!{}", policy.guards[g as usize].name),
        guard::g_not(policy.guards[g as usize].root.clone()),
    );
    let rewritten = subst_complement_test(tail, g, Pattern::Star(Box::new(Pattern::Test(neg))));
    let mut cand = rule.clone();
    cand.tail = rewritten;
    cand.id = format!("{}_l5", rule.id);
    tmp.rules.clear();
    tmp.rules.push(cand.clone());
    let mut scratch = Report::new();
    match admit_rule(&tmp, &cand, &[], caps, store_horizon, &mut scratch) {
        Ok(cr) => Some(format!(
            "{} {} ;",
            cand.mode.glyph(),
            pattern::render(&cr.tail)
        )),
        Err(_) => {
            rep.suggestions_withheld += 1;
            None
        }
    }
}

/// Replace `Not(Test(g))` occurrences with `repl`.
fn subst_complement_test(p: &Pattern, g: u32, repl: Pattern) -> Pattern {
    match p {
        Pattern::Not(inner) => {
            if matches!(**inner, Pattern::Test(x) if x == g) {
                repl
            } else {
                Pattern::Not(Box::new(subst_complement_test(inner, g, repl)))
            }
        }
        Pattern::Seq(a, b) => Pattern::Seq(
            Box::new(subst_complement_test(a, g, repl.clone())),
            Box::new(subst_complement_test(b, g, repl)),
        ),
        Pattern::Union(a, b) => Pattern::Union(
            Box::new(subst_complement_test(a, g, repl.clone())),
            Box::new(subst_complement_test(b, g, repl)),
        ),
        Pattern::Star(a) => Pattern::Star(Box::new(subst_complement_test(a, g, repl))),
        other => other.clone(),
    }
}
