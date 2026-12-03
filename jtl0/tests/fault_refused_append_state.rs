// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Gate: a refused append may change what the store is, so it may not leave behind an invariant
//! that the **next** call asserts. One arm per refusal variant that can reject a *first timed*
//! append, a table arm over all of them, the decide-path leg, and the counter leg.
//!
//! **The defect this owns (design rule D11).** `Store::check_append_time` runs first on every
//! timed ingest and, for a store that had no time basis, it *opens* one: `self.timed = true`. After
//! it, four more checks can still refuse the same append — typing, value content, kind packing,
//! horizon, field pool — and the store is then **timed with no committed stamp**. Before the fix
//! the next timed append read that stamp with
//! `.expect("a timed store holds at least one timestamp")`, i.e. it asserted an invariant the
//! refusal one call earlier had already broken. One bad first event from the stream kills the host
//! process, on the path whose whole discipline is a typed refusal. The original reproduction was the
//! oversized-value route; the same state is reachable through four other refusals. This gate exists
//! because a *fixed* crash is not a *closed class*.
//!
//! **The law this gate pins (D11).** A function that can refuse must not leave state that a later
//! invariant relies on. Here the surviving state is legitimate and deliberate — the time basis is a
//! property of the *stream*, not of the event that was refused — so the closure is not to roll it
//! back but to make every later read total: the newest stamp *seen* is
//! `max(newest committed, newest capacity-refused)`, and when neither exists there is no order to
//! violate yet. Two consequences, asserted per variant:
//!
//! * a **capacity** refusal (`ValueContentExceeded`, `FieldPoolExceeded`, `HorizonExceeded`) declined
//!   evidence that existed, so its stamp enters the ordering law (an older append comes back
//!   `OutOfOrderTime`) and poisons the windows that would have covered it
//!   (`Uncertified(Truncated)`);
//! * a **typing / unit** refusal (`MalformedEvent`, `KindIdExceeded`, `TimeUnitUndeclared`,
//!   `TimeUnitImplausible`) means the caller never made a valid statement about that event, so its
//!   stamp is not evidence and does **not** order the stream — a later, older stamp is accepted. A
//!   unit refusal may not even half-open the axis: `is_timed()` stays false.
//!
//! **`KindIdExceeded` is reachable, but only from a raised kind ceiling.** The store's packing holds
//! a kind id in [`KIND_ID_BITS`] bits ([`MAX_ENTRY_KIND_ID`] = 65 535) while `Schema`'s default
//! ceiling is 1 024, so at the shipped `Caps::max_event_kinds` the packing guard is dead code —
//! `Schema::check_fields` refuses an undeclared id first, as `MalformedEvent`. It becomes live at
//! `Schema::with_max_kinds(> 65 535)`, the caller-raised twin of that cap, and `kind_id_wide` builds
//! exactly that shape (65 537 declared kinds, the last one past the packing). Pinned here rather
//! than assumed: "unreachable" is a claim about a cap another module owns.
//!
//! **Mutation control: `fault-refused-first-append-assert`.** Restores the pre-fix read —
//! `times.last().expect(...)` — and nothing else. It reddens **8 of the 11 arms**: the six variant
//! arms whose second leg appends into a half-open axis (`malformed_event`, `kind_id_wide`,
//! `value_content`, `field_pool`, `horizon_full`, `mixed_basis`), the table arm (six panic rows, one
//! per variant), and `the_decide_path_answers_over_a_half_open_axis`. It leaves three green —
//! `unit_undeclared` and `stamp_implausible` (those pin the other half of the law, that a refused
//! stamp may not open the axis at all, and the pre-fix code was already total there) and
//! `each_refusal_variant_moves_its_own_counter` (one refusal per store, so it never reaches the read
//! the mutant broke). What this mutant says about **G16** matters more than the red: the restored line
//! carries a `panic-ok:` exemption, and `tools/check-panic-discipline.sh` was green
//! beside it. The grep cannot see an exemption whose *reason is false* — "invariant set by
//! check_append_time" named an invariant a refusal path broke. G16 is the tripwire for an unexempted
//! site; only this gate can see a lie.
//!
//! Run: `cargo test --release --test fault_refused_append_state`
//! Red demo: `cargo test --release --features fault-refused-first-append-assert --test fault_refused_append_state`

use std::any::Any;

use jtl0::admit::{load, Caps, Mode, Policy, Rule};
use jtl0::eval::{Monitor, UncertifiedWhy, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::{Store, StoreError, FIELD_POOL_SLOT_BYTES, MAX_ENTRY_KIND_ID};
use jtl0::value::{Event, Schema, Sort, TimeUnit, Value};

/// The stamp the refused first append carries. Every variant refuses *this* append.
const BAD: i64 = 100;
/// A stamp after it: the call that, before the fix, was the crash.
const AFTER: i64 = 101;
/// A stamp before it. Whether the refused moment orders the stream is the per-variant difference
/// between a capacity refusal and a typing one, and both answers have to be typed.
const BEFORE: i64 = 50;

/// The window the decide-path leg asks about: `[AFTER - WINDOW, AFTER]` covers the refused `BAD`.
const WINDOW: i64 = 8;

/// `t2` is the kind every arm appends cleanly; `t3` carries an `Entity` payload — the value form a
/// per-value content ceiling refuses — and its third slot is what a field-pool ceiling refuses.
const T2: &[(&str, Sort)] = &[("who", Sort::Int), ("flag", Sort::Int)];
const T3: &[(&str, Sort)] = &[("who", Sort::Int), ("flag", Sort::Int), ("payload", Sort::Entity)];
const KIND_T2: u32 = 0;
const KIND_T3: u32 = 1;

/// The pool that holds exactly one `t2` event: enough for the clean append, not enough for `t3`.
const POOL_TWO_SLOTS: usize = 2 * FIELD_POOL_SLOT_BYTES;
/// Wide enough for a `t3` event's three slots, so there the content ceiling is what refuses.
const POOL_THREE_SLOTS: usize = 3 * FIELD_POOL_SLOT_BYTES;
/// A per-value content ceiling that a 4 KiB `Entity` is over and an 8 B one is under.
const VALUE_CEILING: usize = 512;

fn schema() -> Schema {
    let mut s = Schema::new();
    assert!(s.declare_time_unit(TimeUnit::Millis), "panic-ok: fixture unit");
    assert!(
        s.declare_max_rate(1),
        "panic-ok: one event per unit keeps `rate x within(T)` inside this fixture's horizon"
    );
    s.add_kind("t2", T2).expect("panic-ok: fixture kind");
    s.add_kind("t3", T3).expect("panic-ok: fixture kind");
    s
}

/// The same two kinds with **no** declared time unit: a declared stamp against this schema is a
/// `TimeUnitUndeclared` refusal.
fn schema_without_unit() -> Schema {
    let mut s = Schema::new();
    s.add_kind("t2", T2).expect("panic-ok: fixture kind");
    s.add_kind("t3", T3).expect("panic-ok: fixture kind");
    s
}

/// A schema whose kind ceiling is raised past the store's packing, so the **last** declared kind sits
/// one id above [`MAX_ENTRY_KIND_ID`]. Only such a caller can make `KindIdExceeded` live — see the
/// module header. `k{i}` for i in `0..=65_536`; `k0` is the one the follow-up appends use.
fn wide_kind_schema() -> Schema {
    let last = MAX_ENTRY_KIND_ID as usize + 1; // the first id the packing cannot hold
    let mut s = Schema::with_max_kinds(last + 1);
    assert!(
        s.declare_time_unit(TimeUnit::Millis),
        "panic-ok: fixture unit"
    );
    for i in 0..=last {
        s.add_kind(&format!("k{i}"), &[("who", Sort::Int)])
            .expect("panic-ok: the ceiling above is one past this loop");
    }
    s
}

/// One keyed `past(1, WINDOW)` rule carrying `within(WINDOW)`, so the decide path can be asked about
/// a window that covers a refused moment and must answer rather than guess.
fn policy() -> Policy {
    let mut p = Policy::new(schema());
    let hot = p.add_guard("hot", g_cmp(g_field("flag"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("t2", Mode::Forbid, pattern::past(1, WINDOW as usize, hot))
            .on_kind(KIND_T2)
            .partitioned(&["who"], &[])
            .within(WINDOW),
    );
    p
}

fn caps() -> Caps {
    Caps {
        max_time_window: Some(WINDOW),
        max_window: WINDOW as usize,
        max_rules: 2,
        max_keys_per_rule: 16,
        max_state_bytes_per_rule: 1 << 20,
        max_state_bytes_total: 1 << 21,
        ..Caps::default()
    }
}

/// `who = 7, flag = 1` — the values the policy's key and guard both read. For `t3`, a payload inside
/// the content ceiling.
fn clean(kind: u32) -> Vec<Value> {
    match kind {
        KIND_T2 => vec![Value::Int(7), Value::Int(1)],
        _ => vec![Value::Int(7), Value::Int(1), Value::Entity("t".repeat(8))],
    }
}

/// The `StoreError` variant name, without matching on payload numbers (the payloads are other gates'
/// claims; this one is about which mechanism answered).
fn refused_as(e: &StoreError) -> String {
    match e {
        StoreError::HorizonExceeded { .. } => "HorizonExceeded".to_string(),
        StoreError::MalformedEvent(_) => "MalformedEvent".to_string(),
        StoreError::FieldPoolExceeded { .. } => "FieldPoolExceeded".to_string(),
        StoreError::OutOfOrderTime { .. } => "OutOfOrderTime".to_string(),
        StoreError::MixedTimeBase { .. } => "MixedTimeBase".to_string(),
        StoreError::TimeUnitUndeclared { .. } => "TimeUnitUndeclared".to_string(),
        StoreError::TimeUnitImplausible { .. } => "TimeUnitImplausible".to_string(),
        StoreError::KindIdExceeded { .. } => "KindIdExceeded".to_string(),
        StoreError::ValueContentExceeded { .. } => "ValueContentExceeded".to_string(),
        StoreError::StaleDecision { .. } => "StaleDecision".to_string(),
    }
}

fn answered(r: &Result<(), StoreError>) -> String {
    match r {
        Ok(()) => "Ok".to_string(),
        Err(e) => refused_as(e),
    }
}

/// One refusal that can reject a **first timed** append, and everything this gate needs to know
/// about it: which ceiling answers, what state it leaves, and what the next call must get back.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Variant {
    /// Typing: the event does not match its kind, so nothing about it was ever committed.
    MalformedEvent,
    /// Kind packing: the id is declared (a raised kind ceiling) but the record cannot hold it.
    KindIdWide,
    /// Capacity: one value carries more than the declared per-value ceiling.
    ValueContent,
    /// Capacity: the append would take the field pool past its declared bound.
    FieldPool,
    /// Capacity: the retained-entry ceiling is full — at horizon 0 that is the *first* append.
    HorizonFull,
    /// Time gate: a declared stamp against a schema that never declared a unit.
    UnitUndeclared,
    /// Time gate: a stamp implausible for the declared unit.
    StampImplausible,
    /// The half-open axis: after a refused first timed append, an undeclared append.
    MixedBasis,
}

impl Variant {
    const ALL: &'static [Variant] = &[
        Variant::MalformedEvent,
        Variant::KindIdWide,
        Variant::ValueContent,
        Variant::FieldPool,
        Variant::HorizonFull,
        Variant::UnitUndeclared,
        Variant::StampImplausible,
        Variant::MixedBasis,
    ];

    fn name(&self) -> &'static str {
        match self {
            Variant::MalformedEvent => "malformed_event",
            Variant::KindIdWide => "kind_id_wide",
            Variant::ValueContent => "value_content",
            Variant::FieldPool => "field_pool",
            Variant::HorizonFull => "horizon_full",
            Variant::UnitUndeclared => "unit_undeclared",
            Variant::StampImplausible => "stamp_implausible",
            Variant::MixedBasis => "mixed_basis",
        }
    }

    /// The horizon this variant's store is sized with.
    fn horizon(&self) -> usize {
        match self {
            Variant::HorizonFull => 0,
            _ => 16,
        }
    }

    /// The declared `max_field_pool_bytes` for this variant's store.
    fn pool_bytes(&self) -> usize {
        match self {
            Variant::FieldPool => POOL_TWO_SLOTS,
            _ => POOL_THREE_SLOTS,
        }
    }

    /// The refusal this variant must produce — the identity of the mechanism, not just "an error".
    fn expected(&self) -> &'static str {
        match self {
            Variant::MalformedEvent | Variant::MixedBasis => "MalformedEvent",
            Variant::KindIdWide => "KindIdExceeded",
            Variant::ValueContent => "ValueContentExceeded",
            Variant::FieldPool => "FieldPoolExceeded",
            Variant::HorizonFull => "HorizonExceeded",
            Variant::UnitUndeclared => "TimeUnitUndeclared",
            Variant::StampImplausible => "TimeUnitImplausible",
        }
    }

    /// Did this refusal decline evidence that existed? Only those stamps enter the ordering law, and
    /// only those poison a window.
    fn declined_evidence(&self) -> bool {
        matches!(
            self,
            Variant::ValueContent | Variant::FieldPool | Variant::HorizonFull
        )
    }

    /// The append that opens the time basis and is then refused. Always the first call on a fresh
    /// store, so the state under test is exactly "a refusal that already changed the store".
    fn first_append(self, st: &mut Store) -> Result<(), StoreError> {
        let r = match self {
            // Two values against a kind that declares three: a typing refusal, one step behind the
            // time gate that opened the axis.
            Variant::MalformedEvent | Variant::MixedBasis => st
                .append_timed_fields(&schema(), KIND_T3, &[Value::Int(7), Value::Int(1)], BAD)
                .map(|_| ()),
            Variant::KindIdWide => st
                .append_timed_fields(
                    &wide_kind_schema(),
                    MAX_ENTRY_KIND_ID + 1,
                    &[Value::Int(7)],
                    BAD,
                )
                .map(|_| ()),
            Variant::ValueContent => st
                .append_timed_fields(
                    &schema(),
                    KIND_T3,
                    &[Value::Int(7), Value::Int(1), Value::Entity("t".repeat(4096))],
                    BAD,
                )
                .map(|_| ()),
            Variant::FieldPool => st
                .append_timed_fields(&schema(), KIND_T3, &clean(KIND_T3), BAD)
                .map(|_| ()),
            Variant::HorizonFull => st
                .append_timed_fields(&schema(), KIND_T2, &clean(KIND_T2), BAD)
                .map(|_| ()),
            Variant::UnitUndeclared => st
                .append_timed_fields(
                    &schema_without_unit(),
                    KIND_T2,
                    &clean(KIND_T2),
                    BAD,
                )
                .map(|_| ()),
            Variant::StampImplausible => st
                .append_timed_fields(
                    &schema(),
                    KIND_T2,
                    &clean(KIND_T2),
                    TimeUnit::Millis.max_plausible() + 1,
                )
                .map(|_| ()),
        };
        r
    }

    /// The schema this variant's follow-up appends must present, since `check_append_time` reads the
    /// unit from it.
    fn follow_schema(self) -> Schema {
        match self {
            Variant::UnitUndeclared => schema_without_unit(),
            // The wide-ceiling schema is the only one that declares the kind this variant appends.
            Variant::KindIdWide => wide_kind_schema(),
            _ => schema(),
        }
    }

    /// The kind and values a follow-up append uses. `KindIdWide`'s schema declares only 1-field
    /// kinds, so it cannot use `t2`.
    fn follow_event(self) -> (u32, Vec<Value>) {
        match self {
            Variant::KindIdWide => (0, vec![Value::Int(7)]),
            _ => (KIND_T2, clean(KIND_T2)),
        }
    }

    /// A follow-up append at `stamp`, of a well-formed event for this variant's schema.
    fn follow(self, st: &mut Store, stamp: i64) -> Result<(), StoreError> {
        let (kind, values) = self.follow_event();
        st.append_timed_fields(&self.follow_schema(), kind, &values, stamp)
            .map(|_| ())
    }

    /// What an append stamped **before** the refused one must come back as. A capacity refusal's
    /// stamp orders the stream, so an older stamp is `OutOfOrderTime`; a typing refusal's stamp is
    /// not evidence, so an older stamp is accepted. `unit_undeclared` never even reached that law.
    fn older_leg(self) -> &'static str {
        match self {
            Variant::ValueContent | Variant::FieldPool | Variant::HorizonFull => "OutOfOrderTime",
            Variant::UnitUndeclared => "TimeUnitUndeclared",
            _ => "Ok",
        }
    }

    /// What the *later* well-formed append must come back as. Everything except a horizon-0 store
    /// and a schema with no unit is accepted — and being accepted is precisely what the pre-fix code
    /// could not do without panicking.
    fn later_leg(self) -> &'static str {
        match self {
            Variant::HorizonFull => "HorizonExceeded",
            Variant::UnitUndeclared => "TimeUnitUndeclared",
            _ => "Ok",
        }
    }

    /// Entries this variant's store holds after the later append.
    fn entries_after(self) -> usize {
        match self {
            // A horizon-0 store never admits anything, and a schema with no unit never admits a
            // declared stamp; the undeclared leg is checked separately.
            Variant::HorizonFull | Variant::UnitUndeclared => 0,
            _ => 1,
        }
    }

    /// Which store counters this variant is allowed to move, by name.
    fn counters(self) -> &'static [&'static str] {
        match self {
            // The typing route carries its diagnosis in the refusal, not in a level.
            Variant::MalformedEvent | Variant::MixedBasis => &[],
            Variant::KindIdWide => &["kind"],
            Variant::ValueContent => &["value", "capacity"],
            Variant::FieldPool => &["pool", "capacity"],
            Variant::HorizonFull => &["capacity"],
            Variant::UnitUndeclared | Variant::StampImplausible => &["time"],
        }
    }
}

/// The whole shape for one variant, as a list of broken laws (empty = green). Failures are *returned*
/// rather than asserted so the table arm can collect every variant's failures in one run, and so a
/// panic in the engine cannot hide a law that also broke.
fn check_variant(v: Variant) -> Vec<String> {
    let mut fails: Vec<String> = Vec::new();
    let fail = |f: &mut Vec<String>, m: String| f.push(m);

    // Leg 1 — the refusal, and the state it leaves behind.
    let (mut st, first) = {
        let mut s = Store::with_pool(v.horizon(), v.horizon(), v.pool_bytes())
            .with_value_ceiling(VALUE_CEILING);
        let r = v.first_append(&mut s);
        (s, r)
    };
    if answered(&first) != v.expected() {
        fail(&mut fails, format!(
            "{}: the first timed append must be refused as {}, came back {}",
            v.name(),
            v.expected(),
            answered(&first)
        ));
    }
    // The time basis is a property of the stream, so a refusal that ran *after* the time gate leaves
    // it open — that is the half-open axis this gate is about. A time-gate refusal must not open it.
    let axis_open = !matches!(v, Variant::UnitUndeclared | Variant::StampImplausible);
    if st.is_timed() != axis_open {
        fail(&mut fails, format!(
            "{}: is_timed() = {} after the refusal; the time gate {} have opened it",
            v.name(),
            st.is_timed(),
            if axis_open { "must" } else { "must not" }
        ));
    }
    if st.len() != 0 {
        fail(&mut fails, format!(
            "{}: a refused append committed {} entries; the history must be exactly as it was",
            v.name(),
            st.len()
        ));
    }
    // The newest stamp *seen* is the mark every window is measured against. A refusal that declined
    // evidence that existed holds that mark with nothing committed; a typing refusal holds nothing,
    // because no valid statement about time was made.
    let hw_expected: Option<i64> = if v.declined_evidence() { Some(BAD) } else { None };
    if st.evidence_high_water() != hw_expected {
        fail(&mut fails, format!(
            "{}: evidence_high_water() = {:?}, expected {:?} — {}",
            v.name(),
            st.evidence_high_water(),
            hw_expected,
            if v.declined_evidence() {
                "a capacity refusal declines evidence, so its stamp counts"
            } else {
                "a typing/unit refusal made no valid statement about time, so its stamp does not"
            }
        ));
    }
    if st.newest_time().is_some() {
        fail(&mut fails, format!(
            "{}: a timed store with nothing committed must report newest_time() = None, got {:?}",
            v.name(),
            st.newest_time()
        ));
    }

    // Leg 2 — an append stamped before the refused one. Both possible answers are laws; neither may
    // be a panic. On a second store, because leg 3 needs the mark to be untouched.
    let (mut st2, _) = {
        let mut s = Store::with_pool(v.horizon(), v.horizon(), v.pool_bytes())
            .with_value_ceiling(VALUE_CEILING);
        let r = v.first_append(&mut s);
        (s, r)
    };
    let older = v.follow(&mut st2, BEFORE);
    if answered(&older) != v.older_leg() {
        fail(&mut fails, format!(
            "{}: an append stamped {BEFORE} after the refusal came back {}, expected {}",
            v.name(),
            answered(&older),
            v.older_leg()
        ));
    }

    // Leg 3 — the later well-formed append. This is the call that used to assert.
    let later = v.follow(&mut st, AFTER);
    if answered(&later) != v.later_leg() {
        fail(&mut fails, format!(
            "{}: the append stamped {AFTER} after the refusal came back {}, expected {}",
            v.name(),
            answered(&later),
            v.later_leg()
        ));
    }

    // Leg 4 — the axis and the entry array stay position-aligned, so a window floor can never read
    // the wrong event's stamp, and no stamp slot exists that no entry owns.
    if st.len() != v.entries_after() {
        fail(&mut fails, format!(
            "{}: the store holds {} entries after the later leg, expected {}",
            v.name(),
            st.len(),
            v.entries_after()
        ));
    }
    for i in 0..st.len() {
        if st.is_timed() != st.time_at(i).is_some() {
            fail(&mut fails, format!(
                "{}: entry {i} of {} — is_timed() = {} but time_at({i}) = {:?}",
                v.name(),
                st.len(),
                st.is_timed(),
                st.time_at(i)
            ));
        }
    }
    if st.is_timed() && st.time_at(st.len()).is_some() {
        fail(&mut fails, format!(
            "{}: the time index is longer than the entry array ({} entries, a stamp at index {})",
            v.name(),
            st.len(),
            st.len()
        ));
    }
    let first_pos = st.first_pos();
    for (i, e) in st.entries().iter().enumerate() {
        if e.pos != first_pos + i as u64 {
            fail(&mut fails, format!(
                "{}: entry {i} is tagged pos {}, expected {} (first_pos {})",
                v.name(),
                e.pos,
                first_pos + i as u64,
                first_pos
            ));
        }
        if st.at(e.pos).is_none() {
            fail(&mut fails, format!("{}: entry at pos {} does not resolve", v.name(), e.pos));
        }
    }

    // Leg 5 — the variant's own extra law.
    match v {
        // The half-open axis must answer an undeclared append with `MixedTimeBase`, not by reading a
        // stamp that was never committed. Before the fix the assert ran ahead of this refusal, so an
        // unrelated law was decided by the earlier refusal.
        Variant::MixedBasis => {
            let r = st
                .append_timed_fields(
                    &schema(),
                    KIND_T2,
                    &clean(KIND_T2),
                    jtl0::value::UNDECLARED_TIME,
                )
                .map(|_| ());
            if answered(&r) != "MixedTimeBase" {
                fail(&mut fails, format!(
                    "mixed_basis: an undeclared append into a half-open axis came back {}, \
                     expected MixedTimeBase",
                    answered(&r)
                ));
            }
        }
        // A schema with no unit never opened an axis, so the undeclared posture still works and
        // stays undeclared: the refusal did not half-open the basis either way.
        Variant::UnitUndeclared => {
            let r = st
                .append_fields(&schema_without_unit(), KIND_T2, &clean(KIND_T2))
                .map(|_| ());
            if answered(&r) != "Ok" {
                fail(&mut fails, format!(
                    "unit_undeclared: an undeclared append against a unit-less schema came back {}, \
                     expected Ok",
                    answered(&r)
                ));
            }
            if st.is_timed() || st.len() != 1 || st.time_at(0).is_some() {
                fail(&mut fails, format!(
                    "unit_undeclared: after an undeclared append, is_timed() = {}, len = {}, \
                     time_at(0) = {:?}",
                    st.is_timed(),
                    st.len(),
                    st.time_at(0)
                ));
            }
        }
        _ => {}
    }
    fails
}

/// `catch_unwind` turns an engine panic into a row instead of an abort, so one run names every
/// broken variant. The panic payload is reported verbatim: under the mutant it is the pre-fix
/// assert's own message.
fn check_variant_catch(v: Variant) -> Result<Vec<String>, String> {
    let name = v.name();
    std::panic::catch_unwind(move || check_variant(v)).map_err(|p| panic_message(&p, name))
}

fn panic_message(p: &Box<dyn Any + Send>, name: &str) -> String {
    let msg = if let Some(s) = p.downcast_ref::<&str>() {
        (*s).to_string()
    } else if let Some(s) = p.downcast_ref::<String>() {
        s.clone()
    } else {
        "unprintable payload".to_string()
    };
    format!("{name}: the engine panicked instead of refusing: {msg}")
}

// ---------------- one arm per refusal variant, plus the time-gate pair ----------------

#[test]
fn malformed_event_first_append_leaves_no_broken_invariant() {
    report(&Variant::MalformedEvent, check_variant(Variant::MalformedEvent));
}

#[test]
fn kind_id_wide_first_append_leaves_no_broken_invariant() {
    report(&Variant::KindIdWide, check_variant(Variant::KindIdWide));
}

#[test]
fn value_content_first_append_leaves_no_broken_invariant() {
    report(&Variant::ValueContent, check_variant(Variant::ValueContent));
}

#[test]
fn field_pool_first_append_leaves_no_broken_invariant() {
    report(&Variant::FieldPool, check_variant(Variant::FieldPool));
}

#[test]
fn horizon_full_first_append_leaves_no_broken_invariant() {
    report(&Variant::HorizonFull, check_variant(Variant::HorizonFull));
}

#[test]
fn unit_undeclared_first_append_does_not_half_open_the_axis() {
    report(&Variant::UnitUndeclared, check_variant(Variant::UnitUndeclared));
}

#[test]
fn stamp_implausible_first_append_does_not_half_open_the_axis() {
    report(&Variant::StampImplausible, check_variant(Variant::StampImplausible));
}

#[test]
fn mixed_basis_into_a_half_open_axis_is_a_typed_refusal() {
    report(&Variant::MixedBasis, check_variant(Variant::MixedBasis));
}

fn report(v: &Variant, fails: Vec<String>) {
    println!(
        "G-refused-append-state arm {}: refusal={}, declined_evidence={}, older_stamp_leg={}, \
         later_leg={}, laws_broken={}",
        v.name(),
        v.expected(),
        v.declined_evidence(),
        v.older_leg(),
        v.later_leg(),
        fails.len(),
    );
    for f in &fails {
        println!("  RED {f}");
    }
    assert!(fails.is_empty(), "panic-ok: every broken law is printed above");
}

/// The table arm: all eight variants in one run, each under `catch_unwind`, so a crash class gets a
/// **table** rather than the first abort in the process. Multi-assert gates must collect failures
/// independently (the g57 lesson), and for a crash class that is the difference between naming one
/// broken variant and naming all of them.
#[test]
fn every_refusal_variant_leaves_no_broken_invariant() {
    let mut rows: Vec<String> = Vec::new();
    let mut failures: Vec<String> = Vec::new();
    for v in Variant::ALL {
        match check_variant_catch(*v) {
            Ok(fails) if fails.is_empty() => rows.push(format!(
                "  {:<18} refusal={:<19} next append answers; axis, entries and counters hold",
                v.name(),
                v.expected()
            )),
            Ok(fails) => {
                rows.push(format!("  {:<18} RED ({} law(s))", v.name(), fails.len()));
                for f in fails {
                    println!("  RED {f}");
                    failures.push(f);
                }
            }
            Err(msg) => {
                rows.push(format!("  {:<18} RED (engine panicked)", v.name()));
                println!("  RED {msg}");
                failures.push(msg);
            }
        }
    }
    println!("G-refused-append-state: every refusal that can reject a first timed append");
    for r in &rows {
        println!("{r}");
    }
    assert!(
        failures.is_empty(),
        "panic-ok: every failing variant is printed above ({} law(s) broken)",
        failures.len()
    );
}

/// The store half of the class is only half of it: the **answer** path also reads the state a refusal
/// left behind. A timed store with no committed entry and a refused stamp must answer
/// `Uncertified(Truncated)` about a window covering that moment — never a certified answer over
/// evidence the store declined to hold. The control is the typing refusal, which declined nothing
/// that existed, so an empty history is simply empty and `Allow` is the honest certified answer.
#[test]
fn the_decide_path_answers_over_a_half_open_axis() {
    let out = load(&policy(), &caps(), 64);
    assert!(out.accepted(), "panic-ok: fixture policy: {:?}", out.refusals);
    let loaded = out.loaded;
    let mut rows: Vec<String> = Vec::new();

    for v in [Variant::MalformedEvent, Variant::ValueContent] {
        let (mut st, first) = {
            let mut s = Store::with_pool(v.horizon(), v.horizon(), v.pool_bytes())
                .with_value_ceiling(VALUE_CEILING);
            let r = v.first_append(&mut s);
            (s, r)
        };
        assert_eq!(
            answered(&first),
            v.expected(),
            "panic-ok: the probe leg is the refused case, got {first:?}"
        );
        let mut mon = Monitor::new(&loaded);
        let mut rep = Report::default();
        mon.commit(&loaded, &st, &mut rep);
        let before = mon.decide(
            &loaded,
            &st,
            "t2",
            &Event::at(KIND_T2, clean(KIND_T2), AFTER),
            1 << 20,
            &mut rep,
        );
        // Over a store that holds nothing, the only difference between the two variants is whether a
        // moment inside this candidate's window was refused. That must show up in the verdict.
        match v {
            Variant::ValueContent => match &before {
                Verdict::Uncertified(u) => {
                    assert_eq!(u.why, UncertifiedWhy::Truncated, "fail closed, and say why")
                }
                other => panic!(
                    "panic-ok: a window covering refused evidence may not answer {other:?}"
                ),
            },
            Variant::MalformedEvent => assert!(
                matches!(before, Verdict::Allow),
                "a typing refusal declined nothing that existed, so an empty history is an \
                 empty history: {before:?}"
            ),
            _ => unreachable!("the loop above names only these two variants"), // panic-ok: a fixture-loop invariant, not an input path
        }

        // The append that used to be the crash, then the same question with evidence in the store.
        st.append_timed_fields(&schema(), KIND_T2, &clean(KIND_T2), AFTER)
            .expect("panic-ok: a well-formed later append is legal; pre-7e88a2e this call panicked");
        mon.commit(&loaded, &st, &mut rep);
        let after = mon.decide(
            &loaded,
            &st,
            "t2",
            &Event::at(KIND_T2, clean(KIND_T2), AFTER),
            1 << 20,
            &mut rep,
        );
        rows.push(format!(
            "  {:<18} empty store: {:<22} after one accepted append: {:<22} \
             window_fail_closed={} uncertified_truncated={}",
            v.name(),
            verdict_label(&before),
            verdict_label(&after),
            rep.window_fail_closed,
            rep.uncertified_truncated,
        ));
        match v {
            // Still poisoned: the refused stamp lies inside the window this candidate asks about, so
            // one accepted append does not make the window complete.
            Variant::ValueContent => {
                assert_eq!(
                    verdict_label(&after),
                    "uncertified(Truncated)",
                    "one accepted append does not un-poison a window that covers a refused moment"
                );
                // The fail-closed answer is also a counted one. This route's level is
                // `window_fail_closed`, not `uncertified_truncated`: the window law has its own
                // counter, and the arm reads the level the mechanism actually moves.
                assert!(
                    rep.window_fail_closed >= 2,
                    "both fail-closed asks must be counted: window_fail_closed = {}",
                    rep.window_fail_closed
                );
            }
            _ => assert_eq!(
                verdict_label(&after),
                "deny",
                "the typing refusal left no hole, so the same question is answered for real"
            ),
        }
    }
    println!("G-refused-append-state decide path over a half-open axis (window {WINDOW}):");
    for r in &rows {
        println!("{r}");
    }
}

fn verdict_label(v: &Verdict) -> String {
    match v {
        Verdict::Allow => "allow".to_string(),
        Verdict::Deny(_) => "deny".to_string(),
        Verdict::Uncertified(u) => format!("uncertified({:?})", u.why),
    }
}

/// The counters must move for the refusal that happened and not for the ones that did not: this
/// gate's arms read the store's own counters, so a level that moves for two mechanisms would make
/// the table arm weaker than it looks. Pinned per variant.
#[test]
fn each_refusal_variant_moves_its_own_counter() {
    let mut rows: Vec<String> = Vec::new();
    for v in Variant::ALL {
        let (st, _) = {
            let mut s = Store::with_pool(v.horizon(), v.horizon(), v.pool_bytes())
                .with_value_ceiling(VALUE_CEILING);
            let r = v.first_append(&mut s);
            (s, r)
        };
        let (pool, kind, value, time, cap) = (
            st.field_pool_refusals(),
            st.kind_id_refusals(),
            st.value_content_refusals(),
            st.time_refusals(),
            st.capacity_refusals(),
        );
        let got: Vec<&str> = [
            if kind == 1 { Some("kind") } else { None },
            if pool == 1 { Some("pool") } else { None },
            if value == 1 { Some("value") } else { None },
            if time == 1 { Some("time") } else { None },
            if cap == 1 { Some("capacity") } else { None },
        ]
        .into_iter()
        .flatten()
        .collect();
        // Each counter is either exactly 1 or exactly 0 for one refusal — a counter that moved twice
        // is as much a lie as one that did not move.
        assert!(
            pool <= 1 && kind <= 1 && value <= 1 && time <= 1 && cap <= 1,
            "{}: one refusal moved a counter twice (pool={pool} kind={kind} value={value} \
             time={time} capacity={cap})",
            v.name()
        );
        assert_eq!(
            got,
            v.counters().to_vec(),
            "{}: the refusal moved {got:?} (pool={pool} kind={kind} value={value} time={time} \
             capacity={cap}); expected {:?}",
            v.name(),
            v.counters()
        );
        assert_eq!(st.len(), 0, "{}: the refusal committed an entry", v.name());
        rows.push(format!(
            "  {:<18} counters moved: [{}]",
            v.name(),
            if got.is_empty() { "none — the diagnosis is in the refusal".to_string() } else { got.join(", ") }
        ));
    }
    println!("G-refused-append-state counters, one refusal per fresh store:");
    for r in &rows {
        println!("{r}");
    }
}
