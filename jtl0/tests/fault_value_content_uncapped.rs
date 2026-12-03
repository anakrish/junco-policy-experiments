// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Gate: the content a committed value **carries** is bounded by a declared cap, charged in the
//! unit it is held in, and a store that refuses to hold it fails closed.
//!
//! **The defect this owns.** `Caps::max_field_pool_bytes` prices a retained value as one
//! [`FIELD_POOL_SLOT_BYTES`] = 32 B slot whatever that value holds. A `Value::Entity` /
//! `Value::UninternedText` also carries its string, and before `Caps::max_value_bytes` nothing in
//! the caps bounded its length. The adversarial shape — 512 values of 65 536 B — retained **33 554 432 B**
//! of payload while the store charged **32 768 B** of slots: a 1 025× gap between the declared number
//! and the heap, invisible in the report because the real number was computed (`Store::approx_bytes`)
//! and thrown away. An earlier change made it visible (`store_content_bytes`); this gate owns the bound.
//!
//! Three claims, each with an arm that can fail:
//!
//! 1. **charged ≥ held.** `Store::charged_bytes` prices retained evidence as slots **plus** content,
//!    and it is graded against the independent walk (`Store::value_bytes_walk`, `Store::approx_bytes`),
//!    never against itself. A tally that stops being charged on some mutation route is the failure
//!    mode already seen for the content level, so every route — pooled append, named append, owned append,
//!    each cut — is walked against the maintained level in one arm.
//! 2. **oversized content is refused at the boundary, never truncated and never absorbed.**
//!    `StoreError::ValueContentExceeded`, on both ingest routes, leaving the history byte-for-byte as
//!    it was and counting `Report::store_value_refusals`.
//! 3. **the refusal is a capacity refusal, so it fails closed.** The evidence the store declined to
//!    hold advances `Store::evidence_high_water`, and a later `within(T)` ask whose window covers that
//!    moment answers `Uncertified(Truncated)` — never a count over whatever happens to be retained.
//!
//! The pair arms matter: `held_content_stays_inside_the_ceiling_the_caps_afford` is the one that says
//! the ceiling is a *memory* bound rather than a counter, and it is measured against live heap.
//!
//! Four mutation controls, one per claim this gate makes. Each restores one defect and nothing else,
//! and each must go red here:
//!
//! * `fault-uncapped-value-content` — the refusal is removed, so a value is priced as one slot
//!   whatever it carries again. Red on 6 of 8 arms: the two refusal arms, the named-route arm, the
//!   fail-closed pair, the ceiling arm, and the ordering arm.
//! * `fault-value-level-no-decrement` — the content tally stops subtracting on the removal route.
//!   Red on the differential arm (`the_content_charge_matches_the_walk_after_every_mutation_route`).
//! * `fault-walk-sees-only-slot-cost` — the independent walk goes back to slot pricing, i.e. the
//!   check goes blind while the code stays right. Red on the two charge-unit arms and the differential.
//! * `fault-capacity-retention-absorbs-refusal` — the refusal is returned but not recorded as a
//!   capacity refusal, so nothing poisons the window that covered the refused evidence. Red on the
//!   fail-closed arms.
//!
//! Run: `cargo test --release --test fault_value_content_uncapped`
//! Red demo: `cargo test --release --features fault-uncapped-value-content --test fault_value_content_uncapped`.

use jtl0::admit::{load, Caps, Mode, Policy, Rule};
use jtl0::eval::{Monitor, UncertifiedWhy, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::{Store, StoreError, FIELD_POOL_SLOT_BYTES};
use jtl0::value::{Event, Schema, Sort, TimeUnit, Value};

mod common;

// The live-heap arm needs the shared per-thread counting allocator; `src/` never sees an allocator.
#[global_allocator]
static COUNTING: common::measure::Counting = common::measure::Counting;

/// The declared ceiling the wide arms use: 64 KiB of retained content per value.
const WIDE: usize = 65_536;

/// The adversarial payload width. `Value::Entity(s)` retains `s.len() + 8`, so this payload lands
/// **exactly** at the ceiling and is accepted; `entity(WIDE)` is one slot over it and is refused.
const WIDE_PAYLOAD: usize = WIDE - 8;

/// `who` is the Int partition key, `flag` drives the guard, `payload` is the value form that
/// carries its string with the event.
const FIELDS: &[(&str, Sort)] = &[("who", Sort::Int), ("flag", Sort::Int), ("payload", Sort::Entity)];

fn schema(fields: &[(&'static str, Sort)]) -> Schema {
    let mut s = Schema::new();
    assert!(s.declare_time_unit(TimeUnit::Millis), "panic-ok: fixture unit");
    assert!(
        s.declare_max_rate(1),
        "panic-ok: one event per unit keeps `rate x within(T)` inside these fixtures' horizon"
    );
    s.add_kind("t0", fields).expect("panic-ok: fixture kinds are legal");
    s
}

/// One keyed `past(1, window)` rule carrying `within(window)`, so a window can be *placed* and a
/// known-incomplete window is a question the engine answers rather than one it guesses.
fn keyed_policy(window: usize, fields: &[(&'static str, Sort)]) -> Policy {
    let mut p = Policy::new(schema(fields));
    let hot = p.add_guard("hot", g_cmp(g_field("flag"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("t0", Mode::Forbid, pattern::past(1, window, hot))
            .on_kind(0)
            .partitioned(&["who"], &[])
            .within(window as i64),
    );
    p
}

fn caps(window: usize) -> Caps {
    Caps {
        max_time_window: Some(window as i64),
        max_window: window,
        max_rules: 2,
        max_keys_per_rule: 16,
        max_state_bytes_per_rule: 1 << 20,
        max_state_bytes_total: 1 << 21,
        ..Caps::default()
    }
}

/// A store sized from declared numbers, with the per-value ceiling the load published. The point of
/// `with_value_ceiling` is that the ceiling a run enforces is the ceiling a load reported, rather
/// than a number re-typed at the call site.
fn store_with(horizon: usize, pool_bytes: usize, max_value_bytes: usize) -> Store {
    Store::with_pool(horizon, horizon, pool_bytes).with_value_ceiling(max_value_bytes)
}

fn entity(len: usize) -> Value {
    Value::Entity("t".repeat(len))
}

// ------------------------------------------------------- charged bytes vs bytes held ----

/// Probe: under 64 KiB values, the charge tracks the heap. Before this change the same shape charged
/// 32 B per value and retained 65 560; the invariant `charged >= held` was violated by three orders of
/// magnitude and nothing in the report could see it.
#[test]
fn wide_values_are_charged_in_the_unit_they_are_held_in() {
    let horizon = 96usize;
    let l = load_ok(&keyed_policy(8, FIELDS), &caps(8), horizon);
    let sch = schema(FIELDS);
    let mut st = store_with(horizon, horizon * FIELDS.len() * FIELD_POOL_SLOT_BYTES, WIDE);
    let mut mon = Monitor::new(&l);
    let mut rep = Report::default();
    for i in 0..64 {
        st.append_timed_fields(
            &sch,
            0,
            &[Value::Int(1), Value::Int(1), entity(WIDE_PAYLOAD)],
            i as i64 + 1,
        )
        .expect("panic-ok: a value exactly at the declared ceiling is accepted");
        mon.commit(&l, &st, &mut rep);
    }

    // The content level and its independent walk agree, and the charge is not below the walk.
    assert_eq!(
        st.value_bytes(),
        st.value_bytes_walk(),
        "the maintained content level must equal the walk over the same values"
    );
    let walk = st.approx_bytes();
    assert!(
        st.charged_bytes() >= walk,
        "charged {} B must never fall below the {} B the store actually holds",
        st.charged_bytes(),
        walk
    );
    assert_eq!(
        st.charged_bytes(),
        walk,
        "and the charge is the same quantity in the same unit, not a loose upper bound"
    );

    // The pre-fix number — pool slots alone — is published beside the charge so the amplification is
    // readable rather than assumed away: here the slot view would have understated the heap ~680x.
    assert!(
        st.charged_bytes() > 100 * st.field_pool_bytes(),
        "the content must dominate the slot charge ({} vs {} B), which is exactly the shape that \
         used to be charged as {} B",
        st.charged_bytes(),
        st.field_pool_bytes(),
        st.field_pool_bytes()
    );
    // What the declared caps entitle the store to hold, and what it holds: the bound is a number.
    assert!(
        st.charged_bytes() <= st.charged_ceiling_bytes(),
        "held {} B must sit inside the {} B the declared caps afford",
        st.charged_bytes(),
        st.charged_ceiling_bytes()
    );

    // The same pair from the report, so an operator sees it without reading the source.
    assert_eq!(rep.store_value_bytes, st.value_bytes() as u64);
    assert_eq!(rep.store_charged_bytes, st.charged_bytes() as u64);
    assert_eq!(rep.store_content_bytes, walk as u64);
    assert!(
        rep.store_charged_bytes >= rep.store_content_bytes,
        "the published invariant: charged {} >= content {}",
        rep.store_charged_bytes,
        rep.store_content_bytes
    );
    assert_eq!(rep.max_value_bytes, WIDE, "the ceiling the store enforces is the one published");
    println!(
        "G-value wide: pool {} B | content {} B | charged {} B | ceiling {} B | held/wide {}",
        st.field_pool_bytes(),
        st.value_bytes(),
        st.charged_bytes(),
        st.charged_ceiling_bytes(),
        st.value_bytes() / WIDE
    );
}

/// Control: with a one-byte payload, charged and content are the same order of magnitude, so the arm
/// above is measuring the payload and not the fixture's bookkeeping.
#[test]
fn a_narrow_value_is_charged_about_what_it_holds() {
    let horizon = 96usize;
    let sch = schema(FIELDS);
    let mut st = store_with(horizon, horizon * FIELDS.len() * FIELD_POOL_SLOT_BYTES, WIDE);
    for i in 0..64 {
        st.append_timed_fields(
            &sch,
            0,
            &[Value::Int(1), Value::Int(1), entity(1)],
            i as i64 + 1,
        )
        .expect("panic-ok: a 1 B value is inside every declared bound here");
    }
    assert!(
        st.charged_bytes() < 2 * st.approx_bytes() / 2 + 64,
        "narrow values are charged at what they hold: charged {} B, held {} B",
        st.charged_bytes(),
        st.approx_bytes()
    );
    assert_eq!(st.value_content_refusals(), 0, "nothing here should cross the ceiling");
    assert_eq!(st.value_bytes(), st.value_bytes_walk());
    // The unit `value_retained_bytes` charges: an `Int` costs 16 B, a 1 B `Entity` 9 B, so the widest
    // value on the row is the Int. The level reports what the store charged, not what the payload was.
    assert_eq!(st.value_bytes_max(), 16, "the widest retained value is published as a level");
}

/// The differential: the maintained level is graded against the walk after **every**
/// mutation route, so a route that writes or drops values without charging the tally reddens here
/// instead of publishing a quietly stale number.
#[test]
fn the_content_charge_matches_the_walk_after_every_mutation_route() {
    let horizon = 64usize;
    let sch = schema(FIELDS);
    let mut st = store_with(horizon, horizon * FIELDS.len() * FIELD_POOL_SLOT_BYTES, 4096);
    let check = |st: &Store, at: &str| {
        assert_eq!(
            st.value_bytes(),
            st.value_bytes_walk(),
            "content level and walk disagree {at}: {} vs {}",
            st.value_bytes(),
            st.value_bytes_walk()
        );
        assert!(
            st.charged_bytes() >= st.approx_bytes(),
            "charged below held {at}: {} vs {}",
            st.charged_bytes(),
            st.approx_bytes()
        );
    };
    check(&st, "on an empty store");
    // A value the ceiling refuses charges nothing: the history is unchanged, so the level is too.
    let before = st.value_bytes();
    let refused = st.append_timed_fields(&sch, 0, &[Value::Int(1), Value::Int(1), entity(4097)], 1);
    assert!(
        matches!(refused, Err(StoreError::ValueContentExceeded { .. })),
        "panic-ok: gate assertion, got {refused:?}"
    );
    assert_eq!(st.value_bytes(), before, "a refused append charges exactly nothing");
    check(&st, "after a refused append");

    // The timed pooled route.
    for i in 0..8i64 {
        st.append_timed_fields(
            &sch,
            0,
            &[Value::Int(i), Value::Int(1), entity((i * 100) as usize)],
            i + 2,
        )
        .expect("panic-ok: inside the declared bounds");
        check(&st, "after a timed pooled append");
    }

    // The untimed routes, on a store that declares no time basis (a timed store refuses an
    // undeclared stamp with `MixedTimeBase`, which is the law, not an accident).
    let mut ut = store_with(horizon, horizon * FIELDS.len() * FIELD_POOL_SLOT_BYTES, 4096);
    check(&ut, "on an empty untimed store");
    ut.append_fields(&sch, 0, &[Value::Int(9), Value::Int(1), entity(700)])
        .expect("panic-ok: inside the declared bounds");
    check(&ut, "after an untimed pooled append");
    ut.append(&sch, &Event::new(0, vec![Value::Int(10), Value::Int(1), entity(900)]))
        .expect("panic-ok: inside the declared bounds");
    check(&ut, "after a cloned &Event append");
    ut.append_owned(&sch, Event::new(0, vec![Value::Int(11), Value::Int(1), entity(1100)]))
        .expect("panic-ok: inside the declared bounds");
    check(&ut, "after an owned append");
    let named: [(&str, Value); 3] = [
        ("who", Value::Int(12)),
        ("flag", Value::Int(1)),
        ("payload", entity(1200)),
    ];
    ut.append_named(&sch, 0, &named).expect("panic-ok: inside the declared bounds");
    check(&ut, "after a named append");
    ut.append_named(
        &sch,
        0,
        &[
            ("who", Value::Int(13)),
            ("flag", Value::Int(1)),
            ("payload", entity(1300)),
        ],
    )
    .expect("panic-ok: inside the declared bounds");
    check(&ut, "after a second named append");
    st.truncate_front(2);
    check(&st, "after a timed store truncate_front(2)");
    ut.truncate_front(2);
    check(&ut, "after an untimed store truncate_front(2)");
    ut.truncate_to(2);
    check(&ut, "after an untimed store truncate_to(2)");
    // Each removal route. Every one of them goes through `truncate_front`, which is where the
    // subtraction lives; dropping it is the single mutation that reddens this arm.
    st.truncate_front(2);
    check(&st, "after truncate_front(2)");
    st.truncate_to(6);
    check(&st, "after truncate_to(6)");
    st.truncate_older_than(20, 4);
    check(&st, "after truncate_older_than");
    st.truncate_to(0);
    check(&st, "after emptying the store");
    assert_eq!(st.value_bytes(), 0, "an emptied store holds no content");
    st.append_timed_fields(&sch, 0, &[Value::Int(1), Value::Int(1), entity(64)], 100)
        .expect("panic-ok: inside the declared bounds");
    check(&st, "after appending to an emptied store");
    println!(
        "G-value tally: content {} B, charged {} B, held {} B, peak {} B, widest {} B",
        st.value_bytes(),
        st.charged_bytes(),
        st.approx_bytes(),
        st.value_bytes_peak(),
        st.value_bytes_max()
    );
}

// ------------------------------------------------------ the refusal at the boundary ----

fn load_ok(p: &Policy, c: &Caps, horizon: usize) -> jtl0::admit::LoadedPolicy {
    let out = load(p, c, horizon);
    assert!(out.accepted(), "{:?}", out.refusals);
    out.loaded
}

/// Probe: a value past the declared ceiling is **refused**, not truncated and not absorbed, on the
/// pooled route; the refusal names the field and both numbers, and leaves the history as it was.
#[test]
fn an_oversized_value_is_refused_at_append_and_leaves_the_history_unchanged() {
    let horizon = 32usize;
    let sch = schema(FIELDS);
    // The ceiling is inclusive: a value of exactly `limit` bytes of retained content is accepted,
    // one byte more is refused. `entity(n)` retains `n + 8`, so 1016 / 1017 straddle 1 024.
    let mut st = store_with(horizon, horizon * FIELDS.len() * FIELD_POOL_SLOT_BYTES, 1024);
    st.append_timed_fields(&sch, 0, &[Value::Int(1), Value::Int(1), entity(1016)], 1)
        .expect("panic-ok: a value exactly at the ceiling is accepted");
    let len_before = st.len();
    let bytes_before = st.approx_bytes();
    let err = st
        .append_timed_fields(&sch, 0, &[Value::Int(1), Value::Int(1), entity(1017)], 2)
        .expect_err("panic-ok: the arm asserts the refusal");
    match err {
        StoreError::ValueContentExceeded { field, bytes, limit } => {
            assert_eq!(field, 2, "the refusal names the offending field position");
            assert_eq!(bytes, 1025, "and the content it refused");
            assert_eq!(limit, 1024, "and the declared ceiling that bound it");
        }
        other => panic!("panic-ok: gate expected ValueContentExceeded, got {other:?}"),
    }
    assert_eq!(st.len(), len_before, "nothing was written");
    assert_eq!(st.approx_bytes(), bytes_before, "and nothing was truncated");
    assert_eq!(st.value_content_refusals(), 1, "the refusal is counted");
    assert_eq!(
        st.capacity_refusals(),
        1,
        "and counted as a capacity refusal, because the evidence is known-missing, not absent"
    );
    assert_eq!(st.field_pool_refusals(), 0, "the pool bound is a different bound");

    // The unit is the store's own content formula (`value_retained_bytes`): an `Int` charges 16 B, an
    // `Entity` charges its length + 8. So a 16 B ceiling admits exactly the fixed-width sorts and the
    // empty entity, and refuses `entity(9)` at 17 B — the boundary moves with the declared number, not
    // with the fixture, which is the arm that shows the check is a check. A ceiling of `0` is legal and
    // refuses *every* value, because no sort charges less than its fixed width.
    let mut shut = store_with(horizon, horizon * FIELDS.len() * FIELD_POOL_SLOT_BYTES, 0);
    assert!(matches!(
        shut.append_fields(&sch, 0, &[Value::Int(1), Value::Int(1), Value::Entity(String::new())]),
        Err(StoreError::ValueContentExceeded { field: 0, .. })
    ));
    assert_eq!(shut.value_content_refusals(), 1, "a ceiling of 0 refuses everything, counted");
    assert!(shut.is_empty(), "and nothing was written");

    let mut tight = store_with(horizon, horizon * FIELDS.len() * FIELD_POOL_SLOT_BYTES, 16);
    assert!(
        matches!(
            tight.append_fields(&sch, 0, &[Value::Int(1), Value::Int(1), Value::Entity(String::new())]),
            Ok(_)
        ),
        "at a 16 B ceiling the fixed-width sorts still land"
    );
    assert!(matches!(
        tight.append_fields(&sch, 0, &[Value::Int(1), Value::Int(1), entity(9)]),
        Err(StoreError::ValueContentExceeded { field: 2, bytes: 17, limit: 16 })
    ));
}

/// The named ingest route refuses the same value the pooled route refuses: two entry points, one
/// rule, no drift — the same reason `Schema::check_fields` is shared.
#[test]
fn the_named_append_route_refuses_the_same_value() {
    let horizon = 32usize;
    let sch = schema(FIELDS);
    let mut st = store_with(horizon, horizon * FIELDS.len() * FIELD_POOL_SLOT_BYTES, 512);
    let given: [(&str, Value); 3] = [
        ("who", Value::Int(1)),
        ("payload", entity(4096)),
        ("flag", Value::Int(1)),
    ];
    let err = st
        .append_named(&sch, 0, &given)
        .expect_err("panic-ok: the arm asserts the refusal");
    assert!(
        matches!(err, StoreError::ValueContentExceeded { field: 2, bytes: 4104, limit: 512 }),
        "the named route refuses the same value, naming its **declared** field position (the given          order was who, payload, flag; the kind declares who, flag, payload): {err:?}"
    );
    assert!(st.is_empty(), "and wrote nothing");
    // A malformed candidate is still a typing refusal, not a content refusal: the checks do not
    // displace each other.
    let bad: [(&str, Value); 3] = [
        ("who", Value::Int(1)),
        ("nope", entity(4096)),
        ("flag", Value::Int(1)),
    ];
    assert!(
        matches!(
            st.append_named(&sch, 0, &bad),
            Err(StoreError::MalformedEvent(_))
        ),
        "an undeclared field name is still MalformedEvent"
    );
}

// ------------------------------------------------ fail-closed on refused evidence ----

/// Probe: the refusal advances `evidence_high_water`, so a later window that would have covered that
/// moment is answered `Uncertified(Truncated)`. Control: the same trace with the value inside the
/// ceiling answers **certified** — which is what makes the fail-closed half a measurement.
#[test]
fn refused_evidence_makes_a_dependent_verdict_fail_closed_not_guess() {
    let window = 8usize;
    let horizon = 64usize;
    let run = |payload_len: usize| {
        let l = load_ok(&keyed_policy(window, FIELDS), &caps(window), horizon);
        let sch = schema(FIELDS);
        let mut st = store_with(horizon, horizon * FIELDS.len() * FIELD_POOL_SLOT_BYTES, 512);
        let mut mon = Monitor::new(&l);
        let mut rep = Report::default();
        for i in 0..6 {
            st.append_timed_fields(&sch, 0, &[Value::Int(7), Value::Int(1), entity(8)], i as i64 + 1)
                .expect("panic-ok: inside the declared bounds");
            mon.commit(&l, &st, &mut rep);
        }
        // The event the store refuses for content, stamped in the middle of the stream.
        let refused = st.append_timed_fields(
            &sch,
            0,
            &[Value::Int(7), Value::Int(1), entity(payload_len)],
            7,
        );
        // A later event, accepted, so the stream has moved past the refused stamp.
        st.append_timed_fields(&sch, 0, &[Value::Int(7), Value::Int(1), entity(8)], 8)
            .expect("panic-ok: inside the declared bounds");
        mon.commit(&l, &st, &mut rep);
        let verdict = mon.decide(
            &l,
            &st,
            "t0",
            &Event::at(0, vec![Value::Int(7), Value::Int(1), entity(8)], 8),
            1 << 20,
            &mut rep,
        );
        (refused, st, mon, rep, verdict)
    };

    let (refused, st, _mon, rep, verdict) = run(4096);
    assert!(
        matches!(refused, Err(StoreError::ValueContentExceeded { .. })),
        "panic-ok: the probe arm is the refused case, got {refused:?}"
    );
    assert_eq!(rep.store_value_refusals, 1);
    assert_eq!(st.capacity_refused_time(), Some(7), "the refused stamp is remembered");
    assert_eq!(st.evidence_high_water(), Some(8), "and the high-water moved past it");
    assert!(
        st.window_covers_refused(8, window as i64),
        "the window a later candidate asks about covers the refused moment"
    );
    match &verdict {
        Verdict::Uncertified(u) => {
            assert_eq!(u.why, UncertifiedWhy::Truncated, "fail closed, and say why");
            println!("G-value fail-closed: {:?}", u.why);
        }
        other => panic!(
            "panic-ok: a window with known-missing evidence may not answer {other:?}"
        ),
    }

    // Control: the identical trace with the value inside the ceiling answers a certified verdict.
    let (refused_ok, st_ok, _mon2, rep2, verdict_ok) = run(8);
    assert!(refused_ok.is_ok(), "nothing is refused in the control");
    assert_eq!(rep2.store_value_refusals, 0);
    assert!(st_ok.capacity_refused_time().is_none());
    assert!(
        matches!(verdict_ok, Verdict::Deny(_) | Verdict::Allow),
        "the control answers a verdict, which is what makes the arm above a measurement: {verdict_ok:?}"
    );
}

// ------------------------------------------------ the bound on memory, not on counters ----

/// Probe: with the ceiling declared, a hostile stream of wide values cannot make the store hold more
/// than the declared caps afford — measured against **live heap**, not against another counter. Under
/// `fault-uncapped-value-content` the refusals disappear, the same stream is accepted, and this arm
/// goes red: the ceiling is a memory bound, not a tally.
#[test]
fn held_content_stays_inside_the_ceiling_the_caps_afford() {
    let horizon = 128usize;
    // A deliberately tight pool bound (4 096 B = 128 slots), so the ceiling the two caps afford is a
    // number the payload could blow: 4 096 + 512 x 128 = 69 632 B, against 16 KiB per hostile value.
    let pool_bytes = 4_096usize;
    let ceiling_per_value = 512usize;
    let hostile_payload = 16 * 1024;

    let drive = |ceiling: usize| -> (usize, usize, u64) {
        let sch = schema(FIELDS);
        let mut st = store_with(horizon, pool_bytes, ceiling);
        let w = common::measure::mark();
        for i in 0..horizon {
            let _ = st.append_timed_fields(
                &sch,
                0,
                &[Value::Int(1), Value::Int(1), entity(hostile_payload)],
                i as i64 + 1,
            );
        }
        let live = (w.bytes() - w.freed_bytes()) as usize;
        (live, st.charged_bytes(), st.value_content_refusals())
    };

    let (live_bounded, charged, refusals) = drive(ceiling_per_value);
    let ceiling_total = store_with(horizon, pool_bytes, ceiling_per_value).charged_ceiling_bytes();
    // The heap assertion first: under the mutation control this is the arm that reddens, and it
    // reddens on the bytes, not on a counter that the control also moves.
    assert!(
        live_bounded <= 4 * ceiling_total,
        "a hostile stream left {live_bounded} B live against a declared ceiling of {ceiling_total} B \
         ({refusals} refusals): the ceiling must bound the heap, not only the counters"
    );
    assert!(refusals > 0, "the wide stream must be refused, got {refusals} refusals");
    assert!(
        charged <= ceiling_total,
        "the store charged {} B against a declared ceiling of {} B",
        charged,
        ceiling_total
    );
    // The factor: 4x covers the allocator's block bookkeeping and the store's own arrays. It is
    // deliberately *not* a factor of the payload width, which is the multiplication the pre-fix shape
    // allowed (a 16 KiB value charged as a 32 B slot: 512x per value).

    // Control pair: the *same* stream with the ceiling raised to its width is accepted, and the heap
    // it leaves is far above the bounded arm. So the arm above measures the ceiling, not the fixture.
    let (live_wide, charged_wide, refusals_wide) = drive(hostile_payload + 8);
    assert_eq!(refusals_wide, 0, "at its own width nothing is refused");
    assert!(
        live_wide > 4 * live_bounded,
        "the same stream at a permissive ceiling must hold more ({live_wide} vs {live_bounded} B), \
         or the bounded arm is measuring nothing"
    );
    assert!(charged_wide > 20 * charged, "and charges for it: {charged_wide} vs {charged} B");
    println!(
        "G-value heap: bounded live {live_bounded} B / charged {charged} B / refusals {refusals} | \
         permissive live {live_wide} B / charged {charged_wide} B"
    );
}

// ------------------------------------------- the refused stamp still orders the stream ----

/// The refusal runs after the time gate sets `timed`, so a store can be timed with **no committed
/// timestamp**: the earlier code asserted one was present there and panicked. One oversized first
/// event was enough to crash the ingest path. The stamp a refusal declined still proves time passed,
/// so the next append is answered by a typed refusal, counted, and the ordering law still binds.
#[test]
fn a_refused_first_timed_append_still_orders_the_stream_instead_of_panicking() {
    let horizon = 16usize;
    let sch = schema(FIELDS);
    let mut st = store_with(horizon, horizon * FIELDS.len() * FIELD_POOL_SLOT_BYTES, 64);
    let first = st.append_timed_fields(&sch, 0, &[Value::Int(1), Value::Int(1), entity(4096)], 100);
    assert!(
        matches!(first, Err(StoreError::ValueContentExceeded { .. })),
        "panic-ok: the probe is the refusal, got {first:?}"
    );
    assert!(st.is_timed(), "the store did declare a time basis, and has no committed stamp");
    assert_eq!(st.evidence_high_water(), Some(100), "the refused stamp is the newest moment seen");

    // Older than the refused stamp: out of order, refused, no panic.
    let back = st.append_timed_fields(&sch, 0, &[Value::Int(1), Value::Int(1), entity(8)], 50);
    assert!(
        matches!(back, Err(StoreError::OutOfOrderTime { prev: 100, got: 50, .. })),
        "the refused stamp participates in the ordering law: {back:?}"
    );
    assert_eq!(st.time_refusals(), 1);
    // Newer than it: accepted, and the axis continues from the moment the store refused.
    st.append_timed_fields(&sch, 0, &[Value::Int(1), Value::Int(1), entity(8)], 101)
        .expect("panic-ok: a later stamp is legal");
    assert_eq!(st.len(), 1);
    assert_eq!(st.evidence_high_water(), Some(101));
}
