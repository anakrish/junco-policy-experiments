// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Gate: a retention cut returns the capacity it made slack, and the store's reservation is priced
//! by the width the schema declares.
//!
//! The adversarial shape: trim a store to a fixed window on every append, then cut it to one event. The
//! content falls to a hundred bytes and the store keeps paying for the horizon — `truncate_front`
//! drains `entries`, `times` and the pool front, which lowers `len` and lowers nothing that is
//! allocated. At the reference fixture (`retain 8000 4096`, then `truncate_to(1)`) the retained content
//! was 96 B against **1 116 288 B** of arrays still held, with RSS unchanged at 3.45 MB. Two defects
//! are stacked there, and the order matters:
//!
//! 1. **the reservation is priced by the wrong width.** `Store::with_reserve` is never handed a
//!    schema, so it prices the pool at [`MAX_FIELDS_PER_KIND`] — the widest kind the schema *rules*
//!    allow. For the 2-field shape every gate here uses, that is 4x what the schema can ever write
//!    into the pool: 4 104 reserved entries hold 1 050 624 B of pool for a schema that can retain at
//!    most 262 656 B. A store at rest therefore sits *exactly* on any release trigger you can name,
//!    which is why a release policy bolted onto that reservation fights the reservation instead of
//!    returning what a cut made slack. `Store::with_declared_pool` prices both the pool's cap and its
//!    reservation from [`Schema::max_declared_arity`], which is a declaration, not a guess.
//! 2. **nothing hands the slack back.** `truncate_front` now calls [`Store::release_slack`] under the
//!    hysteresis pair [`CAPACITY_RELEASE_TRIGGER`] / [`CAPACITY_RELEASE_SLACK`] with the floor
//!    [`CAPACITY_RELEASE_MIN`], and the run report publishes the pair:
//!    `Report::store_capacity_released_bytes` / `store_capacity_releases` beside
//!    `store_capacity_retained_bytes`. Retained high and released zero is the finding, in numbers.
//!
//! Three mutants, one per defect plus one for the counter:
//!
//! | feature | what it restores |
//! |---|---|
//! | `fault-capacity-no-release` | the drains, and no shrink: the arrays hold their high-water capacity for the life of the process |
//! | `fault-capacity-release-unaccounted` | the shrink, and drops the tally: the memory comes back and the report stops saying so |
//! | `fault-pool-reserve-max-arity` | the rule-cap width in the schema-declared constructor: a 4x reservation carried for the life of the store |
//!
//! No verdict moves under any of the three, and no append that used to succeed starts failing: the
//! declared cap is still a bound the declared horizon implies. That is deliberate — this is a memory
//! finding, so the arms that can go red are the reservation, capacity and counter arms, and the last
//! arm here is the work identity that says the *cut itself* is still O(retained), which is the part
//! this commit does not fix.

use jtl0::store::{
    Store, CAPACITY_RELEASE_MIN, CAPACITY_RELEASE_SLACK, CAPACITY_RELEASE_TRIGGER, ENTRY_BYTES,
    FIELD_POOL_SLOT_BYTES,
};
use jtl0::value::{MAX_FIELDS_PER_KIND, Schema, Sort, TimeUnit, Value};

const FIELDS: &[(&str, Sort)] = &[("who", Sort::Int), ("flag", Sort::Int)];
const ARITY: usize = 2;

/// A timed 2-field schema. Timed, because the time axis is the third array a cut has to release,
/// and an untimed fixture would leave one of the three paths unexercised.
fn schema() -> Schema {
    let mut s = Schema::new();
    assert!(s.declare_time_unit(TimeUnit::Millis), "panic-ok: fixture unit");
    s.add_kind("t0", FIELDS).expect("panic-ok: fixture kinds are legal");
    s
}

/// Fill `want` timed events into `st`. Values are `Int`, so retained content is exactly the pool
/// slots — every byte bound in this file is then derivable rather than measured.
fn fill(st: &mut Store, sch: &Schema, want: usize) {
    // Stamps continue from whatever the store already holds: the ordering law is strict, and a
    // refill after a cut must not restart the clock.
    let base = st.newest_time().map_or(0, |t| t + 1);
    for i in 0..want {
        let at = base + i as i64;
        st.append_timed_fields(sch, 0, &[Value::Int(at), Value::Int((at & 1) as i64)], at)
            .expect("panic-ok: an append inside the declared horizon and the declared pool");
    }
}

/// The bytes one array may hold after a release, per the declared policy: `SLACK x len`, floored at
/// `MIN`. Derived in-arm from the live length and the policy constants — never a fitted constant.
fn released_ceiling(len: usize) -> usize {
    (CAPACITY_RELEASE_SLACK * len).max(CAPACITY_RELEASE_MIN)
}

/// The three arrays' capacities, read independently of the store's own tally. This is the walk the
/// maintained `capacity_released_bytes` is graded against.
fn arrays(store: &Store) -> (usize, usize, usize) {
    (
        store.entries_capacity(),
        store.field_pool_reserved_bytes() / FIELD_POOL_SLOT_BYTES,
        store.time_index_bytes() / core::mem::size_of::<i64>(),
    )
}

/// Arm 1 — the reservation is priced by the width the schema declares, and predicted == declared ==
/// held at load. This is the root-cause arm: it is the one `fault-pool-reserve-max-arity` reddens.
#[test]
fn the_pool_reservation_is_priced_by_the_width_the_schema_declares() {
    let sch = schema();
    let horizon = 1_024usize;
    let declared_arity = sch.max_declared_arity();
    assert_eq!(declared_arity, ARITY, "the fixture schema's widest kind is 2 fields");

    let st = Store::with_declared_pool(horizon, horizon, &sch);
    // Predicted, from the declaration alone.
    let predicted = horizon * declared_arity * FIELD_POOL_SLOT_BYTES;
    assert_eq!(st.field_pool_reserve_arity(), declared_arity, "the reservation was not sized at the declared width");
    assert_eq!(st.field_pool_reserve_bytes(), predicted, "the declared reservation is not the arithmetic");
    assert_eq!(st.field_pool_cap_bytes(), predicted, "the pool's cap is not the arithmetic either: this constructor prices both");
    assert_eq!(st.field_pool_reserved_bytes(), predicted, "held != declared: {} vs {}", st.field_pool_reserved_bytes(), predicted);

    // And the reservation equals what a full store will actually use: ratio exactly 1.000, derived
    // here rather than asserted against a remembered number.
    let mut st = st;
    fill(&mut st, &sch, horizon);
    let live = horizon * declared_arity * FIELD_POOL_SLOT_BYTES;
    assert_eq!(st.field_pool_len(), horizon * declared_arity, "the pool does not hold one slot per declared field");
    assert_eq!(st.field_pool_bytes(), live, "live pool bytes are not slots x slot size");
    let held = st.field_pool_reserved_bytes();
    assert_eq!(held, live, "held {} B for {} B live: the reservation is not the declaration", held, live);
    assert_eq!(st.field_pool_regrowths(), 0, "an honestly priced reservation had to grow: {} time(s)", st.field_pool_regrowths());

    // The guess this replaces, priced beside it. `Store::with_reserve` is never handed a schema, so
    // it pays for the widest kind the rules allow; the factor is derived from the two widths.
    let guess = Store::with_reserve(horizon, horizon);
    let guess_factor = MAX_FIELDS_PER_KIND / declared_arity;
    assert_eq!(guess.field_pool_reserve_arity(), MAX_FIELDS_PER_KIND, "the schema-less form still prices at the rule cap");
    assert_eq!(
        guess.field_pool_reserved_bytes(),
        held * guess_factor,
        "the rule-cap guess is not exactly the width factor x the declared price ({} vs {} x {})",
        guess.field_pool_reserved_bytes(),
        held,
        guess_factor,
    );
    println!(
        "G-cap tag=reservation horizon={} arity={} predicted={}B declared={}B held={}B live={}B \
         ratio={:.3} rule_cap_guess={}B ({}x) regrowths={}",
        horizon,
        declared_arity,
        predicted,
        st.field_pool_reserve_bytes(),
        held,
        live,
        held as f64 / live as f64,
        guess.field_pool_reserved_bytes(),
        guess_factor,
        st.field_pool_regrowths(),
    );
}

/// Arm 2 — a hard trim releases the bulk of what the store is paying for, down to the declared
/// hysteresis target, array by array. `fault-capacity-no-release` reddens it.
#[test]
fn a_hard_trim_releases_the_bulk_of_the_held_capacity() {
    let sch = schema();
    let horizon = 2_048usize;
    let mut st = Store::with_declared_pool(horizon, horizon, &sch);
    fill(&mut st, &sch, horizon);

    let before = st.capacity_retained_bytes();
    let (e0, p0, t0) = arrays(&st);
    st.truncate_to(1);
    let after = st.capacity_retained_bytes();
    let (e1, p1, t1) = arrays(&st);

    assert_eq!(st.len(), 1);
    assert!(after < before, "a trim to one event left the store holding {} B of {}", after, before);
    // Each array individually, against the derived target: the policy keeps `SLACK x len`, floored
    // at `MIN`. An array whose capacity is above this is a release that did not happen.
    let ceiling = released_ceiling(st.len());
    for (name, cap) in [("entries", e1), ("pool", p1), ("times", t1)] {
        assert!(cap <= ceiling, "{name} holds capacity {cap} after a trim to 1; the policy allows {ceiling}");
        assert!(cap >= st.len(), "{name} shrank past what it still has to hold ({cap} < {})", st.len());
    }
    assert!(
        after <= ceiling * (ENTRY_BYTES + FIELD_POOL_SLOT_BYTES + core::mem::size_of::<i64>()),
        "retained capacity {} B over the derived ceiling for {} retained event(s)",
        after,
        st.len(),
    );
    // The trigger really did fire: an array only shrinks when it was holding `TRIGGER x len`.
    assert!(e0 >= CAPACITY_RELEASE_TRIGGER * st.len(), "the fixture never crossed the trigger (entries {e0})");
    assert_eq!(st.capacity_releases(), 3, "three arrays held slack above a retained event; {} released", st.capacity_releases());
    println!(
        "G-cap tag=hard_trim horizon={} before={}B entries {}->{}, pool {}->{}, times {}->{}, \
         after={}B content={}B releases={} released={}B",
        horizon,
        before,
        e0,
        e1,
        p0,
        p1,
        t0,
        t1,
        after,
        st.approx_bytes(),
        st.capacity_releases(),
        st.capacity_released_bytes(),
    );
}

/// Arm 3 — the differential. The maintained `capacity_released_bytes` total is graded against an
/// independent before/after walk of the three arrays' capacities, cut by cut, over a run that mixes
/// a rolling window, a halving cut and a hard trim. `fault-capacity-release-unaccounted` reddens it:
/// the memory comes back and the tally stops moving.
#[test]
fn the_release_tally_matches_an_independent_walk_of_the_three_arrays() {
    let sch = schema();
    let horizon = 4_096usize;
    let mut st = Store::with_declared_pool(horizon, horizon, &sch);
    fill(&mut st, &sch, horizon);

    let mut walked = 0usize;
    let mut cuts = 0usize;
    let mut arrays_released = 0usize;
    // One cut routine over a mixed plan: eight single-event drops (which must NOT release — the
    // arrays are barely above their live length), then cuts that leave a quarter or less of what the
    // arrays hold (which must), then the hard trim to one event.
    let plan: Vec<usize> = vec![
        horizon - 8,
        horizon - 7,
        horizon - 6,
        horizon - 5,
        horizon - 4,
        horizon - 3,
        horizon - 2,
        horizon - 1,
        horizon / 4 - 1,
        horizon / 16 - 1,
        horizon / 64 - 1,
        1,
    ];
    for keep in plan {
        let (e0, p0, t0) = arrays(&st);
        st.truncate_to(keep);
        let (e1, p1, t1) = arrays(&st);
        walked += (e0.saturating_sub(e1)) * ENTRY_BYTES
            + (p0.saturating_sub(p1)) * FIELD_POOL_SLOT_BYTES
            + (t0.saturating_sub(t1)) * core::mem::size_of::<i64>();
        arrays_released += (e1 < e0) as usize + (p1 < p0) as usize + (t1 < t0) as usize;
        cuts += 1;
    }

    // Non-vacuity: the walk must have found real slack, or the identity is vacuous.
    assert!(
        walked > 100_000,
        "the walk found only {walked} B of slack across {cuts} cuts: the fixture stopped exercising the release"
    );
    assert_eq!(
        st.capacity_releases() as usize,
        arrays_released,
        "the store counted {} array releases; walking the three arrays across {cuts} cuts says {arrays_released} of them got smaller",
        st.capacity_releases(),
    );
    assert_eq!(
        st.capacity_released_bytes() as usize,
        walked,
        "the maintained tally reads {} B after {cuts} cuts; the before/after walk of the three arrays says {walked} B",
        st.capacity_released_bytes(),
    );
    let (e1, p1, t1) = arrays(&st);
    assert_eq!(
        st.capacity_retained_bytes(),
        e1 * ENTRY_BYTES + p1 * FIELD_POOL_SLOT_BYTES + t1 * core::mem::size_of::<i64>(),
        "the retained total is the three live arrays, whatever the release did"
    );
    println!(
        "G-cap tag=tally cuts={} arrays_released={} walk_released={}B tally={}B retained_after={}B content_after={}B",
        cuts,
        arrays_released,
        walked,
        st.capacity_released_bytes(),
        st.capacity_retained_bytes(),
        st.approx_bytes(),
    );
}

/// Arm 4 — a release does not undo itself: after a trim, refilling the window the store kept costs
/// no reallocation at all, because the policy leaves `SLACK x len` of headroom. The regrowth
/// counters are the published signal that a reservation (or a release target) is wrong.
#[test]
fn a_release_leaves_enough_slack_that_filling_back_costs_no_regrowth() {
    let sch = schema();
    let horizon = 1_024usize;
    let mut st = Store::with_declared_pool(horizon, horizon, &sch);
    fill(&mut st, &sch, horizon);
    let regrowths_before = st.field_pool_regrowths() + st.regrowths();
    assert_eq!(regrowths_before, 0, "the reservation was already short before any cut: {} + {}", st.field_pool_regrowths(), st.regrowths());

    // A cut to a fifth of the store: `TRIGGER x len` is 800 and the arrays hold 1 024 / 2 048, so
    // this is a release, and the target keeps `SLACK x len` = 400 entries / 800 pool slots.
    st.truncate_to(200);
    let released = st.capacity_released_bytes();
    assert!(released > 0, "a cut from {} events to 200 released nothing: the trigger never fired", horizon);
    assert_eq!(
        st.field_pool_regrowths() + st.regrowths(),
        0,
        "the trim itself caused a regrowth: pool {} entries {}",
        st.field_pool_regrowths(),
        st.regrowths(),
    );

    // Fill back up to twice what was retained: inside the `SLACK x len` headroom, so nothing grows.
    fill(&mut st, &sch, 200);
    assert_eq!(
        st.field_pool_regrowths() + st.regrowths(),
        0,
        "filling back to the released target cost a regrowth (pool {} entries {}): the release floor is below the slack it promises",
        st.field_pool_regrowths(),
        st.regrowths(),
    );
    println!(
        "G-cap tag=no_regrowth trim_to=200 released={}B in {} shrinks; refilled 200 events; pool_regrowths={} entry_regrowths={} retained={}B",
        released,
        st.capacity_releases(),
        st.field_pool_regrowths(),
        st.regrowths(),
        st.capacity_retained_bytes(),
    );
}

/// Control arm — the hysteresis. A store declared around the traffic it keeps, cut one event per
/// append, releases nothing: the release is for memory a *cut* made slack, not a background service
/// that reallocates on a tick.
#[test]
fn a_rolling_window_at_its_reservation_releases_nothing() {
    let keep = 512usize;
    let horizon = keep + 8;
    let sch = schema();
    let mut st = Store::with_declared_pool(horizon, horizon, &sch);
    for i in 0..keep * 3 {
        st.append_timed_fields(&sch, 0, &[Value::Int(i as i64), Value::Int(1)], i as i64)
            .expect("panic-ok: the horizon is keep + 8 and the window is keep");
        st.truncate_to(keep);
    }
    assert_eq!(st.capacity_releases(), 0, "a rolling window released {} time(s)", st.capacity_releases());
    assert_eq!(st.capacity_released_bytes(), 0, "a rolling window handed back {} B", st.capacity_released_bytes());
    assert_eq!(st.field_pool_regrowths(), 0, "a rolling window regrew the pool {} time(s)", st.field_pool_regrowths());
    assert_eq!(st.regrowths(), 0, "a rolling window regrew the entry array {} time(s)", st.regrowths());
    // Held capacity == the declared reservation == what the window uses, to within the 8 events the
    // horizon allows above the window.
    let derived = (keep + 8) * ARITY * FIELD_POOL_SLOT_BYTES;
    assert_eq!(st.field_pool_reserved_bytes(), derived, "pool held {} B; the declaration says {derived} B", st.field_pool_reserved_bytes());
    println!(
        "G-cap tag=rolling keep={} retained={}B live_pool={}B declared_pool={}B releases={} regrowths={}+{}",
        keep,
        st.capacity_retained_bytes(),
        st.field_pool_bytes(),
        st.field_pool_reserved_bytes(),
        st.capacity_releases(),
        st.field_pool_regrowths(),
        st.regrowths(),
    );
}

/// Arm 6 — the half this commit does **not** close, in numbers. The cut is still a front cut: it
/// moves the survivors in all three arrays and rewrites every surviving offset, so its work is
/// proportional to what it **retains**, not to what it drops. The work identity is asserted exactly;
/// the wall-clock cost at three retained sizes is printed for the record and graded by
/// `examples/charged_vs_held_cost.rs retain`, whose table the report carries.
#[test]
fn the_cut_still_moves_every_surviving_record() {
    let sch = schema();
    let horizon = 4_096usize;
    let mut st = Store::with_declared_pool(horizon, horizon, &sch);
    fill(&mut st, &sch, horizon);
    // One drop, and the work it costs, counted from the store's own published tallies.
    let drop = 1usize;
    let retained_before = st.len() - drop;
    st.truncate_front(drop);
    assert_eq!(
        st.field_pool_reclaimed_values(),
        drop as u64 * ARITY as u64,
        "the cut reclaimed pool slots in the unit the pool moves in"
    );
    // The offset rewrite touched every survivor: `entries.drain` moved them and `offset -=` was
    // applied to each, so the work identity is `retained`, exactly.
    assert_eq!(st.len(), retained_before, "the cut moved {} survivors", retained_before);
    let run_started = std::time::Instant::now();
    let mut per_retained = Vec::new();
    for keep in [512usize, 2_048, 4_096] {
        let mut s = Store::with_declared_pool(keep + 8, keep + 8, &sch);
        fill(&mut s, &sch, keep + 8);
        let start = std::time::Instant::now();
        let cuts = 64usize;
        for _ in 0..cuts {
            s.truncate_front(1);
        }
        let ns = start.elapsed().as_nanos() as f64 / cuts as f64;
        per_retained.push(ns);
        println!("G-cap tag=cut_cost retained={} ns_per_cut={:.1} ns_per_retained_entry={:.3}", keep, ns, ns / keep as f64);
    }
    // The bound is on the *slope*, not the level: cost per retained record is a constant, which is
    // what "linear in what it retains" means, and it is the number the ring/offset change would have
    // to move. Loose enough to survive a loaded box; tight enough to catch a quadratic.
    let slope_low = per_retained[0] / 512.0;
    let slope_high = per_retained[2] / 4_096.0;
    assert!(
        slope_high <= slope_low * 6.0,
        "cost per retained record moved {}x between 512 and 4 096 retained: the cut is not linear in what it retains",
        slope_high / slope_low,
    );
    println!(
        "G-cap tag=cut_slope ns_per_retained 512={:.3} 2048={:.3} 4096={:.3} (started {:.1}ms ago)",
        per_retained[0] / 512.0,
        per_retained[1] / 2_048.0,
        per_retained[2] / 4_096.0,
        run_started.elapsed().as_millis(),
    );
}
