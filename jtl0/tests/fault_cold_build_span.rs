// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! A keyed build's cold (first-touch) walk must be bounded by what the **rule** can read, not by
//! how much the **store** happens to hold.
//!
//! A keyed decide that finds no carrier for a key builds one: phase 1 probes the retained entries
//! right to left until the carrier holds the rule's own-event quota (`needed_folds`, derived from the
//! declared span), and phase 2 folds the bounded range under the step meter. Two stops exist for phase
//! 1 — the quota (the span bound) and the scan floor. The floor was applied only under a **position**
//! window (`key_window > 0`), so a `within(T)` rule, whose window is the time axis and whose
//! `key_window` is 0, had no floor at all: a sparse key's probe walked to the bottom of the retained
//! store, once per ask.
//!
//! Measured in this gate's fixture (one keyed `past(1,4,hot)` rule, `within(8)`, every ask a key the
//! store never fed — the `churn` shape) at three store sizes, before the fix:
//!
//! | store positions | `rebuild_events` per cold ask | `within(8)` vs `within(4096)` |
//! |---|---|---|
//! | 1 024 | **1 024.00** | identical |
//! | 4 096 | **4 096.00** | identical |
//! | 16 384 | **16 384.00** | identical |
//!
//! The declared window moved nothing, and the cost was linear in the store: `N` asks over a store of
//! `N` positions is `N^2` positions examined. After the floor clamp the same three rows are **9.00**
//! each (the window holds 9 positions at 1 ms per event), i.e. independent of store length — 1 820x at
//! 16 384. Charged steps stay 1.00 per ask, and every verdict is unchanged.
//!
//! The floor is `max(store.first_pos(), window_floor)` — the store's own bottom, or the rule's window
//! floor, whichever is higher — taken through `PartitionTable::window_floor`, the same arithmetic
//! `apply_window` uses on the decide path and the cold (non-resident) tier already clamped itself to.
//! One arithmetic, so the two keyed tiers cannot disagree about where the window starts.
//!
//! Arms:
//!
//! * `a_cold_keyed_build_stops_at_the_time_floor` — the claim, measured per ask.
//! * `the_cold_build_does_not_grow_with_the_retained_store` — the same shape at three store sizes:
//!   flat per-ask work while the store grows 16x.
//! * `the_window_bounds_the_walk_when_the_store_is_longer_than_it` — 16 384 positions, `within(4096)`:
//!   4 097, not 16 384.
//! * `the_declared_span_is_the_other_bound_control` — the quota is the binding limit when the floor
//!   does not bite, and the clamp did not disturb it (`bounded_builds` moves, work == the span).
//! * `the_store_floor_is_the_absolute_floor_after_a_cut` — retention moved `first_pos` above the time
//!   floor: the walk stops at `first_pos` and covers exactly what is retained.
//! * `the_clamped_walk_still_sees_evidence_inside_the_window` — inclusivity: a feed exactly at the
//!   floor is seen (`deny`), one position below it is not (`allow`). A clamp that cut one position too
//!   far, or kept one too many, shows up here as a verdict, not as a counter.
//!
//! Mutant: `fault-cold-floor-unclamped` restores the `key_window > 0` gate on the clamp. Arms 1, 2, 3
//! and 5 go red on their counters; the verdict arms stay green, because the defect costs work, not
//! correctness — which is the point of measuring it with counters and gating the verdicts separately.

use jtl0::admit::{load, Caps, LoadedPolicy, Mode, Policy, Rule};
use jtl0::eval::{Monitor, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, TimeUnit, Value};

const KIND: u32 = 0;
/// `past(1, 4, hot)`: the rule's declared span, and the quota a keyed carrier must fold of its own
/// key's stream before it may answer.
const SPAN: usize = 4;

fn schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind("ev", &[("who", Sort::Int), ("n", Sort::Int)])
        .expect("panic-ok: two declared fields, inside the kind ceiling");
    s.declare_time_unit(TimeUnit::Millis);
    s
}

/// One keyed `within(window)` rule over integer keys.
fn policy(window: i64) -> Policy {
    let mut p = Policy::new(schema());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("hot_key", Mode::Forbid, pattern::past(1, SPAN, hot))
            .on_kind(KIND)
            .partitioned(&["who"], &[])
            .within(window),
    );
    p
}

/// The ceilings a fixture with `keys` bound keys needs, derived from the loader's own arithmetic so
/// the fixture cannot drift from what its loader charges.
fn caps(window: i64, keys: usize, horizon: usize) -> Caps {
    Caps {
        max_time_window: Some(window),
        max_horizon: horizon,
        max_keys_per_rule: keys,
        // This gate owns the cold-build span law, and its fixture needs a 16 392-key cap to make
        // the store longer than the window. A cap that wide with a partial feed licenses ~32 800
        // steps of commit work per accepted event, which is `Caps::max_commit_steps_per_event`'s
        // law (gate `tests/fault_feed_fanout`), not this one - so it is lifted BY NAME here rather
        // than left to a default this fixture has no opinion about.
        max_commit_steps_per_event: usize::MAX,
        max_key_table_bytes: jtl0::state::reserve_eager_key_table_bytes(keys, 1),
        max_key_bytes_total: 1 << 30,
        max_keys_total: 4_000_000,
        max_route_copy_bytes: 256_000_000,
        max_state_bytes_per_rule: 64_000_000,
        max_state_bytes_total: 64_000_000,
        ..Caps::default()
    }
}

fn load_ok(window: i64, keys: usize, horizon: usize) -> LoadedPolicy {
    let out = load(&policy(window), &caps(window, keys, horizon), horizon);
    assert!(out.accepted(), "fixture must load, got {:?}", out.refusals);
    out.loaded
}

fn label(v: &Verdict) -> String {
    match v {
        Verdict::Uncertified(u) => format!("uncert({:?})", u.why),
        other => format!("{other:?}")
            .split('(')
            .next()
            .unwrap_or("?")
            .to_lowercase(),
    }
}

/// One key per event (`who = i`), one event per millisecond, every value matching `hot`.
fn fill(store: &mut Store, events: usize) {
    let sch = schema();
    for i in 0..events {
        store
            .append(
                &sch,
                &Event::at(KIND, vec![Value::Int(i as i64), Value::Int(1)], i as i64 + 1),
            )
            .expect("panic-ok: the fixture sizes its own horizon");
    }
}

/// Ask `asks` keys the store never fed, at stamp `at`, and report the counters one ask moved.
fn ask_cold_keys(
    mon: &mut Monitor,
    loaded: &LoadedPolicy,
    store: &Store,
    asks: usize,
    at: i64,
    rep: &mut Report,
) -> Vec<String> {
    let mut labels = Vec::new();
    for a in 0..asks {
        let who = 1_000_000 + a as i64;
        labels.push(label(&mon.decide(
            loaded,
            store,
            "hot_key",
            &Event::at(KIND, vec![Value::Int(who), Value::Int(1)], at),
            1 << 20,
            rep,
        )));
    }
    labels
}

/// `rebuild_events` per ask, the cost measure this finding is about.
fn per_ask(total: u64, asks: usize) -> f64 {
    total as f64 / asks as f64
}

#[test]
fn a_cold_keyed_build_stops_at_the_time_floor() {
    // 4 096 retained positions, `within(8)`, 256 asks for keys the store never fed. At 1 ms per
    // event the window [newest-8, newest] holds 9 positions, so a build that respects the floor
    // examines 9 entries (probe) and folds at most those 9. Before the clamp it examined 4 096.
    let events = 4_096usize;
    let window = 8i64;
    let loaded = load_ok(window, events + 8, events + 8);
    let mut store = Store::new(events + 8);
    fill(&mut store, events);
    let mut mon = Monitor::new(&loaded);
    let mut rep = Report::new();
    mon.commit(&loaded, &store, &mut rep);
    let before = (rep.rebuild_events, rep.replay_positions_examined);
    let labels = ask_cold_keys(&mut mon, &loaded, &store, 256, events as i64, &mut rep);
    let moved = rep.rebuild_events - before.0;
    let examined = rep.replay_positions_examined - before.1;
    let store_len = store.len();
    let builds = rep.full_builds;
    let bounded = rep.bounded_builds;
    let trunc = rep.uncertified_truncated;
    let budget = rep.budget_exhausted;
    let steps = per_ask(rep.decision_steps, 256);
    let per = per_ask(moved, 256);
    let per_ex = per_ask(examined, 256);
    println!(
        "cold build: store={store_len} within({window}) asks=256 rebuild_events={moved} \
         per_ask={per:.2} examined={examined} per_ask={per_ex:.2} full_builds={builds} \
         bounded_builds={bounded} steps_per_ask={steps:.2} uncert_truncated={trunc} \
         budget_exhausted={budget}",
    );
    assert_eq!(store.len(), events, "nothing was trimmed: the bound is the floor, not the store");
    assert!(
        per_ask(moved, 256) <= (window + 1) as f64,
        "a cold build examined {:#.1} entries per ask where the declared window holds {}",
        per_ask(moved, 256),
        window + 1
    );
    assert_eq!(
        labels.iter().collect::<std::collections::HashSet<_>>().len(),
        1,
        "the same shape must answer the same way: {:?}",
        labels[0]
    );
    assert_eq!(labels[0], "allow", "a key the store never fed has no match inside the window");
    assert_eq!(rep.uncertified_truncated, 0, "a bounded walk inside the window is a complete walk");
    assert_eq!(rep.budget_exhausted, 0);
    assert_eq!(rep.full_builds, 256, "each ask is a fresh key, so each build is a first touch");
}

#[test]
fn the_cold_build_does_not_grow_with_the_retained_store() {
    // The finding's shape: the same policy, the same window, three store sizes. Cost must be flat in
    // the store. Before the clamp it was 1 024.00 / 4 096.00 / 16 384.00 per ask - exactly the store
    // length, so `N` asks over a store of `N` positions examined `N^2` entries.
    let window = 8i64;
    let mut per_ask_at = Vec::new();
    for &events in [1_024usize, 4_096, 16_384].iter() {
        let loaded = load_ok(window, events + 8, events + 8);
        let mut store = Store::new(events + 8);
        fill(&mut store, events);
        let mut mon = Monitor::new(&loaded);
        let mut rep = Report::new();
        mon.commit(&loaded, &store, &mut rep);
        let before = rep.rebuild_events;
        ask_cold_keys(&mut mon, &loaded, &store, 256, events as i64, &mut rep);
        let each = per_ask(rep.rebuild_events - before, 256);
        let store_len = events;
        let per_ex = per_ask(rep.replay_positions_examined, 256);
        println!(
            "cold build scaling: store={store_len} within({window}) rebuild_events_per_ask={each:.2} \
             examined_per_ask={per_ex:.2}",
        );
        per_ask_at.push(each);
    }
    let lo = per_ask_at.iter().cloned().fold(f64::INFINITY, f64::min);
    let hi = per_ask_at.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
    println!("cold build scaling: per_ask={per_ask_at:?} ratio={:.3}", hi / lo);
    assert!(
        hi / lo <= 1.05,
        "per-ask work grew {:.1}x with a 16x larger store: {per_ask_at:?}",
        hi / lo
    );
    assert!(
        hi <= (window + 2) as f64,
        "per-ask work {hi} is not bounded by the declared window ({window})"
    );
}

#[test]
fn the_window_bounds_the_walk_when_the_store_is_longer_than_it() {
    // 16 384 retained positions under `within(4096)`: the floor sits 4 097 positions above the store's
    // bottom, so the walk is bounded by the declared window even though the store is four times
    // longer. Before the clamp: 16 384 per ask.
    let events = 16_384usize;
    let window = 4_096i64;
    let loaded = load_ok(window, events + 8, events + 8);
    let mut store = Store::new(events + 8);
    fill(&mut store, events);
    let mut mon = Monitor::new(&loaded);
    let mut rep = Report::new();
    mon.commit(&loaded, &store, &mut rep);
    let before = rep.rebuild_events;
    ask_cold_keys(&mut mon, &loaded, &store, 64, events as i64, &mut rep);
    let each = per_ask(rep.rebuild_events - before, 64);
    let store_len = store.len();
    let ratio = store_len as f64 / window as f64;
    println!(
        "cold build vs store length: store={store_len} within({window}) \
         rebuild_events_per_ask={each:.2} store_over_window={ratio:.2}",
    );
    assert!(
        each <= (window + 1) as f64,
        "a cold build examined {each:.1} entries per ask where the window holds {}",
        window + 1
    );
    assert!(each < store.len() as f64 / 2.0, "the store, not the window, bounded the walk");
}

#[test]
fn the_declared_span_is_the_other_bound_control() {
    // The other bound, and the control that the clamp did not disturb it. `within(4096)` over a
    // 4 096-position store puts the floor at the store's bottom, so nothing clamps; the stop must come
    // from the quota - the carrier folding the rule's declared span of its own key's stream. Key 7 owns
    // exactly `SPAN` events at the newest end of the store, so its probe stops after the span.
    let events = 4_096usize;
    let window = 4_096i64;
    let loaded = load_ok(window, events + 8, events + 8);
    let mut store = Store::new(events + 8);
    let sch = schema();
    for i in 0..events {
        let who = if i + SPAN >= events { 7 } else { i as i64 };
        store
            .append(&sch, &Event::at(KIND, vec![Value::Int(who), Value::Int(1)], i as i64 + 1))
            .expect("panic-ok: the fixture sizes its own horizon");
    }
    let mut mon = Monitor::new(&loaded);
    let mut rep = Report::new();
    mon.commit(&loaded, &store, &mut rep);
    let before = (rep.rebuild_events, rep.bounded_builds, rep.full_builds);
    let mut labels = Vec::new();
    for _ in 0..64 {
        labels.push(label(&mon.decide(
            &loaded,
            &store,
            "hot_key",
            &Event::at(KIND, vec![Value::Int(7), Value::Int(1)], events as i64),
            1 << 20,
            &mut rep,
        )));
    }
    let each = per_ask(rep.rebuild_events - before.0, 64);
    let store_len = store.len();
    let bounded = rep.bounded_builds - before.1;
    let full = rep.full_builds - before.2;
    let steps = per_ask(rep.decision_steps, 64);
    let verdict = labels[0].clone();
    println!(
        "span-bound control: store={store_len} within({window}) rebuild_events_per_ask={each:.2} \
         bounded_builds={bounded} full_builds={full} verdict={verdict} steps_per_ask={steps:.2}",
    );
    assert_eq!(store.len(), events, "the floor is the store bottom here, so nothing is clamped away");
    assert!(
        each <= SPAN as f64,
        "the quota should stop the probe at the declared span ({SPAN}), saw {each:.1}"
    );
    assert_eq!(bounded, 64, "every build stopped at the quota, so the span is what bound this arm");
    assert_eq!(full, 0, "no build ran to the floor, so the span bound is not an artifact of a short store");
    assert_eq!(verdict, "deny", "a key with its whole quota of matches inside the window is a match");
}

#[test]
fn the_store_floor_is_the_absolute_floor_after_a_cut() {
    // `max(store.first_pos(), time_floor)`, the other half of the bound. A retention cut moves
    // `first_pos` above the time floor, so the absolute floor is the store's bottom: the walk covers
    // exactly the retained store. With a narrow window the time floor is higher, and the walk stops
    // there instead.
    for (window, expect_max) in [(4_096i64, None), (64i64, Some(65.0))] {
        let events = 4_096usize;
        let loaded = load_ok(window, events + 8, events + 8);
        let mut store = Store::new(events + 8);
        fill(&mut store, events);
        // A cut, not a windowed tick: the retained range starts at position 3 000.
        store.truncate_front(3_000);
        let mut mon = Monitor::new(&loaded);
        let mut rep = Report::new();
        mon.commit(&loaded, &store, &mut rep);
        let before = rep.rebuild_events;
        ask_cold_keys(&mut mon, &loaded, &store, 64, store.newest_time().expect("panic-ok: a timed store has a newest stamp"), &mut rep);
        let each = per_ask(rep.rebuild_events - before, 64);
        let first = store.first_pos();
        let retained = store.len();
        println!(
            "cut store: first_pos={first} retained={retained} within({window}) \
             rebuild_events_per_ask={each:.2}",
        );
        assert_eq!(store.first_pos(), 3_000, "the cut must actually move the store floor");
        match expect_max {
            // The time floor (position 1) is below `first_pos`, so the retained store is the bound -
            // and it is the honest one: nothing outside the retained range can be examined.
            None => assert!(
                each <= store.len() as f64,
                "{each:.1} examined per ask where only {} positions are retained",
                store.len()
            ),
            // The time floor is above `first_pos`, so the window binds even inside a cut store.
            Some(m) => assert!(each <= m, "{each:.1} examined per ask where the window holds 65"),
        }
    }
}

#[test]
fn the_clamped_walk_still_sees_evidence_inside_the_window() {
    // Inclusivity, as a verdict. The store holds one event for key 11 at **exactly** the inclusive
    // floor `newest - window`, and one for key 12 one position below it (plus their ordinary early
    // events, far below the floor). The clamp must keep the first and must not read the second, so the
    // answers are `deny` and `allow`. A clamp one position too far turns the first into `allow`; one
    // that keeps an extra position turns the second into `deny`.
    let events = 4_096usize;
    let window = 64i64;
    let newest = events as i64; // stamps run 1..=events
    let floor_stamp = newest - window;
    let loaded = load_ok(window, events + 8, events + 8);
    let mut store = Store::new(events + 8);
    let sch = schema();
    for i in 0..events {
        let stamp = i as i64 + 1;
        let who = if stamp == floor_stamp {
            11
        } else if stamp == floor_stamp - 1 {
            12
        } else {
            100 + i as i64
        };
        store
            .append(&sch, &Event::at(KIND, vec![Value::Int(who), Value::Int(1)], stamp))
            .expect("panic-ok: the fixture sizes its own horizon");
    }
    let mut mon = Monitor::new(&loaded);
    let mut rep = Report::new();
    mon.commit(&loaded, &store, &mut rep);
    let ask = |who: i64, mon: &mut Monitor, rep: &mut Report| {
        label(&mon.decide(
            &loaded,
            &store,
            "hot_key",
            &Event::at(KIND, vec![Value::Int(who), Value::Int(1)], newest),
            1 << 20,
            rep,
        ))
    };
    let at_floor = ask(11, &mut mon, &mut rep);
    let below = ask(12, &mut mon, &mut rep);
    println!(
        "window edge: newest={newest} within({window}) floor_stamp={floor_stamp} | \
         key 11 at the floor -> {at_floor} | key 12 one below -> {below} | \
         rebuild_events={} uncert_truncated={}",
        rep.rebuild_events,
        rep.uncertified_truncated,
    );
    assert_eq!(at_floor, "deny", "a feed at exactly the inclusive floor is inside the window");
    assert_eq!(below, "allow", "a feed below the floor is outside it; reading it would evaluate the wider rule");
    assert_eq!(rep.uncertified_truncated, 0, "an in-window edge ask must not be refused");
    assert_eq!(store.first_pos(), 0, "this arm keeps the whole store, so the floor is the time axis");
}
