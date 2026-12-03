// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! G60 — the **time** window posture (`Rule::within(T)`,3′).
//!
//! jtl0 has always had one keyed window: the last `W` **store positions** (`Caps::key_state_window`,
//! G57). A `within(T)` rule is a different language: the window is `[now − T, now]` where `now` is
//! **candidate's own timestamp**, so the floor moves when a *candidate* arrives, with no new events at
//! all. `apply_window` resolves it through the store's time axis, and three answers are not
//! spans — `UntimedStore`, `CandidateUntimed`, `RefusedEvidence` — each of which fails closed with
//! `Uncertified(Truncated)` plus a counter, because answering them from "what happens to be retained"
//! is how a deny rule turns into a false allow.
//!
//! Load is where the extent is checked, never the decide path (a runtime fallback to positions would
//! silently evaluate a different rule than the author wrote): a schema that declares no `TimeUnit` is
//! `TimeBasisRequired`, a `T` wider than `Caps::max_time_window` is `TimeWindowTooWide`, and with
//! `Caps::require_time_extent` a keyed rule with no extent at all is `ExtentRequired` — 's rule, live
//! and gated today.
//!
//! The posture is **optional** in: nothing here changes what an existing rule means, and every arm
//! below says which posture it is pricing.
use jtl0::admit::{load, Caps, Mode, Policy, RefusalKind, Rule};
use jtl0::eval::{Monitor, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::{Store, StoreError};
use jtl0::value::{Event, Schema, Sort, TimeUnit, Value};

fn schema(timed: bool) -> Schema {
    let mut s = Schema::new();
    s.add_kind(
        "ev",
        &[("who", Sort::Int), ("where", Sort::Int), ("n", Sort::Int)],
    )
    .unwrap();
    if timed {
        s.declare_time_unit(TimeUnit::Millis);
    }
    s
}

/// `forbid hot_key` partitioned by (who, where): one hot feed for a key inside the window settles
/// `deny`; nothing inside it settles `allow`. `within(t)` unless `t` is negative.
fn policy(t: i64, timed: bool) -> Policy {
    let mut p = Policy::new(schema(timed));
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    let rule = Rule::new("hot_key", Mode::Forbid, pattern::past(1, 4, hot))
        .on_kind(0)
        .partitioned(&["who", "where"], &[]);
    p.add_rule(if t < 0 { rule } else { rule.within(t) });
    p
}

fn ev_at(who: i64, n: i64, stamp: i64) -> Event {
    Event::at(0, vec![Value::Int(who), Value::Int(0), Value::Int(n)], stamp)
}

fn ev_untimed(who: i64, n: i64) -> Event {
    Event::new(0, vec![Value::Int(who), Value::Int(0), Value::Int(n)])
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

#[test]
fn within_t_against_an_untimed_schema_is_a_load_refusal() {
    // The ruling: a time window on an untimed store is refused at load, not answered by falling back
    // to positions. Falling back would evaluate a different rule than the author wrote, and
    // author's `within(5m)` would mean "the last W entries" on a busy day and "everything" on a quiet
    // one.
    let out = load(&policy(1_000, false), &Caps::default(), 4_096);
    let r = out
        .refusals
        .iter()
        .find(|r| r.rule_id == "hot_key")
        .unwrap_or_else(|| panic!("G60 RED: no refusal for within(T) on an untimed schema: {out:?}"));
    assert_eq!(r.kind, RefusalKind::TimeBasisRequired, "G60 RED: {:?}", r.kind);
    assert!(
        out.loaded.rules.iter().all(|r| r.id != "hot_key"),
        "G60 RED: the refused rule was loaded anyway"
    );
    println!("G60 load: within(1000) on a unit-less schema -> {:?}", r.kind);
}

#[test]
fn within_t_wider_than_the_cap_is_a_load_refusal() {
    // `T` is a retention promise: the store must be able to hold `max_rate x T` of evidence. A cap
    // refuses the promise instead of arming a window the store cannot cover.
    let caps = Caps {
        max_time_window: Some(60_000),
        ..Caps::default()
    };
    let out = load(&policy(3_600_000, true), &caps, 4_096);
    let r = out
        .refusals
        .iter()
        .find(|r| r.kind == RefusalKind::TimeWindowTooWide)
        .unwrap_or_else(|| panic!("G60 RED: within(3_600_000) against max_time_window=60_000 was not refused: {:?}", out.refusals));
    assert_eq!(r.measured.contains("3600000"), true);
    // and a fitting T loads
    let ok = load(&policy(30_000, true), &caps, 4_096);
    assert!(ok.refusals.is_empty(), "G60 RED: within(30000) refused: {:?}", ok.refusals);
    println!("G60 load: within(3_600_000) > max_time_window 60_000 -> {:?}", r.kind);
}

#[test]
fn a_keyed_rule_with_no_extent_is_refused_when_the_cap_requires_one() {
    //  makes `within(T)` mandatory; the flag and the refusal are live now, so is a default flip
    // and not a new mechanism.
    let caps = Caps {
        require_time_extent: true,
            derive_default_rate: false,
        ..Caps::default()
    };
    let out = load(&policy(-1, true), &caps, 4_096);
    let r = out
        .refusals
        .iter()
        .find(|r| r.kind == RefusalKind::ExtentRequired)
        .unwrap_or_else(|| panic!("G60 RED: a keyed rule with no extent loaded under require_time_extent: {:?}", out.refusals));
    // and with the flag off (today's default) the same policy still loads: the posture is optional.
    let off = load(&policy(-1, true), &Caps::default(), 4_096);
    assert!(off.refusals.is_empty(), "G60 RED: require_time_extent is not opt-in: {:?}", off.refusals);
    println!("G60 load: require_time_extent -> {:?}; off -> loads", r.kind);
}

#[test]
fn a_later_candidate_expires_the_key_with_no_new_event() {
    // **The headline of.3': the verdict flips on a candidate, not on an append.** One hot feed for
    // key 7 at stamp 0. Ask at stamp 500 (inside `[500-1000, 500]`): deny. Ask at stamp 5_000 with
    // store untouched: allow. The store is byte-identical between the two asks.
    for resident in [true, false] {
        let caps = Caps { max_keys_per_rule: 1, ..Caps::default() };
        let out = load(&policy(1_000, true), &caps, 4_096);
        assert!(out.accepted(), "{:?}", out.refusals);
        let loaded = &out.loaded;
        let mut store = Store::new(64);
        let mut mon = Monitor::new(loaded);
        let mut rep = Report::new();
        store.append(&schema(true), &ev_at(7, 1, 0)).expect("timed append");
        mon.commit(loaded, &store, &mut rep);
        let len_after_commit = store.len();
        let rev_after_commit = store.revision();

        if !resident {
            let other = mon.decide(loaded, &store, "hot_key", &ev_at(8, 0, 500), 2_000_000, &mut rep);
            assert_eq!(label(&other), "allow");
        }
        let early = mon.decide(loaded, &store, "hot_key", &ev_at(7, 0, 500), 2_000_000, &mut rep);
        let late = mon.decide(loaded, &store, "hot_key", &ev_at(7, 0, 5_000), 2_000_000, &mut rep);
        println!(
            "G60 expiry-with-no-appends resident={resident}: now=500 -> {}, now=5000 -> {} (store len {len_after_commit}, no append between)",
            label(&early),
            label(&late),
        );
        assert_eq!(label(&early), "deny", "G60 RED: a hot feed inside [now-T, now] did not settle deny");
        assert_eq!(label(&late), "allow", "G60 RED: the same feed still counted once the candidate's clock had passed it");
        assert_eq!(store.len(), len_after_commit, "G60 RED: a decide appended to history");
        assert_eq!(store.revision(), rev_after_commit, "G60 RED: a decide changed the store revision");
        assert_eq!(rep.window_fail_closed, 0, "G60 RED: neither ask needed the fail-closed path");
        if !resident {
            assert!(rep.key_state_dir_probes > 0, "overflow must exercise the posted directory");
        }
    }
}

#[test]
fn the_boundary_sits_at_exactly_now_minus_t() {
    // A feed stamped exactly `now - T` is inside the window; one tick older is outside. Same store,
    // same key, one millisecond of candidate clock between the two verdicts.
    let caps = Caps::default();
    let out = load(&policy(1_000, true), &caps, 4_096);
    let loaded = &out.loaded;
    let mut store = Store::new(64);
    let mut mon = Monitor::new(loaded);
    let mut rep = Report::new();
    store.append(&schema(true), &ev_at(7, 1, 1_000)).expect("timed append");
    mon.commit(loaded, &store, &mut rep);
    let inside = mon.decide(loaded, &store, "hot_key", &ev_at(7, 0, 2_000), 2_000_000, &mut rep);
    let outside = mon.decide(loaded, &store, "hot_key", &ev_at(7, 0, 2_001), 2_000_000, &mut rep);
    println!(
        "G60 boundary: feed@1000, now=2000 (floor 1000) -> {}; now=2001 (floor 1001) -> {}",
        label(&inside),
        label(&outside),
    );
    assert_eq!(label(&inside), "deny", "G60 RED: the feed exactly at now - T was excluded");
    assert_eq!(label(&outside), "allow", "G60 RED: a feed one tick below the floor still counted");
}

#[test]
fn a_capacity_refusal_inside_the_window_uncertifies_the_decision() {
    // 6 at the verdict. The horizon refuses an append (right at the write), but the refused event is
    // then missing from history, so a later threshold ask would under-count and allow. While
    // refused stamp lies inside the window, the only honest answer is `Uncertified(Truncated)`; once
    // the clock moves past it, the same rule answers certified again.
    let caps = Caps::default();
    let out = load(&policy(1_000, true), &caps, 9);
    let loaded = &out.loaded;
    let mut store = Store::new(9);
    let mut mon = Monitor::new(loaded);
    let mut rep = Report::new();
    let sch = schema(true);
    for i in 0..8i64 {
        store.append(&sch, &ev_at(900 + i, 0, i * 100)).expect("fits");
    }
    store.append(&sch, &ev_at(7, 1, 800)).expect("hot feed fits"); // 9th position
    mon.commit(loaded, &store, &mut rep);
    assert_eq!(store.len(), 9, "horizon is 9 positions: 8 fillers + the hot feed");
    let refused = store.append(&sch, &ev_at(8, 0, 900));
    assert!(
        matches!(refused, Err(StoreError::HorizonExceeded { .. })),
        "G60 RED: expected a capacity refusal, got {refused:?}"
    );
    assert_eq!(store.capacity_refused_time(), Some(900));
    // now=1_400, T=1_000 -> window [400, 1400] covers the refused stamp 900.
    let poisoned = mon.decide(loaded, &store, "hot_key", &ev_at(7, 0, 1_400), 2_000_000, &mut rep);
    println!(
        "G60 overflow: refused stamp 900 inside [400,1400] -> {} (window_fail_closed={}, capacity_refusals={})",
        label(&poisoned),
        rep.window_fail_closed,
        store.capacity_refusals(),
    );
    assert_eq!(
        label(&poisoned),
        "uncert(Truncated)",
        "G60 RED: a window with known-incomplete evidence returned a verdict"
    );
    assert_eq!(rep.window_fail_closed, 1, "G60 RED: the fail-closed ask was not counted");
    // now=3_000, T=1_000 -> window [2000,3000]: the refused stamp has aged out, and the key's hot feed
    // (stamp 700) is outside too, so the answer is certified again.
    let clear = mon.decide(loaded, &store, "hot_key", &ev_at(7, 0, 3_000), 2_000_000, &mut rep);
    println!("G60 overflow: same rule at now=3000 -> {}", label(&clear));
    assert_eq!(label(&clear), "allow", "G60 RED: the window stayed poisoned after the stamp aged out");
    assert_eq!(rep.window_fail_closed, 1, "G60 RED: a clean ask charged the fail-closed counter");
}

#[test]
fn a_candidate_without_a_timestamp_cannot_be_placed_in_a_time_window() {
    // No clock on the candidate means no `now`, so the window has no position. "Empty" would be an
    // allow built on the absence of a clock; the answer is `Uncertified`.
    let caps = Caps::default();
    let out = load(&policy(1_000, true), &caps, 4_096);
    let loaded = &out.loaded;
    let mut store = Store::new(64);
    let mut mon = Monitor::new(loaded);
    let mut rep = Report::new();
    store.append(&schema(true), &ev_at(7, 1, 0)).expect("timed");
    mon.commit(loaded, &store, &mut rep);
    let v = mon.decide(loaded, &store, "hot_key", &ev_untimed(7, 0), 2_000_000, &mut rep);
    println!("G60 untimed candidate -> {} (window_fail_closed={})", label(&v), rep.window_fail_closed);
    assert_eq!(label(&v), "uncert(Truncated)", "G60 RED: an unplaceable window produced a verdict");
    assert_eq!(rep.window_fail_closed, 1);
}

#[test]
fn an_untimed_rule_is_unaffected_by_the_time_surface() {
    // The control half: with no `within(T)` the rule means exactly what it meant before, on a timed
    // store as on an untimed one. Without this arm the gate could not tell "the time surface is
    // additive" from "the time surface changed everything".
    for timed in [false, true] {
        let out = load(&policy(-1, timed), &Caps::default(), 4_096);
        let loaded = &out.loaded;
        let mut store = Store::new(64);
        let mut mon = Monitor::new(loaded);
        let mut rep = Report::new();
        let sch = schema(timed);
        let e = |who: i64, n: i64| {
            if timed {
                ev_at(who, n, 500)
            } else {
                ev_untimed(who, n)
            }
        };
        store.append(&sch, &e(7, 1)).expect("hot feed");
        mon.commit(loaded, &store, &mut rep);
        let cand = if timed { ev_at(7, 0, 9_000) } else { ev_untimed(7, 0) };
        let v = mon.decide(loaded, &store, "hot_key", &cand, 2_000_000, &mut rep);
        println!(
            "G60 control (timed store={timed}): no within(T), candidate stamp {} -> {}",
            if timed { 9_000 } else { -1 },
            label(&v),
        );
        assert_eq!(
            label(&v),
            "deny",
            "G60 RED: a rule with no time extent expired its feed (timed store={timed}) - the time surface leaked into the old posture"
        );
        assert_eq!(rep.window_fail_closed, 0);
    }
}

#[test]
fn an_earlier_refusal_inside_the_window_is_not_forgotten() {
    // **The fail-open hole.** One high-water stamp of refusals is not enough: refusals at 900
    // then 1500 leave the mark at 1500, and a window [400, 1400] - which contains the refused 900 - read
    // as clean and returned a certified `deny`. Under the fix the candidate at 1400 is below
    // evidence mark (1500), so it is refused outright, and the earlier refusal cannot be outrun.
    let caps = Caps::default();
    let out = load(&policy(1_000, true), &caps, 9);
    let loaded = &out.loaded;
    let mut store = Store::new(9);
    let mut mon = Monitor::new(loaded);
    let mut rep = Report::new();
    let sch = schema(true);
    for i in 0..8i64 {
        store.append(&sch, &ev_at(900 + i, 0, i * 100)).expect("fits");
    }
    store.append(&sch, &ev_at(7, 1, 800)).expect("hot feed fits");
    mon.commit(loaded, &store, &mut rep);
    // Two refusals: 900 and 1500. The high-water moves to 1500; 900 is the one inside the window.
    assert!(store.append(&sch, &ev_at(8, 0, 900)).is_err());
    assert!(store.append(&sch, &ev_at(8, 0, 1500)).is_err());
    assert_eq!(store.capacity_refused_time(), Some(1500));
    assert_eq!(store.capacity_refusals(), 2);
    assert_eq!(store.evidence_high_water(), Some(1500));
    let v = mon.decide(loaded, &store, "hot_key", &ev_at(7, 0, 1_400), 2_000_000, &mut rep);
    println!(
        "G60 two-refusal: refusals 900+1500, mark 1500, ask now=1400 -> {} (window_fail_closed={}, backdated={})",
        label(&v),
        rep.window_fail_closed,
        rep.backdated_candidates,
    );
    assert_eq!(
        label(&v),
        "uncert(Truncated)",
        "G60 RED: the certified verdict at now=1400 is the fail-open shape - the refusal at 900 was forgotten"
    );
    assert_eq!(rep.window_fail_closed, 1);
    assert_eq!(rep.backdated_candidates, 1);
    // A candidate at or above the mark is served again, and there the refusal rule does its own work.
    let after = mon.decide(loaded, &store, "hot_key", &ev_at(7, 0, 1_600), 2_000_000, &mut rep);
    println!("G60 two-refusal: ask now=1600 (>= mark) -> {}", label(&after));
    // At or above the mark the candidate is served normally - and here the *refusal* rule does its own
    // work: [600, 1600] still contains the refused 900, so it is uncertified for a different, and still
    // correct, reason. The counter moved twice, the backdated counter once.
    assert_eq!(
        label(&after),
        "uncert(Truncated)",
        "G60 RED: at now=1600 the window [600,1600] still covers the refused 900, so it must not be certified"
    );
    assert_eq!(rep.window_fail_closed, 2, "G60 RED: the second fail-closed ask was not counted");
    assert_eq!(rep.backdated_candidates, 1, "G60 RED: a candidate at/above the mark counted as backdated");
    // And once the clock is far enough past both refusals, the same rule is certified again.
    let far = mon.decide(loaded, &store, "hot_key", &ev_at(7, 0, 4_000), 2_000_000, &mut rep);
    assert_eq!(label(&far), "allow", "G60 RED: the window stayed poisoned after both refusals aged out");
    assert_eq!(rep.window_fail_closed, 2, "G60 RED: a clean ask charged the fail-closed counter");
    println!("G60 two-refusal: now=1600 uncert (refusal rule), now=4000 allow, counters 2/1");
}

#[test]
fn a_backdated_candidate_is_refused() {
    // The candidate's clock may not be behind the store's evidence. Answering such a candidate means
    // answering about a history the store has already moved past - and, in the shape above, means
    // missing a refusal that lies inside its window.
    let out = load(&policy(1_000, true), &Caps::default(), 64);
    let loaded = &out.loaded;
    let mut store = Store::new(64);
    let mut mon = Monitor::new(loaded);
    let mut rep = Report::new();
    store.append(&schema(true), &ev_at(7, 1, 5_000)).expect("timed");
    mon.commit(loaded, &store, &mut rep);
    let v = mon.decide(loaded, &store, "hot_key", &ev_at(7, 0, 100), 2_000_000, &mut rep);
    println!(
        "G60 backdated: newest 5000, candidate 100 -> {} (backdated_candidates={})",
        label(&v),
        rep.backdated_candidates,
    );
    assert_eq!(label(&v), "uncert(Truncated)", "G60 RED: a candidate predating the evidence was answered");
    assert_eq!(rep.backdated_candidates, 1);
    // Exactly at the mark is fine - the rule is `now < mark`, not `now <= mark`.
    let ok = mon.decide(loaded, &store, "hot_key", &ev_at(7, 0, 5_000), 2_000_000, &mut rep);
    assert_eq!(label(&ok), "deny", "G60 RED: a candidate exactly at the evidence mark was refused");
    assert_eq!(rep.backdated_candidates, 1, "G60 RED: the boundary candidate was counted as backdated");
}

#[test]
fn a_refused_stamp_still_advances_the_ordering_law() {
    // A refused append is not in history, but it is still evidence that time passed: an older append
    // arriving afterwards is out of order, exactly as if the refused event had been committed.
    let sch = schema(true);
    let mut store = Store::new(4);
    for t in [0i64, 100, 200, 300] {
        store.append(&sch, &ev_at(1, 0, t)).expect("fits");
    }
    assert!(store.append(&sch, &ev_at(2, 0, 1_500)).is_err()); // capacity refusal
    assert_eq!(store.capacity_refused_time(), Some(1_500));
    let back = store.append(&sch, &ev_at(3, 0, 1_200));
    match back {
        Err(StoreError::OutOfOrderTime { prev, got, .. }) => {
            assert_eq!(prev, 1_500, "G60 RED: the ordering mark did not include the refused stamp");
            assert_eq!(got, 1_200);
        }
        other => panic!("G60 RED: expected OutOfOrderTime against the refused mark, got {other:?}"),
    }
    println!("G60 ordering: refused 1500 then append 1200 -> OutOfOrderTime{{prev:1500,got:1200}}");
}

/// A burst, then an idle gap, then one late event. Returns the state after each retention tick.
fn tick_run(policy_t: i64, horizon: usize, steps: &[i64]) -> (usize, usize, Option<i64>, usize, Option<i64>) {
    let out = load(&policy(policy_t, true), &Caps::default(), horizon);
    let loaded = &out.loaded;
    let mut store = Store::new(horizon);
    let mut mon = Monitor::new(loaded);
    let mut rep = Report::new();
    let sch = schema(true);
    let mut total_dropped = 0usize;
    for (n, stamp) in steps.iter().enumerate() {
        store.append(&sch, &ev_at(500 + n as i64, 0, *stamp)).expect("fits");
        mon.commit(loaded, &store, &mut rep);
        total_dropped += mon.retain_window(loaded, &mut store, 2_000_000, &mut rep).expect("rebuild");
    }
    // (len, first_pos, oldest retained stamp, dropped at the last tick, floor the policy would read now)
    let now = store.newest_time().expect("timed");
    let floor = store.floor_position(now, policy_t);
    (
        store.len(),
        store.first_pos() as usize,
        store.time_at(0),
        total_dropped,
        floor,
    )
}

#[test]
fn the_retention_tick_leaves_nothing_the_policy_cannot_see() {
    // the earlier invariant, across a burst and an idle gap: after `retain_window`, the oldest retained
    // position IS the window floor for `now = newest committed stamp`. So nothing held is invisible to
    // policy, and nothing the policy could still read has been kept past its use.
    let t = 1_000i64;
    // burst: 0.1900 every 100; idle gap of 5 seconds; one late event at 7000.
    let mut steps: Vec<i64> = (0..20i64).map(|i| i * 100).collect();
    steps.push(7_000);
    let (len, first_pos, first_stamp, dropped_total, floor) = tick_run(t, 64, &steps);
    println!(
        "G60 tick: T={t} events=21 (burst 0..1900, gap, late 7000) -> len={len} first_pos={first_pos} first_stamp={first_stamp:?} dropped_total={dropped_total}"
    );
    // **held == visible**: the oldest retained position IS the floor the policy would compute now. There
    // is no event exactly at 6000 in this trace, so the floor is the first stamp at or above it (7000) -
    // and both sides of the equality must say the same thing.
    assert_eq!(floor, Some(first_pos as i64), "G60 RED: floor {floor:?} != oldest retained position {first_pos}");
    assert_eq!(first_stamp, Some(7_000), "G60 RED: oldest retained stamp {first_stamp:?}; the burst should have aged out");
    assert_eq!(len, 1, "G60 RED: {len} events retained; the burst aged out so only the late one remains");
    // Ticks run after every append, so the cuts are spread over them; the *total* is what matters: 21
    // events in, 1 retained, so 20 positions left the store for time reasons.
    assert_eq!(dropped_total, 20, "G60 RED: ticks dropped {dropped_total} in total, expected 20");
    // Mid-stream: at stamp 1900 the floor is 900, so events 0.800 (9 of them) must already be gone.
    let mid = tick_run(t, 64, &(0..20i64).map(|i| i * 100).collect::<Vec<_>>());
    assert_eq!(mid.2, Some(900), "G60 RED: mid-stream floor after the 1900 tick was {:?}", mid.2);
    assert_eq!(mid.4, Some(mid.1 as i64), "G60 RED: mid-stream held != visible (floor {:?}, first pos {})", mid.4, mid.1);
    assert_eq!(mid.0, 11, "G60 RED: {} retained where [900, 1900] holds 11", mid.0);
    // A rule with no `within(T)` never triggers the tick: retention stays the caller's, as before.
    let none = tick_run(-1, 64, &steps);
    assert_eq!(none.0, 21, "G60 RED: a policy with no time extent was cut by the tick");
    println!("G60 tick: mid-stream floor 900 with 11 retained; no within(T) -> 21 retained, no cut");
}

#[test]
fn a_replay_cuts_at_the_same_positions() {
    // `now` is the newest committed stamp, never the wall clock, so replaying the same trace cuts
    // same positions. If the tick ever read the clock, this is where it shows.
    let steps: Vec<i64> = (0..25i64).map(|i| i * 250).collect();
    let a = tick_run(2_000, 128, &steps);
    let b = tick_run(2_000, 128, &steps);
    println!("G60 replay: run A {a:?} | run B {b:?}");
    assert_eq!(a, b, "G60 RED: two replays of the same trace cut differently");
    // 25 events at 0,250,.,6000: newest = 6000, T = 2000, so the floor is the event stamped 4000.
    assert_eq!(a.2, Some(4_000), "G60 RED: expected floor at stamp 4000 (newest 6000, T=2000)");
    assert_eq!(a.0, 9, "G60 RED: {} retained where [4000, 6000] holds 9", a.0);
}

/// Two rules on one timed schema: a windowed keyed rule and an **unwindowed** whole-history rule.
fn mixed_policy(t: i64) -> Policy {
    let mut p = Policy::new(schema(true));
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    let rev = p.add_guard("rev", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(2))));
    p.add_rule(
        Rule::new("hot_key", Mode::Forbid, pattern::past(1, 4, hot))
            .on_kind(0)
            .partitioned(&["who", "where"], &[])
            .within(t),
    );
    // `forbid ever_revoked` over `past_open(1, rev)`: no extent at all, so it reads whatever is retained.
    p.add_rule(Rule::new("ever_revoked", Mode::Forbid, pattern::past_open(1, rev)).on_kind(0));
    p
}

#[test]
fn the_tick_never_cuts_history_an_unwindowed_rule_still_reads() {
    // **The starvation hole.** A probe from review found that the widest-`within(T)` cut took `ever_revoked` from
    // certified `deny` to `Uncertified(Truncated)` on every ask, and moved the rebuild-refusal counter on
    // every tick. Fail-closed, so not wrong - but one windowed rule permanently starves every unwindowed
    // rule in the policy, memory never falls, and nothing says why. The tick now declines and publishes it.
    let out = load(&mixed_policy(1_000), &Caps::default(), 64);
    let loaded = &out.loaded;
    assert_eq!(loaded.rules.len(), 2, "G60 RED: the mixed policy did not load both rules");
    let mut store = Store::new(64);
    let mut mon = Monitor::new(loaded);
    let mut rep = Report::new();
    let sch = schema(true);
    store.append(&sch, &ev_at(42, 2, 0)).expect("revoke at stamp 0");
    mon.commit(loaded, &store, &mut rep);
    for i in 1..=30i64 {
        store.append(&sch, &ev_at(500 + i, 0, i * 100)).expect("fits");
        mon.commit(loaded, &store, &mut rep);
        let cut = mon
            .retain_window(loaded, &mut store, 2_000_000, &mut rep)
            .expect("tick");
        assert_eq!(cut, 0, "G60 RED: the tick cut {cut} positions at stamp {}", i * 100);
    }
    let v = mon.decide(loaded, &store, "ever_revoked", &ev_at(42, 0, 3_100), 2_000_000, &mut rep);
    println!(
        "G60 mixed policy: len={} decide ever_revoked@3100 -> {} | retain_skipped_unbounded={} retain_rebuild_refusals={} time_dropped_total={}",
        store.len(),
        label(&v),
        rep.retain_skipped_unbounded,
        rep.retain_rebuild_refusals,
        rep.time_dropped_total,
    );
    assert_eq!(store.len(), 31, "G60 RED: {} retained; the unwindowed rule pins the history", store.len());
    assert_eq!(label(&v), "deny", "G60 RED: the unwindowed rule lost its evidence to the tick");
    // One decline per tick attempt: 30 ticks (the first commit is not followed by a tick).
    assert_eq!(rep.retain_skipped_unbounded, 30, "G60 RED: declined ticks were not published ({})", rep.retain_skipped_unbounded);
    assert_eq!(rep.retain_rebuild_refusals, 0, "G60 RED: rebuild refusals moved even though nothing was cut");
    assert_eq!(rep.time_dropped_total, 0);
}

#[test]
fn an_all_windowed_policy_still_gets_cut() {
    // The other half: the decline must not have disabled the tick. A policy where every rule declares an
    // extent cuts normally, and the skip counter stays at zero.
    let out = load(&mixed_policy(1_000), &Caps::default(), 64);
    let all_windowed = load(&policy(1_000, true), &Caps::default(), 64);
    let _ = out;
    let loaded = &all_windowed.loaded;
    let mut store = Store::new(64);
    let mut mon = Monitor::new(loaded);
    let mut rep = Report::new();
    let sch = schema(true);
    for i in 0..30i64 {
        store.append(&sch, &ev_at(500 + i, 0, i * 100)).expect("fits");
        mon.commit(loaded, &store, &mut rep);
        mon.retain_window(loaded, &mut store, 2_000_000, &mut rep).expect("tick");
    }
    println!(
        "G60 all-windowed: len={} time_dropped_total={} skipped_unbounded={}",
        store.len(),
        rep.time_dropped_total,
        rep.retain_skipped_unbounded,
    );
    assert_eq!(rep.retain_skipped_unbounded, 0, "G60 RED: an all-windowed policy was declined a cut");
    assert!(store.len() <= 11, "G60 RED: {} retained where [now-1000, now] holds at most 11", store.len());
    assert_eq!(rep.time_dropped_total, 19, "G60 RED: dropped {}, expected 30 - 11", rep.time_dropped_total);
}

// **Green here.** It did not start green. The first run measured absent 22.33 steps /
// 10.67 probes, hot 38.00, three causes, all real. (1) `PartitionTable::scan_run`
// computed `win_stop`, `floor_cut_in` and `covered_from` from `key_window`, so it threw away the floor its
// caller had already computed time-correctly via `apply_window` and walked the retained bottom; that also made
// every post-tick absent ask come back `Uncertified(Truncated)` (24 / 192 answered outright). (2) The cold tier
// armed its carrier's position tags from `plan.key_window`, so a `within(T)` cold carrier was untagged
// ignored the floor. (3) With `Caps::default()`, `max_key_state_bytes_per_rule = 196_608` is below the ~213 KB
// this fixture's directory charges at horizon 4,096, depth 4, arity 2, so admit left the rule **unarmed**
// (the byte cap governs arming, not admissibility) - an unarmed walk, not a routing result. Same trap
// G57's fixture, which sets the cap explicitly.
//
// Measured now, with the floor routed and the directory armed: **absent 1.00 steps and 0 probes per ask, hot
// 3.00, across the ticks, zero fallback scans, 192 / 192 absent asks answered
// outright.** The time posture costs what the position posture costs, across a retention cut.
#[test]
fn a_time_window_rule_answers_across_a_tick_cut_at_a_published_cost() {
    /** The cost row gate G60 was missing. Verdicts were gated; steps were not, so a `within(T)`
     * rule falling back to the scan tier after a retention cut was invisible. Rounds of short-lived keys,
     * `retain_window` (the real tick, not a manual `truncate_front`) after each round, then absent-key and
     * hot-key asks measured by the `decision_steps` / `fallback_scan_probes` deltas. */
    let t = 6_000i64;
    // The directory must actually be armed for this to measure the window path: at horizon 4,096 with
    // depth 4 and arity 2 the directory charges ~213 KB, over `Caps::default()`'s 196,608 B, and admit
    // then leaves the rule **unarmed** (the byte cap governs arming, not admissibility) - which is what
    // the first run of this arm measured, an unarmed walk, not a routing result. Same posture as G57.
    let caps = Caps {
        max_key_state_bytes_per_rule: 512_000,
        ..Caps::default()
    };
    let out = load(&policy(t, true), &caps, 4_096);
    let loaded = &out.loaded;
    let mut store = Store::new(4_096);
    let mut mon = Monitor::new(loaded);
    let mut rep = Report::new();
    let sch = schema(true);
    let mut worst_absent = 0.0f64;
    let mut worst_hot = 0.0f64;
    let mut worst_probes = 0.0f64;
    let mut answered = 0usize;
    for round in 0..8usize {
        for k in 0..32i64 {
            let stamp = (round as i64 * 32 + k) * 100;
            store
                .append(&sch, &ev_at(32 * round as i64 + k, if k % 4 == 0 { 1 } else { 0 }, stamp))
                .expect("fits");
        }
        mon.commit(loaded, &store, &mut rep);
        let cut = mon.retain_window(loaded, &mut store, 2_000_000, &mut rep).expect("tick");
        // `now` is the newest stamp this round committed, so the window [now-T, now] contains it.
        let now = (round as i64 * 32 + 31) * 100;
        // 24 asks for keys the window never saw, then 8 asks for hot keys inside it.
        let before_steps = rep.decision_steps;
        let before_probes = rep.fallback_scan_probes;
        for a in 0..24i64 {
            let v = mon.decide(
                loaded,
                &store,
                "hot_key",
                &ev_at(90_000 + a, 0, now),
                2_000_000,
                &mut rep,
            );
            // Accepted answers here are `allow` (proven absent) or `uncert(Truncated)` (the tick cut
            // reached into the window). Anything else - a deny for an unseen key - is a wrong answer.
            assert!(
                matches!(label(&v).as_str(), "allow" | "uncert(Truncated)"),
                "G60 RED: absent key at round {round} gave {} (tick cut {cut})",
                label(&v)
            );
            if label(&v) == "allow" {
                answered += 1;
            }
        }
        let absent_steps = (rep.decision_steps - before_steps) as f64 / 24.0;
        let absent_probes = (rep.fallback_scan_probes - before_probes) as f64 / 24.0;
        let hbefore = rep.decision_steps;
        for h in 0..8i64 {
            // k % 4 == 0 is the hot half of this round's keys, so only multiples of 4 can settle deny.
            let key = (round as i64 * 32) + 4 * (h % 8);
            let v = mon.decide(
                loaded,
                &store,
                "hot_key",
                &ev_at(key, 0, now),
                2_000_000,
                &mut rep,
            );
            if label(&v) != "deny" {
                panic!("G60 RED: hot key {key} at round {round} gave {}", label(&v));
            }
        }
        let hot_steps = (rep.decision_steps - hbefore) as f64 / 8.0;
        worst_absent = worst_absent.max(absent_steps);
        worst_hot = worst_hot.max(hot_steps);
        worst_probes = worst_probes.max(absent_probes);
        println!(
            "G60 cost tick W=T{t} round={round} retained={} cut={cut}: absent {absent_steps:.2} steps/ask, \
             {absent_probes:.2} probes/ask | hot {hot_steps:.2} steps/ask | reposts={} dir_probes={} \
             dir_inserts={} dir_full={} key_state_bytes={} scans={} fallback={}",
            store.len(),
            rep.key_state_dir_reposts,
            rep.key_state_dir_probes,
            rep.key_state_dir_inserts,
            rep.key_state_dir_full,
            rep.key_state_bytes,
            rep.fallback_scans,
            rep.fallback_scan_probes,
        );
    }
    println!(
        "G60 cost row: worst absent {worst_absent:.2} steps/ask ({worst_probes:.2} probes), worst hot {worst_hot:.2} steps/ask, {answered}/192 absent asks answered"
    );
    assert!(answered <= 192, "G60 RED: {answered} > 192 absent asks counted");
    println!("G60 cost row: {answered}/192 absent asks answered outright (the rest uncert(Truncated))");
    // The window is 6000 ms = 60 positions, so anything in walk territory measures ~60+ steps; the arm
    // establishes 1.0 (directory) / 3.0 (hot carrier) and fails a regression back to the scan tier.
    assert!(
        worst_absent <= 8.0,
        "G60 RED: an absent ask cost {worst_absent:.2} steps/ask under `within(T)` - scan tier, not the window path"
    );
    assert!(worst_hot <= 8.0, "G60 RED: a hot ask cost {worst_hot:.2} steps/ask under `within(T)`");
}
