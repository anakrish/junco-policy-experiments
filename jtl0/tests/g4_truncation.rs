// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G4 — truncation and horizon honesty.**
//!
//! Append past the horizon, then truncate. Verdicts must become
//! `Uncertified(Truncated)`, never a silent Allow / Deny computed over the shortened
//! history. "the truncation must surface as `Uncertified`,
//! never silently". Repair is an explicit, metered `Monitor::rebuild`, and it is itself
//! refused when the retained history cannot answer the rule.

use jtl0::admit::{load, Caps, LoadedPolicy, Mode, Policy, Rule};
use jtl0::eval::{decide, Monitor, UncertifiedWhy, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::store::StoreError;
use jtl0::value::{Event, Schema, Sort, Value};

fn schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind("k", &[("n", Sort::Int)]).unwrap();
    s
}

fn policy() -> Policy {
    let mut p = Policy::new(schema());
    let g = p.add_guard("big", g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1))));
    // an unbounded-scan rule and a bounded-window rule, side by side
    p.add_rule(Rule::new("ever_big", Mode::Require, pattern::star(pattern::test(g))));
    p.add_rule(Rule::new("recent_big", Mode::Require, pattern::past(1, 3, g)));
    p.add_rule(Rule::new("tiny_window", Mode::Require, pattern::past(1, 1, g)));
    // a rule that needs 7 positions of lookback: the store horizon is what makes it
    // answerable or not
    p.add_rule(Rule::new("deep_prev", Mode::Require, pattern::prev(6, g)));
    p
}

fn store_with(horizon: usize, values: &[i64]) -> Store {
    let mut st = Store::new(horizon);
    for v in values {
        st.append(&schema(), &Event::new(0, vec![Value::Int(*v)]))
            .expect("append");
    }
    st
}

fn load_one() -> LoadedPolicy {
    let out = load(&policy(), &Caps::default(), 16);
    assert!(out.accepted(), "{:?}", out.refusals);
    out.loaded
}

#[test]
fn appending_past_the_horizon_is_refused_and_the_candidate_is_uncertified() {
    let l = load_one();
    let mut st = store_with(4, &[1, 0, 1, 0]);
    let overflow = st.append(&schema(), &Event::new(0, vec![Value::Int(7)]));
    match overflow {
        Err(StoreError::HorizonExceeded { len, horizon }) => assert_eq!((len, horizon), (4, 4)),
        other => panic!("expected HorizonExceeded, got {other:?}"),
    }
    assert_eq!(st.len(), 4, "the rejected event never entered the history");
    assert_eq!(st.revision(), 4);

    // A candidate that could not be committed must not be answered as if it had been
    // the kernel is asked about a rule whose needs the store cannot meet.
    let mut rep = Report::new();
    let small = Store::new(2);
    let v = decide(l.rule("deep_prev").unwrap(), &l, &small, &Event::new(0, vec![Value::Int(9)]), 500, &mut rep);
    match &v {
        Verdict::Uncertified(u) => {
            assert_eq!(u.why, UncertifiedWhy::HorizonExceeded);
            assert!(u.note.contains("lookback"), "{}", u.note);
        }
        other => panic!("expected HorizonExceeded, got {other}"),
    }
    assert_eq!(rep.horizon_exceeded, 1);
}

#[test]
fn truncation_makes_the_warm_path_uncertified_never_a_silent_verdict() {
    let l = load_one();
    let mut st = store_with(16, &[1, 0, 1, 0, 1, 0, 1, 0]);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);

    // before truncation: certified
    let cand = Event::new(0, vec![Value::Int(0)]);
    // history [1,0,1,0,1,0,1,0]: ever_big (all events big) fails -> Require denies;
    // recent_big sees a big in the last 3 -> allows; tiny_window looks at the newest
    // event (0) -> denies.
    for (id, deny) in [("ever_big", true), ("recent_big", false), ("tiny_window", true), ("deep_prev", true)] {
        let v = mon.decide(&l, &st, id, &cand, 50, &mut rep);
        assert!(!v.is_uncertified(), "{id} should be certified before retention: {v}");
        assert_eq!(v.is_deny(), deny, "{id} => {v}");
    }

    // retention: drop the oldest 5
    st.truncate_front(5);
    rep.truncations += 1;
    assert_eq!(st.dropped(), 5);
    assert_eq!(st.revision(), 9, "retention bumps the revision");

    for id in ["ever_big", "recent_big", "tiny_window", "deep_prev"] {
        let v = mon.decide(&l, &st, id, &cand, 50, &mut rep);
        match &v {
            Verdict::Uncertified(u) => assert_eq!(u.why, UncertifiedWhy::Truncated, "{id}"),
            other => panic!("G4 RED: {id} answered `{other}` over a shortened history"),
        }
    }
    assert_eq!(rep.uncertified_truncated, 4);
    println!("G4 warm path: 3 rules uncertified after dropping {} events", st.dropped());
}

#[test]
fn the_cold_path_is_uncertified_when_the_rule_needs_what_was_dropped() {
    let l = load_one();
    let mut st = store_with(16, &[1, 0, 1, 0, 1, 0, 1, 0]);
    st.truncate_front(5); // retained: positions 5.8
    let mut rep = Report::new();
    let cand = Event::new(0, vec![Value::Int(0)]);

    // `ever_big` scans the whole history: the dropped part is gone, so no answer.
    let v = decide(l.rule("ever_big").unwrap(), &l, &st, &cand, 500, &mut rep);
    assert!(matches!(&v, Verdict::Uncertified(u) if u.why == UncertifiedWhy::Truncated), "{v}");

    // `recent_big` needs at most 3 positions and 4 are retained: a cold replay over
    // what is retained is sound, so it answers (and answers Allow: a big is retained).
    let v = decide(l.rule("recent_big").unwrap(), &l, &st, &cand, 500, &mut rep);
    assert!(!v.is_uncertified(), "cold replay can answer a bounded rule: {v}");
    assert!(matches!(v, Verdict::Allow), "{v}");

    // but with only 1 event retained, `recent_big` (window 3) also loses data
    let mut tiny = store_with(16, &[1, 0, 1, 0, 1, 0, 1, 0]);
    tiny.truncate_to(1);
    let v = decide(l.rule("recent_big").unwrap(), &l, &tiny, &cand, 500, &mut rep);
    assert!(matches!(&v, Verdict::Uncertified(u) if u.why == UncertifiedWhy::Truncated), "{v}");
}

#[test]
fn rebuild_is_explicit_metered_and_refused_when_the_data_is_gone() {
    let l = load_one();
    let mut st = store_with(16, &[1, 0, 1, 0, 1, 0, 1, 0]);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    st.truncate_front(5);
    let cand = Event::new(0, vec![Value::Int(0)]);

    // the first rule inspected is the whole-history one: rebuilding it would answer
    // different question, so the refusal is Truncated, and it comes before any budget
    let err = mon.rebuild(&l, &st, 100_000, &mut rep).expect_err("ever_big cannot be repaired");
    assert_eq!(err.why, UncertifiedWhy::Truncated, "{err:?}");
    assert_eq!(err.rule_id, "ever_big");
    let v = mon.decide(&l, &st, "recent_big", &cand, 50, &mut rep);
    assert!(matches!(&v, Verdict::Uncertified(u) if u.why == UncertifiedWhy::Truncated), "{v}");

    // A bounded-only policy can be repaired, but only inside a big enough budget.
    let mut p2 = Policy::new(schema());
    let g2 = p2.add_guard("big", g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1))));
    p2.add_rule(Rule::new("recent_big", Mode::Require, pattern::past(1, 3, g2)));
    let out2 = load(&p2, &Caps::default(), 16);
    assert!(out2.accepted());
    let l2 = out2.loaded;
    // **Published fact:** a monitor that has already folded the whole declared span
    // answers from it in one metered step, and does not walk the retained store to discover
    // that it has nothing to do — the carrier's covered interval `[covered_from,
    // covered_through]` against the rule's required span says so. G28 arm D1 asserts the same
    // property on the shipped shape; it is asserted here because this fixture is the small one
    // reader can check by hand. The store is a fresh one with no retention behind it, because
    // a dirty slot is the `Truncated` refusal and that is a different arm of this gate.
    let mut caught_up = Monitor::new(&l2);
    let st_current = store_with(16, &[1, 0, 1]);
    caught_up.commit(&l2, &st_current, &mut rep);
    let quick = caught_up.decide(&l2, &st_current, "recent_big", &cand, 1, &mut rep);
    assert!(
        !quick.is_uncertified(),
        "a carrier that already covers the declared span answers at budget 1: {quick}"
    );
    // `Monitor::rebuild` is the *repair* path: it re-establishes coverage from the oldest
    // position the rule's span reaches, so it is metered even when the carrier was current.
    //  bounded that walk to the declared span — 3 folds for `past[1..3]`, not the 3-event
    // store and not the history before it — and 1 step cannot pay for it.
    let mut mon2 = Monitor::new(&l2);
    mon2.commit(&l2, &st, &mut rep);
    let e = mon2.rebuild(&l2, &st, 1, &mut rep).expect_err("rebuild must be metered");
    assert_eq!(e.why, UncertifiedWhy::BudgetExhausted, "{e:?}");
    assert!(e.note.contains("budget of 1 steps"), "{}", e.note);
    mon2.rebuild(&l2, &st, 10_000, &mut rep).expect("repairable");
    let v = mon2.decide(&l2, &st, "recent_big", &cand, 50, &mut rep);
    assert!(!v.is_uncertified(), "repaired: {v}");
    assert!(matches!(v, Verdict::Allow), "{v}");
    assert!(rep.cold_replay_events > 0);
    println!("G4 rebuild: refused for `{}` ({}) after {} replayed events",
        e.rule_id, e.note, rep.cold_replay_events);
}

#[test]
fn the_uncertified_ladder_is_distinguishable_from_a_deny() {
    // a refusal must be distinguishable from a crash and
    // a verdict. Same history, three different reasons, each named.
    let l = load_one();
    let mut rep = Report::new();
    let cand = Event::new(0, vec![Value::Int(0)]);

    let mut truncated = store_with(16, &[1, 0, 1, 0, 1, 0, 1, 0]);
    truncated.truncate_front(7);
    let a = decide(l.rule("ever_big").unwrap(), &l, &truncated, &cand, 500, &mut rep);

    let small = Store::new(2);
    let b = decide(l.rule("deep_prev").unwrap(), &l, &small, &cand, 500, &mut rep);

    let full = store_with(16, &[0, 0, 0, 0]);
    let c = decide(l.rule("ever_big").unwrap(), &l, &full, &cand, 1, &mut rep);

    let why = |v: &Verdict| match v {
        Verdict::Uncertified(u) => Some(u.why),
        _ => None,
    };
    assert_eq!(why(&a), Some(UncertifiedWhy::Truncated));
    assert_eq!(why(&b), Some(UncertifiedWhy::HorizonExceeded));
    assert_eq!(why(&c), Some(UncertifiedWhy::BudgetExhausted));
    assert_ne!(a.to_string(), b.to_string());
    assert_ne!(b.to_string(), c.to_string());
    println!("G4 ladder: {} | {} | {}", a, b, c);
}
