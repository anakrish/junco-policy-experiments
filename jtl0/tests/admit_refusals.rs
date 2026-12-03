// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! load-time admission. Caps fire as **refusals**, and a refusal never degrades
//! the rules that were accepted. The state-bytes arithmetic is checked per rule here;
//! the corpus-level version is gate G3.

use jtl0::admit::{load, Caps, LoadedPolicy, Mode, Policy, RefusalKind, Rule};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern::{self, CountCmp, Pattern};
use jtl0::value::{Event, Schema, Sort, Value};

fn schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind("call", &[("n", Sort::Int), ("ok", Sort::Bool)]).unwrap();
    s.add_kind("write", &[("ok", Sort::Bool), ("n", Sort::Int)]).unwrap();
    s
}

fn policy_with(tails: Vec<(String, Pattern)>) -> Policy {
    let mut p = Policy::new(schema());
    let g = p.add_guard("big", g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1))));
    let h = p.add_guard("ok", g_cmp(g_field("ok"), CmpOp::Eq, g_lit(Value::Bool(true))));
    for (id, tail) in tails {
        let _ = (g, h);
        p.add_rule(Rule::new(&id, Mode::Forbid, tail));
    }
    p
}

fn first_refusal_kind(p: &Policy, caps: &Caps, horizon: usize) -> (RefusalKind, String, String) {
    let out = load(p, caps, horizon);
    assert_eq!(out.refusals.len(), 1, "expected one refusal, got {:?}", out.refusals);
    let r = &out.refusals[0];
    assert!(!r.measured.is_empty() && !r.cap.is_empty(), "payload must carry both fields: {r}");
    (r.kind, r.measured.clone(), r.cap.clone())
}

#[test]
fn too_many_rules_is_a_refusal_not_a_truncation() {
    let tails: Vec<(String, Pattern)> = (0..5).map(|i| (format!("r{i}"), pattern::test(0))).collect();
    let p = policy_with(tails);
    let caps = Caps { max_rules: 3, ..Caps::default() };
    let (kind, measured, cap) = first_refusal_kind(&p, &caps, 32);
    assert_eq!(kind, RefusalKind::TooManyRules);
    assert!(measured.contains("rules=5") && cap.contains("MAX_RULES=3"), "{measured} / {cap}");
}

#[test]
fn pattern_node_cap_fires() {
    // build a deep nest of unions
    let mut t = pattern::test(0);
    for _ in 0..40 {
        t = pattern::union(t, pattern::epsilon());
    }
    let p = policy_with(vec![("deep".to_string(), t)]);
    let caps = Caps { max_pattern_nodes: 64, ..Caps::default() };
    let (kind, measured, cap) = first_refusal_kind(&p, &caps, 32);
    assert_eq!(kind, RefusalKind::PatternNodes);
    assert!(measured.contains("pattern_nodes=81"), "{measured}");
    assert!(cap.contains("MAX_PATTERN_NODES=64"), "{cap}");
}

#[test]
fn guard_atom_cap_fires() {
    let mut p = Policy::new(schema());
    let mut conj = jtl0::guard::g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1)));
    for i in 2..10 {
        conj = jtl0::guard::g_and(
            conj,
            jtl0::guard::g_cmp(g_field("n"), CmpOp::Le, g_lit(Value::Int(i))),
        );
    }
    let g = p.add_guard("many_atoms", conj);
    p.add_rule(Rule::new("wide", Mode::Forbid, pattern::test(g)));
    let (kind, measured, cap) = first_refusal_kind(&p, &Caps::default(), 32);
    assert_eq!(kind, RefusalKind::GuardAtoms);
    assert!(measured.contains("guard_atoms_total=9"), "{measured}");
    assert!(cap.contains("GUARD_ATOMS_TOTAL=8"), "{cap}");
}

#[test]
fn state_bytes_cap_per_rule_fires_on_a_big_window() {
    let p = policy_with(vec![("wide_window".to_string(), pattern::past(1, 900, 0))]);
    let caps = Caps { max_state_bytes_per_rule: 256, ..Caps::default() };
    let (kind, measured, cap) = first_refusal_kind(&p, &caps, 4096);
    assert_eq!(kind, RefusalKind::StateBytesRule);
    // 900 ring + 16 carrier overhead + 3 600 witness queue (900 `u32` store positions,
    // `WindowState::match_positions`, one slot per ring slot, charged by
    // `reserve_tree_bytes`) + 16 coverage interval (`state::COVERAGE_BYTES` = 8 watermark
    // + 8 lower coverage edge, and: both edges are state, so the reserve
    // predicts both) = 4 532 B. The cap under test is unchanged at 256 B; only the reserve
    // arithmetic moved, and it moves the refusal message, not the outcome.
    assert!(measured.contains("state_reserve = 4532 B"), "{measured}");
    assert!(cap.contains("MAX_STATE_BYTES_PER_RULE = 256 B"), "{cap}");
    // and the rule is *not* loaded
    assert!(load(&p, &caps, 4096).loaded.rules.is_empty());
}

#[test]
fn policy_wide_state_cap_refuses_the_rule_that_overflows_and_keeps_the_rest() {
    let tails: Vec<(String, Pattern)> = (0..4)
        .map(|i| (format!("w{i}"), pattern::past(1, 200, 0)))
        .collect();
    let p = policy_with(tails);
    let caps = Caps { max_state_bytes_total: 3_500, ..Caps::default() };
    let out = load(&p, &caps, 4096);
    assert_eq!(out.loaded.rules.len(), 3, "three rules fit, the fourth is refused");
    assert_eq!(out.refusals.len(), 1);
    assert_eq!(out.refusals[0].kind, RefusalKind::StateBytesTotal);
    assert_eq!(out.refusals[0].rule_id, "w3", "the refusal names the rule that overflowed");
    assert!(out.refusals[0].measured.contains("running_total=4128"), "{}", out.refusals[0]);
    // 1 032 B per rule = 200 ring + 16 overhead + 800 witness queue + 16 coverage
    // interval. The **total** cap is the number under test, so it re-arms with
    // per-rule arithmetic: 3 500 B is still exactly three rules (3 096) with the fourth
    // (4 128) refused, which is the same refusal this arm existed to check.
    assert_eq!(out.report.state_bytes_predicted, 3 * 1_032);
}

#[test]
fn a_declared_horizon_smaller_than_the_span_is_refused_with_the_fix_printed() {
    let p = policy_with(vec![("needs_more".to_string(), pattern::since(2, 6, 0, 0))]);
    let mut p = p;
    p.rules[0].horizon_declared = Some(4);
    let out = load(&p, &Caps::default(), 64);
    assert_eq!(out.refusals.len(), 1);
    let r = &out.refusals[0];
    assert_eq!(r.kind, RefusalKind::HorizonInsufficient);
    assert!(r.measured.contains("span_hi = 7"), "{}", r.measured);
    assert!(r.cap.contains("declared horizon = 4"), "{}", r.cap);
    assert_eq!(r.candidate_rewrites.len(), 1, "the fix is printed: {:?}", r.candidate_rewrites);
    assert!(r.candidate_rewrites[0].contains("declare horizon 7"));
}

#[test]
fn an_unbounded_span_under_a_declared_horizon_is_refused() {
    let p = policy_with(vec![("star_liar".to_string(), pattern::star(pattern::test(0)))]);
    let mut p = p;
    p.rules[0].horizon_declared = Some(8);
    let (kind, measured, cap) = first_refusal_kind(&p, &Caps::default(), 64);
    assert_eq!(kind, RefusalKind::UnboundedSpan);
    assert!(measured.contains("∞"), "{measured}");
    assert!(cap.contains("declared horizon = 8"), "{cap}");
}

#[test]
fn a_span_the_store_cannot_retain_is_refused_at_load() {
    let p = policy_with(vec![("too_long".to_string(), pattern::prev(30, 0))]);
    let (kind, measured, cap) = first_refusal_kind(&p, &Caps::default(), 16);
    assert_eq!(kind, RefusalKind::HorizonCap);
    assert!(measured.contains("span_hi = 31"), "{measured}");
    assert!(cap.contains("store horizon = 16"), "{cap}");
}

#[test]
fn degenerate_window_parameters_are_refused() {
    let p = policy_with(vec![("lo_gt_hi".to_string(), pattern::past(5, 3, 0))]);
    assert_eq!(first_refusal_kind(&p, &Caps::default(), 64).0, RefusalKind::WindowParams);
    let p = policy_with(vec![("empty_window".to_string(), pattern::past(0, 0, 0))]);
    assert_eq!(first_refusal_kind(&p, &Caps::default(), 64).0, RefusalKind::WindowParams);
    let p = policy_with(vec![("since_bad".to_string(), pattern::since(9, 4, 0, 0))]);
    assert_eq!(first_refusal_kind(&p, &Caps::default(), 64).0, RefusalKind::WindowParams);
}

#[test]
fn oversized_window_is_refused_by_the_window_cap() {
    let p = policy_with(vec![("huge".to_string(), pattern::past(1, 5000, 0))]);
    let (kind, measured, cap) = first_refusal_kind(&p, &Caps::default(), 4096);
    assert_eq!(kind, RefusalKind::WindowParams);
    assert!(cap.contains("hi <= MAX_WINDOW=1024"), "{cap}");
    assert!(measured.contains("5000"), "{measured}");
}

/// Law L1: a root-level `~` is eliminated **into the mode**, never the reverse. The
/// author's mode is kept for rendering (a refusal or explanation must not tell
/// author something that contradicts their own file).
#[test]
fn root_complement_is_lifted_into_the_mode() {
    let mut p = Policy::new(schema());
    let g = p.add_guard("big", g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1))));
    p.add_rule(Rule::new(
        "no_absence",
        Mode::Forbid,
        pattern::not(pattern::seq3(pattern::all(), pattern::test(g), pattern::all())),
    ));
    let out = load(&p, &Caps::default(), 32);
    assert!(out.accepted(), "{:?}", out.refusals);
    assert_eq!(out.report.polarity_flips_applied, 1);
    let r = out.loaded.rule("no_absence").unwrap();
    assert_eq!(r.author_mode, Mode::Forbid, "author mode is preserved");
    assert_eq!(r.mode, Mode::Require, "compiled mode is flipped");
    assert!(!matches!(r.tail, Pattern::Not(_)), "the complement is gone from the tail");
    assert!(r.warnings.iter().any(|w| w.contains("law L1")), "{:?}", r.warnings);
}

#[test]
fn nullable_star_warning_is_surfaced_at_load() {
    let p = policy_with(vec![("vacuous".to_string(), pattern::star(pattern::all()))]);
    let out = load(&p, &Caps::default(), 32);
    assert!(out.accepted());
    let r = out.loaded.rule("vacuous").unwrap();
    assert!(
        r.warnings.iter().any(|w| w.contains("Star over a nullable operand")),
        "{:?}",
        r.warnings
    );
}

#[test]
fn a_refused_rule_does_not_degrade_the_others() {
    let mut p = Policy::new(schema());
    let g = p.add_guard("big", g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1))));
    p.add_rule(Rule::new("good1", Mode::Forbid, pattern::test(g)));
    p.add_rule(Rule::new("bad", Mode::Forbid, pattern::intersect(pattern::test(g), pattern::test(g))));
    p.add_rule(Rule::new("good2", Mode::Require, pattern::past(1, 4, g)));
    let out = load(&p, &Caps::default(), 32);
    assert_eq!(out.loaded.rules.len(), 2, "both good rules survive");
    assert_eq!(out.refusals.len(), 1);
    assert_eq!(out.refusals[0].rule_id, "bad");
    assert_eq!(out.report.refusals, 1);
    assert_eq!(out.loaded.rule("good2").unwrap().span.hi, Some(4));
}

// ------------------------------------------------------------------ decide

fn loaded_one(mode: Mode, tail: Pattern) -> LoadedPolicy {
    let mut p = Policy::new(schema());
    let g = p.add_guard("big", g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1))));
    let h = p.add_guard("ok", g_cmp(g_field("ok"), CmpOp::Eq, g_lit(Value::Bool(true))));
    let _ = h;
    p.add_rule(Rule::new("r", mode, tail));
    let out = load(&p, &Caps::default(), 32);
    assert!(out.accepted(), "{:?}", out.refusals);
    out.loaded
}

fn ev(n: i64, ok: bool) -> Event {
    // kind 0 declares (n, ok); kind 1 declares (ok, n)
    Event::new(0, vec![Value::Int(n), Value::Bool(ok)])
}

#[test]
fn polarity_is_a_mode_and_the_duality_is_one_line() {
    use jtl0::eval::{decide, Verdict};
    let mut rep = jtl0::report::Report::new();
    let store = {
        let mut s = jtl0::store::Store::new(32);
        s.append(&schema(), &ev(5, true)).unwrap();
        s
    };
    let cand = ev(1, true);
    let tail = pattern::seq3(pattern::all(), pattern::test(0), pattern::all()); // contains a big n
    let forbid = loaded_one(Mode::Forbid, tail.clone());
    let require = loaded_one(Mode::Require, tail.clone());
    let v1 = decide(forbid.rule("r").unwrap(), &forbid, &store, &cand, 1000, &mut rep);
    let v2 = decide(require.rule("r").unwrap(), &require, &store, &cand, 1000, &mut rep);
    assert!(v1.is_deny(), "Forbid: the tail matched, so it denies: {v1}");
    assert!(matches!(v2, Verdict::Allow), "Require: the tail matched, so it allows: {v2}");
    if let Verdict::Deny(d) = &v1 {
        assert!(!d.witness.positions.is_empty(), "a denial must carry positions");
        assert!(d.reason.contains("matched=true"), "{}", d.reason);
        assert_eq!(d.author_mode, Mode::Forbid);
    }
    // duality table
    assert!(Mode::Forbid.violated_by(true) && !Mode::Forbid.violated_by(false));
    assert!(!Mode::Require.violated_by(true) && Mode::Require.violated_by(false));
}

#[test]
fn a_candidate_of_another_kind_is_a_certified_allow() {
    use jtl0::eval::{decide, Verdict};
    let mut rep = jtl0::report::Report::new();
    let mut p = Policy::new(schema());
    let g = p.add_guard("big", g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1))));
    let mut r = Rule::new("on_call", Mode::Forbid, pattern::test(g));
    r.applies_to = Some(0); // kind `call`
    p.add_rule(r);
    let out = load(&p, &Caps::default(), 32);
    assert!(out.accepted());
    let mut store = jtl0::store::Store::new(32);
    store.append(&schema(), &ev(9, true)).unwrap();
    let candidate_of_other_kind = Event::new(1, vec![Value::Bool(true), Value::Int(9)]);
    let v = decide(out.loaded.rule("on_call").unwrap(), &out.loaded, &store, &candidate_of_other_kind, 999, &mut rep);
    assert_eq!(v, Verdict::Allow, "the rule is not a claim about this candidate");
}

#[test]
fn cold_budget_exhaustion_is_uncertified_not_a_verdict() {
    use jtl0::eval::{decide, UncertifiedWhy, Verdict};
    let mut rep = jtl0::report::Report::new();
    let l = loaded_one(Mode::Forbid, pattern::star(pattern::test(0)));
    let mut store = jtl0::store::Store::new(32);
    for i in 0..10 {
        store.append(&schema(), &ev(i, true)).unwrap();
    }
    let v = decide(l.rule("r").unwrap(), &l, &store, &ev(1, true), 3, &mut rep);
    match v {
        Verdict::Uncertified(u) => {
            assert_eq!(u.why, UncertifiedWhy::BudgetExhausted);
            assert!(u.note.contains("budget of 3 steps"), "{}", u.note);
        }
        other => panic!("expected Uncertified(BudgetExhausted), got {other}"),
    }
    assert_eq!(rep.budget_exhausted, 1);
}

#[test]
fn a_store_too_small_for_the_rule_is_horizon_exceeded() {
    use jtl0::eval::{decide, UncertifiedWhy, Verdict};
    let mut rep = jtl0::report::Report::new();
    let l = loaded_one(Mode::Forbid, pattern::prev(6, 0));
    let small = jtl0::store::Store::new(3); // horizon 3 < min_lookback 7
    let v = decide(l.rule("r").unwrap(), &l, &small, &ev(1, true), 1000, &mut rep);
    match v {
        Verdict::Uncertified(u) => assert_eq!(u.why, UncertifiedWhy::HorizonExceeded),
        other => panic!("expected HorizonExceeded, got {other}"),
    }
    assert_eq!(rep.horizon_exceeded, 1);
}

#[test]
fn warm_monitor_agrees_with_cold_decide_and_spends_its_steps_at_commit() {
    use jtl0::eval::{decide, Monitor, Verdict};
    let mut rep = jtl0::report::Report::new();
    let l = loaded_one(Mode::Forbid, pattern::past(2, 3, 0));
    let mut store = jtl0::store::Store::new(32);
    for i in [1i64, 0, 1, 0, 0, 1] {
        store.append(&schema(), &ev(i, true)).unwrap();
    }
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &store, &mut rep);
    let before = rep.decision_steps;
    let warm = mon.decide(&l, &store, "r", &ev(1, true), 50, &mut rep);
    let warm_steps = rep.decision_steps - before;
    let cold = decide(l.rule("r").unwrap(), &l, &store, &ev(1, true), 1000, &mut rep);
    assert_eq!(warm, cold, "warm and cold paths must agree");
    assert!(matches!(warm, Verdict::Allow), "only 1 hit in the last 3 positions: {warm}");
    assert!(rep.commit_steps > 0, "the write path is where the work is");
    // 6 committed events x 1 rule for the write path, plus the **3 positions the cold read
    // actually replays**: bounded the cold replay to the rule's declared span
    // (`past[2..3]` reads 3 positions), so the cold arm no longer walks all 6. The bound is
    // the win this change is about; gate G33 prices it and G34 proves the bounded
    // full scans give the same verdict.
    assert_eq!(rep.event_visits, 6 + 3, "one visit per (rule, committed event) on the write path, one per position inside the declared span on the cold read");
    assert!(warm_steps <= 2, "the warm read is O(1) in history length: {warm_steps}");
    assert_eq!(rep.cold_replay_events, 3, "the cold path replayed the declared span, not the store");
}

#[test]
fn reserves_are_reported_at_load() {
    let tails: Vec<(String, Pattern)> = vec![
        ("w".to_string(), pattern::past(1, 8, 0)),
        ("c".to_string(), pattern::count(0, CountCmp::Le, 3)),
        ("s".to_string(), pattern::star(pattern::test(0))),
    ];
    let p = policy_with(tails);
    let out = load(&p, &Caps::default(), 16);
    assert!(out.accepted());
    let expected: usize = out
        .loaded
        .rules
        .iter()
        .map(|r| jtl0::state::reserve_state_bytes(&r.tail, 16))
        .sum();
    assert_eq!(out.report.state_bytes_predicted, expected as u64);
    assert_eq!(out.report.state_bytes_measured, expected as u64);
    assert_eq!(out.report.pattern_nodes, 4, "past(1) + count(1) + star/test(2)");
    assert_eq!(out.report.guard_atoms, 3);
    assert_eq!(out.report.span_bounded_rules, 1, "only the window is span-bounded");
    assert_eq!(out.report.span_unbounded_rules, 2, "count and star are not (counts, and cycles)");
}
