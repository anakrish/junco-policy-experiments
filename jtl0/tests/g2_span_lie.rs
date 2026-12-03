// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G2 — span-analysis lie corpus.**
//!
//! Rules that *look* span-bounded to an author who wrote a bounded-looking tail. Each
//! one declares a horizon; span analysis must either refuse it or report it unbounded.
//! A control at the end proves the gate is not vacuous: a genuinely bounded rule at
//! same horizon is accepted.

use jtl0::admit::{load, Caps, Mode, Policy, RefusalKind, Rule};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern::{self, CountCmp, Pattern};
use jtl0::value::{Schema, Sort, Value};

fn policy(tails: Vec<(&str, Pattern, Option<usize>)>) -> Policy {
    let mut s = Schema::new();
    s.add_kind("k", &[("n", Sort::Int)]).unwrap();
    let mut p = Policy::new(s);
    let g = p.add_guard("g0", g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1))));
    let h = p.add_guard("g1", g_cmp(g_field("n"), CmpOp::Le, g_lit(Value::Int(3))));
    let _ = h;
    for (id, tail, horizon) in tails {
        let _ = (g, h);
        let mut r = Rule::new(id, Mode::Forbid, tail);
        r.horizon_declared = horizon;
        p.add_rule(r);
    }
    p
}

/// The lie corpus: each entry is (id, tail, why-it-looks-bounded).
fn liars() -> Vec<(&'static str, Pattern, &'static str)> {
    vec![
        ("star_epsilon", pattern::star(pattern::epsilon()), "a star of a zero-length body still has no upper length bound"),
        ("star_nullable", pattern::star(pattern::all()), "Star(all) — the body is nullable, the star is still unbounded"),
        ("star_test", pattern::star(pattern::test(0)), "one Test leaf, width 1, but the cycle has no bound"),
        ("all_in_seq", pattern::seq3(pattern::test(0), pattern::all(), pattern::test(0)), "`all` in the middle looks like a fixed gap; it is Σ*"),
        ("open_window", pattern::past_open(1, 0), "`past[1..]` has no upper window"),
        ("open_since", pattern::since_open(0, 0, 1), "an omitted `since` window is [0,∞)"),
        ("count_root", pattern::count(1, CountCmp::Le, 2), "a count is O(1) state but `counts, not lengths`: no span bound"),
        ("star_of_star", pattern::star(pattern::star(pattern::epsilon())), "a star of a star of ε: the same trap twice"),
    ]
}

#[test]
fn every_lie_is_refused_when_the_author_declares_a_horizon() {
    let declared: Vec<(&str, Pattern, Option<usize>)> = liars()
        .iter()
        .map(|(id, p, _)| (*id, p.clone(), Some(8)))
        .collect();
    let out = load(&policy(declared), &Caps::default(), 64);
    let mut seen: Vec<(String, RefusalKind)> = Vec::new();
    for r in &out.refusals {
        seen.push((r.rule_id.clone(), r.kind));
        assert!(!r.measured.is_empty() && !r.cap.is_empty(), "payload: {r}");
        assert!(r.measured.contains("∞") || r.kind == RefusalKind::UnboundedSpan, "the payload must name the unbounded bound: {r}");
    }
    assert_eq!(out.refusals.len(), liars().len(), "every liar must be refused: {seen:?}");
    assert_eq!(out.loaded.rules.len(), 0);
    for (_, kind) in &seen {
        assert_eq!(*kind, RefusalKind::UnboundedSpan);
    }
    println!("G2 refused {} span-liars: {:?}", seen.len(), seen);
    // the per-rule notes must teach the author which trap arm they hit
    for id in ["star_epsilon", "all_in_seq", "open_window", "count_root"] {
        let r = out.refusals.iter().find(|r| r.rule_id == id).unwrap();
        assert!(r.note.contains("trap arms"), "{id}: {}", r.note);
    }
    let _ = "why-it-looks-bounded";
}

#[test]
fn the_same_rules_without_a_declared_horizon_are_admitted_and_reported_unbounded() {
    let undeclared: Vec<(&str, Pattern, Option<usize>)> =
        liars().iter().map(|(id, p, _)| (*id, p.clone(), None)).collect();
    let out = load(&policy(undeclared), &Caps::default(), 64);
    assert!(out.accepted(), "no horizon claimed, so nothing is contradicted: {:?}", out.refusals);
    assert_eq!(out.report.span_unbounded_rules, liars().len() as u64);
    assert_eq!(out.report.span_bounded_rules, 0);
    for r in &out.loaded.rules {
        assert!(!r.span_bounded, "{} should be reported unbounded", r.id);
        assert_eq!(r.span.hi, None);
    }
    println!("G2 reported {} rules unbounded at load (admitted, not degraded)", out.report.span_unbounded_rules);
}

#[test]
fn control_a_genuinely_bounded_rule_at_the_same_horizon_is_accepted() {
    // If this control ever loads the same way as the liars, G2 is decorative.
    let bounded: Vec<(&str, Pattern, Option<usize>)> = vec![
        ("window", pattern::past(1, 8, 0), Some(8)),
        ("prev", pattern::prev(7, 0), Some(8)),
        ("since", pattern::since(1, 6, 0, 1), Some(8)),
        ("regex_seq3", pattern::seq3(pattern::test(0), pattern::test(0), pattern::test(0)), Some(3)),
        ("union_bounded", pattern::union(pattern::past(1, 8, 0), pattern::prev(7, 0)), Some(8)),
    ];
    let out = load(&policy(bounded), &Caps::default(), 64);
    assert!(out.accepted(), "{:?}", out.refusals);
    assert_eq!(out.report.span_bounded_rules, 5);
    assert_eq!(out.report.span_unbounded_rules, 0);
    let r = out.loaded.rule("regex_seq3").unwrap();
    assert_eq!((r.span.lo, r.span.hi), (3, Some(3)));
    let r = out.loaded.rule("union_bounded").unwrap();
    assert_eq!((r.span.lo, r.span.hi), (1, Some(8)));
}

#[test]
fn narrowing_does_not_make_an_intersect_author_bounded() {
    // `hi(P & Q) = min(hi P, hi Q)` narrows the result, but this slice refuses `&`
    // outright — the narrowing must never be credited to the operand.
    let mut s = Schema::new();
    s.add_kind("k", &[("n", Sort::Int)]).unwrap();
    let mut p = Policy::new(s);
    let g = p.add_guard("g0", g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1))));
    let liar = pattern::intersect(pattern::star(pattern::test(g)), pattern::past(1, 3, g));
    assert_eq!(pattern::span(&liar).hi, Some(3), "the analysis narrows, honestly");
    let mut r = Rule::new("narrowed", Mode::Forbid, liar);
    r.horizon_declared = Some(4);
    p.add_rule(r);
    let out = load(&p, &Caps::default(), 64);
    assert_eq!(out.refusals.len(), 1);
    assert_eq!(out.refusals[0].kind, RefusalKind::MidStreamBoolean, "`&` is refused before span is consulted");
}
