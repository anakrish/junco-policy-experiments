// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//!  (load-level half of the resolvability story): a guard that names a field some
//! declared event kind lacks makes the **rule** a load error. The compile-level half
//! (`guard::compile` returning `GuardError`) is in `tests/guards_deny_surface.rs`; this file
//! checks the refusal shape, the counter, and that no rule is accepted with
//! silently-false atom inside it.

use jtl0::admit::{load, Caps, Mode, Policy, Refusal, RefusalKind, Rule};
use jtl0::guard::{g_cmp, g_field, g_lit, g_not, CmpOp};
use jtl0::pattern;
use jtl0::value::{Sort, TextIntern, Value};

fn split_schema() -> Policy {
    let mut s = jtl0::value::Schema::new();
    s.add_kind("a_kind", &[("a", Sort::Int)]).unwrap();
    s.add_kind("b_kind", &[("a", Sort::Int), ("b", Sort::Text)]).unwrap();
    Policy::new(s)
}

fn assert_payload(r: &Refusal) {
    assert!(!r.measured.is_empty(), "measured must never be empty: {r}");
    assert!(!r.cap.is_empty(), "cap must never be empty: {r}");
}

#[test]
fn a_rule_reaching_an_unresolvable_guard_is_refused_and_counted() {
    let mut pool = TextIntern::new();
    let lit = pool.intern("b0").expect("intern pool: fixture text stays inside Caps::max_intern_*"); // panic-ok: fixture, one literal
    let mut p = split_schema();
    let g = p.add_guard("uses_b", g_cmp(g_field("b"), CmpOp::Eq, g_lit(Value::Text(lit))));
    p.add_rule(Rule::new("r", Mode::Forbid, pattern::test(g)));
    let out = load(&p, &Caps::default(), 32);
    assert_eq!(out.refusals.len(), 1);
    let r = &out.refusals[0];
    assert_eq!(r.kind, RefusalKind::UnresolvedField);
    assert_eq!(r.rule_id, "r", "a refusal names the rule, never an index");
    assert_payload(r);
    assert!(r.measured.contains("a_kind") && r.measured.contains("`b`"), "{r}");
    assert!(r.note.contains("silently-false"), "the note must say why: {r}");
    assert!(out.loaded.rules.is_empty());
    assert_eq!(out.report.scoping_refusals, 1);
    assert_eq!(out.report.refusals, 1);
}

#[test]
fn every_rule_touching_the_bad_guard_is_refused_not_just_the_first() {
    let mut pool = TextIntern::new();
    let lit = pool.intern("b0").expect("intern pool: fixture text stays inside Caps::max_intern_*"); // panic-ok: fixture, one literal
    let mut p = split_schema();
    let g = p.add_guard("uses_b", g_not(g_cmp(g_field("b"), CmpOp::Ne, g_lit(Value::Text(lit)))));
    p.add_rule(Rule::new("r1", Mode::Forbid, pattern::test(g)));
    p.add_rule(Rule::new("r2", Mode::Require, pattern::past(1, 3, g)));
    let g3 = p_guard_ok(&mut p);
    p.add_rule(Rule::new("r3", Mode::Forbid, pattern::test(g3)));
    let out = load(&p, &Caps::default(), 32);
    assert_eq!(out.refusals.len(), 2, "both rules reaching the bad guard are refused");
    assert_eq!(out.loaded.rules.len(), 1);
    assert_eq!(out.loaded.rules[0].id, "r3");
    assert_eq!(out.report.scoping_refusals, 2);
}

fn p_guard_ok(p: &mut Policy) -> u32 {
    p.add_guard("ok_a", g_cmp(g_field("a"), CmpOp::Ge, g_lit(Value::Int(1))))
}

#[test]
fn declaring_the_field_everywhere_makes_the_same_rule_load() {
    let mut pool = TextIntern::new();
    let lit = pool.intern("b0").expect("intern pool: fixture text stays inside Caps::max_intern_*"); // panic-ok: fixture, one literal
    // The fix for this refusal class is a schema change, not a rule change, so
    // candidate_rewrites is honestly empty and the note points at the side condition.
    let mut p = split_schema();
    let g = p.add_guard("uses_b", g_cmp(g_field("b"), CmpOp::Eq, g_lit(Value::Text(lit))));
    p.add_rule(Rule::new("r", Mode::Forbid, pattern::test(g)));
    let refused = load(&p, &Caps::default(), 32);
    assert_eq!(refused.refusals[0].candidate_rewrites.len(), 0, "honest empty");

    let mut s2 = jtl0::value::Schema::new();
    s2.add_kind("a_kind", &[("a", Sort::Int), ("b", Sort::Text)]).unwrap();
    s2.add_kind("b_kind", &[("a", Sort::Int), ("b", Sort::Text)]).unwrap();
    let mut p2 = Policy::new(s2);
    let g2 = p2.add_guard("uses_b", g_cmp(g_field("b"), CmpOp::Eq, g_lit(Value::Text(lit))));
    p2.add_rule(Rule::new("r", Mode::Forbid, pattern::test(g2)));
    let accepted = load(&p2, &Caps::default(), 32);
    assert!(accepted.accepted(), "{:?}", accepted.refusals);
    assert_eq!(accepted.report.scoping_refusals, 0);
}
