// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G5 — refusal shape.**
//!
//! A refusal is a component, not an error string (
//! every shape this slice refuses, this gate asserts the payload is *actionable*: the offending
//! subpattern is rendered, both number fields are non-empty, the binding cap is named,
//! and `candidate_rewrites` is either a rewrite the checker **re-admitted** itself or
//! honestly empty with a sentence saying why.

use jtl0::admit::{load, Caps, Mode, Policy, Refusal, RefusalKind, Rule};
use jtl0::guard::{g_cmp, g_field, g_lit, g_not, CmpOp};
use jtl0::pattern::{self, Pattern};
use jtl0::value::{Schema, Sort, Value};

fn policy_with(tail: Pattern) -> Policy {
    let mut s = Schema::new();
    s.add_kind("k", &[("n", Sort::Int)]).unwrap();
    let mut p = Policy::new(s);
    let a = p.add_guard("a", g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1))));
    let b = p.add_guard("b", g_cmp(g_field("n"), CmpOp::Le, g_lit(Value::Int(4))));
    let c = p.add_guard("c", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(2))));
    // id 3: the negation of `b`, which is exactly what the L5 rewrite suggests, so
    // rewrite this test re-admits by hand refers to a guard that really exists
    let d = p.add_guard("!b", g_not(g_cmp(g_field("n"), CmpOp::Le, g_lit(Value::Int(4)))));
    let _ = (a, b, c, d);
    p.add_rule(Rule::new("shaped", Mode::Forbid, tail));
    p
}

fn load_one(tail: Pattern, caps: &Caps) -> jtl0::admit::LoadOutcome {
    let out = load(&policy_with(tail), caps, 32);
    assert_eq!(out.refusals.len(), 1, "expected exactly one refusal, got {:?}", out.refusals);
    let r = &out.refusals[0];
    assert_eq!(r.rule_id, "shaped", "a refusal names the rule, never an index");
    assert!(!r.measured.is_empty(), "measured must never be empty: {r}");
    assert!(!r.cap.is_empty(), "cap must never be empty: {r}");
    assert!(!r.note.is_empty(), "note must never be empty: {r}");
    out
}

fn payload_hygiene(r: &Refusal) {
    // "never empty" applies to the numbers, and an empty rewrite list must be
    // *explained*, not merely blank.
    assert!(r.measured.contains("tail = "), "the offending subpattern must be rendered: {r}");
    if r.candidate_rewrites.is_empty() {
        assert!(
            r.note.contains("candidate_rewrites is empty") || r.note.contains("empty because"),
            "an honest empty list must say so: {r}"
        );
    }
}

#[test]
fn mid_stream_complement_of_a_single_event_test_is_refused_with_a_checked_rewrite() {
    // `a ; ~b ; c` — law L5 covers exactly this operand shape.
    let tail = pattern::seq3(pattern::test(0), pattern::not(pattern::test(1)), pattern::test(2));
    let out = load_one(tail.clone(), &Caps::default());
    let r = &out.refusals[0];
    assert_eq!(r.kind, RefusalKind::MidStreamBoolean);
    payload_hygiene(r);
    assert!(r.cap.contains("a later tier"), "the cap must name the tier that would admit it: {r}");
    assert_eq!(r.candidate_rewrites.len(), 1, "L5 rewrite expected: {:?}", r.candidate_rewrites);
    let rw = &r.candidate_rewrites[0];
    // the printed fix substitutes Star(Test ¬b) for ~b
    // id 4 is the checker's own `!b` guard (the next free id in the scratch policy it
    // re-admitted against): the printed fix substitutes Star(Test ¬b) for ~b
    assert!(rw.contains("g4*"), "rewritten tail should hold the negated guard under a star: {rw}");
    assert!(rw.contains("forbid"), "the rewrite keeps the author's mode: {rw}");
    assert_eq!(out.report.suggestions_withheld, 0);
    // The claim "machine-checked" means exactly that: a rewrite of this shape must
    // itself load. Re-derive it here against the policy's own declared negation (id 3)
    // and admit it.
    let rewritten = pattern::seq3(pattern::test(0), pattern::star(pattern::test(3)), pattern::test(2));
    let second = load(&policy_with(rewritten.clone()), &Caps::default(), 32);
    assert!(second.accepted(), "the printed rewrite must compile: {:?}", second.refusals);
    assert!(second.loaded.rule("shaped").unwrap().tail == rewritten);
}

#[test]
fn an_uncompilable_suggestion_is_withheld_and_counted() {
    // Same shape, but a cap under which the L5 rewrite cannot be admitted (the negated
    // guard adds a second atom). Printing the fix would be a lie, so it is withheld.
    let tail = pattern::seq3(pattern::test(0), pattern::not(pattern::test(1)), pattern::test(0));
    let caps = Caps { max_guard_atoms_per_rule: 1, ..Caps::default() };
    let out = load_one(tail, &caps);
    let r = &out.refusals[0];
    assert_eq!(r.kind, RefusalKind::MidStreamBoolean);
    assert!(r.candidate_rewrites.is_empty(), "an uncompilable fix must not be printed: {:?}", r.candidate_rewrites);
    assert_eq!(out.report.suggestions_withheld, 1, "withholding is a published counter");
    payload_hygiene(r);
}

#[test]
fn a_multi_event_operand_has_no_rewrite_and_says_so() {
    // `~(P ; Q)`: BOOLCLOSURE-3. `(~P);(~Q)` is not equal — the falsifier is
    // w=[A,B] with P=Test(A), Q=Test(B), split at the empty prefix.
    let inner = pattern::seq(pattern::test(1), pattern::test(2));
    let tail = pattern::seq(pattern::test(0), pattern::not(inner));
    let out = load_one(tail, &Caps::default());
    let r = &out.refusals[0];
    assert_eq!(r.kind, RefusalKind::MidStreamBoolean);
    assert!(r.candidate_rewrites.is_empty());
    assert!(r.note.contains("no verdict-preserving rewrite exists"), "{r}");
    assert!(r.note.contains("no verdict-preserving rewrite"), "the refusal must say why no rewrite is offered: {r}");
    payload_hygiene(r);
}

#[test]
fn intersection_is_refused_at_any_depth_with_no_offered_split() {
    let nested = pattern::seq(pattern::test(0), pattern::intersect(pattern::test(1), pattern::test(2)));
    let out = load_one(nested, &Caps::default());
    let r = &out.refusals[0];
    assert_eq!(r.kind, RefusalKind::MidStreamBoolean);
    assert!(r.cap.contains("position product"), "{r}");
    assert!(r.candidate_rewrites.is_empty());
    assert!(r.note.contains("not RuleId-preserving"), "the refusal must say why splitting is not offered: {r}");
    payload_hygiene(r);

    // at the tail root, `&` is refused too: this slice buys no product construction
    let at_root = pattern::intersect(pattern::test(0), pattern::test(1));
    let out = load_one(at_root, &Caps::default());
    assert_eq!(out.refusals[0].kind, RefusalKind::MidStreamBoolean);
    assert!(out.refusals[0].candidate_rewrites.is_empty());
}

#[test]
fn a_nested_temporal_construct_is_refused_with_an_empty_honest_list() {
    // `a ; past[1..2](b)`: the carrier is anchored at the read point, so inside
    // sequence it would need one instance per split point.
    let tail = pattern::seq(pattern::test(0), pattern::past(1, 2, 1));
    let out = load_one(tail, &Caps::default());
    let r = &out.refusals[0];
    assert_eq!(r.kind, RefusalKind::NestedTemporal);
    assert!(r.cap.contains("root-level"), "{r}");
    assert!(r.measured.contains("past[1..2] g1"), "the subpattern is rendered: {r}");
    assert!(r.candidate_rewrites.is_empty());
    assert!(r.note.contains("asks a different question"), "{r}");
    payload_hygiene(r);

    // same construct at the root, or under a root `|`, is admitted
    let root = load(&policy_with(pattern::past(1, 2, 1)), &Caps::default(), 32);
    assert!(root.accepted(), "{:?}", root.refusals);
    let root_union = load(
        &policy_with(pattern::union(pattern::past(1, 2, 1), pattern::prev(1, 0))),
        &Caps::default(),
        32,
    );
    assert!(root_union.accepted(), "{:?}", root_union.refusals);
}

#[test]
fn a_second_complement_is_refused_because_l2_is_not_implemented() {
    // Declared absence, not a silent normalization: law L2 (`~~P = P`) is not in this
    // slice, so the shape is refused rather than quietly fixed.
    let tail = pattern::not(pattern::not(pattern::seq(pattern::all(), pattern::test(0))));
    let out = load_one(tail, &Caps::default());
    let r = &out.refusals[0];
    assert_eq!(r.kind, RefusalKind::MidStreamBoolean);
    assert!(r.note.contains("L2"), "the refusal must name the law it does not implement: {r}");
    assert!(r.candidate_rewrites.is_empty());
    payload_hygiene(r);
}

#[test]
fn a_policy_of_refusals_keeps_its_payloads_distinct_and_loads_nothing_it_should_not() {
    let shapes: Vec<Pattern> = vec![
        pattern::seq(pattern::test(0), pattern::not(pattern::test(1))),
        pattern::seq(pattern::test(0), pattern::intersect(pattern::test(1), pattern::test(2))),
        pattern::seq(pattern::test(0), pattern::past(1, 2, 1)),
        pattern::not(pattern::not(pattern::test(0))),
    ];
    let mut s = Schema::new();
    s.add_kind("k", &[("n", Sort::Int)]).unwrap();
    let mut p = Policy::new(s);
    let a = p.add_guard("a", g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1))));
    let b = p.add_guard("b", g_cmp(g_field("n"), CmpOp::Ne, g_lit(Value::Int(3))));
    p.add_rule(Rule::new("ok_rule", Mode::Require, pattern::past(1, 3, a)));
    for (i, t) in shapes.iter().enumerate() {
        let _ = b;
        p.add_rule(Rule::new(&format!("bad{i}"), Mode::Forbid, t.clone()));
    }
    let out = load(&p, &Caps::default(), 32);
    assert_eq!(out.refusals.len(), 4);
    assert_eq!(out.loaded.rules.len(), 1, "the good rule still loads");
    assert_eq!(out.loaded.rules[0].id, "ok_rule");
    assert_eq!(out.report.refusals, 4);
    let kinds: Vec<RefusalKind> = out.refusals.iter().map(|r| r.kind).collect();
    assert_eq!(kinds, vec![
        RefusalKind::MidStreamBoolean,
        RefusalKind::MidStreamBoolean,
        RefusalKind::NestedTemporal,
        RefusalKind::MidStreamBoolean,
    ]);
    for r in &out.refusals {
        payload_hygiene(r);
        println!("G5 {r}");
    }
    // every guard in the policy is still type-checked: no guard silently became false
    assert_eq!(out.report.scoping_refusals, 0);
}

#[test]
fn a_dangling_guard_reference_is_a_refusal_not_a_panic() {
    // Same discipline as the resolvability rule: refuse, never crash, never assume.
    let mut s = Schema::new();
    s.add_kind("k", &[("n", Sort::Int)]).unwrap();
    let mut p = Policy::new(s);
    let a = p.add_guard("a", g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1))));
    let _ = a;
    p.add_rule(Rule::new("dangling", Mode::Forbid, pattern::test(9)));
    let out = load(&p, &Caps::default(), 32);
    assert_eq!(out.refusals.len(), 1);
    let r = &out.refusals[0];
    assert_eq!(r.kind, RefusalKind::GuardTyping);
    assert!(r.measured.contains("guard id 9"), "{r}");
    assert!(r.cap.contains("guards declared = 1"), "{r}");
    assert!(out.loaded.rules.is_empty());
}
