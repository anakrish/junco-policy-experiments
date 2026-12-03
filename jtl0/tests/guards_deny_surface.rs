// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! typed scalars, guard compilation, and the **resolvability side condition**.
//!
//! The bug class under test: an atom whose operand does not resolve evaluates
//! *false* for both `Eq` and `Neq`, so per-event negation silently under-denies. This kernel
//! turns that into a load error at `guard::compile`. The load-level (`admit`) half
//! of the same story is in `tests/rule_resolvability_refusals.rs`.

use jtl0::guard::{g_cmp, g_field, g_lit, g_not, Atom, CmpOp, Guard, GuardError, GuardNode, Operand};
use jtl0::value::{Schema, Sort, TextIntern, Value};

/// Two kinds where `b` exists only on one of them.
fn split_schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind("a_kind", &[("a", Sort::Int)]).unwrap();
    s.add_kind("b_kind", &[("a", Sort::Int), ("b", Sort::Text)]).unwrap();
    s
}

#[test]
fn guard_naming_an_absent_field_is_a_compile_error_not_a_false_atom() {
    // `b == text` resolves on b_kind but not on a_kind.
    // The literal comes out of a pool: `Symbol`'s fields are private because a
    // hand-built id is the cross-table alias that silently re-keys a policy.
    let mut pool = TextIntern::new();
    let lit = pool.intern("open").expect("intern pool: fixture text stays inside Caps::max_intern_*"); // panic-ok: fixture, one literal
    let g = Guard::new(
        0,
        "uses_b",
        g_cmp(g_field("b"), CmpOp::Eq, g_lit(Value::Text(lit))),
    );
    let err = jtl0::guard::compile(&g, &split_schema()).expect_err("must not compile");
    match err {
        GuardError::UnresolvedField { guard, field, kind } => {
            assert_eq!(guard, "uses_b");
            assert_eq!(field, "b");
            assert_eq!(kind, "a_kind", "the refusal must name the kind that lacks the field");
        }
        other => panic!("wrong error: {other:?}"),
    }
}

#[test]
fn negation_of_an_unresolvable_atom_is_also_refused() {
    // `!(b == t)` is the silently-*true* half of the bug: `Neq` on an unresolved
    // operand is false while `!Eq` is true. Refused, both ways.
    let mut pool = TextIntern::new();
    let lit = pool.intern("open").expect("intern pool: fixture text stays inside Caps::max_intern_*"); // panic-ok: fixture, one literal
    let g = Guard::new(
        0,
        "neg_uses_b",
        g_not(g_cmp(g_field("b"), CmpOp::Eq, g_lit(Value::Text(lit)))),
    );
    let err = jtl0::guard::compile(&g, &split_schema()).expect_err("must not compile");
    assert!(matches!(err, GuardError::UnresolvedField { .. }));
}

#[test]
fn ordering_on_an_unordered_sort_is_refused() {
    let mut s = Schema::new();
    s.add_kind("k", &[("who", Sort::Entity), ("n", Sort::Int)]).unwrap();
    let g = Guard::new(
        0,
        "orders_entity",
        g_cmp(g_field("who"), CmpOp::Lt, g_lit(Value::Entity("@z".into()))),
    );
    let err = jtl0::guard::compile(&g, &s).expect_err("entity ordering must not compile");
    match err {
        GuardError::OrderingOnUnorderedSort { field, sort, .. } => {
            assert_eq!(field, "who");
            assert_eq!(sort, Sort::Entity);
        }
        other => panic!("wrong error: {other:?}"),
    }
    // the same guard with a numeric field compiles
    let ok = Guard::new(
        1,
        "orders_int",
        g_cmp(g_field("n"), CmpOp::Lt, g_lit(Value::Int(3))),
    );
    assert!(jtl0::guard::compile(&ok, &s).is_ok());
}

#[test]
fn sort_mismatch_and_literal_only_atoms_are_refused() {
    let mut s = Schema::new();
    s.add_kind("k", &[("n", Sort::Int)]).unwrap();
    let mismatch = Guard::new(0, "wrong_sort", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Bool(true))));
    assert!(matches!(
        jtl0::guard::compile(&mismatch, &s),
        Err(GuardError::SortMismatch { .. })
    ));
    let const_only = Guard::new(
        1,
        "const_only",
        GuardNode::Atom(Atom {
            lhs: Operand::Lit(Value::Int(1)),
            op: CmpOp::Eq,
            rhs: Operand::Lit(Value::Int(1)),
        }),
    );
    assert!(matches!(
        jtl0::guard::compile(&const_only, &s),
        Err(GuardError::LiteralOnlyAtom { .. })
    ));
}

/// The compile path resolves field names **per kind**. With a single shared index (
/// obvious shortcut), one of these two evaluations would be wrong.
#[test]
fn field_indices_are_resolved_per_kind() {
    let mut s = Schema::new();
    let k0 = s.add_kind("first", &[("a", Sort::Int), ("b", Sort::Int)]).unwrap();
    let k1 = s.add_kind("second", &[("b", Sort::Int), ("a", Sort::Int)]).unwrap();
    let g = Guard::new(0, "b_is_7", g_cmp(g_field("b"), CmpOp::Eq, g_lit(Value::Int(7))));
    let cg = jtl0::guard::compile(&g, &s).expect("resolvable on both kinds");
    assert_eq!(cg.per_kind.len(), 2);
    assert_ne!(
        cg.per_kind[0], cg.per_kind[1],
        "the kinds place `b` at different indices, so the compiled bodies must differ"
    );
    assert_eq!(cg.atoms, 1);
    assert_eq!(
        cg.eval(jtl0::value::EventRef::of(&jtl0::value::Event::new(k0, vec![Value::Int(1), Value::Int(7)]))),
        Some(true),
        "kind `first`: b is at index 1"
    );
    assert_eq!(
        cg.eval(jtl0::value::EventRef::of(&jtl0::value::Event::new(k1, vec![Value::Int(7), Value::Int(1)]))),
        Some(true),
        "kind `second`: b is at index 0"
    );
    assert_eq!(
        cg.eval(jtl0::value::EventRef::of(&jtl0::value::Event::new(k0, vec![Value::Int(7), Value::Int(1)]))),
        Some(false),
        "swapped values must not satisfy the guard"
    );
    // An out-of-range event is an admit / schema invariant violation: it must surface,
    // never degrade to `false`.
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        cg.eval_resolved(jtl0::value::EventRef::of(&jtl0::value::Event::new(k0, vec![Value::Int(1)])))
    }));
    assert!(res.is_err(), "an unresolved index must be loud, not silently false");
}

#[test]
fn schema_rejects_bad_declarations() {
    let mut s = Schema::new();
    assert!(s.add_kind("k", &[("a", Sort::Int)]).is_ok());
    assert!(s.add_kind("k", &[("a", Sort::Int)]).is_err(), "duplicate kind");
    assert!(s.add_kind("m", &[]).is_err(), "arity 0");
    assert!(s.add_kind("m", &[("a", Sort::Int), ("a", Sort::Int)]).is_err(), "dup field");
    let many: Vec<(&str, Sort)> = (0..9).map(|i| ("x", Sort::Int)).collect::<Vec<_>>();
    assert!(matches!(many.len(), 9));
    let fields: Vec<(String, Sort)> = (0..9).map(|i| (format!("f{i}"), Sort::Int)).collect();
    let refs: Vec<(&str, Sort)> = fields.iter().map(|(n, s)| (n.as_str(), *s)).collect();
    assert!(s.add_kind("wide", &refs).is_err(), "arity > MAX_FIELDS_PER_KIND");
}

#[test]
fn decimals_are_exact_and_cross_sort_comparison_is_unrepresentable() {
    let a = Value::dec(3);
    let b = Value::Decimal(3_001);
    assert_eq!(a.partial_cmp_same(&b), Some(std::cmp::Ordering::Less), "3.000 < 3.001");
    assert_eq!(Value::dec(1), Value::Decimal(1_000));
    assert_ne!(Value::dec(1), Value::Int(1), "Decimal and Int are different sorts");
    let mut pool = TextIntern::new();
    let sym = pool.intern("open").expect("intern pool: fixture text stays inside Caps::max_intern_*"); // panic-ok: fixture, one literal
    assert_eq!(Value::dec(2).partial_cmp_same(&Value::Text(sym)), None);
    assert_eq!(Value::Bool(true).partial_cmp_same(&Value::Bool(false)), None);
    assert_eq!(Value::dec(1).sort(), Sort::Decimal);
}

#[test]
fn text_interning_is_by_value() {
    let mut t = TextIntern::new();
    let a = t.intern("open").expect("intern pool: fixture text stays inside Caps::max_intern_*");
    let b = t.intern("open").expect("intern pool: fixture text stays inside Caps::max_intern_*");
    let c = t.intern("close").expect("intern pool: fixture text stays inside Caps::max_intern_*");
    assert_eq!(a, b);
    assert_ne!(a, c);
    assert_eq!(t.len(), 2);
    assert_eq!(t.text(a), Some("open"));
    // The other half of the law: the same spelling in a second table gets the same id
    // and is **not** the same identity, and this table refuses to spell it out.
    let mut other = TextIntern::new();
    let elsewhere = other.intern("open").expect("intern pool: fixture text stays inside Caps::max_intern_*"); // panic-ok: fixture, one literal
    assert_eq!(elsewhere.id(), a.id(), "both tables mint their first id as 0");
    assert_ne!(elsewhere, a, "and are still not the same identity: (id, table) is");
    assert_eq!(t.text(elsewhere), None, "a foreign symbol has no spelling in this table");
    assert_ne!(t.table_id(), other.table_id(), "two live pools never share a table id");
    assert_eq!(t.lookup("close"), Some(c));
    assert_eq!(t.lookup("nope"), None);
    assert!(t.bytes() > 0);
}

#[test]
fn event_builder_orders_by_kind_and_refuses_missing_fields() {
    let s = split_schema();
    let mut pool = TextIntern::new();
    // One interned identity, used on both sides of the comparison below: fabricating `Symbol(1)` was a
    // stand-in for an identity no table minted.
    let who = pool.intern("open").expect("intern pool: fixture text stays inside Caps::max_intern_*"); // panic-ok: fixture, one literal
    let ev = s
        .build_event("b_kind", &[("b", Value::Text(who)), ("a", Value::Int(2))])
        .expect("both fields given");
    assert_eq!(ev.kind, 1);
    assert_eq!(ev.fields, vec![Value::Int(2), Value::Text(who)], "declared order wins");
    assert!(s.build_event("b_kind", &[("a", Value::Int(2))]).is_err(), "missing field");
    assert!(s.check_event(&ev).is_ok());
    let bad = jtl0::value::Event::new(1, vec![Value::Int(2)]);
    assert!(s.check_event(&bad).is_err());
    assert!(
        jtl0::value::render_event(&ev, &s).contains(&format!("b:text#{}", who.id())),
        "a pool-free renderer names the id, the only identity it is allowed to claim"
    );
}
