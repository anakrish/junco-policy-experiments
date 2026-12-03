// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G21 — the `since` ruling: no anchor means NO match (strong `since`).**
//!
//! The bug this gate pins was in the *documentation*: until the change that
//! `pattern::Pattern::Since` said "If no anchor exists, the body must hold over
//! whole retained history" — the **weak** reading — while the carrier
//! (`state::SinceState::holds`, `in_range >= 1`), both decision paths (`eval::decide`,
//! `Monitor::decide`) and the reference oracle (`oracle::lang`, which loops over anchors
//! and returns `false` when there are none) all answered **no match**. A doc that
//! contradicts the engine is a spec bug: the next reader "fixes" the engine to match
//! doc and silently adds matches on exactly the no-anchor traces. For a `Require` rule
//! those extra matches are extra grants, i.e. an under-deny — the bug class this repo
//! refuses (`guard.rs` module header).
//!
//! The ruling, now stated on the node
//!
//! * `body since[lo..hi] anchor` holds **iff** some position `j` at a legal distance
//!   matches `anchor` and every position strictly after `j` matches `body`. No anchor at
//!   a legal distance ⇒ **no match**, whatever the body does.
//! * the weak variant ("with no anchor, the body must hold over the whole retained
//!   history") is expressible as a *separate* construct — "body holds everywhere" is
//!   `star(body)` — and an author who wants it writes that rule. Test
//!   `weak_variant_is_a_separate_construct_and_differs_on_the_no_anchor_row` shows
//!   two answers differ on exactly that row, which is what makes "different construct"
//!   a checked claim rather than a sentence.
//! * the same no-anchor row is asserted for the `past[lo..hi](g)` carrier, which is
//!   other way the surface asks "is there an anchor in the window".
//!
//! **Red arm**: `cargo test --features fault-weak-since` makes `SinceState::holds`
//! answer "match" when the anchor is absent (body held everywhere, history non-empty).
//!  carries the transcript: G21 goes red on the no-anchor arms, and the G1 / G14
//! differentials go red too because the oracle keeps answering "no match".

use jtl0::admit::{load, Caps, LoadedPolicy, Mode, Policy, Rule};
use jtl0::eval::{decide, Monitor, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, g_not, CmpOp};
use jtl0::oracle;
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, Value};

/// One int field: `7` is an anchor match, `9` is the only body violator.
fn schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind("ev", &[("n", Sort::Int)]).expect("kind");
    s
}

fn policy() -> Policy {
    let mut p = Policy::new(schema());
    let a = p.add_guard("anchor", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(7))));
    let b = p.add_guard("body", g_cmp(g_field("n"), CmpOp::Ne, g_lit(Value::Int(9))));
    let nb = p.add_guard("not_body", g_not(g_cmp(g_field("n"), CmpOp::Ne, g_lit(Value::Int(9)))));
    // The ruling's own shape, in both polarities.
    p.add_rule(Rule::new(
        "require_since",
        Mode::Require,
        pattern::since(0, 4, a, b),
    ));
    p.add_rule(Rule::new(
        "forbid_since",
        Mode::Forbid,
        pattern::since(0, 4, a, b),
    ));
    // The open window, same ruling: `since[0..]`.
    p.add_rule(Rule::new(
        "require_since_open",
        Mode::Require,
        pattern::since_open(0, a, b),
    ));
    // The other spelling of "is there an anchor in the window".
    p.add_rule(Rule::new("require_anchor_in_window", Mode::Require, pattern::past(1, 4, a)));
    // The weak variant, spelled as its own construct: "the body holds over the whole
    // retained history". Not `since`, and the point of this gate is that the two are
    // different claims with different answers.
    p.add_rule(Rule::new("forbid_body_everywhere", Mode::Forbid, pattern::star(pattern::test(b))));
    // A `Require` over the complemented body, so the weak construct's negation is
    // visible in the same run (and stays a load-checked shape).
    p.add_rule(Rule::new(
        "require_some_not_body",
        Mode::Require,
        pattern::past(1, 4, nb),
    ));
    p
}

fn author<'a>(p: &'a Policy, id: &str) -> &'a Rule {
    p.rules.iter().find(|r| r.id == id).expect("rule id")
}

fn ev(n: i64) -> Event {
    Event::new(0, vec![Value::Int(n)])
}

fn store_with(values: &[i64]) -> Store {
    let mut st = Store::new(16);
    for v in values {
        st.append(&schema(), &ev(*v)).expect("append");
    }
    st
}

fn loaded() -> LoadedPolicy {
    let out = load(&policy(), &Caps::default(), 16);
    assert!(out.accepted(), "{:?}", out.refusals);
    out.loaded
}

/// The four rows that decide the ruling. `expected` is the certified membership answer
/// of the tail (strong `since`), from the spec written here, not from the kernel.
#[test]
fn no_anchor_is_no_match_on_the_cold_path_warm_path_and_the_oracle() {
    let l = loaded();
    let spec = policy();
    // (trace, anchor?, body-everywhere?, expected membership of `since`)
    let rows: [(&str, &[i64], bool); 4] = [
        ("no anchor, body holds everywhere", &[1, 2, 3], false),
        ("no anchor at all (single event)", &[1], false),
        ("empty history", &[], false),
        ("anchor present, body holds after it", &[7, 1, 2], true),
    ];
    for (label, trace, expected) in rows {
        let st = store_with(trace);
        let cand = ev(0);
        let mut rep = Report::new();
        let cold = decide(l.rule("require_since").unwrap(), &l, &st, &cand, 500, &mut rep);
        // `Require` denies exactly when the tail does NOT match.
        assert_eq!(
            cold.is_deny(),
            !expected,
            "cold path disagrees with the strong-since spec: {label} (trace {trace:?})"
        );
        let mut mon = Monitor::new(&l);
        mon.commit(&l, &st, &mut rep);
        let warm = mon.decide(&l, &st, "require_since", &cand, 500, &mut rep);
        assert_eq!(warm, cold, "warm disagrees with cold on the no-anchor row: {label}");
        let spec_v = oracle::decide(&spec, author(&spec, "require_since"), &st, &cand);
        assert_eq!(
            spec_v.is_deny(),
            cold.is_deny(),
            "the oracle disagrees with the kernel on the no-anchor row: {label}"
        );
    }
}

#[test]
fn anchor_present_control_still_matches_in_both_polarities() {
    let l = loaded();
    // anchor at distance 2, body holds after it: the tail matches.
    let st = store_with(&[7, 1, 2]);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    let r = mon.decide(&l, &st, "forbid_since", &ev(0), 500, &mut rep);
    assert!(r.is_deny(), "the anchor-present control must match: {r}");
    let a = mon.decide(&l, &st, "require_since", &ev(0), 500, &mut rep);
    assert!(!a.is_deny(), "Require must allow when the tail matched: {a}");

    // The open window `since[0..]` answers the same on the same row.
    let o = mon.decide(&l, &st, "require_since_open", &ev(0), 500, &mut rep);
    assert!(!o.is_deny(), "open-window control disagrees: {o}");

    // And the anchor-in-window carrier agrees there is an anchor.
    let w = mon.decide(&l, &st, "require_anchor_in_window", &ev(0), 500, &mut rep);
    assert!(!w.is_deny(), "past[1..4](anchor) says there is no anchor: {w}");
}

#[test]
fn no_anchor_control_rows_are_no_match_for_since_and_for_the_window_carrier() {
    let l = loaded();
    let st = store_with(&[1, 2, 3]); // body holds everywhere, no anchor
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    let cand = ev(0);

    let s = mon.decide(&l, &st, "forbid_since", &cand, 500, &mut rep);
    assert!(!s.is_deny(), "forbid since must not fire without an anchor: {s}");
    let s = mon.decide(&l, &st, "require_since", &cand, 500, &mut rep);
    assert!(s.is_deny(), "require since must fire when no anchor exists: {s}");
    let s = mon.decide(&l, &st, "require_since_open", &cand, 500, &mut rep);
    assert!(s.is_deny(), "the open-window carrier disagrees with the bounded one: {s}");
    let w = mon.decide(&l, &st, "require_anchor_in_window", &cand, 500, &mut rep);
    assert!(w.is_deny(), "past[1..4](anchor) matched with no anchor present: {w}");

    // A body violator with no anchor is still no match: the ruling is about the anchor,
    // and the body never gets to rescue it.
    let st2 = store_with(&[1, 9, 3]);
    let mut mon2 = Monitor::new(&l);
    mon2.commit(&l, &st2, &mut rep);
    let v = mon2.decide(&l, &st2, "require_since", &cand, 500, &mut rep);
    assert!(v.is_deny(), "a body violator changed the no-anchor answer: {v}");
    // and the *separate* weak construct does answer differently there, which is
    // whole reason it is a separate construct.
    let weak = mon2.decide(&l, &st2, "forbid_body_everywhere", &cand, 500, &mut rep);
    assert!(!weak.is_deny(), "`star(body)` must not fire on a violator: {weak}");
}

#[test]
fn weak_variant_is_a_separate_construct_and_differs_on_the_no_anchor_row() {
    let l = loaded();
    let st = store_with(&[1, 2, 3]); // no anchor, body everywhere
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    let cand = ev(0);

    // `since` (strong): no match. `star(body)` (the weak construct): match.
    let since = mon.decide(&l, &st, "forbid_since", &cand, 500, &mut rep);
    let weak = mon.decide(&l, &st, "forbid_body_everywhere", &cand, 500, &mut rep);
    assert!(!since.is_deny(), "since must not match: {since}");
    assert!(weak.is_deny(), "the weak construct must match: {weak}");
    println!(
        "G21 no-anchor row: since[0..4] = no match ({since}), star(body) = match ({weak}) \
         -> the weak reading is a different claim, not a different spelling"
    );

    // And the oracle, written independently, says the same about both.
    let spec = policy();
    for id in ["forbid_since", "forbid_body_everywhere"] {
        let want = oracle::decide(&spec, author(&spec, id), &st, &cand).is_deny();
        let got = mon.decide(&l, &st, id, &cand, 500, &mut rep).is_deny();
        assert_eq!(got, want, "oracle/kernel disagree about `{id}` on the no-anchor row");
    }
}

#[test]
fn the_reason_publishes_the_anchor_count_the_ruling_depends_on() {
    let l = loaded();
    let st = store_with(&[1, 2, 3]);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    let v = mon.decide(&l, &st, "require_since", &ev(0), 500, &mut rep);
    let Verdict::Deny(d) = &v else {
        panic!("expected a denial naming the anchor count, got {v}");
    };
    assert!(
        d.reason.contains("counted 0 anchors"),
        "the denial does not publish the anchor count it rests on: {}",
        d.reason
    );
    assert!(d.reason.contains("newest body violation none"), "{}", d.reason);
    println!("G21 reason text: {}", d.reason);
}
