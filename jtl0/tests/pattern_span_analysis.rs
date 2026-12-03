// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! the pattern algebra and static span analysis, including every trap arm
//!
//!
//! Span is an **over**-approximation of the length set; an under-approximation would
//! make the load-time gate unsound, so each trap arm below asserts the pessimistic
//! answer.

use jtl0::pattern::{self, CountCmp, Pattern, ShapeError, SPAN_SATURATE_HI};

fn inf(sp: pattern::Span) -> bool {
    sp.hi.is_none()
}

#[test]
fn leaf_rows() {
    assert_eq!(pattern::span(&pattern::test(0)).hi, Some(1));
    assert_eq!(pattern::span(&pattern::test(0)).lo, 1);
    assert_eq!(pattern::span(&pattern::epsilon()), pattern::Span::bounded(0, 0));
    assert_eq!(pattern::span(&pattern::all()), pattern::Span::unbounded(0), "`all` is Σ*");
    let e = pattern::span(&pattern::empty());
    assert!(e.unsatisfiable, "Empty propagates ⊥");
}

#[test]
fn nullable_star_is_still_unbounded() {
    // The arm most likely to be written wrong: do NOT special-case "star of
    // nullable / zero-length body".
    assert!(inf(pattern::span(&pattern::star(pattern::epsilon()))));
    assert!(inf(pattern::span(&pattern::star(pattern::all()))));
    assert!(inf(pattern::span(&pattern::star(pattern::test(0)))));
    assert!(inf(pattern::span(&pattern::star(pattern::star(pattern::epsilon())))));
}

#[test]
fn open_upper_bounds_are_infinity_not_the_lower_bound() {
    assert!(inf(pattern::span(&pattern::past_open(3, 0))));
    assert!(inf(pattern::span(&pattern::since_open(2, 0, 1))));
    let sp = pattern::span(&pattern::past_open(3, 0));
    assert_eq!(sp.lo, 3, "the lower bound survives; only the upper collapses to ∞");
}

#[test]
fn unbounded_operand_hidden_inside_a_complement() {
    // `A ; ~(X) ; B`: the unbounded operand is inside `~`, invisible to a width count
    // but decisive for span. hi(~P) = ∞ unconditionally.
    let p = pattern::seq(pattern::test(0), pattern::not(pattern::test(1)));
    assert!(inf(pattern::span(&p)));
    // Conversely `A ; (X ; ~ε) ; B` stays bounded only because `~ε` is a *root-level*
    // shape question; span says ∞ either way, which is the safe direction.
    let q = pattern::seq(pattern::test(0), pattern::not(pattern::epsilon()));
    assert!(inf(pattern::span(&q)));
}

#[test]
fn intersect_narrows_the_result_not_the_operands() {
    // `hi(P & Q) = min(hi P, hi Q)` bounds the *result*; it must never be used
    // claim the operands are bounded.
    let p = pattern::intersect(pattern::star(pattern::test(0)), pattern::past(1, 3, 0));
    let sp = pattern::span(&p);
    assert_eq!(sp.hi, Some(3), "narrowing is implemented");
    assert_eq!(sp.lo, 1, "lo = max(lo P, lo Q) = max(0, 1)");
    assert!(inf(pattern::span(&pattern::star(pattern::test(0)))),
        "the operand is still unbounded: the narrowing buys nothing for the operand");
}

#[test]
fn composition_rows() {
    let s = pattern::span(&pattern::seq(pattern::test(0), pattern::test(1)));
    assert_eq!((s.lo, s.hi), (2, Some(2)));
    let s = pattern::span(&pattern::seq(pattern::past(1, 4, 0), pattern::prev(2, 1)));
    assert_eq!((s.lo, s.hi), (4, Some(7)), "window (1,4) ; prev[2] (3,3)");
    let s = pattern::span(&pattern::union(pattern::test(0), pattern::past(2, 9, 0)));
    assert_eq!((s.lo, s.hi), (1, Some(9)), "union: min lo, max hi");
    let s = pattern::span(&pattern::union(pattern::empty(), pattern::test(0)));
    assert_eq!((s.lo, s.hi), (1, Some(1)), "Empty drops out of a union");
    let s = pattern::span(&pattern::seq(pattern::empty(), pattern::test(0)));
    assert!(s.unsatisfiable, "Empty dominates a sequence");
}

#[test]
fn temporal_rows_use_lookback_reach() {
    assert_eq!(
        (pattern::span(&pattern::past(2, 7, 0)).lo, pattern::span(&pattern::past(2, 7, 0)).hi),
        (2, Some(7))
    );
    assert_eq!(pattern::span(&pattern::prev(0, 0)).hi, Some(1), "prev[0] inspects 1 position");
    assert_eq!(pattern::span(&pattern::prev(5, 0)).hi, Some(6));
    let s = pattern::span(&pattern::since(1, 4, 0, 1));
    assert_eq!((s.lo, s.hi), (2, Some(5)), "since[a..b] with a one-event anchor: (a+1, b+1)");
    // "counts, not lengths": a Count is O(1) state but has no length bound.
    assert!(inf(pattern::span(&pattern::count(0, CountCmp::Le, 3))));
    assert!(inf(pattern::span(&pattern::count_since(0, CountCmp::Ge, 2, 1))));
}

#[test]
fn span_saturates_instead_of_wrapping() {
    let big = SPAN_SATURATE_HI + 10;
    let p = pattern::past(1, big, 0);
    assert_eq!(pattern::span(&p).hi, Some(big), "a single window may exceed the cap");
    let two = pattern::seq(pattern::past(1, big, 0), pattern::past(1, big, 0));
    assert!(inf(pattern::span(&two)), "the sum collapses to ∞, never wraps");
}

#[test]
fn nullable_and_the_nullable_star_warning() {
    assert!(pattern::nullable(&pattern::star(pattern::test(0))));
    assert!(pattern::nullable(&pattern::all()));
    assert!(pattern::nullable(&pattern::epsilon()));
    assert!(!pattern::nullable(&pattern::test(0)));
    assert!(!pattern::nullable(&pattern::seq(pattern::test(0), pattern::epsilon())));
    assert!(pattern::nullable(&pattern::seq(pattern::all(), pattern::epsilon())));
    assert!(pattern::nullable(&pattern::past(0, 3, 0)), "lo = 0 means the window can be empty");

    let mut w = Vec::new();
    pattern::nullable_star_warning(&pattern::star(pattern::epsilon()), &mut w);
    pattern::nullable_star_warning(&pattern::star(pattern::all()), &mut w);
    pattern::nullable_star_warning(&pattern::star(pattern::star(pattern::epsilon())), &mut w);
    // Star(eps), Star(all), and *both* stars of Star(Star(eps)): every nullable-body
    // star gets its own report, so nesting is reported twice.
    assert_eq!(w.len(), 4, "every nullable Star must be reported: {w:?}");
    let mut w2 = Vec::new();
    pattern::nullable_star_warning(&pattern::star(pattern::test(0)), &mut w2);
    assert!(w2.is_empty(), "Star(Test) is not nullable-bodied");
}

#[test]
fn shape_rule_rejects_nesting_this_slice_cannot_certify() {
    // temporal node at the root: fine
    assert!(pattern::shape_error(&pattern::past(1, 3, 0)).is_none());
    // under a root Union: fine
    let u = pattern::union(pattern::past(1, 3, 0), pattern::prev(1, 0));
    assert!(pattern::shape_error(&u).is_none());
    // union of a regex and a temporal node at the root: fine
    let u = pattern::union(pattern::star(pattern::test(0)), pattern::past(1, 3, 0));
    assert!(pattern::shape_error(&u).is_none());
    // temporal node inside a sequence: refused
    let s = pattern::seq(pattern::test(0), pattern::past(1, 3, 0));
    match pattern::shape_error(&s) {
        Some(ShapeError::NestedTemporal { path }) => assert!(path.contains("tail;2"), "{path}"),
        other => panic!("expected NestedTemporal, got {other:?}"),
    }
    // temporal node inside a star: refused
    assert!(matches!(
        pattern::shape_error(&pattern::star(pattern::count(0, CountCmp::Ge, 1))),
        Some(ShapeError::NestedTemporal { .. })
    ));
    // mid-stream complement: refused
    let s = pattern::seq(pattern::test(0), pattern::not(pattern::test(1)));
    assert!(matches!(pattern::shape_error(&s), Some(ShapeError::MidStreamNot { .. })));
    // root complement: allowed (law L1 territory)
    let r = pattern::not(pattern::seq(pattern::all(), pattern::test(0)));
    assert!(pattern::shape_error(&r).is_none());
    // double complement at the root: the second one is not a root
    let d = pattern::not(pattern::not(pattern::test(0)));
    assert!(matches!(pattern::shape_error(&d), Some(ShapeError::NotOperandNotRoot { .. })));
    // any `&`: refused
    let i = pattern::intersect(pattern::test(0), pattern::test(1));
    assert!(matches!(pattern::shape_error(&i), Some(ShapeError::MidStreamIntersect { .. })));
}

#[test]
fn counting_helpers() {
    let p = pattern::seq3(pattern::test(0), pattern::union(pattern::test(1), Pattern::Star(Box::new(pattern::test(2)))), pattern::all());
    assert_eq!(pattern::node_count(&p), 8);
    assert_eq!(pattern::depth(&p), 5);
    let mut ids = Vec::new();
    pattern::guard_ids(&p, &mut ids);
    assert_eq!(ids, vec![0, 1, 2], "in first-visit order, deduplicated");
    let mut ids = Vec::new();
    let q = pattern::since(0, 2, 4, 5);
    pattern::guard_ids(&q, &mut ids);
    assert_eq!(ids, vec![4, 5]);
    let mut ids = Vec::new();
    pattern::guard_ids(&pattern::count_since(1, CountCmp::Eq, 2, 1), &mut ids);
    assert_eq!(ids, vec![1], "a guard used twice is listed once");
}

#[test]
fn render_is_a_printer_not_a_parser() {
    let p = pattern::seq(
        pattern::past(1, 4, 0),
        pattern::not(pattern::union(pattern::prev(2, 1), pattern::count(2, CountCmp::Ge, 3))),
    );
    let s = pattern::render(&p);
    assert!(s.contains("past[1..4] g0"), "{s}");
    assert!(s.contains("~"), "{s}");
    assert!(s.contains("#(g2) >= 3"), "{s}");
}

#[test]
fn the_window_seam_is_declared_and_unattached() {
    assert!(!pattern::WINDOW_SEAM::ATTACHED);
    assert_eq!(pattern::WINDOW_SEAM::MODE, "position-based windows (events, not ticks)");
    // Every window parameter in this slice is an event *count*: `past(1, 4, g)` means
    // "within the last 4 events", so `span` is measured in events end to end.
    let sp = pattern::span(&pattern::past(1, 4, 0));
    assert_eq!((sp.lo, sp.hi), (1, Some(4)), "positions, not ticks");
}
