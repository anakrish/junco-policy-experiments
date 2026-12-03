// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G3 — reserve arithmetic.**
//!
//! `state_bytes_measured` must be within 1.25x of the predicted reserve for *every*
//! rule in a fixed corpus, and a rule that exceeds the cap must be **refused**, never
//! accepted with a shrug. This is the falsifier for "the state model per construct is
//! wrong", which.

use jtl0::admit::{load, Caps, Mode, Policy, RefusalKind, Rule};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern::{self, CountCmp, Pattern};
use jtl0::state;
use jtl0::value::{Schema, Sort, Value};

const HORIZON: usize = 48;

fn carries_temporal(p: &Pattern) -> bool {
    match p {
        Pattern::Past { .. } | Pattern::Prev { .. } | Pattern::Since { .. } | Pattern::Count { .. } => true,
        Pattern::Seq(a, b) | Pattern::Union(a, b) => carries_temporal(a) || carries_temporal(b),
        _ => false,
    }
}

fn corpus() -> Policy {
    let mut s = Schema::new();
    s.add_kind("k", &[("n", Sort::Int), ("ok", Sort::Bool)]).unwrap();
    let mut p = Policy::new(s);
    let g = p.add_guard("big", g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1))));
    let h = p.add_guard("ok", g_cmp(g_field("ok"), CmpOp::Eq, g_lit(Value::Bool(true))));
    let tails: Vec<(&str, Pattern)> = vec![
        ("win_tight", pattern::past(1, 4, g)),
        ("win_wide", pattern::past(1, 40, g)),
        ("win_open", pattern::past_open(2, h)),
        ("prev0", pattern::prev(0, g)),
        ("prev_deep", pattern::prev(30, h)),
        ("since_closed", pattern::since(1, 6, g, h)),
        ("since_open", pattern::since_open(3, g, h)),
        ("count_whole", pattern::count(g, CountCmp::Le, 3)),
        ("count_ge_big", pattern::count(h, CountCmp::Ge, 5000)),
        ("count_anchored", pattern::count_since(g, CountCmp::Eq, 2, h)),
        ("regex_test", pattern::test(g)),
        ("regex_seq3", pattern::seq3(pattern::all(), pattern::test(g), pattern::all())),
        ("regex_star", pattern::star(pattern::test(g))),
        ("regex_nested", pattern::seq(pattern::union(pattern::test(g), pattern::epsilon()), pattern::star(pattern::test(h)))),
        ("union_carriers", pattern::union(pattern::past(1, 12, g), pattern::prev(4, h))),
        ("union_mixed", pattern::union(pattern::star(pattern::test(g)), pattern::past(1, 9, h))),
    ];
    for (id, t) in tails {
        p.add_rule(Rule::new(id, Mode::Forbid, t));
    }
    p
}

#[test]
fn measured_state_is_within_1_25x_of_the_reserve_for_every_rule() {
    let p = corpus();
    let out = load(&p, &Caps::default(), HORIZON);
    assert!(out.accepted(), "{:?}", out.refusals);
    let mut worst = 0.0f64;
    let mut rows = Vec::new();
    for r in &out.loaded.rules {
        let predicted = state::reserve_state_bytes(&r.tail, HORIZON) as f64;
        let measured = state::build_state(&r.tail, HORIZON).bytes_measured() as f64;
        let ratio = measured / predicted;
        worst = worst.max(ratio);
        rows.push(format!("{:<14} predicted {:>5} measured {:>5} ratio {:.3}", r.id, predicted as usize, measured as usize, ratio));
        assert!(
            ratio <= 1.25,
            "G3 RED: rule `{}` measured {measured} vs reserve {predicted} (ratio {ratio:.3})",
            r.id
        );
        assert!(ratio >= 1.0, "reserve must not over-promise either: {}", r.id);
        // the mirrored NFA size must match the real build, or the bitset term of
        // reserve is fiction (regex subtrees only: a temporal node has no NFA)
        if !carries_temporal(&r.tail) {
            assert_eq!(
                state::nfa_state_count(&r.tail),
                state::build_nfa(&r.tail).n_states,
                "nfa_state_count drifted from build_nfa on `{}`",
                r.id
            );
        }
    }
    println!("G3 reserve table (horizon {HORIZON}):");
    for r in &rows {
        println!("  {r}");
    }
    println!("G3 worst ratio = {worst:.3} (cap 1.25); report says measured={} predicted={}",
        out.report.state_bytes_measured, out.report.state_bytes_predicted);
    assert_eq!(
        out.report.state_bytes_measured,
        out.report.state_bytes_predicted,
        "the load report's own totals must match"
    );
    assert!(worst <= 1.25);
    assert!(rows.len() >= 16);
}

#[test]
fn a_rule_over_the_cap_is_refused_not_accepted() {
    // Same corpus, cap set so that exactly the two widest carriers are refused. This is
    // the cap-must-be-hittable control (G-C in BOOLCLOSURE-
    let caps = Caps { max_state_bytes_per_rule: 40, ..Caps::default() };
    let out = load(&corpus(), &caps, HORIZON);
    let refused: Vec<&str> = out.refusals.iter().map(|r| r.rule_id.as_str()).collect();
    assert!(refused.contains(&"win_wide"), "a 40-position ring (56 B) must not fit a 40 B cap: {refused:?}");
    assert!(refused.contains(&"prev_deep"), "prev[30] carries a 31-slot ring: {refused:?}");
    assert!(refused.contains(&"regex_star"), "an unbounded regex reserves horizon-sized witnesses: {refused:?}");
    for r in &out.refusals {
        assert_eq!(r.kind, RefusalKind::StateBytesRule);
        assert!(r.cap.contains("MAX_STATE_BYTES_PER_RULE = 40 B"), "{r}");
    }
    // and the accepted ones really are inside the cap
    for r in &out.loaded.rules {
        assert!(r.state_reserve <= 40, "{} leaked past the cap ({} B)", r.id, r.state_reserve);
    }
    println!("G3 cap control: refused {} of {} rules at a 40 B per-rule cap: {:?}",
        refused.len(), corpus().rules.len(), refused);
}

#[test]
fn reserve_grows_linearly_in_the_declared_window() {
    // If the reserve were fiction (say a constant), the cap control above could never
    // fire, and the horizon story would be decoration.
    let small = state::reserve_state_bytes(&pattern::past(1, 8, 0), HORIZON);
    let big = state::reserve_state_bytes(&pattern::past(1, 64, 0), HORIZON);
    // Growing the window by 56 positions grows the reserve by 56 ring bytes **plus 56
    // witness-queue slots** (`WindowState::match_positions`, one `u32` store position
    // per ring slot, so a denial names its witnesses instead of re-walking the bit ring
    //  * (1 + 4) = 280 B. The slope is still linear in
    // declared window, which is the claim this arm exists to protect; the constant per slot
    // moved from 1 B to 5 B when the queue became state.
    assert_eq!(big - small, 56 * (1 + 4), "one ring byte and one witness u32 per position");
    let p_small = state::reserve_state_bytes(&pattern::prev(4, 0), HORIZON);
    let p_big = state::reserve_state_bytes(&pattern::prev(20, 0), HORIZON);
    assert_eq!(p_big - p_small, 16);
    let c = state::reserve_state_bytes(&pattern::count(0, CountCmp::Ge, 1), HORIZON);
    let c2 = state::reserve_state_bytes(&pattern::count(0, CountCmp::Ge, 10_000), HORIZON);
    assert_eq!(c, c2, "a saturating counter does not care about k");
}
