// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G19 — every denial names the event positions it is justified.**
//!
//! F-defect ( / the hand-run driver): a `past[1..4]` denial came back
//! with `Witness { positions: [] }`. A denial that names no position cannot be checked
//! against the history it came from — not by a human, not by the future checker
//!  ("witness positions really replay to the verdict").
//!
//! What the gate requires, for **every denial in the G1 corpus** (both decision paths)
//!
//! * `positions.len() >= 1`;
//! * every position is inside the retained history: `first_retained <= p < store.len()`;
//! * every position is consistent with the rule's own reported span: with a finite
//!   `span.hi = h`, `read_point - h < p <= read_point` — the rule may not witness
//!   position it declares it does not look at;
//! * the epoch fields travel with the positions (`epoch = Store::revision()`,
//!   `first_retained = Store::first_pos()`), because absolute positions are meaningless
//!   without knowing which history they were counted against.
//!
//! Plus two arms that check the *content*, not just the shape: hand-built bounded
//! carriers must name exactly the indices they matched, and those indices must replay
//! a real guard match when the store is re-read through the guard table.
//!
//! The witness convention each carrier follows is documented on
//! `state::NodeState::witnesses`; in short: a matched bounded carrier names its matched
//! indices, a whole-history counter names its newest match (its justification is
//! published count), and a **non-match** denial (the `Require` shape) names the read point,
//! because there is no matched index to name.

use jtl0::admit::{load, Caps, Mode, Policy, Rule};
use jtl0::eval::{decide, decide as cold_decide, Monitor, Denial, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern::{self, CountCmp};
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, Value};

const SEED: u64 = 0x2026_1125_5EED;
const CASES: usize = 400;

// ---------------------------------------------------------------- corpus arm

/// One denial's witness, checked against the store and the rule's span.
fn check_witness(
    d: &Denial,
    store: &Store,
    span_hi: Option<usize>,
    path: &str,
    label: &str,
    bad: &mut Vec<String>,
) {
    // The one honest exception: a rule that matched an **empty** history has no event
    // name. Then the witness must say so (`read_point == -1`, "nothing was committed"),
    // rather than inventing an index.
    if d.witness.positions.is_empty() {
        if store.is_empty() && d.witness.read_point < 0 {
            return;
        }
        bad.push(format!("{label} [{path}]: denial with NO positions; reason: {}", d.reason));
        return;
    }
    if d.witness.epoch != store.revision() {
        bad.push(format!("{label} [{path}]: witness epoch {} != store revision {}", d.witness.epoch, store.revision()));
    }
    if d.witness.first_retained != store.first_pos() {
        bad.push(format!("{label} [{path}]: witness first_retained {} != store first_pos {}", d.witness.first_retained, store.first_pos()));
    }
    for &p in &d.witness.positions {
        if (p as u64) < store.first_pos() || (p as u64) >= store.next_pos() {
            bad.push(format!("{label} [{path}]: position {p} outside [{}, {}) of the retained history", store.first_pos(), store.next_pos()));
            continue;
        }
        if (p as usize) >= store.len() {
            bad.push(format!("{label} [{path}]: position {p} >= store.len() {}", store.len()));
        }
        if store.at(p as u64).is_none() {
            bad.push(format!("{label} [{path}]: position {p} is not in the store at all"));
        }
        match span_hi {
            // A rule with `span.hi == 0` inspects **no** positions (`eps`, `none`), so
            // read point is the only witness it can honestly name.
            Some(0) => {
                if (p as i64) != d.witness.read_point {
                    bad.push(format!(
                        "{label} [{path}]: a zero-span rule named {p}, but its only legal \
                         witness is the read point {}",
                        d.witness.read_point
                    ));
                }
            }
            Some(h) => {
                let lo = d.witness.read_point - h as i64;
                if (p as i64) <= lo || (p as i64) > d.witness.read_point {
                    bad.push(format!(
                        "{label} [{path}]: position {p} is outside the reported span \
                         (read_point {}, span.hi {h}, so it must lie in ({lo}, {}])",
                        d.witness.read_point, d.witness.read_point
                    ));
                }
            }
            None => {
                if (p as i64) > d.witness.read_point {
                    bad.push(format!("{label} [{path}]: position {p} is newer than the read point {}", d.witness.read_point));
                }
            }
        }
    }
}

#[test]
fn g19_every_denial_in_the_g1_corpus_names_positions_inside_the_history() {
    let cases = jtl0::gen::corpus(SEED, CASES);
    let caps = Caps::default();
    let mut bad: Vec<String> = Vec::new();
    let mut denials = 0usize;
    let mut max_positions = 0usize;

    for case in &cases {
        let out = load(&case.policy, &caps, jtl0::gen::HORIZON);
        assert!(out.accepted(), "generator invariant: {}", case.label);
        let rule = case.policy.rules[case.rule_idx].clone();
        let compiled = out.loaded.rule(&rule.id).expect("rule id survives load");

        // cold path
        let mut rep = Report::new();
        let cold = cold_decide(compiled, &out.loaded, &case.history, &case.candidate, 5000, &mut rep);
        if let Verdict::Deny(d) = &cold {
            denials += 1;
            max_positions = max_positions.max(d.witness.positions.len());
            check_witness(d, &case.history, compiled.span.hi, "cold", &case.label, &mut bad);
        }

        // warm path
        let mut mon = Monitor::new(&out.loaded);
        mon.commit(&out.loaded, &case.history, &mut rep);
        let warm = mon.decide(&out.loaded, &case.history, &rule.id, &case.candidate, 64, &mut rep);
        if let Verdict::Deny(d) = &warm {
            denials += 1;
            max_positions = max_positions.max(d.witness.positions.len());
            check_witness(d, &case.history, compiled.span.hi, "warm", &case.label, &mut bad);
        }
    }

    println!(
        "G19 corpus: {CASES} cases, {} denial verdicts checked (cold + warm), \
         max positions on one denial = {max_positions}",
        denials
    );
    assert!(denials >= 2 * (CASES / 8), "a corpus with no denials proves nothing: {denials}");
    if !bad.is_empty() {
        panic!(
            "G19 RED: {} witness violation(s), first five:\n{}",
            bad.len(),
            bad[..bad.len().min(5)].join("\n")
        );
    }
}

// ---------------------------------------------------------------- carrier arms

fn schema() -> Schema {
    let mut s = Schema::new();
    let _ = s.add_kind("e", &[("n", Sort::Int), ("ok", Sort::Bool)]); // panic-free: constant fixture schema, id 0
    s
}

/// guard 0 = `ok == true`, guard 1 = `n >= 5`.
fn policy_with(tail: pattern::Pattern, mode: Mode) -> Policy {
    let mut p = Policy::new(schema());
    p.add_guard("ok_now", g_cmp(g_field("ok"), CmpOp::Eq, g_lit(Value::Bool(true))));
    p.add_guard("big", g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(5))));
    p.add_rule(Rule::new("r", mode, tail));
    p
}

fn ev(n: i64, ok: bool) -> Event {
    Event::new(0, vec![Value::Int(n), Value::Bool(ok)])
}

fn store_of(events: &[Event], horizon: usize) -> Store {
    let s = schema();
    let mut st = Store::new(horizon);
    for e in events {
        st.append(&s, e).expect("append"); // panic-ok: fixture history below the horizon
    }
    st
}

/// Load, commit, warm-decide, and return the denial.
fn deny(tail: pattern::Pattern, events: &[Event], mode: Mode) -> (Denial, Store) {
    let pol = policy_with(tail, mode);
    let out = load(&pol, &Caps::default(), 32);
    assert!(out.accepted(), "{:?}", out.refusals);
    let st = store_of(events, 32);
    let cand = ev(0, true);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&out.loaded);
    mon.commit(&out.loaded, &st, &mut rep);
    let v = mon.decide(&out.loaded, &st, "r", &cand, 64, &mut rep);
    match v {
        Verdict::Deny(d) => (d, st),
        other => panic!("expected a deny, got {other}"),
    }
}

/// Re-read the store through the compiled guard table: does the named position really
/// match the carrier's guard? This is the check a future checker would do.
fn replays(out: &jtl0::admit::LoadedPolicy, st: &Store, guard: u32, positions: &[u32]) -> Vec<u32> {
    let cg = &out.guards[guard as usize];
    positions
        .iter()
        .copied()
        .filter(|p| match st.at(*p as u64) {
            Some(e) => cg.eval_resolved(e),
            None => false,
        })
        .collect()
}

#[test]
fn g19_bounded_carriers_name_exactly_the_indices_they_matched() {
    // ok flags over positions 0.=5: F T F F T F
    let win = deny(
        pattern::past(1, 4, 0),
        &[ev(0, false), ev(0, true), ev(0, false), ev(0, false), ev(0, true), ev(0, false)],
        Mode::Forbid,
    );
    println!("G19 past[1..4]: positions={:?}", win.0.witness.positions);
    assert_eq!(win.0.witness.positions, vec![4], "the window is positions 2..=5, and only 4 matched");
    assert_eq!(win.0.witness.read_point, 5);
    assert_eq!(win.0.witness.epoch, win.1.revision());
    assert_eq!(win.0.witness.first_retained, 0);
    assert!(win.0.reason.contains("held 1 matches"), "the reason must publish the count: {}", win.0.reason);

    // prev[1] inspects exactly one position: read_point - 1 = 4, which matched.
    let prev = deny(
        pattern::prev(1, 0),
        &[ev(0, false), ev(0, true), ev(0, false), ev(0, false), ev(0, true), ev(0, false)],
        Mode::Forbid,
    );
    println!("G19 prev[1]: positions={:?}", prev.0.witness.positions);
    assert_eq!(prev.0.witness.positions, vec![4]);
    assert!(prev.0.reason.contains("inspected position 4"), "{}", prev.0.reason);

    // whole-history count: the justification is the count, and the one index it can name
    // is its newest match (position 4).
    let cnt = deny(
        pattern::count(0, CountCmp::Ge, 2),
        &[ev(0, false), ev(0, true), ev(0, false), ev(0, true), ev(0, false)],
        Mode::Forbid,
    );
    println!("G19 #(ok) >= 2: positions={:?}", cnt.0.witness.positions);
    assert_eq!(cnt.0.witness.positions, vec![3]);
    assert!(cnt.0.reason.contains("counted 2"), "{}", cnt.0.reason);
}

#[test]
fn g19_since_names_its_anchor_and_every_named_position_replays_to_a_guard_match() {
    // anchor `ok == true` at position 2; body `n >= 5` holds at 3 and 4, so
    // `g0 since[1..3] g1` holds with the anchor at 2.
    let pol = policy_with(pattern::since(1, 3, 0, 1), Mode::Forbid);
    let out = load(&pol, &Caps::default(), 32);
    assert!(out.accepted(), "{:?}", out.refusals);
    let st = store_of(
        &[ev(0, false), ev(0, false), ev(0, true), ev(9, false), ev(7, false)],
        32,
    );
    let cand = ev(0, false);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&out.loaded);
    mon.commit(&out.loaded, &st, &mut rep);
    let v = mon.decide(&out.loaded, &st, "r", &cand, 64, &mut rep);
    let d = match &v {
        Verdict::Deny(d) => d,
        other => panic!("expected a deny, got {other}"),
    };
    println!("G19 since[1..3]: positions={:?} reason={}", d.witness.positions, d.reason);
    assert_eq!(d.witness.positions, vec![2], "the counted anchor is position 2");
    assert!(d.reason.contains("counted 1 anchors"), "{}", d.reason);
    assert!(d.reason.contains("newest body violation 2"), "{}", d.reason);

    // Replay: every named position must match the *anchor* guard when the store is read
    // again through the compiled guard table. Done for three shapes, each with the store
    // it was decided against.
    let win_events = [ev(0, false), ev(0, true), ev(0, false), ev(0, false), ev(0, true), ev(0, false)];
    let (d_win, st_win) = deny(pattern::past(1, 4, 0), &win_events, Mode::Forbid);
    let pol_win = policy_with(pattern::past(1, 4, 0), Mode::Forbid);
    let out_win = load(&pol_win, &Caps::default(), 32);

    let (d_prev, st_prev) = deny(pattern::prev(1, 0), &win_events, Mode::Forbid);
    let pol_prev = policy_with(pattern::prev(1, 0), Mode::Forbid);
    let out_prev = load(&pol_prev, &Caps::default(), 32);

    let cases = [
        (&out_win.loaded, &st_win, 0u32, &d_win.witness.positions),
        (&out_prev.loaded, &st_prev, 0, &d_prev.witness.positions),
        (&out.loaded, &st, 0, &d.witness.positions),
    ];
    for (loaded, store, guard, positions) in cases.iter() {
        let replayed = replays(loaded, store, *guard, positions);
        assert_eq!(replayed, **positions, "a named position did not replay to a guard match");
    }
}

#[test]
fn g19_a_non_match_denial_names_the_read_point_and_says_so_in_the_reason() {
    // `require past[2..4] ok` with only one match in the window: the violation is
    // NON-match (the count fell short), but the window *did* match position 2, and
    // witness names it. A shortfall with no matches at all names the read point instead
    // there is no matched index to name, and inventing one would be a lie.
    let (d, st) = deny(
        pattern::past(2, 4, 0),
        &[ev(0, false), ev(0, false), ev(0, true), ev(0, false)],
        Mode::Require,
    );
    println!("G19 require (shortfall) : positions={:?} reason={}", d.witness.positions, d.reason);
    assert_eq!(d.witness.positions, vec![2], "the window's one match is position 2");
    assert_eq!(d.witness.read_point, 3);
    assert_eq!(d.witness.epoch, st.revision());
    assert!(d.reason.contains("held 1 matches, needs 2"), "the reason must publish the shortfall: {}", d.reason);

    let (d0, st0) = deny(
        pattern::past(2, 4, 0),
        &[ev(0, false), ev(0, false), ev(0, false), ev(0, false)],
        Mode::Require,
    );
    println!("G19 require (no match)  : positions={:?} read_point={}", d0.witness.positions, d0.witness.read_point);
    assert_eq!(d0.witness.positions, vec![3], "a no-match denial names the read point");
    assert_eq!(d0.witness.epoch, st0.revision());
    assert!(d0.reason.contains("held 0 matches, needs 2"), "{}", d0.reason);
    // and the cold path says the same thing.
    let pol = policy_with(pattern::past(2, 4, 0), Mode::Require);
    let out = load(&pol, &Caps::default(), 32);
    let mut rep = Report::new();
    let cold = decide(out.loaded.rule("r").unwrap(), &out.loaded, &st, &ev(0, false), 4096, &mut rep);
    match cold {
        Verdict::Deny(cd) => {
            assert_eq!(cd.witness.positions, vec![2], "cold and warm must name the same positions");
            assert_eq!(cd.witness.read_point, 3);
            assert_eq!(cd.witness.epoch, st.revision());
        }
        other => panic!("cold path must deny too: {other}"),
    }
}
