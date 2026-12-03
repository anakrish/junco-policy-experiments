// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **The boundary-edge matrix: every temporal bound the language states, exercised at the position where it
//! changes answer.**
//!
//! The suite has plenty of gates that ask whether a rule matches *well inside* a window and plenty that ask
//! whether a refusal is honest at the *cap*. What it does not have is a matrix that walks each declared bound
//! from the inside to the outside, one position at a time, and pins **where** the answer flips. Off-by-one
//! bugs do not live in the interior of a range; they live at `hi`, at `k`/`k+1`, at the `within(T)` floor. And
//! an off-by-one in a *lookback* is not a wrong answer only on one shape: it is the same unit confusion the
//! retention faults keep producing (the positional span against a time-trimmed store, the cold-build
//! floor), and the keyed contradiction found earlier sits on exactly that axis — `span.hi = 4` against a
//! store of 15 retained.
//!
//! **The claim, in the strongest form this tree can check.** For an unpartitioned rule the reference evaluator
//! (`oracle::decide`) is a legitimate arbiter — it is positional, whole-store, and has no caps. So each row
//! asserts three things, not one:
//!
//! 1. every cell agrees with the reference (a definite engine answer is the reference's answer);
//! 2. the warm path and the cold path agree with each other at every cell;
//! 3. the engine's **flip offset** equals the reference's flip offset — agreement alone can be had by two
//!    implementations that are both wrong about where the boundary sits, and it can also be had vacuously if
//!    no cell crosses the boundary. So the flip's *location* is the assertion, and a row with no flip is a
//!    failure of the gate, not a pass.
//!
//! **The one row the reference cannot arbitrate.** `oracle::decide` has no notion of time (`src/oracle.rs`
//! never reads a stamp), so the `within(T)` row cannot be told which side of the floor is inclusive. It is
//! asserted in the engine's own terms instead: the answer must be monotone in the distance, must flip exactly
//! once, and the flip must sit at the declared floor — offset `T` or `T + 1`, which side is printed, not
//! assumed. A boundary at `T-5` or `T+9` reddens the row; picking which side is inclusive is a semantics
//! decision this gate deliberately does not make.
//!
//! **Mutation control, and what the matrix does not yet reach (measured, not assumed).**
//! `fault-weak-since` — the `Since` carrier answers "match" when no anchor exists — reddens the `since` row
//! (1 of 6 arms), which is the ruling that row exists to pin. `fault-approx-window`, `fault-guard-lt` and
//! `fault-span` stay green, and so did a hand-tried widening of the `Past` ring length
//! (`state::WindowState`'s `len = hi.max(1) + 1`), which I added, measured, and removed again rather than
//! leaving an undemonstrated mutant in the tree. That is a real limit of this gate as written: the shape that
//! decides what a `past[lo..hi]` counts **inside** the window on the unpartitioned path is not the ring length
//! I mutated, and this matrix does not yet name it. The follow-up this file owes is the same question in the
//! other direction — find the code that bounds `Past` content for a plain rule, and add the row that goes red
//! when it is widened by one.
//!
//! Run: `cargo test --release --offline --test fault_boundary_edges`
//! Red demo: `cargo test --release --offline --features fault-approx-window --test fault_boundary_edges`

use jtl0::admit::{load, Caps, Mode, Policy, Rule};
use jtl0::eval::{decide as cold_decide, Monitor, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::oracle::{decide as oracle_decide, OracleVerdict};
use jtl0::pattern::{self, CountCmp, Pattern};
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, TimeUnit, Value};

const HORIZON: usize = 64;
const BUDGET: usize = 1 << 20;
const ID: &str = "r";

/// Two fields, one integer for the guard to bite on. `who` is here so the same fixture can be re-used keyed
/// by the follow-up investigation without changing the shape of the data.
const FIELDS: [(&str, Sort); 2] = [("who", Sort::Int), ("v", Sort::Int)];

fn schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind("e", &FIELDS).expect("panic-ok: fixture kind");
    s
}

fn schema_timed() -> Schema {
    let mut s = Schema::new();
    s.add_kind("e", &FIELDS).expect("panic-ok: fixture kind");
    s.declare_time_unit(TimeUnit::Millis);
    s
}

fn policy(tail: Pattern, within: Option<i64>) -> Policy {
    let mut p = Policy::new(if within.is_some() { schema_timed() } else { schema() });
    p.add_guard("hot", g_cmp(g_field("v"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_guard("warm", g_cmp(g_field("v"), CmpOp::Eq, g_lit(Value::Int(2))));
    let mut r = Rule::new(ID, Mode::Forbid, tail).on_kind(0);
    if let Some(t) = within {
        r = r.within(t);
    }
    p.add_rule(r);
    p
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
enum Class {
    Allow,
    Deny,
    Uncert,
}

fn class(v: &Verdict) -> Class {
    match v {
        Verdict::Allow => Class::Allow,
        Verdict::Deny(_) => Class::Deny,
        Verdict::Uncertified(_) => Class::Uncert,
    }
}

#[derive(Copy, Clone)]
struct Cell {
    shape: &'static str,
    offset: usize,
    warm: Class,
    cold: Class,
    reference: Option<Class>,
}

/// One cell: build the store the row's recipe asks for, then ask the warm path, the cold path, and (where the
/// row is arbitrate-able) the reference.
fn cell(shape: &'static str, offset: usize, p: &Policy, events: &[Vec<i64>], timed: bool) -> Cell {
    let sch = if timed { schema_timed() } else { schema() };
    let mut st = Store::new(HORIZON);
    for f in events {
        let vs: Vec<Value> = f.iter().map(|x| Value::Int(*x)).collect();
        // A timed row's recipe carries the stamp as a third element; it is not a field of the kind.
        let e = if timed {
            Event::at(0, vec![Value::Int(f[0]), Value::Int(f[1])], f[2])
        } else {
            Event::new(0, vs)
        };
        st.append(&sch, &e).expect("panic-ok: fixture append, one event per row entry");
    }
    let out = load(p, &Caps { max_rules: 4, ..Caps::default() }, HORIZON);
    assert!(out.accepted(), "{shape} offset {offset}: the fixture policy must load: {:?}", out.refusals);
    let l = out.loaded;
    let rule = p.rules[0].clone();

    let mut mon = Monitor::new(&l);
    let mut rep = Report::new();
    let mut cand = Event::new(0, vec![Value::Int(1), Value::Int(0)]);
    let warm = mon.decide(&l, &st, ID, &mut cand, BUDGET, &mut rep);
    let mut cold_rep = Report::new();
    let cold = cold_decide(&l.rules[0], &l, &st, &cand, BUDGET, &mut cold_rep);
    let reference = if timed {
        None // the reference has no clock; this row is arbitrated by monotonicity + the declared floor
    } else {
        Some(match oracle_decide(p, &rule, &st, &cand) {
            OracleVerdict::Allow => Class::Allow,
            OracleVerdict::Deny => Class::Deny,
        })
    };
    Cell { shape, offset, warm: class(&warm), cold: class(&cold), reference }
}

/// The offset at which a row's class first changes, and how many times it changes. Both are asserted: a row
/// that never flips tests a boundary that was never crossed, and a row that flips twice is not a boundary.
fn flips(cells: &[Cell], pick: fn(&Cell) -> Class) -> (Option<usize>, usize) {
    let mut first = None;
    let mut count = 0usize;
    for w in cells.windows(2) {
        if pick(&w[0]) != pick(&w[1]) {
            count += 1;
            if first.is_none() {
                first = Some(w[1].offset);
            }
        }
    }
    (first, count)
}

fn report_row(row: &[Cell]) {
    let shape = row[0].shape;
    let line: Vec<String> = row
        .iter()
        .map(|c| format!("{}={} cold={} ref={}", c.offset, cls(c.warm), cls(c.cold), cls_or_q(c.reference)))
        .collect();
    println!("G-boundary {shape}: {}", line.join(" "));
}

fn cls(c: Class) -> &'static str {
    match c {
        Class::Allow => "allow",
        Class::Deny => "deny",
        Class::Uncert => "uncert",
    }
}

/// `e(v)` events. `hot` = v 1, `warm` = v 2, filler = v 0.
fn ev(v: i64) -> Vec<i64> {
    vec![7, v]
}

// --------------------------------------------------------------- the matrix ----

/// `past[lo..hi]`: the distance from the read point to a matching event, walked across `hi`.
#[test]
fn past_lo_hi_flips_at_the_declared_hi_and_nowhere_else() {
    let mut rows: Vec<Vec<Cell>> = Vec::new();
    for (lo, hi) in [(1usize, 3usize), (2, 4), (3, 3)] {
        let shape = match lo == hi {
            true => "past[lo..lo]",
            false => "past[lo..hi]",
        };
        let p = policy(pattern::past(lo, hi, 0), None);
        // One hot event, then `offset` fillers: its distance from the read point is offset + 1. For
        // lo > 1, precede it with lo - 1 more hot events so the count can be satisfied at every offset.
        let mut row = Vec::new();
        for offset in 0..=(hi + 3) {
            let mut events: Vec<Vec<i64>> = vec![ev(1); lo - 1];
            events.push(ev(1));
            events.extend((0..offset).map(|_| ev(0)));
            row.push(cell(shape, offset, &p, &events, false));
        }
        // The recipe puts `lo` matching events at distances offset+1 .. offset+lo, so the language's claim is
        // that the *farthest* of them is still inside `hi`.
        let (l, h) = (lo, hi);
        check_row(&row, move |o| o + l <= h);
        rows.push(row);
    }
    for r in &rows { report_row(r); }
}

/// The window's *content* boundary: a `past[lo..hi]` counts matches **inside** the last `hi` positions, and a
/// match just outside that window must not count toward it. This row exists because the first version of this
/// gate did not have it: under `fault-approx-window` (the threshold carrier answering "`lo` matches seen"
/// instead of "`lo` matches inside the window") every other row stayed green — a carrier that widens its
/// counting region only shows up on a trace where the extra matches are the ones outside the window. That is
/// the mutation-control rule (a gate must go red under a fault on the route it claims to watch) pointed at the suite's own fixtures.
#[test]
fn matches_just_outside_the_window_never_count_toward_past_lo_hi() {
    let mut rows = Vec::new();
    for (lo, hi) in [(2usize, 3usize), (1, 2), (3, 4)] {
        let p = policy(pattern::past(lo, hi, 0), None);
        let mut row = Vec::new();
        for outside in 0..=3usize {
            let mut events: Vec<Vec<i64>> = vec![ev(1); outside]; // the matches beyond the window
            let gap = hi - lo + 1; // enough fillers that the closest outside match is at distance >= hi
            events.extend((0..gap).map(|_| ev(0)));
            events.extend((0..lo - 1).map(|_| ev(1))); // the matches inside the window: one short of `lo`
            events.push(ev(0)); // the newest position, never a match
            row.push(cell("past[lo..hi] + matches outside", outside, &p, &events, false));
        }
        let shape = row[0].shape;
        for c in &row {
            assert_eq!(c.warm, c.cold, "{shape}: the warm and cold paths disagree with {} matches outside \
                     the window", c.offset);
            assert_eq!(c.warm, Class::Allow, "{shape}: with {} matches outside the window and {} inside, the \
                     engine answered {} — a `past[{lo}..{hi}]` needs {lo} matches **inside** the last {hi} \
                     positions", c.offset, lo - 1, cls(c.warm));
            if let Some(r) = c.reference {
                assert_eq!(c.warm, r, "{shape}: the engine and the reference disagree with {} matches outside \
                         the window", c.offset);
            }
        }
        rows.push(row);
    }
    for r in &rows { report_row(r); }
}

/// `prev[k]`: the event exactly `k` positions before the read point. The boundary is a single position.
#[test]
fn prev_k_matches_at_exactly_k_and_not_at_k_minus_1_or_k_plus_1() {
    let mut rows = Vec::new();
    for k in [1usize, 2, 3] {
        let p = policy(pattern::prev(k, 0), None);
        let mut row = Vec::new();
        for offset in 0..=(k + 3) {
            let mut events = vec![ev(1)];
            events.extend((0..offset).map(|_| ev(0)));
            row.push(cell("prev[k]", offset, &p, &events, false));
        }
        // The recipe puts the matching event `offset` positions before the newest retained event, which is
        // where the read point sits: the language's claim is `offset == k`, and the engine and the reference
        // both have to land there (this is the row that says whether `prev[k]` counts the newest event as
        // distance 0 or distance 1 — the answer is 0, and neither implementation gets to drift).
        let kk = k;
        check_row(&row, move |o| o == kk);
        rows.push(row);
    }
    for r in &rows { report_row(r); }
}

/// `count(g, cmp, k)`: the count itself walked across `k`.
#[test]
fn count_k_flips_at_k_for_eq_le_and_ge() {
    let mut rows = Vec::new();
    for (cmp, glyph) in [(CountCmp::Eq, "count==k"), (CountCmp::Le, "count<=k"), (CountCmp::Ge, "count>=k")] {
        let p = policy(pattern::count(0, cmp, 3), None);
        let mut row = Vec::new();
        for offset in 0..=6usize {
            let mut events: Vec<Vec<i64>> = vec![ev(1); offset];
            events.push(ev(0)); // a non-matching event so the store is never empty at offset 0
            row.push(cell(glyph, offset, &p, &events, false));
        }
        let holds = match cmp {
            CountCmp::Eq => Box::new(|o: usize| o == 3) as Box<dyn Fn(usize) -> bool>,
            CountCmp::Le => Box::new(|o: usize| o <= 3) as Box<dyn Fn(usize) -> bool>,
            CountCmp::Ge => Box::new(|o: usize| o >= 3) as Box<dyn Fn(usize) -> bool>,
        };
        check_row(&row, |o| holds(o));
        rows.push(row);
    }
    for r in &rows { report_row(r); }
}

/// `since[lo..hi](anchor, body)`: the anchor walkable across both the `lo` and the `hi` edge, with the body
/// held fixed at the read point.
#[test]
fn since_anchor_flips_at_lo_and_at_hi() {
    let mut rows = Vec::new();
    for (lo, hi) in [(1usize, 2usize), (2, 3)] {
        let p = policy(pattern::since(lo, hi, 0, 1), None); // anchor = hot, body = warm
        let mut row = Vec::new();
        for offset in 0..=(hi + 3) {
            // Every position after the anchor must satisfy the body guard, so the fillers are body events.
            let mut events = vec![ev(1)]; // the anchor
            events.extend((0..=offset).map(|_| ev(2))); // the body, from the anchor to the read point
            row.push(cell("since[lo..hi]", offset, &p, &events, false));
        }
        let (l, h) = (lo, hi);
        check_row(&row, move |o| l <= o + 1 && o + 1 <= h);
        rows.push(row);
    }
    for r in &rows { report_row(r); }
}

/// `within(T)`: the floor of a declared time extent, walked one millisecond at a time across `now - T`.
///
/// Where the extent actually bites matters as much as where the edge is, and the first version of this row got
/// it wrong: `within(T)` is **not** a bound on what a decision reads (an ask over a store that still holds an
/// 590 ms-old event reads it, whatever the rule declared — see the matrix row's counterpart in #16, where the
/// lookback that binds is measured in positions). The extent is applied by **retention**: `retain_window` trims
/// the store to `widest_time_extent` (read off the rule at load, `admit::rule_time_extent`), which is also why
/// one unwindowed rule pins the whole store. So this row puts the event at the floor and asks what
/// retention leaves behind, and then whether the decision is consistent with that.
#[test]
fn within_T_retention_floor_is_a_single_millisecond_wide_at_the_declared_extent() {
    const T: i64 = 100;
    const BASE: i64 = 10_000;
    let p = policy(pattern::past_open(1, 0), Some(T));
    let caps = Caps {
        max_rules: 4,
        max_window: 512,
        max_horizon: 512,
        derive_default_rate: true,
        ..Caps::default()
    };
    let mut observed: Vec<(i64, bool, &'static str, &'static str)> = Vec::new();
    for back in [95i64, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] {
        let sch = schema_timed();
        let mut st = Store::new(512);
        st.append(&sch, &Event::at(0, vec![Value::Int(7), Value::Int(1)], BASE - back))
            .expect("panic-ok: fixture append");
        for age in (1..back).rev() {
            st.append(&sch, &Event::at(0, vec![Value::Int(7), Value::Int(0)], BASE - age))
                .expect("panic-ok: fixture append");
        }
        let out = load(&p, &caps, 512);
        assert!(out.accepted(), "within({T}) back {back}: fixture policy must load: {:?}", out.refusals);
        let l = out.loaded;
        let mut mon = Monitor::new(&l);
        let mut rep = Report::new();
        mon.retain_window(&l, &mut st, BUDGET, &mut rep).ok();
        // Positions are append order, not stamps: the hot event is position 0, so it survives exactly while
        // the retention floor has not passed it.
        let retained = st.at(0).is_some();
        let mut cand = Event::new(0, vec![Value::Int(7), Value::Int(0)]);
        let warm = mon.decide(&l, &st, ID, &mut cand, BUDGET, &mut rep);
        // `now` is the newest retained stamp, not the fixture's `BASE` (the newest event is one millisecond
        // before it), so the distance the extent is measured against is `back - 1`.
        let distance = back - 1;
        observed.push((distance, retained, cls(class(&warm)), if retained { "kept" } else { "trimmed" }));
    }
    for (distance, retained, verdict, state) in &observed {
        println!("G-boundary within({T}): {distance} ms before the newest event -> {state}, decision {verdict}");
    }
    // The floor is a single step wide and sits at the declared extent: which side of `now - T` is inclusive is
    // published above, not assumed here; what is asserted is that there is exactly one step and that it is the
    // declared one, and that the decision never disagrees with what retention left in the store.
    let kept: Vec<i64> = observed.iter().filter(|(_, r, _, _)| *r).map(|(b, _, _, _)| *b).collect();
    let trimmed: Vec<i64> = observed.iter().filter(|(_, r, _, _)| !*r).map(|(b, _, _, _)| *b).collect();
    assert!(!kept.is_empty() && !trimmed.is_empty(), "within({T}): retention trimmed nothing or everything \
             across the declared floor — the extent is not what bounded the store: {observed:?}");
    assert!(kept.iter().all(|b| *b < trimmed.iter().copied().min().unwrap()),
        "within({T}): the floor is not monotone in age — kept {kept:?} trimmed {trimmed:?}");
    let edge = trimmed.iter().copied().min().unwrap();
    assert!(edge == T || edge == T + 1, "within({T}): retention starts dropping events at age {edge} ms, which \
             is neither the declared extent nor one step off it: {observed:?}");
    for (distance, retained, verdict, _) in &observed {
        match (retained, *verdict) {
            (true, "deny") => {}
            (true, v) => panic!("panic-ok: within({T}): an event {distance} ms before the newest is retained \
                                 but the decision says {v} — the state and the answer disagree"),
            (false, "allow") | (false, "uncert") => {}
            (false, v) => panic!("panic-ok: within({T}): the event {distance} ms before the newest was trimmed \
                                 by retention and the decision still says {v}"),
        }
    }
    let side = if edge == T { "the event at exactly now - T is trimmed (extent is exclusive at the floor)" }
        else { "the event at exactly now - T is kept (extent is inclusive at the floor)" };
    println!("G-boundary within({T}): one-step floor at age {edge} ms — {side}");
}

/// The per-row law. `declared` is the boundary **as the language states it**, written down from the row's
/// own parameters rather than read off the engine: for `past[lo..hi]` with a match at distance `offset + 1`,
/// that is `offset + 1 <= hi`; for `prev[k]`, `offset + 1 == k`; for `count(g, ==k)`, `count == k`. The row
/// passes when the engine's matching offsets, the cold path's, and the reference's are all exactly that set.
///
/// Set equality is the assertion, not "one flip": a `prev[k]` boundary is a point (two crossings), a
/// `since[lo..hi]` boundary is a window (two crossings), a `past[lo..hi]` boundary is a threshold (one). A
/// crossing count would have to be written per shape and would let a wrong-but-steady boundary through; the
/// set says exactly which positions the language claims and which the three implementations answer.
fn check_row(row: &[Cell], declared: impl Fn(usize) -> bool) {
    let shape = row[0].shape;
    for c in row {
        assert_eq!(c.warm, c.cold, "{shape} offset {}: the warm path says {} and the cold path says {}",
            c.offset, cls(c.warm), cls(c.cold));
        assert_ne!(c.warm, Class::Uncert, "{shape} offset {}: the engine refused a {}-event fixture it is \
                     declared to answer", c.offset, c.offset + 2);
        if let Some(r) = c.reference {
            assert_eq!(c.warm, r, "{shape} offset {}: the engine says {} and the reference says {}",
                c.offset, cls(c.warm), cls(r));
        }
    }
    let want: Vec<usize> = row.iter().filter(|c| declared(c.offset)).map(|c| c.offset).collect();
    let got: Vec<usize> = row.iter().filter(|c| c.warm == Class::Deny).map(|c| c.offset).collect();
    let refgot: Vec<usize> = row.iter().filter(|c| c.reference == Some(Class::Deny)).map(|c| c.offset).collect();
    assert_eq!(got, want, "{shape}: the language declares a match at offsets {want:?}, the engine answered \
                           `deny` at {got:?}");
    assert_eq!(refgot, want, "{shape}: the language declares a match at offsets {want:?}, the reference \
                              answered `deny` at {refgot:?}");
    assert!(!want.is_empty() && want.len() < row.len(), "{shape}: the row never crosses the boundary \
             (match set {want:?} of {} cells), so it exercises nothing", row.len());
}

fn cls_or_q(c: Option<Class>) -> &'static str {
    match c {
        Some(Class::Allow) => "allow",
        Some(Class::Deny) => "deny",
        Some(Class::Uncert) => "uncert",
        None => "n/a",
    }
}
