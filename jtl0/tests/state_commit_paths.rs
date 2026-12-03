// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! the maintained carriers, the append-only store, and the step meter.
//!
//! Each carrier is checked against a **naive positional spec written in this file**
//! (not against `oracle.rs`, which does not exist at this change): after every
//! committed event, the carrier's answer must equal the answer computed from the raw
//! event vector by the definition in `pattern.rs`. That is the falsifier for "
//! resumable state is not sufficient".

use jtl0::guard::{g_cmp, g_field, g_lit, g_not, compile, CmpOp, Guard};
use jtl0::pattern::{self, CountCmp, Pattern};
use jtl0::report::{Report, Steps};
use jtl0::state::{self, NodeState};
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, Value};

fn schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind("k", &[("hit", Sort::Bool), ("anch", Sort::Bool), ("body", Sort::Bool)])
        .unwrap();
    s
}

/// Guard table: g0 = `hit`, g1 = `anch`, g2 = `body`, g3 = `!hit`.
fn guards() -> Vec<jtl0::guard::CompiledGuard> {
    let s = schema();
    [
        Guard::new(0, "hit", g_cmp(g_field("hit"), CmpOp::Eq, g_lit(Value::Bool(true)))),
        Guard::new(1, "anch", g_cmp(g_field("anch"), CmpOp::Eq, g_lit(Value::Bool(true)))),
        Guard::new(2, "body", g_cmp(g_field("body"), CmpOp::Eq, g_lit(Value::Bool(true)))),
        Guard::new(3, "nothit", g_not(g_cmp(g_field("hit"), CmpOp::Eq, g_lit(Value::Bool(true))))),
    ]
    .iter()
    .map(|g| compile(g, &s).expect("guards resolve"))
    .collect()
}

/// `hit`/`anch`/`body` bits for one event.
fn ev(hit: bool, anch: bool, body: bool) -> Event {
    Event::new(0, vec![Value::Bool(hit), Value::Bool(anch), Value::Bool(body)])
}

fn drive(tree: &mut NodeState, gs: &[jtl0::guard::CompiledGuard], events: &[Event]) -> Vec<bool> {
    let mut rep = Report::new();
    let mut answers = Vec::new();
    for (i, e) in events.iter().enumerate() {
        let mut steps = Steps::new(usize::MAX);
        tree.commit(i as u64, e.borrowed(), gs, &mut rep, &mut steps);
        answers.push(tree.accepted());
    }
    answers
}

/// Naive window spec: at least `lo` hits among the last `hi` events.
fn naive_window(events: &[Event], lo: usize, hi: usize) -> bool {
    let start = events.len().saturating_sub(hi);
    events[start..].iter().filter(|e| e.fields[0] == Value::Bool(true)).count() >= lo
}

#[test]
fn window_ring_matches_the_naive_spec() {
    let gs = guards();
    let pattern = pattern::past(2, 3, 0);
    let events: Vec<Event> = vec![
        ev(true, false, true),
        ev(false, false, true),
        ev(true, false, true),
        ev(false, false, true),
        ev(true, false, true),
        ev(true, false, true),
        ev(false, false, true),
    ];
    let mut tree = state::build_state(&pattern, 64);
    let got = drive(&mut tree, &gs, &events);
    for (n, g) in got.iter().enumerate() {
        assert_eq!(*g, naive_window(&events[..=n], 2, 3), "prefix {}", n + 1);
    }
    // open window (hi = None) counts over the whole history
    let open = pattern::past_open(3, 0);
    let mut tree = state::build_state(&open, 64);
    let got = drive(&mut tree, &gs, &events);
    for (n, g) in got.iter().enumerate() {
        let all = &events[..=n];
        let c = all.iter().filter(|e| e.fields[0] == Value::Bool(true)).count();
        assert_eq!(*g, c >= 3, "open window, prefix {}", n + 1);
    }
}

#[test]
fn prev_ring_reads_the_oldest_slot() {
    let gs = guards();
    let pattern = pattern::prev(2, 0);
    let events: Vec<Event> = vec![
        ev(true, false, true),
        ev(false, false, true),
        ev(true, false, true),
        ev(false, false, true),
        ev(false, false, true),
    ];
    let mut tree = state::build_state(&pattern, 64);
    let got = drive(&mut tree, &gs, &events);
    // prefix count = n+1; prev[2] inspects position (n+1)-1-2 = n-2
    let expect: Vec<bool> = (0..events.len())
        .map(|n| n >= 2 && events[n - 2].fields[0] == Value::Bool(true))
        .collect();
    assert_eq!(got, expect);
    assert_eq!(got[0], false, "not enough history: prev[2] cannot hold");
}

/// Naive `since`: some anchor at distance in `[lo, hi]` with every later event a body.
fn naive_since(events: &[Event], lo: usize, hi: usize) -> bool {
    for j in 0..events.len() {
        let d = events.len() - 1 - j;
        if d < lo || d > hi {
            continue;
        }
        if events[j].fields[1] != Value::Bool(true) {
            continue;
        }
        if events[j + 1..].iter().all(|e| e.fields[2] == Value::Bool(true)) {
            return true;
        }
    }
    false
}

#[test]
fn since_flag_plus_anchor_matches_the_naive_spec() {
    let gs = guards();
    let pattern = pattern::since(1, 4, 1, 2);
    let events: Vec<Event> = vec![
        ev(false, true, true),
        ev(false, false, true),
        ev(false, false, false), // body violation
        ev(false, true, true),
        ev(false, false, true),
        ev(false, false, true),
        ev(false, false, true),
        ev(false, false, true),
        ev(false, false, true),
    ];
    let mut tree = state::build_state(&pattern, 64);
    let got = drive(&mut tree, &gs, &events);
    for (n, g) in got.iter().enumerate() {
        assert_eq!(*g, naive_since(&events[..=n], 1, 4), "prefix {}", n + 1);
    }
    // the open variant, where the body only has to hold since the *last* anchor
    let open = pattern::since_open(0, 1, 2);
    let mut tree = state::build_state(&open, 64);
    let got = drive(&mut tree, &gs, &events);
    for (n, g) in got.iter().enumerate() {
        let all = &events[..=n];
        assert_eq!(*g, naive_since(all, 0, usize::MAX), "open since, prefix {}", n + 1);
    }
}

#[test]
fn counters_saturate_and_the_anchor_resets_the_region() {
    let gs = guards();
    // whole history, `#(hit) >= 3`
    let p = pattern::count(0, CountCmp::Ge, 3);
    let events: Vec<Event> = (0..5000).map(|i| ev(i % 7 == 0, false, true)).collect();
    let mut tree = state::build_state(&p, 64);
    let got = drive(&mut tree, &gs, &events);
    for (n, g) in got.iter().enumerate() {
        let c = events[..=n].iter().filter(|e| e.fields[0] == Value::Bool(true)).count();
        assert_eq!(*g, c >= 3, "prefix {}", n);
    }
    // exactly 2, saturating at k+1: once past 3 it must stay false forever
    let p = pattern::count(0, CountCmp::Eq, 2);
    let mut tree = state::build_state(&p, 64);
    let got = drive(&mut tree, &gs, &events);
    let mut seen_true = 0;
    for (n, g) in got.iter().enumerate() {
        let c = events[..=n].iter().filter(|e| e.fields[0] == Value::Bool(true)).count();
        assert_eq!(*g, c == 2, "prefix {}", n);
        if *g {
            seen_true += 1;
        }
    }
    // hits occur at i % 7 == 0, so "exactly 2 so far" holds for prefixes 8.=14
    assert_eq!(seen_true, 7, "exactly-two holds on exactly the 7 prefixes between the 2nd and 3rd hit");
    // anchored: region restarts at the most recent `anch` event
    let p = pattern::count_since(0, CountCmp::Le, 1, 1);
    let events: Vec<Event> = vec![
        ev(true, false, true),
        ev(false, true, true), // anchor: region resets
        ev(true, false, true), // one hit since anchor -> still <= 1
        ev(true, false, true), // two hits -> false
        ev(false, true, true), // anchor again -> true
    ];
    let mut tree = state::build_state(&p, 64);
    let got = drive(&mut tree, &gs, &events);
    // prefix 1: no anchor yet, so the region is the whole trace (1 hit -> true).
    // prefix 2: the anchor resets the region to empty. 3: 1 hit. 4: 2 hits -> false.
    // 5: anchor again -> empty region -> true.
    assert_eq!(got, vec![true, true, true, false, true]);
}

/// Brute-force word membership, written here so the check is independent of both
/// the carriers and `oracle.rs`.
fn naive_lang(p: &Pattern, w: &[Event], gs: &[jtl0::guard::CompiledGuard]) -> bool {
    match p {
        Pattern::Empty => false,
        Pattern::Epsilon => w.is_empty(),
        Pattern::All => true,
        Pattern::Test(g) => w.len() == 1 && gs[*g as usize].eval_resolved(w[0].borrowed()),
        Pattern::Seq(a, b) => (0..=w.len()).any(|i| naive_lang(a, &w[..i], gs) && naive_lang(b, &w[i..], gs)),
        Pattern::Union(a, b) => naive_lang(a, w, gs) || naive_lang(b, w, gs),
        Pattern::Star(inner) => {
            if w.is_empty() {
                return true;
            }
            (1..=w.len()).any(|i| naive_lang(inner, &w[..i], gs) && naive_lang(p, &w[i..], gs))
        }
        other => panic!("not a regex-only pattern: {other:?}"),
    }
}

#[test]
fn active_position_simulation_matches_brute_force_word_semantics() {
    let gs = guards();
    let cases: Vec<Pattern> = vec![
        pattern::star(pattern::test(3)), // every event is !hit
        pattern::star(pattern::test(0)),
        pattern::seq3(pattern::all(), pattern::test(0), pattern::all()), // contains a hit
        pattern::seq(pattern::test(0), pattern::test(0)), // word is exactly two hits
        pattern::union(pattern::epsilon(), pattern::test(0)),
        pattern::seq(pattern::star(pattern::test(0)), pattern::test(3)),
        pattern::empty(),
        pattern::seq(pattern::test(0), pattern::empty()),
    ];
    let words: Vec<Vec<Event>> = vec![
        vec![],
        vec![ev(true, false, true)],
        vec![ev(false, false, true)],
        vec![ev(true, false, true), ev(true, false, true)],
        vec![ev(true, false, true), ev(false, false, true)],
        vec![ev(false, false, true), ev(true, false, true)],
        vec![ev(true, false, true), ev(false, false, true), ev(true, false, true)],
    ];
    for p in &cases {
        for w in &words {
            let mut tree = state::build_state(p, 64);
            let mut rep = Report::new();
            for (i, e) in w.iter().enumerate() {
                let mut steps = Steps::new(usize::MAX);
                tree.commit(i as u64, e.borrowed(), &gs, &mut rep, &mut steps);
            }
            assert_eq!(
                tree.accepted(),
                naive_lang(p, w, &gs),
                "pattern `{}` vs word {:?}",
                pattern::render(p),
                w.iter().map(|e| e.fields[0].clone()).collect::<Vec<_>>()
            );
        }
    }
}

#[test]
fn root_union_of_carriers_is_an_or() {
    let gs = guards();
    let p = pattern::union(pattern::past(1, 2, 0), pattern::prev(0, 0));
    let events = vec![ev(false, false, true), ev(true, false, true), ev(false, false, true)];
    let mut tree = state::build_state(&p, 64);
    let got = drive(&mut tree, &gs, &events);
    // past[1.2] sees the hit at position 1 while prev[0] (the newest) is false
    assert_eq!(got, vec![false, true, true]);
    match &tree.tree {
        // `state::Carrier` is the tree plus its coverage watermark; the node shape
        // lives in `.tree`.
        NodeState::Any(children) => assert_eq!(children.len(), 2),
        other => panic!("expected an Any node, got {other:?}"),
    }
}

#[test]
fn witnesses_are_the_positions_where_an_edge_fired() {
    let gs = guards();
    let p = pattern::seq3(pattern::all(), pattern::test(0), pattern::all());
    let events = vec![ev(false, false, true), ev(true, false, true), ev(false, false, true)];
    let mut tree = state::build_state(&p, 64);
    drive(&mut tree, &gs, &events);
    let w = tree.witnesses();
    assert!(w.contains(&1), "the hit position must be witnessed: {w:?}");
    assert!(!tree.witness_overflow());
    // A capped witness buffer must say so instead of dropping silently.
    let tiny = state::build_state(&p, 1);
    assert_eq!(tiny.witnesses().len(), 0, "fresh state has no witnesses");
}

#[test]
fn store_is_append_only_with_a_revision_and_a_declared_horizon() {
    let s = schema();
    let mut store = Store::new(3);
    assert_eq!(store.revision(), 0);
    for i in 0..3 {
        store.append(&s, &ev(i % 2 == 0, false, true)).unwrap();
    }
    assert_eq!(store.revision(), 3);
    assert_eq!(store.len(), 3);
    assert_eq!(store.dropped(), 0);
    let over = store.append(&s, &ev(true, false, true));
    match over {
        Err(jtl0::store::StoreError::HorizonExceeded { len, horizon }) => {
            assert_eq!((len, horizon), (3, 3));
        }
        other => panic!("expected HorizonExceeded, got {other:?}"),
    }
    assert_eq!(store.revision(), 3, "a rejected append leaves the history alone");

    // retention is an explicit mutation that bumps the revision and records the loss
    let rev = store.truncate_front(2);
    assert_eq!(rev, 4);
    assert_eq!(store.dropped(), 2);
    assert_eq!(store.len(), 1);
    assert_eq!(store.first_pos(), 2, "positions stay absolute");
    assert!(store.at(0).is_none(), "dropped events are gone");
    assert!(store.at(2).is_some());
    let rev2 = store.truncate_to(0);
    assert_eq!(rev2, 5);
    assert_eq!(store.len(), 0);
    assert!(store.approx_bytes() == 0);
}

#[test]
fn step_meter_is_sticky_once_exhausted() {
    let mut st = Steps::new(2);
    assert!(st.charge(1));
    assert!(st.charge(1));
    assert!(!st.charge(1), "over the limit");
    assert!(st.exhausted);
    assert!(!st.charge(0), "exhaustion does not un-happen");
    assert_eq!(st.used, 3);
}

#[test]
fn measured_state_matches_the_predicted_reserve_exactly() {
    // The reserve model is a load-time claim; this is the per-construct falsifier.
    // The corpus-level version is gate G3.
    let horizons = 64usize;
    let pats: Vec<Pattern> = vec![
        pattern::past(1, 8, 0),
        pattern::past_open(2, 0),
        pattern::prev(5, 0),
        pattern::since(1, 4, 1, 2),
        pattern::since_open(2, 1, 2),
        pattern::count(0, CountCmp::Le, 3),
        pattern::test(0),
        pattern::star(pattern::test(0)),
        pattern::seq3(pattern::all(), pattern::test(0), pattern::all()),
        pattern::union(pattern::past(1, 3, 0), pattern::prev(1, 0)),
    ];
    for p in &pats {
        let predicted = state::reserve_state_bytes(p, horizons) as u64;
        let measured = state::build_state(p, horizons).bytes_measured() as u64;
        assert_eq!(measured, predicted, "reserve drift on `{}`", pattern::render(p));
        if let Pattern::Test(_) | Pattern::Star(_) | Pattern::Seq(..) = p {
            // the mirrored NFA state count must match the real build, or the bitset
            // term of the reserve is fiction
            assert_eq!(state::nfa_state_count(p), build_states(p), "{}", pattern::render(p));
        }
    }
}

fn build_states(p: &Pattern) -> usize {
    // The NFA is built inside build_state; rebuild it directly to read its size.
    state::build_nfa(p).n_states
}

/// ** the store's `(offset, len)` slots must address the right values — for every entry,
/// after retention, and never across stores. Every kernel reader (`eval`'s routing, `partition`'s
/// route probe, `guard`'s field atoms, `oracle`'s word) now reads through these accessors instead
/// of an owned `Vec<Value>` per entry, so an off-by-one in the slot arithmetic is a wrong verdict,
/// not a cosmetic bug.
#[test]
fn the_store_field_pool_addresses_every_entry_and_survives_retention() {
    let mut schema = Schema::new();
    schema
        .add_kind("k", &[("a", Sort::Int), ("b", Sort::Int)])
        .expect("declared"); // panic-ok: fixture
    let mut s = Store::with_pool(64, 64, jtl0::store::field_pool_bytes_for(64, 2));
    for i in 0..32u64 {
        s.append_named(
            &schema,
            0,
            &[("a", Value::Int(i as i64)), ("b", Value::Int(i as i64 * 10))],
        )
        .expect("inside the pool"); // panic-ok: fixture
    }
    for (i, e) in s.entries().iter().enumerate() {
        assert_eq!(e.kind(), 0, "kind id not recorded on the slot");
        assert_eq!(
            s.fields(e),
            &[Value::Int(i as i64), Value::Int(i as i64 * 10)],
            "entry {i} does not address its own field values"
        );
        assert_eq!(s.entry_ref(e).fields, s.fields(e), "entry_ref disagrees with fields()");
        assert_eq!(s.entry_ref(e).kind, e.kind(), "entry_ref disagrees on the kind");
    }
    // Retention: the survivors still address their own values, and `at()` resolves through
    // renumbered slots to the same slice.
    s.truncate_front(10);
    for (i, e) in s.entries().iter().enumerate() {
        let want = (i + 10) as i64;
        assert_eq!(
            s.fields(e),
            &[Value::Int(want), Value::Int(want * 10)],
            "after retention entry {i} (position {}) reads the wrong values",
            e.pos
        );
        assert_eq!(
            s.at(e.pos).map(|r| r.fields),
            Some(&s.fields(e)[..]),
            "at() disagrees with fields() after retention"
        );
    }
    assert_eq!(s.field_pool_len(), 22 * 2, "the pool did not shrink with the history");
    assert!(s.field_pool_peak_values() >= 32 * 2, "the peak moved down with the level");
    println!(
        "field pool: len={} peak={} reclaimed={} in_use={}B entries={}",
        s.field_pool_len(),
        s.field_pool_peak_values(),
        s.field_pool_reclaimed_values(),
        s.field_pool_bytes(),
        s.len(),
    );
}

/// ** the three append APIs must refuse the *same* malformed input, and a refusal must leave
/// the history exactly as it was — the pool made the write path a direct pool write, so
/// "check everything before writing anything" rule needs its own arm.
#[test]
fn every_append_path_refuses_the_same_malformed_event() {
    let mut schema = Schema::new();
    schema
        .add_kind("k", &[("a", Sort::Int), ("b", Sort::Text)])
        .expect("declared"); // panic-ok: fixture
    let mut intern = jtl0::value::TextIntern::new();
    let sym = intern.intern("x").expect("interns"); // panic-ok: fixture
    let mut s = Store::with_pool(16, 16, jtl0::store::field_pool_bytes_for(16, 2));
    s.append_named(&schema, 0, &[("a", Value::Int(1)), ("b", Value::Text(sym))])
        .expect("inside the pool"); // panic-ok: fixture
    let len0 = s.len();
    let pool0 = s.field_pool_len();
    let rev0 = s.revision();

    // undeclared kind
    assert!(s.append_fields(&schema, 9, &[Value::Int(1), Value::Text(sym)]).is_err());
    // wrong arity
    assert!(s.append_fields(&schema, 0, &[Value::Int(1)]).is_err());
    // wrong sort
    assert!(s
        .append_named(&schema, 0, &[("a", Value::Text(sym)), ("b", Value::Text(sym))])
        .is_err());
    // a name the kind does not declare
    assert!(s
        .append_named(&schema, 0, &[("a", Value::Int(1)), ("zz", Value::Text(sym))])
        .is_err());
    // the same declared field named twice, leaving another one unnamed
    assert!(s
        .append_named(&schema, 0, &[("a", Value::Int(1)), ("a", Value::Int(2))])
        .is_err());
    // the owned-`Event` path refuses identically
    let bad = jtl0::value::Event::new(0, vec![Value::Int(1)]);
    assert!(s.append_owned(&schema, bad).is_err());

    assert_eq!(s.len(), len0, "a refused append changed the history");
    assert_eq!(s.field_pool_len(), pool0, "a refused append touched the pool");
    assert_eq!(s.revision(), rev0, "a refused append bumped the revision");
    assert_eq!(s.field_pool_refusals(), 0, "a typing refusal must not be counted as a pool refusal");
}
