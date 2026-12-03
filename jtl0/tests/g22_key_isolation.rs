// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G22 — per-key isolation: one key's events must never advance another key's
//! state.**
//!
//! This is the bug class that concatenating key coordinates into one string invites: if
//! keys are flattened
//! into one string, or if a coordinate is dropped, two claims share a carrier and each
//! one's history is polluted by the other's events. The failure is silent — the verdict
//! changes, nothing is refused, and the counter still reads "1 rule".
//!
//! Every test here is built so that **mixing the keys changes the verdict**, which is
//! what makes the assertion a gate rather than a smoke test.
//!
//! **Red arm**: `cargo test --features fault-key-collision`, which drops the last key
//! coordinate (`partition::fault_collapse`), so `(who:0, where:0)` and `(who:0, where:1)`
//! become one carrier, which is what makes that arm go red.

use jtl0::admit::{load, Caps, LoadedPolicy, Mode, Policy, Rule};
use jtl0::eval::{decide, Monitor, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, TextIntern, Value};

fn schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind("ev", &[("who", Sort::Int), ("where", Sort::Int), ("n", Sort::Int)])
        .expect("kind");
    s.add_kind("doc", &[("a", Sort::Text), ("b", Sort::Text), ("n", Sort::Int)])
        .expect("kind");
    s
}

fn policy() -> Policy {
    let mut p = Policy::new(schema());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    // Counting shape: two `hot` events *of this key* inside the key's last 8 positions.
    p.add_rule(
        Rule::new("two_hot", Mode::Forbid, pattern::past(2, 8, hot))
            .on_kind(0)
            .partitioned(&["who", "where"], &[]),
    );
    // Ordering shape: the event one position back *in this key's stream* was `hot`.
    p.add_rule(
        Rule::new("prev_hot", Mode::Forbid, pattern::prev(1, hot))
            .on_kind(0)
            .partitioned(&["who", "where"], &[]),
    );
    p
}

fn ev(who: i64, where_: i64, n: i64) -> Event {
    Event::new(0, vec![Value::Int(who), Value::Int(where_), Value::Int(n)])
}

fn loaded() -> LoadedPolicy {
    let out = load(&policy(), &Caps::default(), 64);
    assert!(out.accepted(), "{:?}", out.refusals);
    out.loaded
}

/// Decide a rule for one key, warm and cold, and assert the two paths agree. Returns
/// whether the rule **denied**. Both paths are separate implementations of the keyed
/// read (`Monitor::decide_keyed` with its bind-and-replay, `eval::decide_keyed_cold`
/// with its filtered replay), so their agreement is a differential, not a tautology.
fn both_paths(l: &LoadedPolicy, st: &Store, id: &str, cand: &Event, rep: &mut Report) -> bool {
    let rule = l.rule(id).expect("rule");
    let cold = decide(rule, l, st, cand, 10_000, rep);
    let mut mon = Monitor::new(l);
    mon.commit(l, st, rep);
    let warm = mon.decide(l, st, id, cand, 10_000, rep);
    assert_eq!(
        warm, cold,
        "warm and cold disagree about key {} of rule `{id}` (candidate {cand:?})",
        eval_key(cand)
    );
    match (&warm, &cold) {
        (Verdict::Uncertified(u), _) | (_, Verdict::Uncertified(u)) => {
            panic!("a complete history must not be Uncertified: {u:?}")
        }
        _ => {}
    }
    warm.is_deny()
}

fn eval_key(c: &Event) -> String {
    format!("({}, {})", c.fields[0], c.fields[1])
}

#[test]
fn counting_two_events_from_two_keys_never_makes_one_key_count_two() {
    let l = loaded();
    let mut st = Store::new(64);
    // One `hot` event in each of two keys. Neither key has two.
    st.append(&schema(), &ev(0, 0, 1)).expect("append");
    st.append(&schema(), &ev(0, 1, 1)).expect("append");
    let mut rep = Report::new();

    let a = both_paths(&l, &st, "two_hot", &ev(0, 0, 0), &mut rep);
    let b = both_paths(&l, &st, "two_hot", &ev(0, 1, 0), &mut rep);
    assert!(
        !a && !b,
        "key (0,0) saw {} hot events and key (0,1) saw its own; a denial here means the \
         two carriers were mixed (keys_live = {}, key_commits = {})",
        if a { 2 } else { 1 },
        rep.keys_live,
        rep.key_commits
    );

    // Control: the same two events *inside one key* do make it deny, so the shape really
    // does count two and the assertion above is about isolation, not about a carrier that
    // can never fire.
    let mut st2 = Store::new(64);
    st2.append(&schema(), &ev(0, 0, 1)).expect("append");
    st2.append(&schema(), &ev(0, 0, 1)).expect("append");
    let c = both_paths(&l, &st2, "two_hot", &ev(0, 0, 0), &mut rep);
    assert!(c, "two hot events in ONE key must deny: the counting carrier is not working");
    println!(
        "G22 counting: keys_live = {}, key_commits = {}, route_probes = {}, rebuilds = {}",
        rep.keys_live, rep.key_commits, rep.route_probes, rep.partition_rebuilds
    );
}

#[test]
fn interleaved_keys_do_not_advance_each_others_ordering_state() {
    let l = loaded();
    let mut st = Store::new(64);
    // key A: hot then not-hot -> prev[1] of A's stream is hot => deny
    // key B: one not-hot event -> B has no previous event => allow
    st.append(&schema(), &ev(0, 0, 1)).expect("A hot");
    st.append(&schema(), &ev(0, 1, 0)).expect("B");
    st.append(&schema(), &ev(0, 0, 0)).expect("A");
    let mut rep = Report::new();

    let a = both_paths(&l, &st, "prev_hot", &ev(0, 0, 0), &mut rep);
    let b = both_paths(&l, &st, "prev_hot", &ev(0, 1, 0), &mut rep);
    assert!(a, "key A's own previous event was hot, so A must deny");
    assert!(
        !b,
        "key B's stream has no previous event; it denies only if A's hot event leaked into \
         B's carrier (merged stream would read `not hot` and A would flip to allow)"
    );

    // The merged-stream shape, spelled out: if the carriers were one, A's read point would
    // be the shared one and its `prev[1]` would be B's event. Assert the read points
    // kernel reports are per key.
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    let da = mon.decide(&l, &st, "prev_hot", &ev(0, 0, 0), 64, &mut rep);
    let db = mon.decide(&l, &st, "prev_hot", &ev(0, 1, 0), 64, &mut rep);
    let (Verdict::Deny(x), Verdict::Allow) = (&da, &db) else {
        panic!("expected deny for A and allow for B, got {da} / {db}");
    };
    // A's carrier read its newest event (position 2); B's read its own (position 1).
    assert_eq!(x.witness.read_point, 2, "A's read point is not A's newest event: {x:?}");
    println!(
        "G22 ordering: A read_point = {}, B verdict = {db}; keys_live = {}",
        x.witness.read_point, rep.keys_live
    );
}

#[test]
fn typed_key_tuples_separate_what_a_string_key_would_collide() {
    // The pair that a concatenated key (`a | b`) would fuse: ("ab","c") vs ("a","bc").
    let mut intern = TextIntern::new();
    let ab = Value::Text(intern.intern("ab").expect("intern pool: fixture text stays inside Caps::max_intern_*"));
    let c = Value::Text(intern.intern("c").expect("intern pool: fixture text stays inside Caps::max_intern_*"));
    let a = Value::Text(intern.intern("a").expect("intern pool: fixture text stays inside Caps::max_intern_*"));
    let bc = Value::Text(intern.intern("bc").expect("intern pool: fixture text stays inside Caps::max_intern_*"));

    // A partitioned rule over the `doc` kind, keyed by (a, b).
    let mut p = Policy::new(schema());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("two_hot_doc", Mode::Forbid, pattern::past(2, 8, hot))
            .on_kind(1)
            .partitioned(&["a", "b"], &[]),
    );
    let out = load(&p, &Caps::default(), 64);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l2 = out.loaded;

    let mut st = Store::new(64);
    st.append(&p.schema, &Event::new(1, vec![ab.clone(), c.clone(), Value::Int(1)]))
        .expect("append ab|c");
    st.append(&p.schema, &Event::new(1, vec![a.clone(), bc.clone(), Value::Int(1)]))
        .expect("append a|bc");
    let mut rep = Report::new();
    let one = both_paths(
        &l2,
        &st,
        "two_hot_doc",
        &Event::new(1, vec![ab, c, Value::Int(0)]),
        &mut rep,
    );
    let two = both_paths(
        &l2,
        &st,
        "two_hot_doc",
        &Event::new(1, vec![a, bc, Value::Int(0)]),
        &mut rep,
    );
    assert!(
        !one && !two,
        "keys (\"ab\",\"c\") and (\"a\",\"bc\") were treated as one (keys_live = {})",
        rep.keys_live
    );
    // One monitor, both keys asked: two distinct tuples must occupy two slots.
    let mut mon = Monitor::new(&l2);
    mon.commit(&l2, &st, &mut rep);
    mon.decide(&l2, &st, "two_hot_doc", &Event::new(1, vec![Value::Text(intern.intern("ab").expect("intern pool: fixture text stays inside Caps::max_intern_*")), Value::Text(intern.intern("c").expect("intern pool: fixture text stays inside Caps::max_intern_*")), Value::Int(0)]), 64, &mut rep);
    mon.decide(&l2, &st, "two_hot_doc", &Event::new(1, vec![Value::Text(intern.intern("a").expect("intern pool: fixture text stays inside Caps::max_intern_*")), Value::Text(intern.intern("bc").expect("intern pool: fixture text stays inside Caps::max_intern_*")), Value::Int(0)]), 64, &mut rep);
    assert_eq!(mon.keys_live(), 2, "two distinct tuples must occupy two slots");
    assert!(mon.key_table_bytes() > 0, "the key table holds no bytes: the counter is fake");
    println!(
        "G22 collision: keys_live = {} for the colliding-on-concat pair, key_table_bytes = {}",
        mon.keys_live(),
        mon.key_table_bytes()
    );
}

#[test]
fn a_key_with_no_events_answers_from_its_own_empty_carrier_not_from_another_keys() {
    let l = loaded();
    let mut st = Store::new(64);
    st.append(&schema(), &ev(0, 0, 1)).expect("append");
    st.append(&schema(), &ev(0, 0, 1)).expect("append");
    let mut rep = Report::new();
    // Key (0,1) has never been seen at all: two_hot must allow it, while (0,0) denies.
    let quiet = both_paths(&l, &st, "two_hot", &ev(0, 1, 0), &mut rep);
    let loud = both_paths(&l, &st, "two_hot", &ev(0, 0, 0), &mut rep);
    assert!(!quiet, "an unseen key answered with another key's events");
    assert!(loud, "the key that does have events failed to answer with them");
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    mon.decide(&l, &st, "two_hot", &ev(0, 1, 0), 64, &mut rep);
    mon.decide(&l, &st, "two_hot", &ev(0, 0, 0), 64, &mut rep);
    assert_eq!(mon.keys_live(), 2, "both keys must be resident after being asked about");
}
