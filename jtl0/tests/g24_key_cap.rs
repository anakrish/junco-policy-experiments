// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G24 — the key cap is a refusal, never a truncation.**
//!
//! A partitioned rule holds at most `Caps::max_keys_per_rule` keys
//! (`partition::PartitionTable`). Two things must be true when the claims outrun
//! table, and both are asserted here
//!
//! 1. the cost is **charged at load** where it is knowable — `key_cap × per-key reserve`
//!    against `MAX_STATE_BYTES_PER_RULE`, refused with a payload naming both numbers
//!    
//! 2. when the keys only appear at run time, the decision about a key that could not be
//!    made resident is `Uncertified(KeyCapExceeded)` with measured vs cap. **No key is
//!    evicted to make room**, because an evicted carrier keeps answering from a history
//!    that missed events: that is `fault-silent-truncate`'s bug wearing a hash map.
//!
//! The cap is on *resident* keys, not on claims. The cold path (`eval::decide`) keeps no
//! table, so it answers any key by replaying that key's history under the step meter
//! which is precisely the fallback the design doc prices (`partition_rebuilds`, capped by
//! the meter). One arm here asserts the two disagree on purpose.

//!  narrowed the reach of this law, and said so.** An over-cap key is no longer always
//! refusal: a keyed rule with exact routing, a declared fold quota (`build_depth = Some(d)`),
//! per-key representations bounded by their own declaration is answered past the cap from
//! load-priced per-key state directory (`Caps::max_key_state_bytes_per_rule`),
//! `tests/g54_key_overflow_verdicts.rs` owns that side — including the law that a directory answer
//! may never contradict a cold replay. The two refusal arms below pin the posture where the refusal
//! is still the designed answer (directory disarmed), so the law keeps its teeth on the side it
//! still governs.
//!
//! **Red arm**: `cargo test --features fault-key-truncate`, which evicts a resident key on
//! overflow and keeps answering. has the transcript.
//!
//! **Amended (tier F).** The warm refusal this gate pins is the designed
//! answer only while **both** per-key answer tiers are disarmed. A later change adds the second tier — an exact
//! scan of the retained store, armed by default at
//! `Caps::max_fallback_scan_bytes_per_rule = 4 096` — and with it armed the same call answers:
//! fixture has 2 retained positions, so the scan charges probe 2 + fold 2 = 4 steps, well inside
//! arm's `budget = 64`, and `covered_from = 0 = oldest_retained` licenses `covers`' older-edge arm,
//! so warm returns the `Deny` the retained store supports. Measured (same fixture
//! shape, 4 096-position store, 200 distinct keys, directory disarmed): **200 / 200 answered**, 184
//! scans, 73 600 probes and 73 600 folds, `cold_replay_events = 0`, reserve 404 B per keyed rule.
//! The two refusal arms below therefore pin `max_fallback_scan_bytes_per_rule: 0` explicitly — they
//! are the *disarmed-posture* law and keep all their teeth there. The armed-posture law (warm must
//! reach cold's verdict class and witness for a key the table cannot hold) is gate **G55**.

use jtl0::admit::{load, Caps, Mode, Policy, RefusalKind, Rule};
use jtl0::eval::{decide, Monitor, UncertifiedWhy, Verdict};
use jtl0::guard::{g_cmp, g_field, g_key_field, g_lit, g_not, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, Value};

fn schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind("ev", &[("who", Sort::Int), ("where", Sort::Int), ("n", Sort::Int)])
        .expect("kind");
    s.add_kind("other", &[("who", Sort::Int), ("n", Sort::Int)]).expect("kind");
    s
}

/// One partitioned rule, narrow window so the *key* cap is what binds.
fn policy_window(window: usize) -> Policy {
    let mut p = Policy::new(schema());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("one_hot", Mode::Forbid, pattern::past(1, window, hot))
            .on_kind(0)
            .partitioned(&["who", "where"], &[]),
    );
    // An unpartitioned rule, to prove a refused key (or a refused rule) never degrades
    // the rest of the policy.
    p.add_rule(Rule::new("whole_store_hot", Mode::Forbid, pattern::past(1, 4, hot)).on_kind(0));
    p
}

fn ev(who: i64, where_: i64, n: i64) -> Event {
    Event::new(0, vec![Value::Int(who), Value::Int(where_), Value::Int(n)])
}

#[test]
fn a_key_beyond_the_cap_is_uncertified_and_says_which_number_binds() {
    //  moved this arm onto the disarmed side of the eligibility line.** A keyed rule with
    // bounded per-key carrier and exact routing is now ANSWERED past the cap from its per-key state
    // directory (gate G54 owns that side and pins it against a cold replay). This arm's subject is
    // the cap-as-refusal, so it pins the posture where that law still rules
    // `max_key_state_bytes_per_rule = 0` disarms the directory, byte-for-byte the earlier path.
    let caps = Caps {
        max_keys_per_rule: 2,
        max_key_state_bytes_per_rule: 0,
        // both per-key answer tiers disarmed — this arm pins the posture where the refusal is
        // the designed answer. Armed, the fallback tier answers (header above, gate G55).
        max_fallback_scan_bytes_per_rule: 0,
        ..Caps::default()
    };
    let out = load(&policy_window(4), &caps, 64);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;

    let mut st = Store::new(64);
    for (w, wh) in [(0, 0), (0, 1), (0, 2)] {
        st.append(&schema(), &ev(w, wh, 1)).expect("append");
        st.append(&schema(), &ev(w, wh, 0)).expect("append");
    }
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);

    // Keys 1 and 2 fit.
    assert!(!mon.decide(&l, &st, "one_hot", &ev(0, 0, 0), 64, &mut rep).is_uncertified());
    assert!(!mon.decide(&l, &st, "one_hot", &ev(0, 1, 0), 64, &mut rep).is_uncertified());
    assert_eq!(mon.keys_live(), 2);

    // Key 3 does not: refused, with the numbers.
    let v = mon.decide(&l, &st, "one_hot", &ev(0, 2, 0), 64, &mut rep);
    let Verdict::Uncertified(u) = &v else {
        panic!("a key beyond the cap must be Uncertified, never a verdict; got {v}");
    };
    assert_eq!(u.why, UncertifiedWhy::KeyCapExceeded);
    assert!(u.measured.contains("keys_live = 2"), "measured: {}", u.measured);
    assert!(u.cap.contains("MAX_KEYS_PER_RULE = 2"), "cap: {}", u.cap);
    assert!(u.note.contains("evicted"), "note: {}", u.note);
    assert_eq!(rep.uncertified_key_cap, 1);
    assert_eq!(rep.keys_over_cap, 1);
    assert!(mon.key_table_bytes() > 0);

    // Asking again is not "now allowed": the refusal is sticky, not a one-off. The key
    // counter counts keys refused (1), the uncertainty counter counts decisions refused (2)
    // they are different axes and both must be published.
    let again = mon.decide(&l, &st, "one_hot", &ev(0, 2, 0), 64, &mut rep);
    assert!(again.is_uncertified(), "a refused key became answerable: {again}");
    assert_eq!(rep.keys_over_cap, 1, "keys refused, not decisions refused");
    assert_eq!(rep.uncertified_key_cap, 2);
    // The resident keys keep answering, and the unpartitioned rule is untouched.
    let ok = mon.decide(&l, &st, "one_hot", &ev(0, 0, 0), 64, &mut rep);
    assert!(ok.is_deny(), "a resident key degraded: {ok}");
    let other = mon.decide(&l, &st, "whole_store_hot", &ev(0, 0, 0), 64, &mut rep);
    assert!(other.is_deny(), "the unpartitioned rule degraded: {other}");
    println!(
        "G24 runtime cap: keys_live = {}, keys_over_cap = {}, key_table_bytes = {}",
        mon.keys_live(),
        rep.keys_over_cap,
        mon.key_table_bytes()
    );
}

#[test]
fn the_cold_path_answers_a_key_the_warm_table_refused_because_it_caches_nothing() {
    // Same cap, same trace: the cold arm has no key table, so it answers by replaying
    // that key's history under the meter. The two paths disagreeing here is the designed
    // difference (resident keys vs claims), not a defect.
    // ** same reason as arm 1 — the cold-vs-warm contrast this arm draws exists on
    // disarmed side; with the directory armed, the warm path answers this key too (G54).
    let caps = Caps {
        max_keys_per_rule: 1,
        max_key_state_bytes_per_rule: 0,
        // the cold / warm asymmetry this arm documents exists only with the fallback disarmed.
        max_fallback_scan_bytes_per_rule: 0,
        ..Caps::default()
    };
    let out = load(&policy_window(4), &caps, 64);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let mut st = Store::new(64);
    st.append(&schema(), &ev(0, 0, 1)).expect("append");
    st.append(&schema(), &ev(0, 1, 1)).expect("append");
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    mon.decide(&l, &st, "one_hot", &ev(0, 0, 0), 64, &mut rep);
    let warm = mon.decide(&l, &st, "one_hot", &ev(0, 1, 0), 64, &mut rep);
    match &warm {
        Verdict::Uncertified(u) => assert_eq!(u.why, UncertifiedWhy::KeyCapExceeded),
        other => panic!("warm must refuse the second key, got {other}"),
    }

    let cold = decide(l.rule("one_hot").unwrap(), &l, &st, &ev(0, 1, 0), 10_000, &mut rep);
    assert!(cold.is_deny(), "the cold arm caches no keys, so it must answer: {cold}");
    // the cold replay may STOP at the witness that settles a monotone tail, so it no longer
    // owes the whole retained store — it owes the events from that witness forward. The full-read
    // law still binds where the verdict is an ABSENCE, so the control below asks for a key
    // store never fed and requires the whole store to be read before the absence may be claimed.
    assert!(
        rep.cold_replay_events >= 1,
        "cold replay read nothing at all: {}",
        rep.cold_replay_events
    );
    let before_absent = rep.cold_replay_events;
    let absent = decide(l.rule("one_hot").unwrap(), &l, &st, &ev(0, 9, 0), 10_000, &mut rep);
    assert!(!absent.is_deny(), "a key the store never fed must not be denied: {absent}");
    assert!(
        rep.cold_replay_events - before_absent >= st.entries().len() as u64,
        "G24 RED: an ABSENCE verdict was claimed after reading {} events from a {}-event store;          absence needs the whole retained store, only a proved witness may stop early",
        rep.cold_replay_events - before_absent,
        st.entries().len()
    );
    println!("G24 cap: warm = {warm}, cold = {cold} (no cache, so no cap)");
}

#[test]
fn the_key_factor_is_charged_at_load_not_discovered_at_decide() {
    //  moved this fixture, and the gate moved with it.** `past[1..1024]` partitioned used
    // mean one 1 024-slot ring per key: 16 x 1 040 B, far past `MAX_STATE_BYTES_PER_RULE`, and
    // loader said so with both numbers. With the aggregate carrier (`pattern::StateRepr::Threshold`,
    // gate G38) the same rule costs 60 B / key, so it now **admits** — that is the change, not
    // hole. The refusal arm therefore runs the declared earlier shape (`Caps::window_repr = Ring`),
    // which is the same arithmetic with the old representation: the point of the gate is that
    // key factor is charged **at load**, whatever the per-key number turns out to be.
    let caps = Caps {
        window_repr: jtl0::pattern::WindowRepr::Ring,
        ..Caps::default()
    };
    let out = load(&policy_window(1024), &caps, 4096);
    assert_eq!(out.refusals.len(), 1, "payloads: {:?}", out.refusals);
    let r = &out.refusals[0];
    assert_eq!(r.kind, RefusalKind::TooManyKeys);
    assert_eq!(r.rule_id, "one_hot");
    assert!(r.measured.starts_with("keys=16 x per-key state "), "measured: {}", r.measured);
    assert!(r.cap.contains("MAX_KEYS_PER_RULE = 16"), "cap: {}", r.cap);
    assert!(!r.note.is_empty() && !r.cap.is_empty());
    // A rewrite is only printed if it would load (`suggestions_withheld` otherwise).
    assert!(
        r.candidate_rewrites.iter().any(|s| s.contains("MAX_KEYS_PER_RULE")),
        "no key-cap rewrite offered: {:?}",
        r.candidate_rewrites
    );
    // The other rule of the policy is untouched: refusing one rule never degrades another.
    assert_eq!(out.loaded.rules.len(), 1);
    assert_eq!(out.loaded.rule("whole_store_hot").map(|r| r.id.as_str()), Some("whole_store_hot"));
    println!("G24 load-time refusal (WindowRepr::Ring, the ring-only shape): {r}");

    // ---- arm: the same rule, the shipping representation, charged and admitted ----
    let out = load(&policy_window(1024), &Caps::default(), 4096);
    assert!(out.accepted(), "the aggregate carrier must fit: {:?}", out.refusals);
    let per_key = out.loaded.rules[0].partition.as_ref().expect("partitioned").per_key_reserve;
    assert!(
        per_key <= 64,
        "G24 RED: a keyed `past[1..1024]` still costs {per_key} B/key — the aggregate \n         carrier did not engage"
    );
    println!(
        "G24 ring-vs-aggregate arm: `past[1..1024]` per key = {per_key} B (window 1024, threshold ring 1 slot), \n         16 keys = {} B, predicted {} == measured {}",
        out.loaded.rules[0].state_reserve,
        out.report.state_bytes_predicted,
        out.report.state_bytes_measured
    );
    assert_eq!(out.report.state_bytes_predicted, out.report.state_bytes_measured);
}

#[test]
fn partition_scope_and_arity_mistakes_are_load_refusals_with_payloads() {
    let mut p = Policy::new(schema());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    let keyed = p.add_guard(
        "mine",
        g_cmp(g_field("who"), CmpOp::Eq, g_key_field("who")),
    );
    // 1. three key coordinates: refused with the split hint.
    p.add_rule(
        Rule::new("three_keys", Mode::Forbid, pattern::past(1, 4, hot))
            .on_kind(0)
            .partitioned(&["who", "where", "n"], &[]),
    );
    // 2. no candidate kind: the key cannot be pinned.
    p.add_rule(
        Rule::new("no_kind", Mode::Forbid, pattern::past(1, 4, hot))
            .partitioned(&["who"], &[]),
    );
    // 3. feed coordinate that is not a key coordinate.
    p.add_rule(
        Rule::new("bad_feed", Mode::Forbid, pattern::past(1, 4, hot))
            .on_kind(0)
            .partitioned(&["who"], &["where"]),
    );
    // 4. a `key.<field>` atom in an unpartitioned rule.
    p.add_rule(Rule::new("keyless", Mode::Forbid, pattern::past(1, 4, keyed)).on_kind(0));
    // 5. a `key.<field>` atom naming a field that is not one of this rule's coordinates.
    p.add_rule(
        Rule::new("wrong_key", Mode::Forbid, pattern::past(1, 4, keyed))
            .on_kind(0)
            .partitioned(&["n"], &[]),
    );
    // 6. a key field the candidate kind does not declare.
    p.add_rule(
        Rule::new("no_such_field", Mode::Forbid, pattern::past(1, 4, hot))
            .on_kind(1)
            .partitioned(&["where"], &[]),
    );
    let out = load(&p, &Caps::default(), 64);
    let kinds: Vec<RefusalKind> = out.refusals.iter().map(|r| r.kind).collect();
    assert_eq!(
        kinds,
        vec![
            RefusalKind::PartitionArity,
            RefusalKind::PartitionScope,
            RefusalKind::PartitionScope,
            RefusalKind::KeyRefScope,
            RefusalKind::KeyRefScope,
            RefusalKind::PartitionScope,
        ],
        "payloads: {:?}",
        out.refusals
    );
    for r in &out.refusals {
        assert!(!r.measured.is_empty() && !r.cap.is_empty() && !r.note.is_empty(), "{r}");
    }
    // The arity refusal names the arity and the way out (the design doc's split hint).
    let arity = &out.refusals[0];
    assert!(arity.measured.contains("partition keys = 3"), "{}", arity.measured);
    assert!(arity.cap.contains("MAX_PARTITION_ARITY = 2"), "{}", arity.cap);
    assert!(arity.note.contains("coarser"), "{}", arity.note);
    // The `key.`-scoped refusals say what a `key.` atom may name, and never answer as
    // silently-false atom.
    for r in out.refusals.iter().filter(|r| r.kind == RefusalKind::KeyRefScope) {
        assert!(r.cap.contains("key"), "{r}");
        assert!(r.measured.contains("key."), "{r}");
    }
    assert!(out.loaded.rules.is_empty(), "a refused rule must not load: {:?}", out.loaded.rules);
}

#[test]
fn a_keyed_guard_that_is_not_a_key_of_the_rule_never_reaches_a_carrier() {
    // The runtime side of the same rule: `key.<field>` resolves at load to a coordinate
    // slot, so the commit path cannot be handed a guard that reads a coordinate the key
    // does not have. Assert the load refusal *and* that no carrier was built for it.
    let mut p = Policy::new(schema());
    // `who` is declared on every kind (the L4 side condition), but this rule keys on `n`.
    let mixed = p.add_guard(
        "mixed",
        g_not(g_cmp(g_field("who"), CmpOp::Eq, g_key_field("who"))),
    );
    p.add_rule(
        Rule::new("half_keyed", Mode::Forbid, pattern::past(1, 4, mixed))
            .on_kind(0)
            .partitioned(&["n"], &["n"]),
    );
    let out = load(&p, &Caps::default(), 64);
    assert_eq!(out.refusals.len(), 1);
    assert_eq!(out.refusals[0].kind, RefusalKind::KeyRefScope);
    assert!(out.refusals[0].measured.contains("key.who"), "{}", out.refusals[0].measured);
    assert!(out.refusals[0].cap.contains("key coordinates"), "{}", out.refusals[0].cap);
    assert!(out.loaded.rules.is_empty());
}
