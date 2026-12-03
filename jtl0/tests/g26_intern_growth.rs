// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G26 — candidate-value interning must be bounded and published: green by
//! default; red under `--features fault-intern-uncapped`).**
//!
//! The defect this gate owns: 50 000 decisions over unique 256-byte principal / resource
//! ids, with **empty history**, leaving **39 MiB** resident after the policy is dropped
//! (39.78–40.86 MiB when re-measured).
//!
//! `value::TextIntern` once had exactly that shape: uncapped, unpublished, and `intern`
//! could not fail. The statement of this gate used to keep its claim in an `#[ignore]`d
//! red arm; the cap now ships (the ruling is in `src/value.rs`), so the claim is asserted
//! **by default**, and the red half moved to a `default = []`
//! mutation control — the same shape every other gate uses
//!
//! ```text
//! cargo test --test g26_intern_growth # green
//! cargo test --test g26_intern_growth --features fault-intern-uncapped # RED: restored
//! ```
//!
//! The wall-clock / memory arms of the same claim are `examples/intern_growth_churn.rs` +
//! `tools/intern-growth-churn-run.sh` (RSS is machine-dependent, so it never runs inside `cargo test`
//! the gate G17 rule). That runner's transcript carries the before / after RSS pair.

use jtl0::admit::{load, Caps, Mode, Policy, Rule};
use jtl0::eval::{Monitor, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, Symbol, TextIntern, Value};

/// The corpus' id width: 256 ASCII bytes per principal and resource (the churn shape).
const ID_BYTES: usize = 256;

fn big_id(i: usize) -> String {
    let head = format!("{i}|");
    let mut s = head.clone();
    s.extend((0..ID_BYTES - head.len()).map(|_| '0'));
    s
}

fn policy(intern: &mut TextIntern) -> Policy {
    let mut schema = Schema::new();
    schema
        .add_kind("lock", &[("p", Sort::Text), ("a", Sort::Text), ("r", Sort::Text)])
        .expect("kind"); // panic-ok: test fixture, a constant schema
    let mut p = Policy::new(schema);
    let v0 = intern
        .intern("v0")
        .expect("one policy literal fits any published pool cap"); // panic-ok: fixture, one literal, caps are >= 0-entry only under a deliberate cap-0 run
    let g = p.add_guard("g0", g_cmp(g_field("r"), CmpOp::Eq, g_lit(Value::Text(v0))));
    p.add_rule(
        Rule::new("r0", Mode::Forbid, pattern::seq(pattern::test(g), pattern::test(g))).on_kind(0),
    );
    p
}

fn caps() -> Caps {
    Caps {
        max_rules: 8,
        max_pattern_nodes: 64,
        max_depth: 32,
        max_state_bytes_per_rule: 4096,
        max_state_bytes_total: 131_072,
        max_guard_atoms_per_rule: 8,
        max_window: 1024,
        max_horizon: 4096,
        max_keys_per_rule: 16,
        ..Caps::default()
    }
}

/// The caps for the two **attribution** arms (1 and 2), which deliberately pre-intern 5 000
/// × 256-byte values *before* the measured decisions: their claim is about the decision path
/// retaining nothing, so the pool cap must not be what stops them. It is still a published
/// cap (16 MiB), not an uncapped table — under the default cap these same arms would be
/// measuring the bypass path, which is arm 3's question.
fn attribution_caps() -> Caps {
    Caps {
        max_intern_entries: 8192,
        max_intern_bytes: 1 << 23,
        ..caps()
    }
}

/// `Symbol`'s fields are private now: a hand-built id is exactly the cross-table alias
/// the finding measures, so every text value here comes out of a pool. The middle field is not read by
/// any guard or key in these arms, so it reuses an already-minted symbol rather than costing the pool
/// an entry the counters below are pinned against.
fn cand(p: Symbol, r: Symbol) -> Event {
    Event::new(
        0,
        vec![
            Value::Text(p),
            Value::Text(p),
            Value::Text(r),
        ],
    )
}

/// Print the published counters, and return them for the assertions below.
fn published(intern: &TextIntern, rep: &mut Report) -> Report {
    intern.publish(rep);
    println!(
        "G26 counters: intern_entries={} intern_bytes={} B intern_evictions={} intern_bypasses={} \
         | caps: max_intern_entries={} max_intern_bytes={} B | pool closed={}",
        rep.intern_entries,
        rep.intern_bytes,
        rep.intern_evictions,
        rep.intern_bypasses,
        intern.max_entries(),
        intern.max_bytes(),
        intern.is_closed(),
    );
    rep.clone()
}

/// 1. The original attribution control, still true and still load-bearing: with the values
/// **already** interned, 5 000 unique-value decisions over an empty history grow no pool, no
/// carrier, and no store. The kernel itself retains nothing per candidate value — which is
/// why the red arm below is about the *pool*, not about `decide`.
#[test]
fn g26_the_decision_path_itself_retains_nothing_per_candidate_value() {
    let n = 5_000usize;
    let c = attribution_caps();
    let mut intern = TextIntern::with_caps(&c);
    let pol = policy(&mut intern);
    let out = load(&pol, &c, 4096);
    assert!(out.accepted(), "{:?}", out.refusals); // panic-ok: fixture policy
    let held_at_load = out.report.state_bytes_measured;
    let loaded = out.loaded;
    let store = Store::new(4096);

    let syms: Vec<_> = (0..n).map(|i| intern.intern(&big_id(i)).expect("pre-interned fixture")).collect();
    let table_before = intern.len();
    let bytes_before = intern.bytes();

    let mut mon = Monitor::new(&loaded);
    let mut rep = Report::new();
    mon.commit(&loaded, &store, &mut rep);
    let held = rep.state_bytes_held;
    assert_eq!(held, held_at_load, "loader's bytes == engine's bytes (gate G20)");
    let mut answered = 0usize;
    for s in &syms {
        match mon.decide(&loaded, &store, "r0", &cand(*s, *s), 100_000, &mut rep) {
            Verdict::Allow | Verdict::Deny(_) => answered += 1,
            Verdict::Uncertified(u) => panic!("uncertified: {:?} {}", u.why, u.note), // panic-ok: test assertion
        }
    }
    assert_eq!(answered, n, "every unique-value decision must be answered");
    assert_eq!(intern.len(), table_before, "5 000 decisions must add nothing to the pool");
    assert_eq!(intern.bytes(), bytes_before);
    assert_eq!(store.len(), 0, "no decision may append");
    mon.commit(&loaded, &store, &mut rep);
    assert_eq!(
        rep.state_bytes_held, held,
        "5 000 unique-value decisions must not change the held carrier size"
    );
}

/// 2. No candidate-keyed cache either (the cache axis): the same rule charged
/// **same** steps for the 1st and the 5 000th distinct value.
#[test]
fn g26_per_decision_work_does_not_depend_on_the_number_of_distinct_candidate_values() {
    let c = attribution_caps();
    let mut intern = TextIntern::with_caps(&c);
    let pol = policy(&mut intern);
    let out = load(&pol, &c, 4096);
    assert!(out.accepted(), "{:?}", out.refusals); // panic-ok: fixture policy
    let loaded = out.loaded;
    let store = Store::new(4096);
    let syms: Vec<_> = (0..5_000).map(|i| intern.intern(&big_id(i)).expect("pre-interned fixture")).collect();

    let mut mon = Monitor::new(&loaded);
    let mut rep = Report::new();
    let mut steps = Vec::new();
    for s in &syms {
        let before = rep.decision_steps;
        mon.decide(&loaded, &store, "r0", &cand(*s, *s), 100_000, &mut rep);
        steps.push(rep.decision_steps - before);
    }
    let first = steps[0];
    assert!(first > 0, "a decision must charge work (gate G20)");
    assert_eq!(
        steps.iter().copied().min(),
        steps.iter().copied().max(),
        "per-decision steps varied with the candidate value: {} distinct values, min {:?} max {:?}",
        syms.len(),
        steps.iter().copied().min(),
        steps.iter().copied().max(),
    );
}

/// 3. **The claim, asserted by default (this was the `#[ignore]`d red arm):** 20 000
/// unique candidate values, interned *per decision* exactly as the churn repro does, must
/// be bounded by a published cap and must show up in `Report`.
/// Under `--features fault-intern-uncapped` this reddens with the numbers
/// (`20000 unique candidate values retained 5 280 010 B of text table (cap 1 048 576 B)`
/// becomes the same shape at the new byte accounting).
#[test]
fn g26_unique_candidate_values_are_bounded_by_a_published_cap() {
    let n = 20_000usize;
    let c = caps();
    let mut intern = TextIntern::with_caps(&c);
    let pol = policy(&mut intern);
    let out = load(&pol, &c, 4096);
    assert!(out.accepted(), "{:?}", out.refusals); // panic-ok: fixture policy
    let report_caps = out.report;
    let loaded = out.loaded;
    let store = Store::new(4096);
    let mut mon = Monitor::new(&loaded);
    let mut rep = Report::new();
    for i in 0..n {
        // The candidate path, not the authoring path: this is what a caller that churns
        // principal ids actually does.
        let v = intern.candidate(&big_id(i));
        let e = Event::new(0, vec![v.clone(), v.clone(), v]);
        mon.decide(&loaded, &store, "r0", &e, 100_000, &mut rep);
    }
    let pubd = published(&intern, &mut rep);

    assert_eq!(
        pubd.intern_entries,
        intern.len() as u64,
        "the published entry count must equal the live pool"
    );
    assert_eq!(
        pubd.intern_bytes,
        intern.bytes() as u64,
        "the published byte count must equal the live pool"
    );
    assert!(
        pubd.intern_entries as usize <= c.max_intern_entries,
        "G26 RED: {n} unique candidate values left {} pool entries (cap {})",
        pubd.intern_entries,
        c.max_intern_entries,
    );
    assert!(
        pubd.intern_bytes as usize <= c.max_intern_bytes,
        "G26 RED: {n} unique candidate values retained {} B of intern pool (cap {} B)",
        pubd.intern_bytes,
        c.max_intern_bytes,
    );
    // The bound is not achieved by answering nothing: every churned value still got
    // verdict (asserted by `answered` in arm 4; here the counters are the claim).
    assert!(rep.decision_steps > 0, "the decisions charged no work: nothing was decided");
    assert!(
        pubd.intern_bypasses >= (n - c.max_intern_entries) as u64,
        "the slow path must be counted: {} bypasses for {n} churned values, cap {}",
        pubd.intern_bypasses,
        c.max_intern_entries,
    );
    // The ruling says the pool never evicts; publishing a zero that is structural is what
    // makes a future eviction policy fail this gate instead of slipping past it.
    assert_eq!(pubd.intern_evictions, 0, "the pool evicted: the published ruling is that the pool never evicts");
    // The caps themselves are in the load report, so "bounded" is checkable from a report.
    assert_eq!(report_caps.max_intern_entries, c.max_intern_entries);
    assert_eq!(report_caps.max_intern_bytes, c.max_intern_bytes);
}

/// 4. **The 50 000-value churn arm, counter half** (the corpus' exact parameter count). The
/// RSS half of this claim lives in `examples/intern_growth_churn.rs`, because RSS is machine state
/// and `cargo test` must not read it. Red under `fault-intern-uncapped`.
#[test]
fn g26_churn_over_50000_unique_values_keeps_the_pool_at_its_cap() {
    let n = 50_000usize;
    let c = caps();
    let mut intern = TextIntern::with_caps(&c);
    let pol = policy(&mut intern);
    let out = load(&pol, &c, 4096);
    assert!(out.accepted(), "{:?}", out.refusals); // panic-ok: fixture policy
    let loaded = out.loaded;
    let store = Store::new(4096);
    let mut mon = Monitor::new(&loaded);
    let mut rep = Report::new();
    let mut answered = 0usize;
    for i in 0..n {
        let v = intern.candidate(&big_id(i));
        let e = Event::new(0, vec![v.clone(), v.clone(), v]);
        match mon.decide(&loaded, &store, "r0", &e, 100_000, &mut rep) {
            Verdict::Allow | Verdict::Deny(_) => answered += 1,
            Verdict::Uncertified(u) => panic!("uncertified: {:?} {}", u.why, u.note), // panic-ok: test assertion
        }
    }
    assert_eq!(answered, n, "the cap may not cost an answer");
    let pubd = published(&intern, &mut rep);
    assert!(pubd.intern_entries as usize <= c.max_intern_entries);
    assert!(pubd.intern_bytes as usize <= c.max_intern_bytes);
    assert_eq!(
        pubd.intern_entries as usize + pubd.intern_bypasses as usize,
        n + 1,
        "every distinct value is either resident or bypassed, exactly once \
         ({} resident + {} bypassed for {n} values + the policy literal)",
        pubd.intern_entries,
        pubd.intern_bypasses,
    );
    assert_eq!(
        pubd.intern_evictions, 0,
        "eviction is not the mechanism this gate pins; if this moves, so must the published ruling"
    );
}

/// 5. The exclusion is explicit, not silent: pool bytes are **not** part
/// `state_bytes_measured/held/predicted` (the report doc says why), so the G3 / G20 identity
/// for what *is* included must still hold exactly while the pool churns.
#[test]
fn g26_pool_growth_does_not_disturb_the_state_bytes_identity() {
    let c = caps();
    let mut intern = TextIntern::with_caps(&c);
    let pol = policy(&mut intern);
    let out = load(&pol, &c, 4096);
    assert!(out.accepted(), "{:?}", out.refusals); // panic-ok: fixture policy
    let at_load = out.report;
    let loaded = out.loaded;
    let store = Store::new(4096);
    let mut mon = Monitor::new(&loaded);
    let mut rep = Report::new();
    mon.commit(&loaded, &store, &mut rep);
    for i in 0..5_000 {
        let v = intern.candidate(&big_id(i));
        let e = Event::new(0, vec![v.clone(), v.clone(), v]);
        mon.decide(&loaded, &store, "r0", &e, 100_000, &mut rep);
    }
    mon.commit(&loaded, &store, &mut rep);
    let pubd = published(&intern, &mut rep);
    assert_eq!(
        at_load.state_bytes_predicted, at_load.state_bytes_measured,
        "G3's equality must survive the intern cap"
    );
    assert_eq!(
        at_load.state_bytes_measured, rep.state_bytes_held,
        "G20's equality must survive the intern cap"
    );
    assert!(
        pubd.intern_bytes > 0,
        "the pool has its own counters; if they read zero the exclusion is silence, not a ruling"
    );
}

/// 6. The refusal half of the ruling: an un-interned value may be **compared** but never
/// stored, and never used as a partition key. Both come back as a named refusal, never as
/// degraded answer (the `KeyRefScope` under-deny class gate G24 refuses).
#[test]
fn g26_an_uninterned_value_may_not_enter_a_store_or_a_key_space() {
    let c = caps();
    let mut intern = TextIntern::with_limits(1, 1 << 20);
    let first = intern.candidate("a");
    let second = intern.candidate("b"); // pool is at its 1-entry cap: this one bypasses
    assert!(matches!(first, Value::Text(_)), "the first value gets an identity");
    assert!(
        matches!(second, Value::UninternedText(_)),
        "the second value at cap must bypass, not reuse an identity: {second:?}"
    );
    assert_ne!(first, second, "two spellings are two values");

    // (a) Control: an unpartitioned `Store` may retain the value. It is exact, and
    // bypass proves no `Symbol` for that spelling exists (the pool is closed, so none can
    // appear later), which is what makes the cross-variant inequality sound.
    let mut schema = Schema::new();
    schema
        .add_kind("k", &[("f", Sort::Text)])
        .expect("kind"); // panic-ok: fixture schema
    let ev = Event::new(0, vec![second.clone()]);
    schema
        .check_event(&ev)
        .expect("an un-interned text is still a well-formed Text value"); // panic-ok: fixture control
    let mut st = Store::new(8);
    st.append(&schema, &ev).expect("a Store may retain it"); // panic-ok: fixture control

    // (b) A partition **key** may not: warm and cold `decide` refuse with their own reason
    // class, and a committed event whose feed tuple carries one makes the key table sticky
    // rather than answer from a carrier that missed events (the under-deny class G24 refuses).
    let mut p = Policy::new(kschema());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("kh", Mode::Forbid, pattern::past(1, 4, hot))
            .on_kind(0)
            .partitioned(&["who"], &["who"]),
    );
    let kc = Caps { max_keys_per_rule: 4, ..Caps::default() };
    let out = load(&p, &kc, 64);
    assert!(out.accepted(), "{:?}", out.refusals); // panic-ok: fixture policy
    let loaded = out.loaded;
    let mut store = Store::new(64);
    for n in [1, 0] {
        store
            // The pool's own interned identity (`first`), not a hand-built id: `Symbol(1)` here
            // was an id this pool never minted, which is the shape the text-identity fix closed the door on.
            .append(&kschema(), &Event::new(0, vec![first.clone(), Value::Int(n)]))
            .expect("append"); // panic-ok: fixture event, interned identity
    }
    let mut mon = Monitor::new(&loaded);
    let mut rep = Report::new();
    mon.commit(&loaded, &store, &mut rep);
    let bypassed = bypass(&mut intern, "zz");
    let cand_event = Event::new(0, vec![bypassed, Value::Int(1)]);
    let warm = mon.decide(&loaded, &store, "kh", &cand_event, 4096, &mut rep);
    let cold = jtl0::eval::decide(
        loaded.rule("kh").expect("rule"), // panic-ok: fixture rule id, survives load
        &loaded,
        &store,
        &cand_event,
        4096,
        &mut rep,
    );
    for (tag, v) in [("warm", &warm), ("cold", &cold)] {
        match v {
            Verdict::Uncertified(u) => assert_eq!(
                u.why,
                jtl0::eval::UncertifiedWhy::ValueNotInterned,
                "{tag}: the refusal class must name the cause, not blame the key cap: {u:?}"
            ),
            other => panic!("{tag}: an un-interned key coordinate must be refused, got {other}"),
        }
    }
    assert_eq!(rep.uncertified_value_not_interned, 2, "both arms must count the refusal");
    println!("G26 key refusal: {warm}");

    // (c) the commit side: feeding a key space with an un-interned value is refused
    // counted, and the table then refuses instead of answering from a carrier that missed it.
    let feed_bad = bypass(&mut intern, "feed-bad");
    store
        .append(&kschema(), &Event::new(0, vec![feed_bad, Value::Int(1)]))
        .expect("the Store accepts the value"); // panic-ok: fixture event
    mon.commit(&loaded, &store, &mut rep);
    let after = mon.decide(&loaded, &store, "kh", &Event::new(0, vec![first.clone(), Value::Int(1)]), 4096, &mut rep);
    match &after {
        Verdict::Uncertified(u) => assert_eq!(u.why, jtl0::eval::UncertifiedWhy::ValueNotInterned, "sticky table: {u:?}"),
        other => panic!("a table that refused a feed must refuse, not answer {other}"),
    }
    println!(
        "G26 sticky table: intern_refused_feeds={} uncertified_value_not_interned={}",
        rep.intern_refused_feeds, rep.uncertified_value_not_interned
    );
    assert_eq!(rep.intern_refused_feeds, 1, "the refused feed must be counted");
    assert_eq!(rep.uncertified_value_not_interned, 3, "and the refusal it causes must be counted");
}

fn kschema() -> Schema {
    let mut s = Schema::new();
    s.add_kind("ev", &[("who", Sort::Text), ("n", Sort::Int)])
        .expect("kind"); // panic-ok: fixture schema
    s
}

/// Builds an un-interned text value *through* the pool (the pool is already at its cap, so
/// this is the bypass path — a `Value::UninternedText` cannot be fabricated, by design).
fn bypass(intern: &mut TextIntern, text: &str) -> Value {
    let v = intern.candidate(text);
    assert!(
        matches!(v, Value::UninternedText(_)),
        "fixture: the pool must already be at its cap for this to be the bypass path"
    );
    v
}
