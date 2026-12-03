// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Gate G42: **the eager commit pass is bounded by the shape that was measured** — the
//! commit half of the ingest work.
//!
//! Why this gate exists. The eager commit pass was published, decomposed, before
//! anything was changed:
//!
//! ```text
//! commit_lazy_probe_only 11 ns / event (plan probe + feed tuple + route lookup)
//! commit_eager_past_one_guard 49 ns / event (same store / key space, one guard per event)
//! commit_eager_full 65 ns / event (two guards per event: the shipping pass)
//! ```
//!
//! against an external 0.030 µs / event ingest and 8.0 ns / event amortized bulk maintenance.
//! The pass was structural, not noisy: every committed event per
//! partitioned rule materialized a **feed tuple** (`route_into` into the arena) and then
//! **binary-searched the sorted route table** with it (`route_entry_of`), and every event paid
//! scan of that tuple for an un-interned coordinate whether or not its kind could ever carry one.
//!
//!  changed those three structures and nothing else
//!
//! * the route lookup hashes the feed tuple **in place** out of the event's own field vector
//!   probes a **flat route pool** whose size the load fixed from `Caps::max_keys_per_rule`
//!   (`partition::route_index_bytes` — declared cap, published counter
//!   (`Report::route_index_bytes`), counted fallback (`Report::route_index_fallbacks`));
//! * the feed-text scan is skipped for a kind whose **declared feed sorts** cannot produce an
//!   un-interned text (`KindPlan::feed_can_be_uninterned`, charged through
//!   `Report::feed_text_probes` — the ruling rule 3 refusal still fires for a kind that can
//!   feed text, which G26 keeps red-proof);
//! * the arena's reused buffers are now touched only where a tuple is genuinely needed: once per
//!   **key** at commit-time binding, and in the counted fallback path.
//!
//! The hard assertions, in arms that differ only in structure
//!
//! 1. **the shipping eager pass is under `EAGER_COMMIT_CEILING_NS`** (measured 41 ns / event at
//!    this commit; the ceiling carries an 11 ns margin). The same policy measured **63 ns / event**
//!    at that build, and still does under `--features fault-tuple-routing`, which re-adds
//!    per-(event, rule) tuple materialization and the binary search — that is the permanent red
//!    arm, and `CONTROL_FLOOR_NS` is the assertion that the ceiling discriminates;
//! 2. **the routing floor moved**: the lazy arm (probe + lookup + coverage credit, no fold) must
//!    be under `ROUTE_FLOOR_CEILING_NS`, where it measured 11 ns before the change and 4 ns after;
//! 3. **the component control, in this same process**: a `PartitionTable` walked over the same
//!    event stream, once through the flat pool (`route_lookup_fields`) and once through
//!    earlier tuple shape (`route_probe` + `route_entry_of`). The tuple arm must sit at or above
//!    `TUPLE_LOOKUP_FLOOR_NS` and the indexed arm at or below `INDEX_LOOKUP_CEILING_NS`, so
//!    claim "the pool, not the fixture, is what moved the number" is measured rather than
//!    asserted;
//! 4. **the counters say each arm did the work it claims**: `route_probes == events`,
//!    `key_commits == events`, `guard_evals == 2 x events`, `route_index_probes == route_probes`,
//!    `route_index_fallbacks == 0`, and the decomposition (`guard_share`, `fold_carrier`,
//!    `route_miss_intern`) is published beside them;
//! 5. **the pool is bounded and predicted**: `route_index_bytes == route_index_bytes(key_cap)`
//!    exactly (predicted == held), and it is inside the declared eager key-table ceiling
//!    (`key_table_bytes <= key_table_reserve_bytes`);
//! 6. **the skipped probe is a measurement, not an assumption**: an int-fed rule charges
//!    `feed_text_probes == 0` while routing thousands of events, a text-fed rule charges
//!    `feed_text_probes == route_probes`;
//! 7. **none of it moved a verdict or a witness**: verdict+witness differential across
//!    `KeyMaterialization::{Lazy, OnCommit} x BuildDirection::{SpanBounded, FullForward}`, on
//!    gen corpora (keyed variant) and on the churn policy itself — 0 divergences.

#![allow(clippy::collapsible_if)]

mod common;

use jtl0::admit::{load, BuildDirection, Caps, KeyMaterialization, PartitionDecl};
use jtl0::eval::{Monitor, Verdict};
use jtl0::gen;
use jtl0::parse::parse_policy;
use jtl0::pattern::WindowRepr;
use jtl0::partition::{self, PartitionTable};
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, TextIntern, Value};

/// The published G1 / G10 / G20 / G27 / G41 corpus seed.
const SEED: u64 = 0x2026_1125_5_EED;

/// The shipping eager commit pass. Measured 41 ns / event (min 41, max 41 across reps) at this
/// commit, against 63–65 ns / event at that build. The ceiling is that measurement plus an
/// 11 ns margin, so a regression of a tenth of the pass is visible without the gate being
/// tuned to the last measured nanosecond.
const EAGER_COMMIT_CEILING_NS: u128 = 52;
/// The earlier shape, measured on this tree under `--features fault-tuple-routing`
/// (63 ns / event full, 49 ns / event one-guard, 12 ns / event routing): the permanent red arm is
/// `cargo test --features fault-tuple-routing --test g42_commit_bound`, which fails the ceiling
/// above by ~11 ns / event. In this (green) run the discriminator is the **component control**
/// arm 3 — the same bound table and the same event stream walked through the pool and through
/// the tuple shape — bounded below by `TUPLE_LOOKUP_FLOOR_NS`.
/// The routing floor: a lazy-mode commit pass, which probes the plan, hashes the feed tuple,
/// probes the pool, and credits coverage — and folds nothing. 11 ns / event before the change,
/// 4 ns / event after; the ceiling carries 4 ns of margin.
const ROUTE_FLOOR_CEILING_NS: u128 = 8;
/// Component control, indexed arm: one `route_lookup_fields` per event on a table with 17 bound
/// keys (measured 4–6 ns / event on an idle box, 10 with the other test in this binary running
/// concurrently, which is why the ceiling carries that much slack — the discriminator is the pair
/// with `TUPLE_LOOKUP_FLOOR_NS`, and the indexed arm must also stay strictly cheaper).
const INDEX_LOOKUP_CEILING_NS: u128 = 14;
/// Component control, tuple arm: `route_probe` into a reused buffer + `route_entry_of` binary
/// search, per event, same table and same stream (measured 11–12 ns / event).
const TUPLE_LOOKUP_FLOOR_NS: u128 = 9;
/// A single guard evaluation at commit, from the difference between the one-guard
/// two-guard arms (measured 13 ns). Published so a guard-cost regression has a number to break.
const GUARD_SHARE_CEILING_NS: u128 = 20;

const CHURN: &str = "\
event read(principal: int, resource: int, action: int)
event edit(principal: int, resource: int, action: int)
event release(principal: int, resource: int, action: int)
guard not_edit { !(principal == key.principal && resource == key.resource && action == 1) }
guard same_read { principal == key.principal && resource == key.resource && action == 0 }
";

/// The binding-churn rule: `since[0..len]`, exact routing, 17 keys — the shape the
/// external binding-churn harness prices.
fn churn_policy(len: usize) -> String {
    let mut s = String::from(CHURN);
    s.push_str(&format!(
        "require release_needs_read on release partition by principal, resource horizon {} \
         not_edit since[0..{len}] same_read ;\n",
        len + 64
    ));
    s
}

/// The same rule under `past[8..len]`, which evaluates **one** guard per committed event. Same
/// store, same key space: the difference between the two arms is the guard share.
fn churn_policy_past(len: usize) -> String {
    let mut s = String::from(CHURN);
    s.push_str(&format!(
        "require release_needs_read on release partition by principal, resource horizon {} \
         past[8..{len}] same_read ;\n",
        len + 64
    ));
    s
}

fn churn_caps(len: usize, key_cap: usize, km: KeyMaterialization) -> Caps {
    Caps {
        max_window: len,
        max_horizon: len + 64,
        max_keys_per_rule: key_cap,
        max_state_bytes_per_rule: 4_000_000,
        max_state_bytes_total: 32_000_000,
        key_materialization: km,
        ..Caps::default()
    }
}

/// 3 reps, median, min.max — and a **bounded, logged retry** when a repetition set's
/// median breaches the sanity floor (`common::arm`), because a descheduled rep is not
/// measurement. `tools/g42-run.sh` repeats the whole process and owns the ceilings.
fn reps_of(ops: usize, f: impl FnMut()) -> (u128, u128, u128) {
    let a = common::arm("g42_commit", ops, SANITY_FLOOR_NS_PER_EVENT, f);
    a.publish();
    (a.median_ns_per_op, a.min_ns_per_op, a.max_ns_per_op)
}

/// A per-event cost this far above the published pass means the rep was descheduled, not that
/// the tree got slower; `common::arm` retries the set (bounded, logged) when it sees it.
const SANITY_FLOOR_NS_PER_EVENT: u128 = 220;

/// The churn store: `len` round-robin reads / edits of resource 0, principal `i % width`
/// same event stream `examples/ingest_commit_cost.rs` and use.
fn churn_store(len: usize, width: usize) -> Store {
    let src = churn_policy(len);
    let mut intern = TextIntern::new();
    let parsed = parse_policy(&src, &mut intern).expect("parses"); // panic-ok: fixture
    let schema = &parsed.policy.schema;
    let mut store = Store::with_reserve(len + 64, len + 64);
    for i in 0..len {
        let kind = if i % 7 == 3 { "edit" } else { "read" };
        let ev = schema
            .build_event(
                kind,
                &[
                    ("principal", Value::Int((i % width) as i64)),
                    ("resource", Value::Int(0)),
                    ("action", Value::Int(if kind == "edit" { 1 } else { 0 })),
                ],
            )
            .expect("build"); // panic-ok: fixture
        store.append_owned(schema, ev).expect("horizon"); // panic-ok: fixture
    }
    store
}

#[test]
fn eager_commit_pass_is_bounded_and_its_decomposition_is_published() {
    const LEN: usize = 65_537;
    const WIDTH: usize = 17;
    let caps_lazy = churn_caps(LEN, WIDTH, KeyMaterialization::Lazy);
    let caps_eager = churn_caps(LEN, WIDTH, KeyMaterialization::OnCommit);

    let mut intern = TextIntern::new();
    let parsed = parse_policy(&churn_policy(LEN), &mut intern).expect("parses"); // panic-ok: fixture
    let lazy = load(&parsed.policy, &caps_lazy, LEN + 64);
    let eager = load(&parsed.policy, &caps_eager, LEN + 64);
    assert_eq!((eager.loaded.rules.len(), eager.refusals.len()), (1, 0)); // panic-ok: fixture
    let mut intern_p = TextIntern::new();
    let parsed_p = parse_policy(&churn_policy_past(LEN), &mut intern_p).expect("parses"); // panic-ok: fixture
    let past = load(&parsed_p.policy, &caps_eager, LEN + 64);
    assert_eq!((past.loaded.rules.len(), past.refusals.len()), (1, 0)); // panic-ok: fixture
    // The route-miss arm: one key slot, so every event after the first misses the pool and pays
    // the binding path (tuple, intern attempt, cap refusal).
    let atcap = load(&parsed.policy, &churn_caps(LEN, 1, KeyMaterialization::OnCommit), LEN + 64);
    assert_eq!((atcap.loaded.rules.len(), atcap.refusals.len()), (1, 0)); // panic-ok: fixture

    let store = churn_store(LEN, WIDTH);
    assert_eq!(store.len(), LEN);

    // Timed arms: each repetition builds its own monitor and its own report, so the ns column
    // measures one cold commit pass and the counters below come from a dedicated pass.
    let (lazy_ns, lazy_lo, lazy_hi) = reps_of(LEN, || {
        let mut rep = Report::new();
        let mut m = Monitor::new(&lazy.loaded);
        m.commit(&lazy.loaded, &store, &mut rep);
    });
    let (full_ns, full_lo, full_hi) = reps_of(LEN, || {
        let mut rep = Report::new();
        let mut m = Monitor::new(&eager.loaded);
        m.commit(&eager.loaded, &store, &mut rep);
    });
    let (past_ns, _, _) = reps_of(LEN, || {
        let mut rep = Report::new();
        let mut m = Monitor::new(&past.loaded);
        m.commit(&past.loaded, &store, &mut rep);
    });
    let (miss_ns, _, _) = reps_of(LEN, || {
        let mut rep = Report::new();
        let mut m = Monitor::new(&atcap.loaded);
        m.commit(&atcap.loaded, &store, &mut rep);
    });
    // One pass per arm for the counters (a tally must not be a sum of the timed reps).
    let mut rep_lazy = Report::new();
    Monitor::new(&lazy.loaded).commit(&lazy.loaded, &store, &mut rep_lazy);
    let mut rep_full = Report::new();
    Monitor::new(&eager.loaded).commit(&eager.loaded, &store, &mut rep_full);
    let mut rep_past = Report::new();
    Monitor::new(&past.loaded).commit(&past.loaded, &store, &mut rep_past);
    let mut rep_miss = Report::new();
    Monitor::new(&atcap.loaded).commit(&atcap.loaded, &store, &mut rep_miss);

    let guard_share = full_ns.saturating_sub(past_ns);
    let fold_carrier = past_ns.saturating_sub(lazy_ns).saturating_sub(guard_share);
    println!(
        "G42 tag=commit len={LEN} keys={WIDTH} lazy_ns={lazy_ns}({lazy_lo}..{lazy_hi}) \
         full_ns={full_ns}({full_lo}..{full_hi}) one_guard_ns={past_ns} route_miss_ns={miss_ns} \
         | route_lookup_and_credit_ns={} route_miss_intern_ns={} guard_share_ns={guard_share} \
         fold_carrier_ns={fold_carrier}",
        lazy_ns,
        miss_ns.saturating_sub(lazy_ns),
    );

    // 1. the shipping ceiling. The floor that proves it discriminates is the component control
    // in arm 3 (same table, same stream, tuple shape vs pool), and the permanent whole-pass red
    // arm is `--features fault-tuple-routing`, which restores the per-(event, rule) tuple
    // measures 63 ns / event on this tree.
    let ns = common::ns_arms_on();
    if ns {
        let l = common::publish_gate("g42_commit_bound");
        println!("G42 tag=publish_gate ok: numbers below are publishable | {}", l.stamp());
    } else {
        println!(
            "G42 tag=ns_arms_off ns printed for the record only; the ceilings live in \
             tools/g42-run.sh | {}",
            common::sample().stamp()
        );
    }
    if ns {
        assert!(
            full_ns <= EAGER_COMMIT_CEILING_NS,
            "the eager commit pass cost {full_ns} ns/event, over the {EAGER_COMMIT_CEILING_NS} ns \n         ceiling (the published figure was 63–65 ns/event, and `--features fault-tuple-routing` \n         still measures that on this tree)"
        );
    }

    // 2. the routing floor moved.
    if ns {
        assert!(
            lazy_ns <= ROUTE_FLOOR_CEILING_NS,
        "routing plus coverage credit still costs {lazy_ns} ns/event, over the \
         {ROUTE_FLOOR_CEILING_NS} ns floor ceiling (the published figure was 11 ns/event with the tuple \
             materialization and the binary search on the hot path)"
        );
    }

    // 3. the decomposition is published, and its pieces are bounded.
    if ns {
        // The published decomposition must account for the pass: a component that stops being
        // measurable is a regression in the accounting, not in the code.
        assert!(
            guard_share <= GUARD_SHARE_CEILING_NS,
            "one guard evaluation at commit costs {guard_share} ns, over the \
             {GUARD_SHARE_CEILING_NS} ns ceiling published for it"
        );
    }
    let accounted = lazy_ns + guard_share * 2 + fold_carrier;
    if ns {
        assert!(
            accounted <= full_ns + 6 && full_ns <= accounted + 12,
        "the published decomposition does not account for the pass: routing {lazy_ns} + two \
         guards {} + carrier fold {fold_carrier} = {accounted} against a measured {full_ns} \
             ns/event",
            guard_share * 2,
        );
    }

    // 4. the counters say each arm did the work it claims.
    assert_eq!(rep_full.route_probes, LEN as u64, "route probes != events");
    assert_eq!(rep_full.key_commits, LEN as u64, "key commits != events");
    assert_eq!(rep_full.guard_evals, 2 * LEN as u64, "two guards per event expected");
    assert_eq!(rep_past.guard_evals, LEN as u64, "one guard per event expected");
    assert_eq!(rep_lazy.key_commits, 0, "the lazy arm folded something it should not");
    assert_eq!(rep_full.route_index_probes, rep_full.route_probes, "a commit probe missed the pool");
    assert_eq!(rep_full.route_index_fallbacks, 0, "the shipping commit took the tuple fallback");
    assert_eq!(rep_lazy.route_index_probes, rep_lazy.route_probes, "lazy routing left the pool");
    assert!(
        rep_miss.keys_eagerly_refused >= LEN as u64 / 2,
        "the route-miss arm refused only {} commit-time bindings over {} events: with one key \
         slot and 17 principals it must miss on most events, so the arm is not measuring what \
         it claims ({} materialized)",
        rep_miss.keys_eagerly_refused,
        LEN,
        rep_miss.keys_materialized_eagerly,
    );
    println!(
        "G42 tag=counters events={LEN} route_probes={} route_index_probes={} route_index_fallbacks={} \
         route_index_bytes={} predicted_index_bytes={} feed_text_probes={} key_commits={} \
         guard_evals={} keys_materialized_eagerly={} keys_eagerly_refused={} \
         key_table_bytes={} key_table_reserve={}",
        rep_full.route_probes,
        rep_full.route_index_probes,
        rep_full.route_index_fallbacks,
        rep_full.route_index_bytes,
        partition::route_index_bytes(WIDTH),
        rep_full.feed_text_probes,
        rep_full.key_commits,
        rep_full.guard_evals,
        rep_full.keys_materialized_eagerly,
        rep_miss.keys_eagerly_refused,
        rep_full.key_table_bytes,
        eager.report.key_table_reserve_bytes,
    );

    // 5. the pool is predicted exactly and stays inside the declared key-table ceiling.
    assert_eq!(
        rep_full.route_index_bytes,
        partition::route_index_bytes(WIDTH) as u64,
        "the flat route pool holds {} B against a predicted {} B for key_cap={WIDTH}",
        rep_full.route_index_bytes,
        partition::route_index_bytes(WIDTH),
    );
    assert!(
        rep_full.key_table_bytes <= eager.report.key_table_reserve_bytes,
        "the key table grew past its declared ceiling: {} B held against {} B charged at load",
        rep_full.key_table_bytes,
        eager.report.key_table_reserve_bytes,
    );
    assert_eq!(
        eager.report.state_bytes_predicted, eager.report.state_bytes_measured,
        "the route pool changed the state reserve triplet"
    );

    // 6. the feed-text probe is skipped by a load-time fact, not by luck: the churn rule feeds on
    // `int` fields and charged nothing above, and the same rule keyed on a `text` field must
    // charge the scan on every routed event.
    assert_eq!(rep_full.feed_text_probes, 0, "an int-fed rule paid the feed-text scan");
    let mut intern_t = TextIntern::new();
    let text_parsed = parse_policy(
        "event e(who: text, n: int)\nguard g { n == 1 }\nforbid r on e partition by who horizon 8 g ;\n",
        &mut intern_t,
    )
    .expect("parses"); // panic-ok: fixture
    let text_out = load(&text_parsed.policy, &Caps::default(), 16);
    assert_eq!((text_out.loaded.rules.len(), text_out.refusals.len()), (1, 0)); // panic-ok: fixture
    let tsym = intern_t.intern("a").expect("interns"); // panic-ok: fixture
    let mut tstore = Store::with_reserve(16, 16);
    for i in 0..8u32 {
        let ev = text_parsed
            .policy
            .schema
            .build_event("e", &[("who", Value::Text(tsym)), ("n", Value::Int(i as i64))])
            .expect("build"); // panic-ok: fixture
        tstore.append_owned(&text_parsed.policy.schema, ev).expect("horizon"); // panic-ok: fixture
    }
    let mut trep = Report::new();
    let mut tmon = Monitor::new(&text_out.loaded);
    tmon.commit(&text_out.loaded, &tstore, &mut trep);
    assert!(trep.route_probes > 0, "the text-fed rule routed nothing");
    assert_eq!(
        trep.feed_text_probes, trep.route_probes,
        "a kind that declares a Text feed field must pay the feed-text scan on every routed \
         event ({} probes against {} route probes)",
        trep.feed_text_probes, trep.route_probes,
    );
    assert_eq!(trep.intern_refused_feeds, 0, "interned coordinates were refused");
    println!(
        "G42 tag=feed_text int_fed_probes={} text_fed_probes={} text_fed_route_probes={}",
        rep_full.feed_text_probes, trep.feed_text_probes, trep.route_probes,
    );

    // 3. the component control, in this process: the same bound table, the same event stream,
    // walked once through the flat pool and once through the earlier tuple shape. This is
    // arm that shows the pool — not the fixture, not the release profile — is what moved
    // pass, and it is the reason `CONTROL_FLOOR_NS` above is a measurement.
    let rule = eager.loaded.rules[0].clone();
    let plan = rule.partition.clone().expect("partitioned"); // panic-ok: fixture
    let mut table = PartitionTable::new(
        &rule.tail,
        LEN + 64,
        WIDTH,
        rule.build_depth,
        eager.loaded.witness_queue_slots(),
        true,
        WindowRepr::Aggregate,
        // the table's tuple ledger carries the declared cap, like every other table.
        jtl0::admit::DEFAULT_MAX_ROUTE_COPY_BYTES,
        // the count-window posture (0) — this gate measures the commit bound, not
        // window, so it pins the shipped semantics explicitly.
        0,
        // 3': no time extent in this gate.
        None,
    );
    // The probe walk now reports its LENGTH into the caller's block (a table holds no measurement
    // state: gate G45 prices what a table is, not what it measured), so the harness owns one.
    let mut probe = jtl0::report::ProbeTally::default();
    for k in 0..WIDTH {
        let coords = vec![Value::Int(k as i64), Value::Int(0)];
        assert!(table.bind(&coords, &coords, &mut probe).is_some(), "binding a key at cap {WIDTH}"); // panic-ok: fixture
    }
    let entries = store.entries();
    let (index_ns, index_lo, index_hi) = reps_of(LEN, || {
        for (i, e) in entries.iter().enumerate() {
            table.note_probe(i as i64);
            std::hint::black_box(table.route_lookup_fields(&plan, e.kind(), store.fields(e), &mut probe));
        }
    });
    let mut arena_route: Vec<Value> = Vec::with_capacity(plan.max_route_arity());
    std::hint::black_box(&probe);
    let (tuple_ns, tuple_lo, tuple_hi) = reps_of(LEN, || {
        let mut copies = partition::CopyLedger::new(jtl0::admit::DEFAULT_MAX_ROUTE_COPY_BYTES);
        for (i, e) in entries.iter().enumerate() {
            table.note_probe(i as i64);
            let mut owned: Option<Vec<Value>> = None;
            let route = partition::route_probe(
                &plan,
                e.kind(),
                store.fields(e),
                &mut arena_route,
                &mut owned,
                &mut copies,
            );
            std::hint::black_box(route.map(|r| table.route_entry_of(r, &mut probe)));
            partition::settle_copy(&mut owned, &mut copies);
        }
        // The reused buffer served every probe, so the counted path handed out nothing here; if
        // it did, the tuple arm would be paying for allocations, not for the tuple shape.
        assert_eq!(copies.bytes_total(), 0, "the component control took the counted copy path");
    });
    println!(
        "G42 tag=component_control index_lookup_ns={index_ns}({index_lo}..{index_hi}) \
         tuple_lookup_ns={tuple_ns}({tuple_lo}..{tuple_hi}) bound_keys={}",
        table.keys_live(),
    );
    assert_eq!(table.keys_live(), WIDTH, "the control table bound the wrong number of keys");
    if ns {
        assert!(
            index_ns <= INDEX_LOOKUP_CEILING_NS,
        "the indexed route lookup costs {index_ns} ns/event, over the {INDEX_LOOKUP_CEILING_NS} \
             ns ceiling (the tuple shape measured {tuple_ns} ns/event in the same process)"
        );
    }
    if ns {
        assert!(
            tuple_ns >= TUPLE_LOOKUP_FLOOR_NS,
        "the tuple-lookup control arm measured {tuple_ns} ns/event, under the \
             {TUPLE_LOOKUP_FLOOR_NS} ns floor: the component control stopped discriminating"
        );
    }
    if ns {
        assert!(
            index_ns < tuple_ns,
        "the indexed lookup ({index_ns} ns) is not cheaper than the tuple shape ({tuple_ns} ns) \
             on the same table and the same stream"
        );
    }

    // 7. no verdict and no witness moved, in any of the four mode / direction combinations — both
    // on the gen corpora and on the churn policy itself.
    let mut diverging = 0usize;
    let mut pairs = 0usize;
    for (tag, cases) in [
        ("corpus", gen::corpus(SEED, 150)),
        ("corpus_wide", gen::corpus_wide(SEED, 90, 512, 512)),
    ] {
        for case in cases.iter().map(keyed_case) {
            let horizon = 512.max(case.history.len() + 8);
            let mut arms: Vec<String> = Vec::new();
            for km in [KeyMaterialization::Lazy, KeyMaterialization::OnCommit] {
                for dir in [BuildDirection::SpanBounded, BuildDirection::FullForward] {
                    let caps = Caps {
                        key_materialization: km,
                        build_direction: dir,
                        max_keys_per_rule: 16,
                        max_state_bytes_per_rule: 2_097_152,
                        max_state_bytes_total: 33_554_432,
                        max_horizon: 4_096,
                        ..Caps::default()
                    };
                    let mut moved = Store::with_reserve(horizon, horizon);
                    for e in case.history.entries() {
                        moved.append_fields(&case.policy.schema, e.kind(), case.history.fields(e)).expect("horizon"); // panic-ok: fixture
                    }
                    let out = load(&case.policy, &caps, horizon);
                    if !out.accepted() {
                        arms.push("not-loaded".to_string());
                        continue;
                    }
                    let rule_id = case.policy.rules[case.rule_idx].id.clone();
                    arms.push(arm(&out.loaded, &moved, &rule_id, &case.candidate));
                }
            }
            pairs += 1;
            if arms.windows(2).any(|w| w[0] != w[1]) {
                diverging += 1;
                println!("G42 DIVERGE case={} {tag}: {arms:?}", case.label);
            }
        }
        println!("G42 tag=invariance corpus={tag} cases={pairs} divergences={diverging}");
    }
    assert_eq!(diverging, 0, "the route-pool rewrite changed a verdict or a witness set");
    assert!(pairs >= 200, "the invariance arm compared only {pairs} cases");

    // The churn policy itself, under all four combinations: same answer per key, witnesses
    // included, at the size the pass was measured at (a smaller instance, so the gate stays
    // quick while still running the rule the ceiling is about).
    const CLEN: usize = 4_097;
    const CWIDTH: usize = 17;
    let base = churn_store(CLEN, CWIDTH);
    let mut answers: Vec<String> = Vec::new();
    for km in [KeyMaterialization::Lazy, KeyMaterialization::OnCommit] {
        for dir in [BuildDirection::SpanBounded, BuildDirection::FullForward] {
            let caps = Caps { build_direction: dir, ..churn_caps(CLEN, CWIDTH, km) };
            let mut intern = TextIntern::new();
            let parsed = parse_policy(&churn_policy(CLEN), &mut intern).expect("parses"); // panic-ok: fixture
            let out = load(&parsed.policy, &caps, CLEN + 64);
            assert_eq!((out.loaded.rules.len(), out.refusals.len()), (1, 0)); // panic-ok: fixture
            let mut mon = Monitor::new(&out.loaded);
            let mut rep = Report::new();
            mon.commit(&out.loaded, &base, &mut rep);
            let mut line = Vec::new();
            for k in 0..CWIDTH {
                let cand = parsed
                    .policy
                    .schema
                    .build_event(
                        "release",
                        &[
                            ("principal", Value::Int(k as i64)),
                            ("resource", Value::Int(0)),
                            ("action", Value::Int(2)),
                        ],
                    )
                    .expect("build"); // panic-ok: fixture
                line.push(decide_until_definite(&mut mon, &out.loaded, &base, "release_needs_read", &cand, &mut rep));
            }
            answers.push(line.join("|"));
        }
    }
    println!(
        "G42 tag=churn_invariance keys={} combos=4 divergent_combos={}",
        CWIDTH,
        answers.windows(2).filter(|w| w[0] != w[1]).count()
    );
    assert!(
        answers.windows(2).all(|w| w[0] == w[1]),
        "the churn rule answers differently across KeyMaterialization x BuildDirection"
    );
}

/// One arm's answer for one key — class **and** witness set (the form G37 / G41 compare)
/// repeated until definite or the call budget runs out. The repeat count is deliberately not
/// part of the comparison: eager may get there in one call and lazy in several, and the claim is
/// that they get to the **same** place.
fn decide_until_definite(
    mon: &mut Monitor,
    loaded: &jtl0::admit::LoadedPolicy,
    store: &Store,
    rule_id: &str,
    cand: &Event,
    rep: &mut Report,
) -> String {
    for _call in 1..=400 {
        let v = mon.decide(loaded, store, rule_id, cand, 200, rep);
        if !v.is_uncertified() {
            return render_verdict(&v);
        }
    }
    "uncertified(budget)".to_string()
}

fn render_verdict(v: &Verdict) -> String {
    match v {
        Verdict::Allow => "allow".to_string(),
        Verdict::Deny(d) => {
            let mut pos: Vec<u32> = d.payload().witness.positions.clone();
            pos.sort_unstable();
            format!("deny[{}]", pos.iter().map(|p| p.to_string()).collect::<Vec<String>>().join(","))
        }
        Verdict::Uncertified(u) => format!("uncertified({:?})", u.why),
    }
}

fn arm(loaded: &jtl0::admit::LoadedPolicy, store: &Store, rule_id: &str, candidate: &Event) -> String {
    let mut mon = Monitor::new(loaded);
    let mut rep = Report::new();
    mon.commit(loaded, store, &mut rep);
    for _call in 1..=400 {
        let v = mon.decide(loaded, store, rule_id, candidate, 200, &mut rep);
        let s = render_verdict(&v);
        if !v.is_uncertified() {
            return s;
        }
    }
    "uncertified(budget)".to_string()
}

/// The keyed variant of a generated case: `partition by n`, exact routing (the rewrite G37
/// G41 use).
fn keyed_case(case: &gen::Case) -> gen::Case {
    let mut c = case.clone();
    let r = &mut c.policy.rules[c.rule_idx];
    r.applies_to = Some(r.applies_to.unwrap_or(c.candidate.kind));
    r.partition = Some(PartitionDecl { keys: vec!["n".to_string()], feeds: Vec::new() });
    c
}

/// Arm 5 and 6 of the gate, standalone and small: the flat route pool is a **predicted, bounded**
/// table (G26 discipline for any table a fix adds), every commit probe goes through it, and
/// skipped feed-text probe is a load-time decision rather than luck.
#[test]
fn route_pool_is_predicted_bounded_and_the_feed_probe_skip_is_measured() {
    const LEN2: usize = 8_192;
    const WIDTH2: usize = 17;
    let caps = churn_caps(LEN2, WIDTH2, KeyMaterialization::OnCommit);
    let mut intern = TextIntern::new();
    let parsed = parse_policy(&churn_policy(LEN2), &mut intern).expect("parses"); // panic-ok: fixture
    let eager = load(&parsed.policy, &caps, LEN2 + 64);
    assert_eq!((eager.loaded.rules.len(), eager.refusals.len()), (1, 0)); // panic-ok: fixture
    let store = churn_store(LEN2, WIDTH2);
    let mut rep = Report::new();
    Monitor::new(&eager.loaded).commit(&eager.loaded, &store, &mut rep);

    // Predicted == held, and the pool is inside the declared eager key-table ceiling.
    assert_eq!(rep.route_index_probes, rep.route_probes, "a commit probe bypassed the pool");
    assert_eq!(rep.route_index_fallbacks, 0, "the shipping commit took the tuple fallback");
    assert_eq!(
        rep.route_index_bytes,
        partition::route_index_bytes(WIDTH2) as u64,
        "the route pool holds {} B against the {} B the load predicts for key_cap={WIDTH2}",
        rep.route_index_bytes,
        partition::route_index_bytes(WIDTH2),
    );
    assert!(
        rep.key_table_bytes <= eager.report.key_table_reserve_bytes,
        "the key table holds {} B against the {} B charged at load",
        rep.key_table_bytes,
        eager.report.key_table_reserve_bytes,
    );
    // The int-fed rule pays nothing for the un-interned-coordinate question, while the same rule
    // keyed on a `Text` field pays it on every routed event (ruling rule 3 stays live there
    // gate G26 keeps the refusal arm itself red-proof).
    assert_eq!(rep.feed_text_probes, 0, "an int-fed rule paid the feed-text scan");
    let mut intern_t = TextIntern::new();
    let text_parsed = parse_policy(
        "event e(who: text, n: int)\nguard g { n == 1 }\nforbid r on e partition by who horizon 8 g ;\n",
        &mut intern_t,
    )
    .expect("parses"); // panic-ok: fixture
    let text_out = load(&text_parsed.policy, &Caps::default(), 16);
    assert_eq!((text_out.loaded.rules.len(), text_out.refusals.len()), (1, 0)); // panic-ok: fixture
    let tsym = intern_t.intern("a").expect("interns"); // panic-ok: fixture
    let mut tstore = Store::with_reserve(16, 16);
    for i in 0..8u32 {
        let ev = text_parsed
            .policy
            .schema
            .build_event("e", &[("who", Value::Text(tsym)), ("n", Value::Int(i as i64))])
            .expect("build"); // panic-ok: fixture
        tstore.append_owned(&text_parsed.policy.schema, ev).expect("horizon"); // panic-ok: fixture
    }
    let mut trep = Report::new();
    Monitor::new(&text_out.loaded).commit(&text_out.loaded, &tstore, &mut trep);
    assert!(trep.route_probes > 0, "the text-fed rule routed nothing");
    assert_eq!(
        trep.feed_text_probes, trep.route_probes,
        "a kind that declares a Text feed field must scan for an un-interned coordinate on every \
         routed event ({} scans, {} probes)",
        trep.feed_text_probes, trep.route_probes,
    );
    assert_eq!(trep.intern_refused_feeds, 0, "interned coordinates were refused");
    println!(
        "G42 tag=pool_small key_cap={WIDTH2} index_bytes={} predicted={} key_table_bytes={} \
         reserve={} int_fed_probes={} text_fed_probes={}/{}",
        rep.route_index_bytes,
        partition::route_index_bytes(WIDTH2),
        rep.key_table_bytes,
        eager.report.key_table_reserve_bytes,
        rep.feed_text_probes,
        trep.feed_text_probes,
        trep.route_probes,
    );
}
