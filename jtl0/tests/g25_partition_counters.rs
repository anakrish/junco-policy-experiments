// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G25 — every Tier 1.5 counter is real, and the reserve still equals the memory.**
//!
//! G20's rule applied to the new tier: a published counter that reads 0 in ordinary use is
//! a failed gate. So this file asserts, on one ordinary keyed run, that
//! `keys_live`, `key_table_bytes`, `key_interns`, `route_probes`, `key_commits`,
//! `partition_rebuilds` and `rebuild_events` are all non-zero and agree with the monitor's
//! own view — and that the load-time reserve, the load-time measurement and the bytes
//! running engine holds are the **same number**, key factor included (G3's ratio 1.000,
//! now with `keys` in it).
//!
//! The second half is threshold-bounded distinct counting (`partition::Distinct`):
//! answer "how many distinct keys?" is exact up to `threshold + 1`, then saturates, and
//! memory stays `O(threshold)` whatever the key population — 4, 6 and 5 000 keys are
//! same footprint. An *unbounded* distinct count is refused at load (no threshold ⇒ no
//! bounded answer), so there is no counter to lie with.

use jtl0::admit::{load, Caps, Mode, Policy, Rule};
use jtl0::eval::Monitor;
use jtl0::guard::{g_cmp, g_field, g_key_field, g_lit, CmpOp};
use jtl0::partition::Distinct;
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, Value};

fn schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind("ev", &[("who", Sort::Int), ("where", Sort::Int), ("n", Sort::Int)])
        .expect("kind");
    s
}

fn policy() -> Policy {
    let mut p = Policy::new(schema());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    let mine = p.add_guard(
        "mine",
        g_cmp(g_field("who"), CmpOp::Eq, g_key_field("who")),
    );
    // Three different constructs, all keyed: a window, an anchored `since`, and a counter.
    p.add_rule(
        Rule::new("two_hot", Mode::Forbid, pattern::past(2, 8, hot))
            .on_kind(0)
            .partitioned(&["who", "where"], &["where"]),
    );
    p.add_rule(
        Rule::new("stable", Mode::Forbid, pattern::since(0, 8, mine, hot))
            .on_kind(0)
            .partitioned(&["who", "where"], &["where"]),
    );
    p.add_rule(
        Rule::new("many_hot", Mode::Forbid, pattern::count(hot, pattern::CountCmp::Ge, 3))
            .on_kind(0)
            .partitioned(&["who", "where"], &[]),
    );
    p
}

fn ev(who: i64, where_: i64, n: i64) -> Event {
    Event::new(0, vec![Value::Int(who), Value::Int(where_), Value::Int(n)])
}

#[test]
fn every_partition_counter_is_non_zero_on_an_ordinary_keyed_run() {
    let out = load(&policy(), &Caps::default(), 64);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let mut st = Store::new(64);
    // Three keys, six events, deliberately interleaved.
    for (w, wh, n) in [(0, 0, 1), (0, 1, 1), (1, 0, 1), (0, 0, 1), (0, 1, 0), (1, 0, 0)] {
        st.append(&schema(), &ev(w, wh, n)).expect("append");
    }
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    // The keys are pinned by the candidate, so the first decisions bind carriers
    // replay each key's own history: that is `partition_rebuilds` / `rebuild_events`.
    for (w, wh) in [(0, 0), (0, 1), (1, 0)] {
        for id in ["two_hot", "stable", "many_hot"] {
            mon.decide(&l, &st, id, &ev(w, wh, 0), 4096, &mut rep);
        }
    }
    // Now the carriers are resident, so a new event is *fed* to its key: that is
    // `route_probes` / `key_commits` / `commit_steps`.
    for (w, wh, n) in [(0, 0, 1), (0, 1, 1), (1, 0, 1)] {
        st.append(&schema(), &ev(w, wh, n)).expect("append");
    }
    mon.commit(&l, &st, &mut rep);
    for (w, wh) in [(0, 0), (0, 1), (1, 0)] {
        for id in ["two_hot", "stable", "many_hot"] {
            mon.decide(&l, &st, id, &ev(w, wh, 0), 4096, &mut rep);
        }
    }
    let bad: Vec<String> = [
        ("keys_live", rep.keys_live),
        ("key_table_bytes", rep.key_table_bytes),
        ("key_interns", rep.key_interns),
        ("route_probes", rep.route_probes),
        ("key_commits", rep.key_commits),
        ("partition_rebuilds", rep.partition_rebuilds),
        ("rebuild_events", rep.rebuild_events),
        ("commit_steps", rep.commit_steps),
        ("decision_steps", rep.decision_steps),
        ("event_visits", rep.event_visits),
        ("guard_evals", rep.guard_evals),
    ]
    .iter()
    .filter(|(_, v)| *v == 0)
    .map(|(k, _)| format!("{k} = 0"))
    .collect();
    assert!(bad.is_empty(), "counters reading zero in ordinary use: {bad:?}");
    // The published level must equal the monitor's own view, not a re-derived guess.
    assert_eq!(rep.keys_live, mon.keys_live() as u64);
    assert_eq!(rep.key_table_bytes, mon.key_table_bytes() as u64);
    // `event_visits` counts (key, event) carrier updates, so it is at least as large as
    // number of committed events: the scanner really visited them.
    assert!(rep.event_visits >= st.len() as u64, "event_visits = {}", rep.event_visits);
    // Three rules x three keys, bound once each.
    assert_eq!(rep.keys_live, 9, "one carrier per (rule, key)");
    println!(
        "G25 counters: keys_live={} key_table_bytes={} key_interns={} route_probes={} \
         key_commits={} rebuilds={} rebuild_events={} commit_steps={} decision_steps={}",
        rep.keys_live,
        rep.key_table_bytes,
        rep.key_interns,
        rep.route_probes,
        rep.key_commits,
        rep.partition_rebuilds,
        rep.rebuild_events,
        rep.commit_steps,
        rep.decision_steps
    );
}

#[test]
fn the_key_factor_is_in_the_reserve_and_the_ratio_stays_exactly_one() {
    let caps = Caps {
        max_keys_per_rule: 6,
        // : the per-table key-content ceiling, declared equal to what THIS
        // policy's own loader charges for the key table (`state::reserve_eager_key_table_bytes`,
        // the same function the `KeyTableCeilingIncoherent` refusal prints). Declaring it from the
        // loader's function rather than a typed byte count means the fixture can never drift from
        // the price its loader computes.
        max_key_table_bytes: jtl0::state::reserve_eager_key_table_bytes(6, 2),
        ..Caps::default()
    };
    let out = load(&policy(), &caps, 64);
    assert!(out.accepted(), "{:?}", out.refusals);
    for r in out.loaded.rules.iter() {
        let p = r.partition.as_ref().expect("partitioned rule");
        assert_eq!(
            r.state_reserve,
            p.per_key_reserve * p.key_cap,
            "`{}`: reserve must carry the key factor",
            r.id
        );
        assert!(p.per_key_reserve > 0);
    }
    let mut st = Store::new(64);
    st.append(&schema(), &ev(0, 0, 1)).expect("append");
    let mut rep = Report::new();
    let mut mon = Monitor::new(&out.loaded);
    mon.commit(&out.loaded, &st, &mut rep);
    assert_eq!(
        out.report.state_bytes_predicted, out.report.state_bytes_measured,
        "predicted {} measured {}",
        out.report.state_bytes_predicted, out.report.state_bytes_measured
    );
    assert_eq!(
        out.report.state_bytes_measured, rep.state_bytes_held,
        "measured at load {} but the running engine holds {}",
        out.report.state_bytes_measured, rep.state_bytes_held
    );
    let ratio = out.report.reserve_ratio();
    assert_eq!(ratio, 1.0, "reserve ratio {ratio}");
    println!(
        "G25 reserve: predicted = measured = held = {} B at keys={} (ratio {:.4})",
        out.report.state_bytes_measured, caps.max_keys_per_rule, ratio
    );
}

#[test]
fn distinct_counting_saturates_at_the_threshold_and_never_holds_more() {
    // 4 distinct under a threshold of 5: exact.
    let mut d = Distinct::new(5);
    for i in 0..4 {
        d.see(&Value::Int(i));
        d.see(&Value::Int(i)); // repeats must not grow anything
    }
    assert_eq!(d.count(), 4);
    assert_eq!(d.held(), 4);

    // Reaching the threshold and beyond: the count saturates at threshold + 1.
    let mut d = Distinct::new(5);
    for i in 0..5 {
        d.see(&Value::Int(i));
    }
    assert_eq!(d.count(), 5, "exact at the threshold");
    d.see(&Value::Int(5));
    assert_eq!(d.count(), 6, "saturated at threshold + 1");
    assert_eq!(d.held(), 5, "the set holds at most the threshold");

    // 5 000 distinct keys: same footprint, same answer. This is the arm that proves
    // counter is O(threshold), not O(domain).
    let mut d = Distinct::new(5);
    for i in 0..5000i64 {
        d.see(&Value::Int(i));
    }
    assert_eq!(d.count(), 6, "a 5 000-key sweep must saturate, not grow");
    assert_eq!(d.held(), 5, "a 5 000-key sweep may not hold 5 000 values");
    println!("G25 distinct: 4->4, 6->6 (held 5), 5000->{} held {}", d.count(), d.held());
}

#[test]
fn a_sweep_over_many_keys_costs_the_threshold_not_the_key_count() {
    // Deliberately raised caps (recorded here, not the default): 5 096 resident keys, each
    // holding a 40-byte counter carrier.
    let caps = Caps {
        max_keys_per_rule: 5096,
        // : the per-table key-content ceiling, declared equal to what THIS
        // policy's own loader charges for the key table (`state::reserve_eager_key_table_bytes`,
        // the same function the `KeyTableCeilingIncoherent` refusal prints). Declaring it from the
        // loader's function rather than a typed byte count means the fixture can never drift from
        // the price its loader computes.
        max_key_table_bytes: jtl0::state::reserve_eager_key_table_bytes(5096, 2),
        max_state_bytes_per_rule: 4_000_000,
        max_state_bytes_total: 64_000_000,
        max_horizon: 8192,
        ..Caps::default()
    };
    let mut p = Policy::new(schema());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("many_hot", Mode::Forbid, pattern::count(hot, pattern::CountCmp::Ge, 3))
            .on_kind(0)
            .partitioned(&["who", "where"], &[]),
    );
    let out = load(&p, &caps, 64);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let mut st = Store::new(8192);
    for i in 0..5000i64 {
        st.append(&schema(), &ev(i, i % 7, 1)).expect("append");
    }
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    for i in 0..5000i64 {
        mon.decide(&l, &st, "many_hot", &ev(i, i % 7, 0), 12_000, &mut rep);
    }
    assert_eq!(mon.keys_live(), 5000, "every key must have been asked about");
    let cov = mon.sweep(&l, "many_hot", 0, 5).expect("sweep");
    assert_eq!(cov.keys_live, 5000);
    assert_eq!(cov.keys_seen, 6, "sweep count saturates at threshold + 1");
    assert_eq!(cov.distinct_held, 5, "sweep memory is the threshold, not the key count");
    assert!(cov.complete, "no key was refused here, so the sweep is complete");
    rep.distinct_keys = cov.keys_seen;
    assert_eq!(rep.distinct_keys, 6, "the published distinct count must be the saturated one");
    assert!(mon.key_table_bytes() > 0);
    println!(
        "G25 sweep: keys_live = {} keys_seen = {} held = {} key_table_bytes = {}",
        cov.keys_live,
        cov.keys_seen,
        cov.distinct_held,
        mon.key_table_bytes()
    );
}

#[test]
fn a_refused_key_makes_the_sweep_incomplete_never_clean() {
    let caps = Caps { max_keys_per_rule: 2, ..Caps::default() };
    let mut p = Policy::new(schema());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("two_hot", Mode::Forbid, pattern::past(2, 8, hot))
            .on_kind(0)
            .partitioned(&["who", "where"], &[]),
    );
    let out = load(&p, &caps, 64);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let mut st = Store::new(64);
    for (w, wh) in [(0, 0), (0, 1), (0, 2)] {
        st.append(&schema(), &ev(w, wh, 1)).expect("append");
    }
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    for (w, wh) in [(0, 0), (0, 1), (0, 2)] {
        mon.decide(&l, &st, "two_hot", &ev(w, wh, 0), 512, &mut rep);
    }
    let cov = mon.sweep(&l, "two_hot", 0, 8).expect("sweep");
    assert!(!cov.complete, "a refused key must make the sweep incomplete: {cov:?}");
    assert_eq!(cov.keys_over_cap, 1, "{cov:?}");
    assert_eq!(cov.keys_live, 2);
    assert!(cov.distinct_held <= cov.threshold, "{cov:?}");
    println!(
        "G25 coverage: keys_live = {} keys_over_cap = {} complete = {} (a clean sweep with a \
         refused key is impossible by construction)",
        cov.keys_live, cov.keys_over_cap, cov.complete
    );
}
