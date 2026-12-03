// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Charged-versus-held cost arms — what an admitted policy plus admitted traffic can make
//! the kernel hold and spend, read next to the numbers the kernel itself publishes.
//!
//! Every arm drives one shape hard and prints the engine's own published counters beside an
//! RSS delta and an allocation tally, so a number the engine predicts can be compared with the
//! resource the run actually consumed. Nothing here is a verdict test: verdicts are the suite's
//! business. These arms exist to make a **cost** claim checkable, and to keep a cost fix
//! falsifiable — an arm that stops moving is a fix that stopped working.
//!
//! RSS comes from `/proc/self/status`; allocation tallies come from a counting
//! `#[global_allocator]` registered **in this binary only** (the kernel never links an
//! allocator, so the `no_std` build stays clean). Run contained:
//! `tools/charged-vs-held-cost-run.sh`, which pins, caps and times each arm.
//!
//!   cargo run --release --offline --example charged_vs_held_cost -- text-store 512 65536
//!   cargo run --release --offline --example charged_vs_held_cost -- text-keys 2048 32768
//!   cargo run --release --offline --example charged_vs_held_cost -- key-total 64 4096
//!   cargo run --release --offline --example charged_vs_held_cost -- fanout 2048 512
//!   cargo run --release --offline --example charged_vs_held_cost -- bypass 2000 256
//!
//! The arm list, with intent, is the runner script; the argument shape of each mode is the
//! `match` at the bottom of this file.

use std::alloc::{GlobalAlloc, Layout, System};
use std::fs;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::time::Instant;

use jtl0::admit::{load, Caps, KeyMaterialization, Mode, Policy, Rule};
use jtl0::eval::Monitor;
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::state::reserve_eager_key_table_bytes;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, TextIntern, Value};

// ---- counting allocator (harness-side; the same trick as the wall-clock allocation arm in
// tests/g10_alloc_accounting.rs, for the same reason: the kernel must not link an allocator) ----
#[global_allocator]
static ARENA: Counting = Counting;
struct Counting;
static ALLOCS: AtomicU64 = AtomicU64::new(0);
static BYTES: AtomicU64 = AtomicU64::new(0);

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCS.fetch_add(1, Relaxed);
        BYTES.fetch_add(layout.size() as u64, Relaxed);
        System.alloc(layout)
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        System.dealloc(ptr, layout)
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        ALLOCS.fetch_add(1, Relaxed);
        BYTES.fetch_add(new_size as u64, Relaxed);
        System.realloc(ptr, layout, new_size)
    }
}

fn rss_bytes() -> u64 {
    let s = fs::read_to_string("/proc/self/status").unwrap_or_default();
    for line in s.lines() {
        if let Some(rest) = line.strip_prefix("VmRSS:") {
            return rest.trim().trim_end_matches(" kB").trim().parse().unwrap_or(0) * 1024;
        }
    }
    0
}

fn kv(k: &str, v: impl std::fmt::Debug) {
    println!("{k}={v:?}");
}

fn delta(now: u64, then: u64) -> i64 {
    now as i64 - then as i64
}

// ---------------- schemas, policies, events ----------------

fn schema_entity() -> Schema {
    let mut s = Schema::new();
    s.add_kind("ev", &[("who", Sort::Entity), ("n", Sort::Int)])
        .expect("panic-ok: fixture schema declares a legal kind");
    s
}
fn schema_int() -> Schema {
    let mut s = Schema::new();
    s.add_kind("ev", &[("who", Sort::Int), ("n", Sort::Int)])
        .expect("panic-ok: fixture schema declares a legal kind");
    s
}
fn schema_int2() -> Schema {
    let mut s = Schema::new();
    s.add_kind("ev", &[("a", Sort::Int), ("b", Sort::Int), ("n", Sort::Int)])
        .expect("panic-ok: fixture schema declares a legal kind");
    s
}
fn schema_text() -> Schema {
    let mut s = Schema::new();
    s.add_kind("ev", &[("who", Sort::Text), ("n", Sort::Int)])
        .expect("panic-ok: fixture schema declares a legal kind");
    s
}

/// One entity-keyed partitioned rule, narrow window so the *key* table is the byte axis.
fn policy_entity() -> Policy {
    let mut p = Policy::new(schema_entity());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("one_hot", Mode::Forbid, pattern::past(1, 8, hot))
            .on_kind(0)
            .partitioned(&["who"], &[]),
    );
    p
}

fn ev_entity(who: &str, n: i64) -> Event {
    Event::new(0, vec![Value::Entity(who.to_string()), Value::Int(n)])
}
fn ev_int(who: i64, n: i64) -> Event {
    Event::new(0, vec![Value::Int(who), Value::Int(n)])
}
fn ev2(a: i64, b: i64, n: i64) -> Event {
    Event::new(0, vec![Value::Int(a), Value::Int(b), Value::Int(n)])
}

/// Per-table levels, read straight off the live monitor (the same getters the report walk
/// uses), so a probe cannot be answered by a load-time number.
fn sums(mon: &Monitor) -> (u64, u64, u64, u64) {
    let mut held = 0u64;
    let mut measured = 0u64;
    let mut table = 0u64;
    let mut dir = 0u64;
    for s in mon.slots() {
        if let jtl0::eval::SlotBody::Keys(t) = &s.body {
            held += t.copy_bytes_held() as u64;
            measured += t.copy_bytes_measured() as u64;
            table += t.key_table_bytes() as u64;
            dir += t.key_state_bytes() as u64;
        }
    }
    (held, measured, table, dir)
}

// ---------------- arm: text payload through the store field-pool cap ----------------
//
// `Caps::max_field_pool_bytes` prices a retained field as `size_of::<Value>()` slots. A
// `Value::Entity(String)` also carries a heap payload; nothing caps its length, so the
// retained-store byte cap holds while the store's real bytes do not.

fn text_store(events: usize, len: usize) {
    let caps = Caps {
        max_horizon: events + 8,
        ..Caps::default()
    };
    let out = load(&policy_entity(), &caps, events + 8);
    assert!(out.accepted(), "{:?}", out.refusals);
    let sch = schema_entity();
    let mut st = Store::with_pool(events + 8, 64, caps.max_field_pool_bytes);
    let r0 = rss_bytes();
    let a0 = ALLOCS.load(Relaxed);
    let b0 = BYTES.load(Relaxed);
    let t0 = Instant::now();
    let mut refused = 0usize;
    for i in 0..events {
        let who = format!("k{i}-{}", "x".repeat(len));
        if st.append(&sch, &ev_entity(&who, 1)).is_err() {
            refused += 1;
        }
    }
    let dt = t0.elapsed();
    println!(
        "PROBE text_store events={events} text_len={len} payload_bytes={}",
        events * len
    );
    kv("store_field_pool_cap_bytes", st.field_pool_cap_bytes());
    kv("store_field_pool_bytes(charged)", st.field_pool_bytes());
    kv("store_field_pool_peak_bytes(charged)", st.field_pool_peak_bytes());
    kv("store_field_pool_len(values)", st.field_pool_len());
    kv("store_field_pool_refusals", st.field_pool_refusals());
    // The content half of the store's price, and the ceiling the two declared caps afford. Before
    // `Caps::max_value_bytes` these lines did not exist, which is why a 1 025x gap between the
    // charged pool bytes and the retained payload was invisible from inside the process.
    kv("max_value_bytes(declared per value)", st.max_value_bytes() as u64);
    kv("store_value_bytes(content charged)", st.value_bytes() as u64);
    kv("store_charged_bytes(slots + content)", st.charged_bytes() as u64);
    kv("store_charged_ceiling_bytes(caps afford)", st.charged_ceiling_bytes() as u64);
    kv("store_value_content_refusals", st.value_content_refusals());
    kv("store_approx_bytes(reported)", st.approx_bytes() as u64);
    kv("appends_refused_by_cap", refused);
    kv("rss_before_bytes", r0);
    kv("rss_after_bytes", rss_bytes());
    kv("rss_delta_bytes", delta(rss_bytes(), r0));
    kv("harness_alloc_bytes", delta(BYTES.load(Relaxed), b0));
    kv("harness_allocs", delta(ALLOCS.load(Relaxed), a0));
    kv("ingest_us_per_event", dt.as_micros() as f64 / events as f64);
}

// ---------------- arm: the per-value content ceiling ----------------
//
// The same shape as `text-store`, with `Caps::max_value_bytes` declared, so the amplification has a
// number in front of it: the store's *content* charge, the ceiling the declared caps afford, and the
// refusals that keep the held bytes inside it. RSS is printed beside all four because the claim being
// made is about memory, not about a counter.

fn value_ceiling(events: usize, len: usize, args: &[String]) {
    // argv[4]: the declared `max_value_bytes` in content bytes (default: the shipped one).
    let cap: usize = args.get(4).and_then(|v| v.parse().ok()).unwrap_or(8_192);
    let caps = Caps {
        max_horizon: events + 8,
        max_value_bytes: cap,
        ..Caps::default()
    };
    let out = load(&policy_entity(), &caps, events + 8);
    assert!(out.accepted(), "{:?}", out.refusals);
    let sch = schema_entity();
    let mut st =
        Store::with_pool(events + 8, 64, caps.max_field_pool_bytes).with_value_ceiling(cap);
    let r0 = rss_bytes();
    let t0 = Instant::now();
    let mut refused = 0usize;
    for i in 0..events {
        let who = format!("k{i}-{}", "x".repeat(len));
        if st.append(&sch, &ev_entity(&who, 1)).is_err() {
            refused += 1;
        }
    }
    let dt = t0.elapsed();
    println!("PROBE value-ceiling events={events} text_len={len} max_value_bytes={cap}");
    kv("max_value_bytes(declared)", st.max_value_bytes() as u64);
    kv("store_field_pool_bytes(charged slots)", st.field_pool_bytes() as u64);
    kv("store_value_bytes(charged content)", st.value_bytes() as u64);
    kv("store_charged_bytes(slots + content)", st.charged_bytes() as u64);
    kv("store_charged_ceiling_bytes(caps afford)", st.charged_ceiling_bytes() as u64);
    kv("store_value_content_refusals", st.value_content_refusals());
    kv("store_capacity_refusals(all capacity classes)", st.capacity_refusals() as u64);
    kv("evidence_high_water(is_some)", if st.evidence_high_water().is_some() { 1 } else { 0 });
    kv("payload_offered_bytes", events as u64 * len as u64);
    kv("rss_delta_bytes", delta(rss_bytes(), r0));
    kv("ingest_us_per_event", dt.as_micros() as f64 / events.max(1) as f64);
}

// ---------------- arm: text keys retained by the partition table ----------------
//
// The key table's declared ceiling (`reserve_eager_key_table_bytes`) and the runtime's bind
// ceiling (`CopyLedger` vs `Caps::max_route_copy_bytes`) both price coordinates in
// `size_of::<Value>()`. `PartitionTable::key_table_bytes`, the content-aware measure, charges
// the string payload. Here the measured number is compared against the declared one.

fn text_keys(keys: usize, len: usize, eager: bool, arm_dir: bool) {
    let caps = Caps {
        max_keys_per_rule: keys,
        max_horizon: keys + 8,
        max_state_bytes_per_rule: keys * 4096,
        max_state_bytes_total: keys * 4096,
        max_key_state_bytes_per_rule: if arm_dir { 1 << 20 } else { 0 },
        max_key_state_bytes_per_timed_rule: if arm_dir { 1 << 20 } else { 0 },
        max_key_state_bytes_total: if arm_dir { keys << 12 } else { 0 },
        max_fallback_scan_bytes_per_rule: 0,
        max_field_pool_bytes: (keys + 8) * 8 * std::mem::size_of::<Value>(),
        key_materialization: if eager {
            KeyMaterialization::OnCommit
        } else {
            KeyMaterialization::Lazy
        },
        ..Caps::default()
    };
    let out = load(&policy_entity(), &caps, keys + 8);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let sch = schema_entity();
    let mut st = Store::with_pool(
        keys + 8,
        64,
        (keys + 8) * 8 * std::mem::size_of::<Value>(),
    );
    let r0 = rss_bytes();
    for i in 0..keys {
        let who = format!("k{i}-{}", "x".repeat(len));
        st.append(&sch, &ev_entity(&who, 1))
            .expect("panic-ok: probe ingests inside the declared horizon");
    }
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    for i in 0..keys {
        let who = format!("k{i}-{}", "x".repeat(len));
        mon.decide(&l, &st, "one_hot", &ev_entity(&who, 1), 4096, &mut rep);
    }
    let (held, measured, table, dir) = sums(&mon);
    println!("PROBE text_keys keys={keys} text_len={len} posture={} key_text_bytes={}", if eager { "eager(OnCommit)" } else { "lazy" }, keys * len);
    kv("keys_live", mon.keys_live());
    kv("keys_over_cap", rep.keys_over_cap);
    kv("max_route_copy_bytes", caps.max_route_copy_bytes);
    kv("route_copy_bytes_held(slot units, enforced cap)", held);
    kv("route_copy_bytes_measured", measured);
    kv("route_copy_refused", rep.route_copy_refused);
    kv("key_table_reserve_bytes(load, at cap)", reserve_eager_key_table_bytes(caps.max_keys_per_rule, 1) as u64);
    kv("key_table_reserve_bytes(published)", out.report.key_table_reserve_bytes);
    kv("key_state_bytes(directory, armed)", dir);
    kv("key_table_bytes(content-aware, measured)", table);
    kv("key_state_directory_bytes", dir);
    kv("state_bytes_predicted", rep.state_bytes_predicted);
    kv("measured_state_bytes", mon.measured_state_bytes() as u64);
    kv("rss_delta_bytes", delta(rss_bytes(), r0));
    kv("harness_alloc_bytes", BYTES.load(Relaxed));
}

// ---------------- arm: per-rule ceilings x the rule count ----------------
//
// `max_route_copy_bytes` is handed to **each** rule's `CopyLedger` (`Monitor::new`), and
// `max_keys_per_rule` is a per-rule count. There is a policy-wide ceiling for key state
// (`max_key_state_bytes_total`) and for the fallback scan (`max_fallback_scan_bytes_total`),
// but none for the route/key tuple family: the sum over rules is published, never bounded.

fn key_total(rules: usize, keys: usize) {
    let mut p = Policy::new(schema_int());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    for r in 0..rules {
        p.add_rule(
            Rule::new(&format!("r{r}"), Mode::Forbid, pattern::past(1, 8, hot))
                .on_kind(0)
                .partitioned(&["who"], &[]),
        );
    }
    let caps = Caps {
        max_keys_per_rule: keys,
        max_rules: rules + 1,
        max_horizon: keys + 8,
        max_state_bytes_per_rule: keys * 256,
        max_state_bytes_total: rules * keys * 256,
        max_key_state_bytes_per_rule: 0,
        max_key_state_bytes_per_timed_rule: 0,
        max_fallback_scan_bytes_per_rule: 0,
        ..Caps::default()
    };
    let out = load(&p, &caps, keys + 8);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let sch = schema_int();
    let mut st = Store::new(keys + 8);
    let r0 = rss_bytes();
    for i in 0..keys {
        st.append(&sch, &ev_int(i as i64, 1))
            .expect("panic-ok: probe ingests inside the declared horizon");
    }
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    for r in 0..rules {
        for i in 0..keys {
            mon.decide(&l, &st, &format!("r{r}"), &ev_int(i as i64, 1), 4096, &mut rep);
        }
    }
    let (held, measured, table, _dir) = sums(&mon);
    println!("PROBE key_total rules={rules} keys_per_rule={keys}");
    kv("max_route_copy_bytes(per rule)", caps.max_route_copy_bytes);
    kv("max_keys_per_rule(per rule)", caps.max_keys_per_rule);
    kv("route_copy_reserve_bytes(sum at load)", out.report.route_copy_reserve_bytes);
    kv("route_copy_bytes_held(sum, live)", held);
    kv("route_copy_bytes_measured(sum)", measured);
    kv("key_table_bytes(sum, live)", table);
    kv("measured_state_bytes(sum)", mon.measured_state_bytes() as u64);
    kv("keys_live(sum over rules)", mon.keys_live() as u64);
    kv("rss_delta_bytes", delta(rss_bytes(), r0));
}

// ---------------- arm: feed-subset routing fan-out ----------------
//
// A rule `partition by a, b fed by a` routes an event on `a` only, so one committed event
// folds into **every bound key sharing that feed value**. The per-event commit cost is then
// O(bound keys), and the only thing that bounds the multiplier is `max_keys_per_rule`.

fn fanout(keys: usize, events: usize) {
    // **The finding's own shape, and the control beside it.** The rule partitions by `a, b` and the
    // kind feeds only `a`, so the route is `(a, ANY)`: every bound key sharing `a` is in the bucket
    // and one accepted event folds into all of them. The exact arm below feeds both coordinates, so
    // its bucket is one key on the same fixture — the pair is what makes the number a measurement of
    // routing rather than of the store.
    //
    // The probe caps open `max_commit_steps_per_event` so the grid still loads (the way the `kindplan`
    // arm opens the plan ceiling), and the shipped default is re-loaded as its own control.
    let build = |feed: &[&str], open: bool| {
        let mut p = Policy::new(schema_int2());
        let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
        p.add_rule(
            Rule::new("shared_feed", Mode::Forbid, pattern::past(1, 8, hot))
                .on_kind(0)
                .partitioned(&["a", "b"], feed),
        );
        let horizon = keys + events + 8;
        let pool = horizon * 8 * std::mem::size_of::<Value>();
        let mut caps = Caps {
            max_keys_per_rule: keys,
            max_horizon: horizon,
            max_field_pool_bytes: pool,
            max_state_bytes_per_rule: keys * 256,
            max_state_bytes_total: keys * 256,
            max_key_state_bytes_per_rule: 0,
            max_key_state_bytes_per_timed_rule: 0,
            max_fallback_scan_bytes_per_rule: 0,
            ..Caps::default()
        };
        if open {
            caps.max_commit_steps_per_event = usize::MAX;
        }
        (p, caps, horizon)
    };
    let run = |feed: &[&str], label: &str| {
        let (p, caps, horizon) = build(feed, true);
        let out = load(&p, &caps, horizon);
        assert!(out.accepted(), "{:?}", out.refusals);
        let l = out.loaded;
        let sch = schema_int2();
        let mut st = Store::with_pool(horizon, 64, horizon * 8 * std::mem::size_of::<Value>());
        let mut rep = Report::new();
        let mut mon = Monitor::new(&l);
        for i in 0..keys {
            st.append(&sch, &ev2(1, i as i64, 1))
                .expect("panic-ok: probe ingests inside the declared horizon");
            mon.decide(&l, &st, "shared_feed", &ev2(1, i as i64, 1), 4096, &mut rep);
        }
        let bound = mon.keys_live();
        let (steps0, probes0) = (rep.commit_steps, rep.route_probes);
        let t0 = Instant::now();
        for i in 0..events {
            st.append(&sch, &ev2(1, i as i64, 1))
                .expect("panic-ok: probe ingests inside the declared horizon");
            mon.commit(&l, &st, &mut rep);
        }
        let dt = t0.elapsed();
        println!("PROBE fanout {label} keys_bound={bound} events={events}");
        kv("keys_live", bound);
        kv("commit_steps_delta", rep.commit_steps - steps0);
        kv("route_probes_delta", rep.route_probes - probes0);
        kv("commit_steps_per_event", (rep.commit_steps - steps0) as f64 / events as f64);
        kv("commit_us_per_event", dt.as_micros() as f64 / events as f64);
        // the per-event fan-out, published rather than averaged away
        kv("commit_fanout_max", rep.commit_fanout_max as usize);
        kv("commit_fanout_work_max", rep.commit_fanout_work_max as usize);
        kv("commit_fanout_ceiling", rep.commit_fanout_ceiling as usize);
        kv("commit_steps_per_event_max", rep.commit_steps_per_event_max as usize);
        kv("commit_steps_ceiling_per_event", rep.commit_steps_ceiling_per_event as usize);
        kv("commit_fold_charge_max", rep.commit_fold_charge_max as usize);
    };
    run(&["a"], "subset_feed(a_of_a_b)");
    run(&["a", "b"], "exact_feed(a_and_b)_CONTROL");
    // The shipped default, same policy: the control that says whether the declared per-event bound
    // binds this shape at all.
    let (p, caps, horizon) = build(&["a"], false);
    let out = load(&p, &caps, horizon);
    kv("shipped_default_accepted", out.accepted() as usize);
    kv(
        "shipped_default_ceiling_steps",
        jtl0::admit::DEFAULT_MAX_COMMIT_STEPS_PER_EVENT,
    );
    kv(
        "shipped_default_derived_steps",
        out.report.commit_steps_ceiling_per_event as usize,
    );
    if !out.accepted() {
        kv(
            "shipped_default_refusal",
            out.refusals
                .first()
                .map(|r| format!("{:?}", r.kind))
                .unwrap_or_else(|| "?".to_string())
                .as_str(),
        );
        kv(
            "shipped_default_measured",
            out.refusals
                .first()
                .map(|r| r.measured.as_str())
                .unwrap_or("?"),
        );
    }
}

// ---------------- arm: the intern pool closes; candidates keep their own text ----------------

fn bypass(n: usize, len: usize) {
    let caps = Caps {
        max_horizon: n + 8,
        ..Caps::default()
    };
    let mut p = Policy::new(schema_text());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("keyed_text", Mode::Forbid, pattern::past(1, 8, hot))
            .on_kind(0)
            .partitioned(&["who"], &[]),
    );
    let out = load(&p, &caps, n + 8);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let sch = schema_text();
    let mut intern = TextIntern::with_caps(&caps);
    let mut st = Store::new(n + 8);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    let a0 = ALLOCS.load(Relaxed);
    let b0 = BYTES.load(Relaxed);
    let r0 = rss_bytes();
    let t0 = Instant::now();
    let mut uncert = 0usize;
    for i in 0..n {
        let who = format!("k{i}-{}", "y".repeat(len));
        let fed = intern.candidate(&who);
        st.append_fields(&sch, 0, &[fed, Value::Int(1)])
            .expect("panic-ok: probe ingests inside the declared horizon");
        let ask = intern.candidate(&who);
        if mon
            .decide(&l, &st, "keyed_text", &Event::new(0, vec![ask, Value::Int(1)]), 4096, &mut rep)
            .is_uncertified()
        {
            uncert += 1;
        }
    }
    let dt = t0.elapsed();
    intern.publish(&mut rep);
    println!("PROBE bypass n={n} text_len={len}");
    kv("intern_entries", rep.intern_entries);
    kv("intern_bytes", rep.intern_bytes);
    kv("intern_bypasses", rep.intern_bypasses);
    kv("intern_refused_feeds", rep.intern_refused_feeds);
    kv("keys_live", mon.keys_live());
    kv("decide_uncertified", uncert);
    kv("harness_allocs_per_event", delta(ALLOCS.load(Relaxed), a0) as f64 / n as f64);
    kv("harness_alloc_bytes_per_event", delta(BYTES.load(Relaxed), b0) as f64 / n as f64);
    kv("decide_us_per_event", dt.as_micros() as f64 / n as f64);
    kv("rss_delta_bytes", delta(rss_bytes(), r0));
}

// ---------------- arm: key churn vs key reuse (per-decision cost) ----------------
//
// One keyed rule, `past[1..span]`, exact routing. `same_key` asks about one key forever;
// `churn` asks about a brand-new key every decision. The second is the shape a stream
// producer controls, and each new key costs a metered replay of its own history.

fn churn(asks: usize, span: usize, key_cap: usize, same_key: bool) {
    let mut p = Policy::new(schema_int());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("one_hot", Mode::Forbid, pattern::past(1, span, hot))
            .on_kind(0)
            .partitioned(&["who"], &[]),
    );
    let horizon = asks + 8;
    let caps = Caps {
        max_keys_per_rule: key_cap,
        max_window: span,
        max_horizon: horizon,
        max_state_bytes_per_rule: 1 << 20,
        max_state_bytes_total: 1 << 20,
        ..Caps::default()
    };
    let out = load(&p, &caps, horizon);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let sch = schema_int();
    let mut st = Store::new(horizon);
    for i in 0..asks {
        let who = if same_key { 0 } else { i as i64 };
        st.append(&sch, &ev_int(who, 1))
            .expect("panic-ok: probe ingests inside the declared horizon");
    }
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    let a0 = ALLOCS.load(Relaxed);
    let t0 = Instant::now();
    let mut uncert = 0usize;
    for i in 0..asks {
        let who = if same_key { 0 } else { i as i64 };
        if mon.decide(&l, &st, "one_hot", &ev_int(who, 1), 1 << 20, &mut rep).is_uncertified() {
            uncert += 1;
        }
    }
    let dt = t0.elapsed();
    println!(
        "PROBE churn asks={asks} span={span} key_cap={key_cap} arm={}",
        if same_key { "same-key" } else { "churn" }
    );
    kv("keys_live", mon.keys_live());
    kv("decide_uncertified", uncert);
    kv("keys_over_cap", rep.keys_over_cap);
    kv("rebuilds", rep.partition_rebuilds);
    kv("rebuild_events", rep.rebuild_events);
    kv("commit_us_per_decide", dt.as_micros() as f64 / asks as f64);
    kv(
        "harness_allocs_per_decide",
        (ALLOCS.load(Relaxed) - a0) as f64 / asks as f64,
    );
}

// ---------------- arm: an over-cap key refusal embeds the key text ----------------
//
// The `KeyCapExceeded` note renders the key (`render_key(coords)`) into three `String`s per
// decision. With an entity key, the refusal payload grows with the key's text, and nothing
// in `Caps` bounds that text.

fn refusal(asks: usize, key_cap: usize, len: usize) {
    let horizon = key_cap + 8;
    // The ceilings this shape has to declare to be reachable at all since the per-value content
    // ceiling landed: a key of `len` bytes of text is only a legal event, and only a
    // **count**-cap refusal, if the value ceiling, the per-key content ceiling and the per-table
    // ceiling all admit it. They are derived from `len`, not fitted, so the arm measures the
    // refusal's prose and nothing else.
    let declared = len + 512;
    let caps = Caps {
        max_keys_per_rule: key_cap,
        max_horizon: horizon,
        max_value_bytes: declared,
        max_key_bytes: declared,
        max_key_table_bytes: key_cap * declared,
        max_key_state_bytes_per_rule: 0,
        max_key_state_bytes_per_timed_rule: 0,
        max_fallback_scan_bytes_per_rule: 0,
        ..Caps::default()
    };
    let out = load(&policy_entity(), &caps, horizon);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let sch = schema_entity();
    let mut st = Store::new(horizon).with_value_ceiling(declared);
    for i in 0..key_cap {
        let who = format!("k{i}-{}", "x".repeat(len));
        st.append(&sch, &ev_entity(&who, 1))
            .expect("panic-ok: probe ingests inside the declared horizon");
    }
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    let a0 = ALLOCS.load(Relaxed);
    let t0 = Instant::now();
    let mut note_bytes = 0usize;
    for i in 0..asks {
        let who = format!("over-{i}-{}", "z".repeat(len));
        let v = mon.decide(&l, &st, "one_hot", &ev_entity(&who, 1), 4096, &mut rep);
        if let jtl0::eval::Verdict::Uncertified(u) = &v {
            note_bytes += u.note.len() + u.measured.len() + u.cap.len();
        }
    }
    let dt = t0.elapsed();
    println!("PROBE refusal asks={asks} key_cap={key_cap} text_len={len}");
    kv("keys_live", mon.keys_live());
    kv("keys_over_cap", rep.keys_over_cap);
    kv("uncert_payload_bytes_total", note_bytes as u64);
    kv("uncert_payload_bytes_per_decision", note_bytes as f64 / asks as f64);
    kv("max_denial_payload_bytes(cap, denials only)", caps.max_denial_payload_bytes);
    kv(
        "harness_allocs_per_decision",
        (ALLOCS.load(Relaxed) - a0) as f64 / asks as f64,
    );
    kv(
        "uncert_bytes_per_second",
        note_bytes as f64 / dt.as_secs_f64(),
    );
    kv("decide_us_per_decision", dt.as_micros() as f64 / asks as f64);
}

// ---------------- arm: the reference oracle on a nested-star policy ----------------
//
// `oracle::lang` enumerates every split point (`Seq`) and every factorization (`Star`), and
// `oracle::decide` feeds it the **whole retained store** with no budget, no meter and no
// depth cap. Same policy, same store: the monitor answers, the oracle does not return.

fn star_policy(nesting: usize, word: usize) -> (Policy, jtl0::admit::Rule, Store) {
    let mut s = Schema::new();
    s.add_kind("ev", &[("n", Sort::Int)]).expect("panic-ok: fixture");
    let mut p = Policy::new(s);
    let a = p.add_guard("a", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    let inner = pattern::union(
        pattern::test(a),
        pattern::seq(pattern::test(a), pattern::test(a)),
    );
    let mut pat = inner;
    for _ in 0..nesting {
        pat = pattern::star(pat);
    }
    let rule = Rule::new("star3", Mode::Forbid, pat).on_kind(0);
    let mut st = Store::new(64);
    for _ in 0..(word - 1) {
        st.append(&p.schema, &Event::new(0, vec![Value::Int(1)]))
            .expect("panic-ok: fixture");
    }
    st.append(&p.schema, &Event::new(0, vec![Value::Int(3)]))
        .expect("panic-ok: fixture");
    (p, rule, st)
}

/// Word length for the oracle arm: every symbol but the last matches, so the star has to
/// enumerate every factorization before it can answer "no".
fn len_word() -> usize {
    std::env::var("JTL0_WORD").ok().and_then(|v| v.parse().ok()).unwrap_or(18)
}

fn oracle_probe(nesting: usize) {
    let word = len_word();
    let (p, rule, st) = star_policy(nesting, word);
    println!("PROBE oracle nesting={nesting} word_len={}", st.len());
    kv("word_len", st.len());
    let t0 = Instant::now();
    let v = jtl0::oracle::decide(&p, &rule, &st, &Event::new(0, vec![Value::Int(1)]));
    let dt = t0.elapsed();
    kv("oracle_us", dt.as_micros() as u64);
    kv("oracle_verdict", format!("{v:?}"));
}

fn star_admit(nesting: usize) {
    let word = len_word();
    let (p, rule, st) = star_policy(nesting, word);
    let mut authored = p.clone();
    authored.rules.push(rule.clone());
    println!("PROBE star_admit nesting={nesting} word_len={}", st.len());
    let out = load(&authored, &Caps::default(), 64);
    kv("accepted_at_default_caps", out.accepted());
    for r in &out.refusals {
        kv("refusal", format!("{:?}", r.kind));
    }
    if out.accepted() {
        let l = out.loaded;
        let mut rep = Report::new();
        let mut mon = Monitor::new(&l);
        mon.commit(&l, &st, &mut rep);
        let t0 = Instant::now();
        let v = mon.decide(&l, &st, "star3", &Event::new(0, vec![Value::Int(1)]), 1 << 20, &mut rep);
        let dt = t0.elapsed();
        kv("engine_us", dt.as_micros() as u64);
        kv("engine_verdict", format!("{v}"));
        kv("state_bytes_predicted", out.report.state_bytes_predicted);
        kv("measured_state_bytes", mon.measured_state_bytes() as u64);
    }
}

// Same routing fan-out, but across `rules` rules: the per-event commit cost is the product
// rules x (keys sharing one feed value), and neither factor has a shared ceiling.
fn fanout_rules(rules: usize, keys: usize, events: usize) {
    let mut p = Policy::new(schema_int2());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    for r in 0..rules {
        p.add_rule(
            Rule::new(&format!("s{r}"), Mode::Forbid, pattern::past(1, 8, hot))
                .on_kind(0)
                .partitioned(&["a", "b"], &["a"]),
        );
    }
    let horizon = keys + events + 8;
    let pool = horizon * 8 * std::mem::size_of::<Value>();
    let caps = Caps {
        max_rules: rules + 1,
        max_keys_per_rule: keys,
        max_horizon: horizon,
        max_field_pool_bytes: pool,
        max_state_bytes_per_rule: keys * 256,
        max_state_bytes_total: rules * keys * 256,
        max_key_state_bytes_per_rule: 0,
        max_key_state_bytes_per_timed_rule: 0,
        max_fallback_scan_bytes_per_rule: 0,
        // open, so the multiplication can be measured; the shipped default is re-loaded below as
        // this arm's own control
        max_commit_steps_per_event: usize::MAX,
        ..Caps::default()
    };
    let out = load(&p, &caps, horizon);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let sch = schema_int2();
    let mut st = Store::with_pool(horizon, 64, pool);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    for i in 0..keys {
        st.append(&sch, &ev2(1, i as i64, 1))
            .expect("panic-ok: probe ingests inside the declared horizon");
        for r in 0..rules {
            mon.decide(&l, &st, &format!("s{r}"), &ev2(1, i as i64, 1), 4096, &mut rep);
        }
    }
    let bound = mon.keys_live();
    let steps0 = rep.commit_steps;
    let t0 = Instant::now();
    for i in 0..events {
        st.append(&sch, &ev2(1, i as i64, 1))
            .expect("panic-ok: probe ingests inside the declared horizon");
        mon.commit(&l, &st, &mut rep);
    }
    let dt = t0.elapsed();
    println!("PROBE fanout_rules rules={rules} keys={keys} events={events}");
    kv("keys_live(per rule)", bound);
    kv("commit_steps_per_event", (rep.commit_steps - steps0) as f64 / events as f64);
    kv("commit_us_per_event", dt.as_micros() as f64 / events as f64);
    kv("commit_ns_per_event_per_rule", dt.as_nanos() as f64 / (events * rules) as f64);
    // The multiplication the single-rule probe cannot show: one accepted event folds into
    // `rules x keys` carriers, and that product - not the per-rule cap - is what the per-event
    // ceiling has to bound.
    kv("commit_fanout_max(per rule)", rep.commit_fanout_max as usize);
    kv("commit_fanout_work_max(policy)", rep.commit_fanout_work_max as usize);
    kv("commit_fanout_ceiling", rep.commit_fanout_ceiling as usize);
    kv("commit_steps_per_event_max", rep.commit_steps_per_event_max as usize);
    kv("commit_steps_ceiling_per_event", rep.commit_steps_ceiling_per_event as usize);
    kv("commit_fold_charge_max", rep.commit_fold_charge_max as usize);
    // The same policy at the shipped per-event bound. This probe arm exists to be the control:
    // the grid it measures is the one the shipped default refuses.
    let caps2 = Caps {
        max_rules: rules + 1,
        max_keys_per_rule: keys,
        max_horizon: horizon,
        max_field_pool_bytes: pool,
        max_state_bytes_per_rule: keys * 256,
        max_state_bytes_total: rules * keys * 256,
        max_key_state_bytes_per_rule: 0,
        max_key_state_bytes_per_timed_rule: 0,
        max_fallback_scan_bytes_per_rule: 0,
        ..Caps::default()
    };
    let out2 = load(&p, &caps2, horizon);
    kv("shipped_default_accepted", out2.accepted() as usize);
    kv(
        "shipped_default_ceiling_steps",
        jtl0::admit::DEFAULT_MAX_COMMIT_STEPS_PER_EVENT,
    );
    if !out2.accepted() {
        kv(
            "shipped_default_refusal",
            out2.refusals
                .first()
                .map(|r| format!("{:?}", r.kind))
                .unwrap_or_else(|| "?".to_string())
                .as_str(),
        );
        kv(
            "shipped_default_measured",
            out2.refusals
                .first()
                .map(|r| r.measured.as_str())
                .unwrap_or("?"),
        );
    }
}

// ---------------- arm: a rule id that is not loaded ----------------
//
// `Monitor::decide` resolves the rule by linear scan, and the not-found refusal names every
// loaded id in its note (`rules.iter().map(clone).collect()` + `join`). The rule id is a
// caller-supplied string, so this is an input path.

fn idmiss(calls: usize, rules: usize) {
    let mut p = Policy::new(schema_int());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    for r in 0..rules {
        p.add_rule(
            Rule::new(&format!("r{r}"), Mode::Forbid, pattern::past(1, 8, hot)).on_kind(0),
        );
    }
    let caps = Caps { max_rules: rules + 1, max_horizon: 64, ..Caps::default() };
    let out = load(&p, &caps, 64);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    let a0 = ALLOCS.load(Relaxed);
    let b0 = BYTES.load(Relaxed);
    let t0 = Instant::now();
    let mut note_bytes = 0usize;
    for i in 0..calls {
        let v = mon.decide(&l, &Store::new(1), &format!("missing{i}"), &ev_int(1, 1), 64, &mut rep);
        if let jtl0::eval::Verdict::Uncertified(u) = &v {
            note_bytes += u.measured.len();
        }
    }
    let dt = t0.elapsed();
    println!("PROBE idmiss calls={calls} rules={rules}");
    kv("note_bytes_per_call", note_bytes as f64 / calls as f64);
    kv("harness_allocs_per_call", (ALLOCS.load(Relaxed) - a0) as f64 / calls as f64);
    kv("harness_bytes_per_call", (BYTES.load(Relaxed) - b0) as f64 / calls as f64);
    kv("decide_us_per_call", dt.as_micros() as f64 / calls as f64);
}

// ---------------- arm: hostile source inside the parser's own caps ----------------
//
// `MAX_SOURCE_BYTES` 262 144 / `MAX_TOKENS` 131 072 / `MAX_NODES` 4 096 / `MAX_DEPTH` 64 are
// counts, so cost per token is what matters. Arms differ only in shape.

fn parse_probe(arm: usize) {
    let head = "event k(a: int, n: int)\nguard g0 { n >= 1 }\n";
    let src = match arm {
        0 => format!("{head}require r1 {}a{};\n", "(".repeat(60_000), ")".repeat(60_000)),
        1 => format!("{head}require r1 a{};\n", "*".repeat(60_000)),
        2 => format!("{head}guard c {{ {}n >= 1 }}\nrequire r1 c ;\n", "!".repeat(60_000)),
        3 => {
            let mut s = String::from(head);
            for i in 0..500 {
                s.push_str(&format!("forbid r{i} on k partition by a, b fed by b horizon 8 g0 ;\n"));
            }
            s
        }
        4 => {
            let mut s = String::from("event k0(a: int)\n");
            for i in 1..1000 {
                s.push_str(&format!("event k{i}(a: int)\n"));
            }
            s.push_str("guard g0 { a >= 1 }\nrequire r1 on k0 g0 ;\n");
            s
        }
        other => panic!("panic-ok: probe arm selector {other}"),
    };
    let mut intern = TextIntern::with_caps(&Caps::default());
    let t0 = Instant::now();
    let r = jtl0::parse::parse_policy(&src, &mut intern);
    let dt = t0.elapsed();
    println!("PROBE parse arm={arm} src_bytes={} src_chars={}", src.len(), src.chars().count());
    kv("parse_us", dt.as_micros() as u64);
    kv("parsed", r.is_ok());
    kv("intern_entries", intern.len());
}

// ---------------- arm: crafted integer keys cluster the two hash indexes ----------------
//
// `partition::value_probe_hash(Value::Int(x))` is `C ^ x`, so a one-coordinate
// integer key's tuple hash is `K ^ x` for a fixed K. Both indexes probe `(h + at) & mask`
// linearly with no chain bound. Keys chosen as `base + j * index_slots` therefore share a
// probe slot exactly, and a probe in that region walks the whole cluster.

fn hashcluster(keys: usize, events: usize) {
    let mut p = Policy::new(schema_int());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("one_hot", Mode::Forbid, pattern::past(1, 8, hot))
            .on_kind(0)
            .partitioned(&["who"], &[]),
    );
    let horizon = keys + events + 8;
    let pool = horizon * 8 * std::mem::size_of::<Value>();
    let caps = Caps {
        max_keys_per_rule: keys,
        max_horizon: horizon,
        max_field_pool_bytes: pool,
        max_state_bytes_per_rule: keys * 256,
        max_state_bytes_total: keys * 256,
        ..Caps::default()
    };
    let out = load(&p, &caps, horizon);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let sch = schema_int();
    // `slots` is the published index size, so the clustering key is not a guess.
    let slots = jtl0::partition::route_index_slots(keys) as i64;
    for crafted in [false, true] {
        let mut st = Store::with_pool(horizon, 64, pool);
        let mut rep = Report::new();
        let mut mon = Monitor::new(&l);
        let key = |j: usize| -> i64 { if crafted { 1 + j as i64 * slots } else { 1 + j as i64 } };
        let t0 = Instant::now();
        for i in 0..keys {
            st.append(&sch, &ev_int(key(i), 1))
                .expect("panic-ok: probe ingests inside the declared horizon");
            mon.decide(&l, &st, "one_hot", &ev_int(key(i), 1), 4096, &mut rep);
        }
        let bind_us = t0.elapsed().as_micros() as f64 / keys as f64;
        let probes0 = {
            let mut n = 0u64;
            for s in mon.slots() {
                if let jtl0::eval::SlotBody::Keys(t) = &s.body {
                    n += t.slot_index_probes();
                }
            }
            n
        };
        let t1 = Instant::now();
        for i in 0..events {
            st.append(&sch, &ev_int(key(i % keys), 1))
                .expect("panic-ok: probe ingests inside the declared horizon");
            mon.commit(&l, &st, &mut rep);
        }
        let commit_us = t1.elapsed().as_micros() as f64 / events as f64;
        let t2 = Instant::now();
        for i in 0..events {
            mon.decide(&l, &st, "one_hot", &ev_int(key(i % keys), 1), 4096, &mut rep);
        }
        let decide_us = t2.elapsed().as_micros() as f64 / events as f64;
        let (probes1, fallbacks, scans) = {
            let mut pr = 0u64;
            let mut fb = 0u64;
            let mut sc = 0u64;
            for s in mon.slots() {
                if let jtl0::eval::SlotBody::Keys(t) = &s.body {
                    pr += t.slot_index_probes();
                    fb += t.slot_index_fallbacks();
                    sc += t.slot_scan_probes();
                }
            }
            (pr, fb, sc)
        };
        println!(
            "PROBE hashcluster keys={keys} events={events} crafted={crafted} index_slots={slots}"
        );
        kv("keys_live", mon.keys_live());
        kv("bind_us_per_key", bind_us);
        kv("commit_us_per_event", commit_us);
        kv("decide_us_per_lookup", decide_us);
        kv("slot_index_probes_delta", probes1 - probes0);
        kv("slot_index_fallbacks", fallbacks);
        kv("slot_scan_probes", scans);
        kv("rss_bytes", rss_bytes());
    }
}

// ---------------- arm: kind names that cluster the kind-name index ----------------
//
// The kind index is open-addressed on an unsalted FNV-1a of the name (`value::kind_name_hash`) with
// linear probing and no chain bound. Its *size* is capped (`max_event_kinds`), its probe cost
// is not. Bucketing declared kind names into one index slot makes every name lookup on the
// ingest path walk the cluster.

fn hashkinds(kinds: usize) {
    // Find `kinds` distinct names sharing the low bits of FNV-1a for this table size.
    let mask = jtl0::value::kind_index_bytes(kinds) / jtl0::value::KIND_INDEX_SLOT_BYTES - 1;
    let mut seen: Vec<(u64, Vec<String>)> = Vec::new();
    let mut n = 0usize;
    let mut tries = 0usize;
    while n < kinds {
        tries += 1;
        let cand = format!("k{tries:07}");
        let bucket = jtl0::value::kind_name_hash(&cand) & (mask as u64);
        let g = seen.iter_mut().find(|(b, _)| *b == bucket);
        match g {
            Some((_, v)) => {
                v.push(cand);
                if v.len() > n {
                    n = v.len();
                }
            }
            None => seen.push((bucket, vec![cand])),
        }
        if tries > 60_000_000 {
            break;
        }
    }
    let best = seen.iter().map(|(_, v)| v.len()).max().unwrap_or(0);
    println!("PROBE hashkinds kinds={kinds} index_slots={}", mask + 1);
    kv("cluster_names_found", best);
    kv("brute_force_tries", tries);

    for arm in ["clustered", "spread"] {
        let mut s = Schema::new();
        let names: Vec<String> = if arm == "clustered" {
            seen.iter().find(|(_, v)| v.len() == best).map(|(_, v)| v.clone()).unwrap_or_default()
        } else {
            (0..best).map(|i| format!("s{i:07}")).collect()
        };
        for nm in &names {
            s.add_kind(nm, &[("a", Sort::Int)]).expect("panic-ok: fixture kinds are legal");
        }
        let t0 = Instant::now();
        let mut got = 0usize;
        for _ in 0..2000 {
            for nm in &names {
                if s.kind_id(nm).is_some() {
                    got += 1;
                }
            }
        }
        let dt = t0.elapsed();
        println!("  arm={arm} kinds_resolved={got}");
        kv("kind_index_bytes", s.kind_index_bytes() as u64);
        kv("kind_id_ns_per_lookup", dt.as_nanos() as f64 / (2000 * names.len()) as f64);
    }
}

// ---------------- arm: per-event retention cut costs O(retained store) ----------------
//
// `truncate_front` drains `entries`, `times` and the **pool front**, then rewrites every
// surviving entry offset (`Store::truncate_front`). Trimming per event, which is how a windowed
// store is supposed to run, is therefore quadratic in the retained store.

fn retain(events: usize, keep: usize) {
    let caps = Caps { max_horizon: keep + 8, ..Caps::default() };
    let out = load(&policy_int_plain(), &caps, keep + 8);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let sch = schema_int();
    // The store is priced by the schema it is handed, not by the widest kind the schema rules
    // allow: the original arm paid `MAX_FIELDS_PER_KIND x 32 B` per reserved entry for a 2-field
    // schema, which is a 4x reservation carried for the life of the store and the reason a
    // capacity release has to sit on top of an honest reservation rather than replace one.
    let mut st = Store::with_declared_pool(keep + 8, keep + 8, &sch);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    let r0 = rss_bytes();
    let mut cut_total = 0u64;
    let t0 = Instant::now();
    for i in 0..events {
        st.append(&sch, &ev_int((i % 16) as i64, 1))
            .expect("panic-ok: probe ingests inside the declared horizon");
        cut_total += st.truncate_to(keep);
        mon.commit(&l, &st, &mut rep);
    }
    let dt = t0.elapsed();
    println!("PROBE retain events={events} keep={keep}");
    kv("cuts_total", cut_total);
    kv("append_commit_cut_us_per_event", dt.as_micros() as f64 / events as f64);
    // The cut's own work, in the units the store moves in: entries moved and offsets rewritten is
    // the retained count, pool slots reclaimed is `keep x arity`. Linear in what is RETAINED, not
    // in what was dropped — that is the half a front cut still pays, and the ring/offset question.
    kv("pool_slots_reclaimed_total", st.field_pool_reclaimed_values());
    kv("positions_dropped_total", st.dropped());
    kv("pool_len_after", st.field_pool_len());
    kv("pool_capacity_bytes(charged)", (st.field_pool_cap_bytes()).to_string());
    kv("capacity_retained_bytes", st.capacity_retained_bytes() as u64);
    kv("capacity_released_bytes", st.capacity_released_bytes());
    kv("capacity_releases", st.capacity_releases());
    kv("pool_regrowths", st.field_pool_regrowths() as u64);
    kv("entry_regrowths", st.regrowths() as u64);
    kv("rss_after_stream_bytes", rss_bytes());
    kv("rss_growth_bytes", delta(rss_bytes(), r0));
    // The hard cut: everything but one event. The content falls to a record; whether the arrays
    // follow it is the whole question this arm was written for.
    let cap_before_trim = st.capacity_retained_bytes();
    let rss_before_trim = rss_bytes();
    st.truncate_to(1);
    kv("rss_after_trim_to_1", rss_bytes());
    kv("rss_change_on_trim_bytes", delta(rss_bytes(), rss_before_trim));
    kv("pool_len_after_trim_to_1", st.field_pool_len());
    kv("approx_bytes_after_trim_to_1", st.approx_bytes() as u64);
    kv("capacity_retained_bytes_after_trim", st.capacity_retained_bytes() as u64);
    kv("capacity_bytes_returned_by_the_trim", (cap_before_trim - st.capacity_retained_bytes()) as u64);
    kv("capacity_released_bytes_total", st.capacity_released_bytes());
    kv("capacity_releases_total", st.capacity_releases());
}

// ---------------- arm: the front cut alone, at three retained sizes ----------------
//
// `retain` above measures append + commit + cut together, and commit walks the retained store, so
// it cannot isolate the cut. This arm measures the cut by itself: fill a store, then drop one event
// at a time and time the drops. The question it answers is whether a cut costs O(what it retains)
// or O(what it drops) — i.e. whether the store still needs the ring/offset layout.

fn cutcost(keep: usize) {
    let cuts = 64usize;
    let horizon = keep + cuts;
    let sch = schema_int();
    let mut st = Store::with_declared_pool(horizon, horizon, &sch);
    for i in 0..horizon {
        st.append(&sch, &ev_int((i % 16) as i64, 1))
            .expect("panic-ok: probe ingests inside the declared horizon");
    }
    let cap_before = st.capacity_retained_bytes();
    let r0 = rss_bytes();
    let t0 = Instant::now();
    for _ in 0..cuts {
        st.truncate_front(1);
    }
    let dt = t0.elapsed();
    let per_cut = dt.as_nanos() as f64 / cuts as f64;
    println!("PROBE cutcost keep={keep} cuts={cuts}");
    kv("store_len_before", st.len() as u64 + cuts as u64);
    kv("ns_per_cut", per_cut as u64);
    kv("ns_per_retained_record", (per_cut / keep as f64) as f64);
    kv("capacity_retained_bytes_before", cap_before as u64);
    kv("capacity_retained_bytes", st.capacity_retained_bytes() as u64);
    kv("capacity_released_bytes", st.capacity_released_bytes());
    kv("capacity_releases", st.capacity_releases());
    kv("pool_regrowths", st.field_pool_regrowths() as u64);
    kv("entry_regrowths", st.regrowths() as u64);
    kv("rss_change_bytes", delta(rss_bytes(), r0));
    // The hard trim at the same size, which is what the adversarial `truncate_to(1)` shape measured.
    let cap_hard_before = st.capacity_retained_bytes();
    let r1 = rss_bytes();
    st.truncate_to(1);
    kv("hard_trim_capacity_before", cap_hard_before as u64);
    kv("hard_trim_capacity_after", st.capacity_retained_bytes() as u64);
    kv("hard_trim_bytes_released", (cap_hard_before - st.capacity_retained_bytes()) as u64);
    kv("hard_trim_rss_change_bytes", delta(rss_bytes(), r1));
    kv("approx_bytes_after_hard_trim", st.approx_bytes() as u64);
}

// ---------------- arm: per-(rule, kind) plan tables at the rule x kind product ----------------
//
// `admit` builds a `KindPlan` per (rule, kind) for partitioned rules. `max_guard_program_bytes`
// is summed across guards, and key state has a total, but nothing totals the plan tables.

fn kindplan(rules: usize, kinds: usize) {
    let mut s = Schema::new();
    for k in 0..kinds {
        s.add_kind(&format!("k{k}"), &[("who", Sort::Int), ("n", Sort::Int)])
            .expect("panic-ok: fixture kinds are legal");
    }
    let mut p = Policy::new(s);
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    for r in 0..rules {
        p.add_rule(
            Rule::new(&format!("r{r}"), Mode::Forbid, pattern::past(1, 8, hot))
                .on_kind((r % kinds) as u32)
                .partitioned(&["who"], &[]),
        );
    }
    let caps = Caps {
        max_rules: rules + 1,
        max_event_kinds: kinds,
        max_horizon: 64,
        // The (rule, kind) plan ceiling now binds this shape, so the arm declares the number this
        // grid needs and measures the RSS anyway; the shipped default is run as its own control
        // below, where the point is that the load is refused rather than paid for.
        max_kind_plan_bytes: usize::MAX / 2,
        ..Caps::default()
    };
    let r0 = rss_bytes();
    let t0 = Instant::now();
    let out = load(&p, &caps, 64);
    let dt = t0.elapsed();
    println!("PROBE kindplan rules={rules} kinds={kinds}");
    kv("accepted", out.accepted());
    for r in &out.refusals {
        kv("refusal", format!("{:?} {}", r.kind, r.measured));
    }
    kv("load_us", dt.as_micros() as u64);
    kv("rss_delta_bytes_load_only", delta(rss_bytes(), r0));
    kv("guard_program_bytes_held", out.report.guard_program_bytes_held);
    kv(
        "kind_plan_bytes_held",
        out.report.kind_plan_bytes_held,
    );
    kv(
        "kind_plan_bytes_predicted",
        out.report.kind_plan_bytes_predicted,
    );
    kv("kind_plans_built", out.report.kind_plans_built);
    kv("kind_plan_rules", out.report.kind_plan_rules);
    if out.accepted() {
        let mon = Monitor::new(&out.loaded);
        kv("rss_delta_bytes_after_monitor_new", delta(rss_bytes(), r0));
        kv("measured_state_bytes", mon.measured_state_bytes() as u64);
    }
    // The control: the same grid at the shipped ceiling. This is the row that says the cap is a
    // mechanism and not a comment — 128 keyed rules over a 1 024-kind schema is refused at load
    // instead of costing 23.7 MB, and the refusal names the bytes the grid needs.
    let ctl = Caps {
        max_rules: rules + 1,
        max_event_kinds: kinds,
        max_horizon: 64,
        ..Caps::default()
    };
    let out2 = load(&p, &ctl, 64);
    kv(
        "shipped_default_accepted",
        out2.accepted(),
    );
    kv(
        "shipped_default_ceiling_bytes",
        ctl.max_kind_plan_bytes,
    );
    for r in &out2.refusals {
        if r.kind == jtl0::admit::RefusalKind::KindPlanBytes {
            kv("shipped_default_refusal", format!("{:?}", r.kind));
            kv("shipped_default_measured", r.measured.clone());
        }
    }
}

// ---------------- arm: a wide-window denial names every position ----------------
//
// `Caps::max_denial_payload_bytes` bounds what a **slot buffer** keeps, explicitly not what a
// denial says ("the ceiling bounds what a slot keeps, not what a denial says"), and the
// witness content is never capped. A wide-window unpartitioned rule therefore re-derives and
// re-allocates a horizon-sized position list on every decision.

fn widenial(window: usize, decisions: usize, queue: usize) {
    let mut p = Policy::new(schema_int());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(Rule::new("wide_hot", Mode::Forbid, pattern::past(1, window, hot)).on_kind(0));
    let caps = Caps {
        max_window: window,
        max_horizon: window,
        max_witness_queue_bytes: queue,
        max_state_bytes_per_rule: window * 64,
        max_state_bytes_total: window * 64,
        max_field_pool_bytes: window * 8 * std::mem::size_of::<Value>(),
        ..Caps::default()
    };
    let out = load(&p, &caps, window);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let sch = schema_int();
    let mut st = Store::with_pool(window, 64, window * 8 * std::mem::size_of::<Value>());
    for i in 0..window {
        st.append(&sch, &ev_int((i % 64) as i64, 1))
            .expect("panic-ok: probe ingests inside the declared horizon");
    }
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    let a0 = ALLOCS.load(Relaxed);
    let b0 = BYTES.load(Relaxed);
    let t0 = Instant::now();
    let mut payload_bytes = 0usize;
    let mut positions = 0usize;
    let mut denies = 0usize;
    for _ in 0..decisions {
        let v = mon.decide(&l, &st, "wide_hot", &ev_int(1, 1), 1 << 20, &mut rep);
        if let jtl0::eval::Verdict::Deny(d) = &v {
            denies += 1;
            let pl = d.payload();
            payload_bytes += pl.bytes();
            positions = pl.witness.positions.len();
        }
    }
    let dt = t0.elapsed();
    println!("PROBE widenial window={window} decisions={decisions} witness_queue_cap={queue}");
    kv("denies", denies);
    kv("witness_positions_in_payload", positions);
    kv("payload_bytes_per_denial", payload_bytes as f64 / denies.max(1) as f64);
    kv("max_denial_payload_bytes", caps.max_denial_payload_bytes);
    kv("payload_oversize_denials", rep.payload_oversize);
    kv("witness_queue_bytes_held", rep.witness_queue_bytes);
    kv("harness_allocs_per_denial", (ALLOCS.load(Relaxed) - a0) as f64 / decisions as f64);
    kv("harness_bytes_per_denial", (BYTES.load(Relaxed) - b0) as f64 / decisions as f64);
    kv("decide_us_per_denial", dt.as_micros() as f64 / decisions as f64);
    kv("payload_bytes_held(slot levels)", rep.payload_bytes_held);
}

// ---------------- arm: a refused load can out-allocate an accepted one ----------------
//
// Refusal payloads carry a **candidate rewrite that is re-admitted by the checker before it
// is printed** (`admit`'s rewrite re-admission, and the `WindowOverflow` site). A policy engineered so
// every rule refuses therefore runs the full per-rule admission, including the per-kind plan
// build, once more per rewrite than a policy that loads.

fn refuseload(rules: usize, kinds: usize, summary_cap: usize) {
    let mut s = Schema::new();
    for k in 0..kinds {
        s.add_kind(&format!("k{k}"), &[("who", Sort::Int), ("n", Sort::Int)])
            .expect("panic-ok: fixture kinds are legal");
    }
    let mut p = Policy::new(s);
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    for r in 0..rules {
        p.add_rule(
            Rule::new(&format!("r{r}"), Mode::Forbid, pattern::past(600, 1024, hot))
                .on_kind((r % kinds) as u32)
                .partitioned(&["who"], &[]),
        );
    }
    let caps = Caps {
        max_rules: rules + 1,
        max_event_kinds: kinds,
        max_window: 1024,
        max_horizon: 64,
        max_summary_slots_per_key: summary_cap,
        ..Caps::default()
    };
    let a0 = ALLOCS.load(Relaxed);
    let b0 = BYTES.load(Relaxed);
    let r0 = rss_bytes();
    let t0 = Instant::now();
    let out = load(&p, &caps, 64);
    let dt = t0.elapsed();
    println!(
        "PROBE refuseload rules={rules} kinds={kinds} summary_slots_cap={summary_cap} accepted={}",
        out.accepted()
    );
    kv("refusals", out.refusals.len());
    kv("kinds_with_a_refusal_rewrite", out.refusals.iter().filter(|r| !r.candidate_rewrites.is_empty()).count());
    kv("load_us", dt.as_micros() as u64);
    kv("harness_allocs", ALLOCS.load(Relaxed) - a0);
    kv("harness_alloc_bytes", BYTES.load(Relaxed) - b0);
    kv("rss_delta_bytes", delta(rss_bytes(), r0));
    kv("suggestions_withheld", out.report.suggestions_withheld);
}

// ---------------- arm: distinct feed values at commit (eager routing churn) ----------------
//
// `ensure_route_index` rebuilds the flat route index when `routes` changed, i.e. after a new
// route is born (`PartitionTable::ensure_route_index`). If a new feed value per event forces that rebuild,
// per-event commit cost grows with the number of routes already placed: ordinary
// high-cardinality traffic, no crafted hashes.

fn routechurn(events: usize) {
    let mut p = Policy::new(schema_int());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("one_hot", Mode::Forbid, pattern::past(1, 8, hot))
            .on_kind(0)
            .partitioned(&["who"], &[]),
    );
    let horizon = events + 8;
    let pool = horizon * 8 * std::mem::size_of::<Value>();
    let caps = Caps {
        max_keys_per_rule: events,
        max_horizon: horizon,
        max_field_pool_bytes: pool,
        max_state_bytes_per_rule: events * 1024,
        max_state_bytes_total: events * 1024,
        max_key_state_bytes_per_rule: 0,
        max_key_state_bytes_per_timed_rule: 0,
        key_materialization: KeyMaterialization::OnCommit,
        ..Caps::default()
    };
    let out = load(&p, &caps, horizon);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let sch = schema_int();
    let mut st = Store::with_pool(horizon, 64, pool);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    let half = events / 2;
    let mut first = 0.0f64;
    let mut second = 0.0f64;
    let mut steps_prev = 0u64;
    let mut probes_prev = 0u64;
    let mut kc_prev = 0u64;
    let mut guard_prev = 0u64;
    for phase in 0..2 {
        let from = phase * half;
        let t0 = Instant::now();
        for i in from..(from + half) {
            st.append(&sch, &ev_int(i as i64, 1))
                .expect("panic-ok: probe ingests inside the declared horizon");
            mon.commit(&l, &st, &mut rep);
        }
        let us = t0.elapsed().as_micros() as f64 / half as f64;
        if phase == 0 { first = us } else { second = us }
        println!(
            "  phase={phase} us_per_event={us:.3} commit_steps_per_event={} route_probes_per_event={} key_commits_per_event={} guard_evals_per_event={}",
            (rep.commit_steps - steps_prev) as f64 / half as f64,
            (rep.route_probes - probes_prev) as f64 / half as f64,
            (rep.key_commits - kc_prev) as f64 / half as f64,
            (rep.guard_evals - guard_prev) as f64 / half as f64,
        );
        steps_prev = rep.commit_steps;
        probes_prev = rep.route_probes;
        kc_prev = rep.key_commits;
        guard_prev = rep.guard_evals;
    }
    let mut rebuilds = 0u64;
    let mut placed = 0u64;
    for s in mon.slots() {
        if let jtl0::eval::SlotBody::Keys(t) = &s.body {
            rebuilds += t.route_index_rebuilds;
            placed += t.route_entries_placed;
        }
    }
    println!("PROBE routechurn events={events} (eager/OnCommit, distinct feed values)");
    kv("keys_live", mon.keys_live());
    kv("route_entries_placed", placed);
    kv("route_index_rebuilds", rebuilds);
    kv("commit_us_per_event_first_half", first);
    kv("commit_us_per_event_second_half", second);
    kv("cost_growth_ratio", second / first);
}

// ---------------- arm: one unwindowed rule pins the whole history ----------------
//
// `Monitor::retain_window` declines to trim at all unless **every** rule carries a time extent, and
// it reads that extent from the **rule** (gate `tests/fault_retention_defeated_by_shape` used to have
// to read it off `rule.partition.and_then(key_time_window)`, a field only a partitioned rule has, so
// an unpartitioned `within(T)` rule counted as unbounded and pinned the store at the horizon). The
// operator sized `max_field_pool_bytes` from `rate x T`; the policy's shape then decides whether that
// promise is what bounds memory, so this arm runs all three shapes:
//   0 every rule windowed and partitioned (the control that trims),
//   1 one unpartitioned rule with NO extent (the fail-closed decline - correct, and published),
//   2 one unpartitioned rule with the same `within(T)` (must trim like 0).

fn timed_schema(rate: i64) -> Schema {
    let mut s = Schema::new();
    assert!(s.declare_time_unit(jtl0::value::TimeUnit::Millis), "panic-ok: fixture unit");
    assert!(s.declare_max_rate(rate), "panic-ok: fixture rate is legal");
    s.add_kind("ev", &[("who", Sort::Int), ("n", Sort::Int)])
        .expect("panic-ok: fixture kind");
    s
}

fn timed_policy(shape: usize, window: i64) -> Policy {
    let mut p = Policy::new(timed_schema(1));
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("timed_hot", Mode::Forbid, pattern::past(1, 8, hot))
            .on_kind(0)
            .partitioned(&["who"], &[])
            .within(window),
    );
    let plain = Rule::new("plain_hot", Mode::Forbid, pattern::past(1, 8, hot)).on_kind(0);
    match shape {
        // One unpartitioned rule that declares the same window: it must be honoured like any other.
        2 => p.add_rule(plain.within(window)),
        // One unpartitioned rule with no extent: it reads the whole history, so the tick declines.
        1 => p.add_rule(plain),
        // The control: every rule windowed and partitioned.
        _ => {}
    }
    p
}

fn retentiondefeat(events: usize, window: i64, shape: usize) {
    let horizon = events + 8;
    let pool = horizon * 2 * std::mem::size_of::<Value>();
    let caps = Caps {
        max_horizon: horizon,
        max_field_pool_bytes: pool,
        max_time_window: Some(window),
        max_keys_per_rule: 512,
        max_state_bytes_per_rule: 1 << 20,
        max_state_bytes_total: 1 << 22,
        key_materialization: KeyMaterialization::OnCommit,
        max_key_state_bytes_per_rule: 0,
        max_key_state_bytes_per_timed_rule: 0,
        ..Caps::default()
    };
    let p = timed_policy(shape, window);
    let out = load(&p, &caps, horizon);
    assert!(out.accepted(), "{:?}", out.refusals);
    let accepted = out.accepted();
    let l = out.loaded;
    let sch = timed_schema(1);
    let mut st = Store::with_pool(horizon, 64, pool);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    let mut ticks = 0usize;
    let t0 = Instant::now();
    for i in 0..events {
        st.append_timed_fields(
            &sch,
            0,
            &[Value::Int((i % 512) as i64), Value::Int(1)],
            i as i64,
        )
        .expect("panic-ok: probe ingests inside the declared horizon");
        mon.commit(&l, &st, &mut rep);
        if mon.retain_window(&l, &mut st, 1 << 20, &mut rep).is_ok() {
            ticks += 1;
        }
    }
    println!(
        "PROBE retentiondefeat events={events} within={window} unpartitioned_rule_shape={shape}"
    );
    kv("us_per_event", t0.elapsed().as_micros() as f64 / events as f64);
    kv("accepted", accepted);
    kv("rules", l.rules.len());
    kv("retain_ticks_that_trimmed", ticks);
    kv("retain_skipped_unbounded", rep.retain_skipped_unbounded);
    kv("rules_without_time_extent", rep.rules_without_time_extent);
    kv("time_dropped_total", rep.time_dropped_total);
    kv("store_len_retained", st.len());
    kv("store_approx_bytes", st.approx_bytes() as u64);
    kv("field_pool_bytes_charged", st.field_pool_bytes() as u64);
    kv("time_index_bytes(uncapped?)", st.time_index_bytes() as u64);
    kv("keys_live", mon.keys_live());
    kv("rss_delta_bytes", delta(rss_bytes(), 0));
}

// ---------------- arm: a trim rebuilds every carrier, including ones that did not need it ----------------
//
// Any retention marks **every** slot dirty (src/eval.rs `note_retention`), and the tick then
// rebuilds each rule's carrier up to its own span - so per-tick cost is `sum of rule spans`,
// regardless of which rule the dropped positions could have affected.

fn tickcost(rules: usize, window: usize, events: usize, skip_retain: bool, key_card: usize) {
    let mut p = Policy::new(timed_schema(1));
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    for r in 0..rules {
        p.add_rule(
            Rule::new(&format!("t{r}"), Mode::Forbid, pattern::past(1, window, hot))
                .on_kind(0)
                .partitioned(&["who"], &[])
                .within(window as i64),
        );
    }
    let horizon = if skip_retain { events + 8 } else { window + 8 };
    let pool = horizon * 8 * std::mem::size_of::<Value>();
    let caps = Caps {
        max_horizon: horizon,
        max_field_pool_bytes: pool,
        max_time_window: Some(window as i64),
        max_rules: rules + 1,
        max_keys_per_rule: key_card,
        max_state_bytes_per_rule: window * key_card * 4,
        max_state_bytes_total: rules * window * key_card * 4,
        key_materialization: KeyMaterialization::OnCommit,
        max_key_state_bytes_per_rule: 0,
        max_key_state_bytes_per_timed_rule: 0,
        // The ceiling the loader's own eager key-table arithmetic prices for this key cap, which is
        // what binding now enforces. Declaring the default (1 MiB) would refuse the load
        // before the tick under measurement ever ran — the same reason five in-repo fixtures derive
        // it the same way. Key arity here is 1: `partitioned(&["who"], &[])`.
        max_key_table_bytes: jtl0::state::reserve_eager_key_table_bytes(key_card, 1),
        // The policy-wide twins of the same arithmetic (the load refuses a shape whose
        // declared per-rule ceilings add past them), so this arm measures the tick instead of the
        // loader's refusal. `rules` keyed rules of `key_card` keys each, priced by the loader's own
        // per-key figure.
        max_keys_total: key_card * rules,
        max_key_bytes_total: key_card * rules * jtl0::admit::DEFAULT_MAX_KEY_BYTES,
        ..Caps::default()
    };
    let out = load(&p, &caps, horizon);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let sch = timed_schema(1);
    let mut st = Store::with_pool(horizon, 64, pool);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    let steps0 = rep.rebuild_events;
    let t0 = Instant::now();
    for i in 0..events {
        st.append_timed_fields(&sch, 0, &[Value::Int((i % key_card) as i64), Value::Int(1)], i as i64)
            .expect("panic-ok: probe ingests inside the declared horizon");
        mon.commit(&l, &st, &mut rep);
        if !skip_retain {
            let _ = mon.retain_window(&l, &mut st, 1 << 20, &mut rep);
        }
    }
    let dt = t0.elapsed();
    println!("PROBE tickcost rules={rules} window={window} events={events} retain={} key_card={key_card}", !skip_retain);
    kv("store_len_retained", st.len());
    kv("rebuild_events_per_event", (rep.rebuild_events - steps0) as f64 / events as f64);
    kv("partition_rebuilds", rep.partition_rebuilds);
    kv("retain_rebuild_refusals", rep.retain_rebuild_refusals);
    kv("us_per_event", dt.as_micros() as f64 / events as f64);
    for (k, v) in [
        ("commit_steps", rep.commit_steps),
        ("commit_store_scans", rep.commit_store_scans),
        ("route_probes", rep.route_probes),
        ("key_commits", rep.key_commits),
        ("guard_evals", rep.guard_evals),
        ("time_dropped_total", rep.time_dropped_total as u64),
        ("watermark_lag_max", rep.watermark_lag_max as u64),
        ("partial_carrier_keys", rep.partial_carrier_keys),
        // The tick's own units: carrier slots thrown away, and carrier slots re-validated in place.
        // Both are counted in **slots**, so "the repair went lazy per bound key" is a number.
        ("carrier_slots_reset", rep.carrier_slots_reset),
        ("carrier_slots_revalidated", rep.carrier_slots_revalidated),
        ("keys_live", rep.keys_live),
        ("keys_over_cap", rep.keys_over_cap),
    ] {
        kv(&format!("{k}_per_event"), v as f64 / events as f64);
    }
}

// ---------------- arm: one stamped jump drops the whole store ----------------
//
// The traffic chooses its own timestamps (`Store::append_timed_fields`). A single large jump
// makes every retained event older than the tick's floor, so one tick drops the whole store and
// `store.dropped()` moves -> `global_invalidation` -> every keyed table resets, rebuilding every
// carrier slot it holds (the cost the retention-tick arm prices).

fn timejump(rules: usize, window: usize, events: usize, jump: i64) {
    let horizon = window * 4 + 8;
    let pool = horizon * 8 * std::mem::size_of::<Value>();
    let mut p = Policy::new(timed_schema(1));
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    for r in 0..rules {
        p.add_rule(
            Rule::new(&format!("t{r}"), Mode::Forbid, pattern::past(1, window, hot))
                .on_kind(0)
                .partitioned(&["who"], &[])
                .within(window as i64),
        );
    }
    let caps = Caps {
        max_horizon: horizon,
        max_field_pool_bytes: pool,
        max_time_window: Some(window as i64),
        max_rules: rules + 1,
        max_keys_per_rule: window.min(512).max(1),
        max_state_bytes_per_rule: window * window.min(512) * 4,
        max_state_bytes_total: rules * window * window.min(512) * 4,
        key_materialization: KeyMaterialization::OnCommit,
        max_key_state_bytes_per_rule: 0,
        max_key_state_bytes_per_timed_rule: 0,
        ..Caps::default()
    };
    let out = load(&p, &caps, horizon);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let sch = timed_schema(1);
    let mut st = Store::with_pool(horizon, 64, pool);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    let mut t = 0i64;
    let mut phase1_us = 0u128;
    let mut phase2_us = 0u128;
    let mut refused_prose_bytes = 0usize;
    let mut allocs_at_jump = 0u64;
    for i in 0..events {
        if i == events / 2 {
            t = t.saturating_add(jump);
        } else {
            t = t.saturating_add(1);
        }
        st.append_timed_fields(
            &sch,
            0,
            &[Value::Int((i % window.min(512).max(1)) as i64), Value::Int(1)],
            t,
        )
        .expect("panic-ok: stamps increase monotonically");
        let a0 = ALLOCS.load(std::sync::atomic::Ordering::Relaxed);
        let t0 = Instant::now();
        mon.commit(&l, &st, &mut rep);
        let r = mon.retain_window(&l, &mut st, 1 << 20, &mut rep);
        let dt = t0.elapsed().as_micros();
        if i < events / 2 {
            phase1_us += dt;
        } else {
            phase2_us += dt;
            if i == events / 2 {
                allocs_at_jump = ALLOCS.load(std::sync::atomic::Ordering::Relaxed) - a0;
            }
        }
        if let Err(u) = r {
            refused_prose_bytes += format!("{u:?}").len();
        }
    }
    let mut trunc = 0usize;
    let mut other = 0usize;
    for i in 0..64 {
        let v = mon.decide(
            &l,
            &st,
            &format!("t{}", i % rules),
            &Event::new(0, vec![Value::Int((i % 512) as i64), Value::Int(1)]),
            1 << 20,
            &mut rep,
        );
        let rendered = format!("{v:?}");
        if rendered.contains("Truncated") {
            trunc += 1;
        } else {
            other += 1;
        }
    }
    println!("PROBE timejump rules={rules} window={window} events={events} jump={jump}");
    kv("asks_answered_Uncertified_Truncated", trunc);
    kv("asks_answered_other", other);
    kv("us_per_event_before_jump", phase1_us as f64 / (events / 2) as f64);
    kv("us_per_event_after_jump", phase2_us as f64 / (events - events / 2) as f64);
    kv("allocations_on_the_jump_event", allocs_at_jump);
    kv("refusal_prose_bytes_total", refused_prose_bytes);
    kv("store_len_retained", st.len());
    kv("time_dropped_total", rep.time_dropped_total);
    kv("retain_rebuild_refusals", rep.retain_rebuild_refusals);
    kv("commit_store_scans_per_event", rep.commit_store_scans as f64 / events as f64);
    kv("partition_rebuilds", rep.partition_rebuilds);
    kv("keys_live", mon.keys_live());
}

// ---------------- arm: one wide kind disables the replay arena monitor-wide ----------------
//
// `ReplayArena::reserve` is called once per monitor with the widest plan
// (arity, key_arity); needed = (2 x route_arity + coord_arity) x 32 B against
// `Caps::max_replay_arena_bytes` (default 512). The question is whether one wide kind can push
// that number past the cap and black out every keyed decide, monitor-wide.
//
// What the shipped admission answers: the shape never loads. The partition-scope law requires
// every feed field to be one of the rule's key coordinates, and `admit` caps partition arity at
// 2, so the widest admissible plan is (2 x 2 + 2) x 32 B = 192 B — inside the default cap by
// construction. The arm publishes the load verdict and the refusal rather than asserting,
// because "unreachable through an admitted policy" is the measurement here.

fn wide_policy(fields_n: usize) -> Policy {
    let mut sch = Schema::new();
    let names: Vec<String> = (0..fields_n).map(|i| format!("f{i}")).collect();
    let f: Vec<(&str, Sort)> = names.iter().map(|n| (n.as_str(), Sort::Int)).collect();
    sch.add_kind("ev", &f).expect("panic-ok: fixture kind");
    let mut p = Policy::new(sch);
    let hot = p.add_guard(
        "hot",
        g_cmp(g_field(names[fields_n - 1].as_str()), CmpOp::Eq, g_lit(Value::Int(1))),
    );
    let keys: Vec<&str> = vec![names[0].as_str(), names[1].as_str()];
    let feeds: Vec<&str> = names[2..].iter().map(|n| n.as_str()).collect();
    p.add_rule(
        Rule::new("wide", Mode::Forbid, pattern::past(1, 8, hot))
            .on_kind(0)
            .partitioned(&keys, &feeds),
    );
    p
}

fn arenablackout(arity: usize, asks: usize, arena_cap: usize) {
    let horizon = 512;
    let caps = Caps {
        max_horizon: horizon,
        max_keys_per_rule: 256,
        max_state_bytes_per_rule: 1 << 20,
        max_state_bytes_total: 1 << 21,
        max_replay_arena_bytes: arena_cap,
        ..Caps::default()
    };
    let out = load(&wide_policy(arity), &caps, horizon);
    println!("PROBE arenablackout arity={arity} asks={asks} arena_cap={}", caps.max_replay_arena_bytes);
    kv("arena_needed_bytes_if_admitted", (2 * (arity - 2) + 2 + arity - 2) * std::mem::size_of::<Value>());
    kv("route_arity", arity - 2);
    kv("accepted_at_load", out.accepted());
    for r in &out.refusals {
        kv("refusal", format!("{:?} {}", r.kind, r.measured));
    }
    if !out.accepted() {
        // The wide plan never reaches a monitor, so there is no keyed decide to time: the load
        // verdict is the measurement.
        return;
    }
    let l = out.loaded;
    let mut st = Store::with_pool(horizon, 64, caps.max_field_pool_bytes);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    let fields: Vec<Value> = (0..arity).map(|_| Value::Int(0)).collect();
    for i in 0..64 {
        let mut f = fields.clone();
        f[arity - 1] = Value::Int(1);
        f[0] = Value::Int(i as i64);
        st.append_fields(&l.schema, 0, &f).expect("panic-ok: probe ingests inside the horizon");
        mon.commit(&l, &st, &mut rep);
    }
    let t0 = Instant::now();
    let mut verdicts = 0usize;
    for i in 0..asks {
        let mut f = fields.clone();
        f[arity - 1] = Value::Int(1);
        f[0] = Value::Int((i % 256) as i64);
        let v = mon.decide(&l, &st, "wide", &Event::new(0, f), 4096, &mut rep);
        verdicts += format!("{v:?}").len();
    }
    let dt = t0.elapsed();
    kv("uncertified_arena_full", rep.uncertified_arena_full);
    kv("budget_exhausted", rep.budget_exhausted);
    kv("verdict_prose_bytes_total", verdicts);
    kv("us_per_ask", dt.as_micros() as f64 / asks as f64);
    kv("keys_live", mon.keys_live());
}

// ---------------- arm: the caller's budget does not bound a cold key's probe walk ----------------
//
// The cold build has two phases: a backward **probe** for the span stop, which is bounded only
// by the span bound and the array length (no `steps.charge`, in the span-stop loop of the keyed cold build), then
// the metered fold. So a `decide` with budget=1 still walks the retained store first.

fn budgetless(events: usize, key_stride: i64, budgets: &[usize], keybase: i64, key_div: i64) {
    let horizon = events + 8;
    let pool = horizon * 2 * std::mem::size_of::<Value>();
    let caps = Caps {
        max_horizon: horizon,
        max_field_pool_bytes: pool,
        max_window: 64,
        max_keys_per_rule: events,
        max_state_bytes_per_rule: events * 512,
        max_state_bytes_total: events * 512,
        key_materialization: KeyMaterialization::Lazy,
        max_key_state_bytes_per_rule: 0,
        max_key_state_bytes_per_timed_rule: 0,
        ..Caps::default()
    };
    let mut sch = Schema::new();
    sch.add_kind("ev", &[("who", Sort::Int), ("n", Sort::Int)])
        .expect("panic-ok: fixture kind");
    let mut p = Policy::new(sch);
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("hot_key", Mode::Forbid, pattern::past(1, 8, hot))
            .on_kind(0)
            .partitioned(&["who"], &[]),
    );
    let out = load(&p, &caps, horizon);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let mut st = Store::with_pool(horizon, 64, pool);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    for i in 0..events {
        st.append_fields(&l.schema, 0, &[Value::Int((i as i64) * key_stride), Value::Int(1)])
            .expect("panic-ok: probe ingests inside the horizon");
        mon.commit(&l, &st, &mut rep);
    }
    kv("PROBE budgetless", format!("events={events} stride={key_stride}"));
    kv("store_len", st.len());
    for b in budgets {
        let e0 = rep.rebuild_events;
        let t0 = Instant::now();
        let mut why = 0usize;
        for i in 0..64 {
            let v = mon.decide(
                &l,
                &st,
                "hot_key",
                &ev_int((i as i64 % key_div.max(1) + keybase) * key_stride, 1),
                *b,
                &mut rep,
            );
            why += format!("{v:?}").len();
        }
        let dt = t0.elapsed();
        println!(
            "budget={b} us_per_ask={} rebuild_events_per_ask={:.1} budget_exhausted_total={} prose_bytes={why}",
            dt.as_micros() as f64 / 64.0,
            (rep.rebuild_events - e0) as f64 / 64.0,
            rep.budget_exhausted,
        );
    }
    kv("partition_rebuilds", rep.partition_rebuilds);
    kv("keys_live", mon.keys_live());
}

// ---------------- arms for the published cost counters ----------------
//
// One shape per published cost counter, each with the flat shape beside it as its control. A
// counter that never moves is a claim nobody can falsify, and a counter that moves under *every*
// shape is noise; so each pair here is written to show both halves — the counter moves under the
// hard shape and stays 0 / flat under the ordinary one. The published number, not the wall clock,
// is what these arms print.

/// Content bytes beside charged bytes: the same store, the same pool cap, two payload lengths. The
/// store charges a retained value as one pool slot; `Report::store_content_bytes` is what the
/// retained events actually hold.
fn content_bytes(events: usize, text_len: usize) {
    let horizon = events + 8;
    let caps = Caps {
        max_horizon: horizon,
        ..Caps::default()
    };
    let out = load(&policy_entity(), &caps, horizon);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let sch = schema_entity();
    let mut st = Store::with_pool(horizon, 64, caps.max_field_pool_bytes);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    for i in 0..events {
        let who = format!("k{i}-{}", "x".repeat(text_len));
        st.append(&sch, &ev_entity(&who, 1))
            .expect("panic-ok: probe ingests inside the declared horizon");
        mon.commit(&l, &st, &mut rep);
    }
    println!("PROBE content_bytes events={events} text_len={text_len} payload_bytes={}", events * text_len);
    kv("charged_pool_bytes", rep.store_field_pool_bytes);
    kv("pool_cap_bytes", rep.store_field_pool_cap_bytes);
    kv("store_content_bytes", rep.store_content_bytes);
    kv(
        "content_over_charged",
        rep.store_content_bytes as f64 / rep.store_field_pool_bytes.max(1) as f64,
    );
    kv("pool_refusals", rep.store_field_pool_refusals);
}

/// The key-table ceiling: one keyed rule, one declared `max_key_table_bytes`, key text either long
/// (the table holds the text) or integer (it does not). `key_table_bytes_over_ceiling` is the
/// number that says the declared ceiling did not describe what the table was holding.
fn key_table_ceiling(keys: usize, text_len: usize, as_int_keys: bool) {
    let horizon = keys + 8;
    let declared = 65_536usize;
    let caps = Caps {
        max_keys_per_rule: keys,
        max_horizon: horizon,
        max_state_bytes_per_rule: keys * 4096,
        max_state_bytes_total: keys * 4096,
        max_key_state_bytes_per_rule: 0,
        max_key_state_bytes_per_timed_rule: 0,
        max_fallback_scan_bytes_per_rule: 0,
        max_field_pool_bytes: (keys + 8) * 8 * std::mem::size_of::<Value>(),
        max_key_table_bytes: declared,
        ..Caps::default()
    };
    let pol = if as_int_keys { policy_int_keyed() } else { policy_entity() };
    let out = load(&pol, &caps, horizon);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let sch = if as_int_keys { schema_int() } else { schema_entity() };
    let mut st = Store::with_pool(horizon, 64, caps.max_field_pool_bytes);
    for i in 0..keys {
        let e = if as_int_keys {
            ev_int(i as i64, 1)
        } else {
            ev_entity(&format!("k{i}-{}", "x".repeat(text_len)), 1)
        };
        st.append(&sch, &e)
            .expect("panic-ok: probe ingests inside the declared horizon");
    }
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    for i in 0..keys {
        let e = if as_int_keys {
            ev_int(i as i64, 1)
        } else {
            ev_entity(&format!("k{i}-{}", "x".repeat(text_len)), 1)
        };
        mon.decide(&l, &st, if as_int_keys { "one_hot" } else { "one_hot" }, &e, 4096, &mut rep);
    }
    println!("PROBE key_table_ceiling keys={keys} text_len={text_len} int_keys={as_int_keys} declared_ceiling={declared}");
    kv("max_key_table_bytes", rep.max_key_table_bytes as u64);
    kv("key_table_bytes", rep.key_table_bytes);
    kv("key_table_bytes_peak", rep.key_table_bytes_peak);
    kv("key_table_bytes_over_ceiling", rep.key_table_bytes_over_ceiling);
    kv("route_copy_bytes_held(slot units)", rep.route_copy_bytes_held);
    kv("keys_live", rep.keys_live);
}

/// Probe LENGTH of the two keyed indexes: crafted integer keys that land in one probe slot versus
/// spread keys, same key count, same table. The lookup counts agree; the step counts do not.
fn probe_length(keys: usize, events: usize, crafted: bool) {
    let horizon = keys + events + 8;
    let pool = horizon * 8 * std::mem::size_of::<Value>();
    let caps = Caps {
        max_keys_per_rule: keys,
        max_horizon: horizon,
        max_field_pool_bytes: pool,
        max_state_bytes_per_rule: keys * 256,
        max_state_bytes_total: keys * 256,
        ..Caps::default()
    };
    let out = load(&policy_int_keyed(), &caps, horizon);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let sch = schema_int();
    let slots = jtl0::partition::route_index_slots(keys) as i64;
    let key = |j: usize| -> i64 { if crafted { 1 + j as i64 * slots } else { 1 + j as i64 } };
    let mut st = Store::with_pool(horizon, 64, pool);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    for i in 0..keys {
        st.append(&sch, &ev_int(key(i), 1))
            .expect("panic-ok: probe ingests inside the declared horizon");
        mon.decide(&l, &st, "one_hot", &ev_int(key(i), 1), 4096, &mut rep);
    }
    for i in 0..events {
        st.append(&sch, &ev_int(key(i % keys), 1))
            .expect("panic-ok: probe ingests inside the declared horizon");
        mon.commit(&l, &st, &mut rep);
        mon.decide(&l, &st, "one_hot", &ev_int(key(i % keys), 1), 4096, &mut rep);
    }
    println!("PROBE probe_length keys={keys} events={events} crafted={crafted} index_slots={slots}");
    kv("slot_index_probes(lookups)", rep.slot_index_probes);
    kv("slot_index_probe_steps", rep.slot_index_probe_steps);
    kv("slot_index_probe_len_max", rep.slot_index_probe_len_max);
    kv("route_probes(lookups)", rep.route_probes);
    kv("route_probe_steps", rep.route_probe_steps);
    kv("route_probe_len_max", rep.route_probe_len_max);
    kv(
        "slot_steps_over_probes",
        rep.slot_index_probe_steps as f64 / rep.slot_index_probes.max(1) as f64,
    );
}

/// Probe LENGTH of the kind-name index: declared kind names clustered into one bucket versus spread
/// names, same kind count, same table size. The chain is a property of the policy text, so it is
/// already visible in the load report.
fn kind_probe_length(kinds: usize, clustered: bool) {
    let names = clustered_names(kinds, clustered);
    let mut s = Schema::with_max_kinds(kinds.max(2));
    for nm in &names {
        s.add_kind(nm, &[("a", Sort::Int)])
            .expect("panic-ok: fixture kinds are legal");
    }
    // The chain is measured by one read-only pass over the declared names (`measure_name_probes`),
    // which is what a load does; the schema itself stores no counters, so the 200x lookup loop below
    // is reported as wall time only.
    let mut probe = jtl0::report::ProbeTally::default();
    s.measure_name_probes(&mut probe);
    let lookups = names.len() * 200;
    let mut got = 0usize;
    let t0 = Instant::now();
    for _ in 0..200 {
        for nm in &names {
            if s.kind_id(nm).is_some() {
                got += 1;
            }
        }
    }
    let dt = t0.elapsed();
    println!("PROBE kind_probe_length kinds={} clustered={clustered} index_slots={}", names.len(), s.kind_index_bytes() / jtl0::value::KIND_INDEX_SLOT_BYTES);
    kv("names_declared", names.len());
    kv("kind_name_lookups(measured pass)", probe.kind_name_lookups);
    kv("kind_name_probe_steps", probe.kind_name_probe_steps);
    kv("kind_name_probe_len_max", probe.kind_name_probe_len_max);
    kv(
        "kind_name_steps_over_lookups",
        probe.kind_name_probe_steps as f64 / probe.kind_name_lookups.max(1) as f64,
    );
    kv("kind_id_ns_per_lookup", dt.as_nanos() as f64 / lookups as f64);
    kv("kind_index_bytes", s.kind_index_bytes() as u64);
    kv("lookups_expected", lookups);
    kv("resolved", got);
}

/// Find `kinds` distinct kind names sharing the low bits of `kind_name_hash` (clustered), or the
/// same count of spread names. The clustering search is the same brute force the kind-index arm
/// uses: the names are policy text, so an author can pick them.
fn clustered_names(kinds: usize, clustered: bool) -> Vec<String> {
    if !clustered {
        return (0..kinds).map(|i| format!("s{i:07}")).collect();
    }
    let mask = jtl0::value::kind_index_bytes(kinds) / jtl0::value::KIND_INDEX_SLOT_BYTES - 1;
    let mut seen: Vec<(u64, Vec<String>)> = Vec::new();
    let mut n = 0usize;
    let mut tries = 0usize;
    while n < kinds && tries <= 40_000_000 {
        tries += 1;
        let cand = format!("k{tries:07}");
        let bucket = jtl0::value::kind_name_hash(&cand) & (mask as u64);
        match seen.iter_mut().find(|(b, _)| *b == bucket) {
            Some((_, v)) => {
                v.push(cand);
                if v.len() > n {
                    n = v.len();
                }
            }
            None => seen.push((bucket, vec![cand])),
        }
    }
    seen.into_iter()
        .map(|(_, v)| v)
        .max_by_key(|v| v.len())
        .unwrap_or_default()
}

/// What a retention repair touches, in slots: the carry path (tag-exact, under cap), the reset path
/// forced by an over-cap latch, the reset path forced by a tail that cannot expire on its own tags,
/// and the same shape with no retention at all as the control.
fn carrier_repair(rules: usize, window: usize, events: usize, shape: usize, key_cap: usize) {
    let mut p = Policy::new(timed_schema(1));
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    for r in 0..rules {
        // shape 2: a `prev(k)` carrier never carries position tags, so a cut cannot be carried
        // across it — the rule keeps the whole-table reset. (A `#` counter is untagged too, but its
        // span is unbounded and `rebuild` refuses a rule whose lookback exceeds the retained store
        // before it resets anything, which would measure the refusal rather than the repair.)
        let tail = if shape == 2 {
            pattern::prev(4, hot)
        } else {
            pattern::past(1, window, hot)
        };
        p.add_rule(
            Rule::new(&format!("t{r}"), Mode::Forbid, tail)
                .on_kind(0)
                .partitioned(&["who"], &[])
                .within(window as i64),
        );
    }
    let skip_retain = shape == 3;
    // shape 1 drives more distinct keys than the cap **inside the retained window**, and binds them
    // at decide: that is the path that latches the table over cap, and over cap the carry path is
    // off by law, so the repair is the whole-table reset again. For the other shapes the window holds
    // at most `key_cap` distinct keys, so the carry path stays legal.
    let over_cap_shape = shape == 1;
    let cardinality = if over_cap_shape { key_cap * 4 } else { key_cap };
    let window = if over_cap_shape { window * 4 } else { window };
    let horizon = if skip_retain { events + 8 } else { window + 8 };
    let pool = horizon * 8 * std::mem::size_of::<Value>();
    let caps = Caps {
        max_horizon: horizon,
        max_field_pool_bytes: pool,
        max_time_window: Some(window as i64),
        max_window: window,
        max_rules: rules + 1,
        max_keys_per_rule: key_cap,
        // the eager key-table charge at this shape is the binding term, so the state ceilings are
        // named above it: the arm's subject is what a repair touches, not whether the load fits.
        max_state_bytes_per_rule: (window * key_cap * 8).max(262_144),
        max_state_bytes_total: rules * (window * key_cap * 8).max(262_144),
        key_materialization: KeyMaterialization::OnCommit,
        max_key_state_bytes_per_rule: 0,
        max_key_state_bytes_per_timed_rule: 0,
        ..Caps::default()
    };
    let out = load(&p, &caps, horizon);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let sch = timed_schema(1);
    let mut st = Store::with_pool(horizon, 64, pool);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    let t0 = Instant::now();
    for i in 0..events {
        st.append_timed_fields(
            &sch,
            0,
            &[Value::Int((i % cardinality) as i64), Value::Int(1)],
            i as i64,
        )
        .expect("panic-ok: probe ingests inside the declared horizon");
        mon.commit(&l, &st, &mut rep);
        if over_cap_shape {
            // Bind at decide, so the above-cap key set walks the cap and latches the table.
            mon.decide(
                &l,
                &st,
                "t0",
                &Event::new(0, vec![Value::Int((i % cardinality) as i64), Value::Int(1)]),
                1 << 20,
                &mut rep,
            );
        }
        if !skip_retain {
            let _ = mon.retain_window(&l, &mut st, 1 << 20, &mut rep);
        }
    }
    let dt = t0.elapsed();
    println!("PROBE carrier_repair rules={rules} window={window} events={events} shape={shape} key_cap={key_cap}");
    kv("carrier_slots_reset", rep.carrier_slots_reset);
    kv("carrier_slots_revalidated", rep.carrier_slots_revalidated);
    kv("resident_carriers_kept", rep.resident_carriers_kept);
    kv("partition_rebuilds", rep.partition_rebuilds);
    kv("commit_store_scans", rep.commit_store_scans);
    kv("keys_over_cap", rep.keys_over_cap);
    kv("keys_live", rep.keys_live);
    kv("keys_eagerly_refused", rep.keys_eagerly_refused);
    kv("keys_materialized_eagerly", rep.keys_materialized_eagerly);
    kv("time_dropped_total", rep.time_dropped_total as u64);
    kv("uncertified_key_cap", rep.uncertified_key_cap);
    kv("us_per_event", dt.as_micros() as f64 / events as f64);
}

/// Denial payload bytes: the same rule, a horizon-wide window versus a narrow one. The ceiling
/// bounds the monitor's reused buffer; these are the bytes the caller is handed.
fn denial_bytes(window: usize, decisions: usize) {
    let mut p = Policy::new(schema_int());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(Rule::new("wide_hot", Mode::Forbid, pattern::past(1, window, hot)).on_kind(0));
    let caps = Caps {
        max_window: window,
        max_horizon: window,
        max_state_bytes_per_rule: window * 64,
        max_state_bytes_total: window * 64,
        max_field_pool_bytes: window * 8 * std::mem::size_of::<Value>(),
        ..Caps::default()
    };
    let out = load(&p, &caps, window);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let sch = schema_int();
    let mut st = Store::with_pool(window, 64, window * 8 * std::mem::size_of::<Value>());
    for i in 0..window {
        st.append(&sch, &ev_int((i % 64) as i64, 1))
            .expect("panic-ok: probe ingests inside the declared horizon");
    }
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    let mut denies = 0usize;
    for _ in 0..decisions {
        let v = mon.decide(&l, &st, "wide_hot", &ev_int(1, 1), 1 << 20, &mut rep);
        if matches!(v, jtl0::eval::Verdict::Deny(_)) {
            denies += 1;
        }
    }
    println!("PROBE denial_bytes window={window} decisions={decisions}");
    kv("denies", denies);
    kv("denial_payload_bytes", rep.denial_payload_bytes);
    kv("denial_payload_bytes_max", rep.denial_payload_bytes_max);
    kv(
        "denial_payload_bytes_per_denial",
        rep.denial_payload_bytes as f64 / denies.max(1) as f64,
    );
    kv("max_denial_payload_bytes(ceiling)", rep.max_denial_payload_bytes as u64);
    kv("payload_bytes_held(slot buffers)", rep.payload_bytes_held);
    kv("payload_oversize", rep.payload_oversize);
}

/// Retained capacity after a trim: the store that grew and was cut, versus the store that was
/// declared at the size it kept. `store_capacity_retained_bytes` is what the arrays still reserve;
/// `store_content_bytes` is what they are being used for.
fn trim_capacity(events: usize, keep: usize, pre_sized: usize) {
    let horizon = events + 8;
    // pre_sized = 1: the store is declared around the window it keeps, so a cut has nothing to
    // release. pre_sized = 0: it is declared for the whole stream, so the cut leaves the reservation.
    let reserved = if pre_sized != 0 { keep + 8 } else { horizon };
    let caps = Caps { max_horizon: horizon, ..Caps::default() };
    let out = load(&timed_policy(0, keep as i64), &caps, horizon);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let sch = timed_schema(1);
    // Priced by the schema's declared width, so the number this arm prints is the reservation the
    // policy actually needs and the release measures what a cut made slack, not what a 4x guess
    // over-paid at construction.
    let mut st = Store::with_declared_pool(reserved, reserved, &sch);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    let mut trimmed = 0usize;
    for i in 0..events {
        st.append_timed_fields(&sch, 0, &[Value::Int((i % 16) as i64), Value::Int(1)], i as i64)
            .expect("panic-ok: probe ingests inside the declared horizon");
        mon.commit(&l, &st, &mut rep);
        if mon.retain_window(&l, &mut st, 1 << 20, &mut rep).is_ok() {
            trimmed += 1;
        }
    }
    // The levels as the tick loop left them: the window is what the policy asked to keep, and the
    // reservation is what the store is still holding for it.
    let st_len_after_ticks = st.len();
    let content_after_ticks = rep.store_content_bytes;
    let capacity_after_ticks = rep.store_capacity_retained_bytes;
    st.truncate_to(1);
    mon.commit(&l, &st, &mut rep);
    println!("PROBE trim_capacity events={events} keep={keep} pre_sized={pre_sized} reserved={reserved}");
    kv("ticks_that_trimmed", trimmed);
    kv("store_len_after_ticks", st_len_after_ticks);
    kv("store_content_bytes_after_ticks", content_after_ticks);
    kv("store_capacity_retained_bytes", capacity_after_ticks);
    kv("store_time_index_bytes", rep.store_time_index_bytes);
    kv("store_capacity_released_bytes", rep.store_capacity_released_bytes);
    kv("store_capacity_releases", rep.store_capacity_releases);
    kv("pool_regrowths", st.field_pool_regrowths() as u64);
    kv("entry_regrowths", st.regrowths() as u64);
    kv(
        "capacity_over_content_after_ticks",
        capacity_after_ticks as f64 / content_after_ticks.max(1) as f64,
    );
    // Then the hard cut: everything but one event. The content falls to a hundred bytes; whether the
    // reservation follows it is the whole question this counter answers.
    kv("store_len_after_cut_to_1", st.len());
    kv("store_content_bytes_after_cut_to_1", rep.store_content_bytes);
    kv(
        "capacity_over_content_after_cut",
        rep.store_capacity_retained_bytes as f64 / rep.store_content_bytes.max(1) as f64,
    );
    kv("pool_bytes(charged)", rep.store_field_pool_bytes);
}

/// A keyed rule over integer keys — the shape the entity-key arms use, with the key text taken out.
fn policy_int_keyed() -> Policy {
    let mut p = Policy::new(schema_int());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("one_hot", Mode::Forbid, pattern::past(1, 8, hot))
            .on_kind(0)
            .partitioned(&["who"], &[]),
    );
    p
}

fn policy_int_plain() -> Policy {
    let mut p = Policy::new(schema_int());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(Rule::new("plain_hot", Mode::Forbid, pattern::past(1, 8, hot)).on_kind(0));
    p
}

fn main() {
    let argv: Vec<String> = std::env::args().collect();
    let mode = argv.get(1).map(|s| s.as_str()).unwrap_or("text-store");
    let a = argv.get(2).and_then(|s| s.parse().ok()).unwrap_or(256);
    let b = argv.get(3).and_then(|s| s.parse().ok()).unwrap_or(4096);
    match mode {
        "text-store" => text_store(a, b),
        "value-ceiling" => value_ceiling(a, b, &argv),
        "text-keys" => text_keys(a, b, argv.get(4).and_then(|s| s.parse::<usize>().ok()).map(|v| v != 0).unwrap_or(false), argv.get(5).and_then(|s| s.parse::<usize>().ok()).map(|v| v != 0).unwrap_or(false)),
        "key-total" => key_total(a, b),
        "fanout" => fanout(a, b),
        "fanout-rules" => fanout_rules(a, b, argv.get(4).and_then(|s| s.parse().ok()).unwrap_or(2048)),
        "bypass" => bypass(a, b),
        "churn" => churn(a, b, argv.get(4).and_then(|s| s.parse().ok()).unwrap_or(16), argv.get(5).map(|s| s == "same").unwrap_or(false)),
        "refusal" => refusal(a, b, argv.get(4).and_then(|s| s.parse().ok()).unwrap_or(4096)),
        "oracle" => oracle_probe(a),
        "star-admit" => star_admit(a),
        "idmiss" => idmiss(a, b),
        "parse" => parse_probe(a),
        "hashcluster" => hashcluster(a, b),
        "hashkinds" => hashkinds(a),
        "retain" => retain(a, b),
        "cutcost" => cutcost(a),
        "kindplan" => kindplan(a, b),
        "refuseload" => refuseload(a, b, argv.get(4).and_then(|s| s.parse().ok()).unwrap_or(512)),
        "routechurn" => routechurn(a),
        "retentiondefeat" => retentiondefeat(a, b as i64, argv.get(4).and_then(|s| s.parse::<usize>().ok()).unwrap_or(0)),
        "timejump" => timejump(a, b, argv.get(4).and_then(|s| s.parse().ok()).unwrap_or(2048), argv.get(5).and_then(|s| s.parse().ok()).unwrap_or(1_000_000)),
        "arenablackout" => arenablackout(a, b, argv.get(4).and_then(|s| s.parse().ok()).unwrap_or(512)),
        "budgetless" => budgetless(
            a,
            b as i64,
            &[argv.get(4).and_then(|s| s.parse().ok()).unwrap_or(64)],
            argv.get(5).and_then(|s| s.parse().ok()).unwrap_or(0),
            argv.get(6).and_then(|s| s.parse().ok()).unwrap_or(64i64),
        ),
        "tickcost" => tickcost(a, b, argv.get(4).and_then(|s| s.parse().ok()).unwrap_or(4096), argv.get(5).and_then(|s| s.parse::<usize>().ok()).map(|v| v != 0).unwrap_or(false), argv.get(6).and_then(|s| s.parse().ok()).unwrap_or(512)),
        "content-bytes" => content_bytes(a, b),
        "key-table-ceiling" => key_table_ceiling(a, b, argv.get(4).and_then(|s| s.parse::<usize>().ok()).map(|v| v != 0).unwrap_or(false)),
        "probe-length" => probe_length(a, b, argv.get(4).and_then(|s| s.parse::<usize>().ok()).map(|v| v != 0).unwrap_or(false)),
        "kind-probe-length" => kind_probe_length(a, b != 0),
        "carrier-repair" => carrier_repair(a, b, argv.get(4).and_then(|s| s.parse().ok()).unwrap_or(512), argv.get(5).and_then(|s| s.parse().ok()).unwrap_or(0), argv.get(6).and_then(|s| s.parse().ok()).unwrap_or(64)),
        "denial-bytes" => denial_bytes(a, b),
        "trim-capacity" => trim_capacity(a, b, argv.get(4).and_then(|s| s.parse().ok()).unwrap_or(0)),
        "widenial" => widenial(a, b, argv.get(4).and_then(|s| s.parse().ok()).unwrap_or(jtl0::state::DEFAULT_MAX_WITNESS_QUEUE_BYTES)),
        other => {
            println!("unknown probe mode {other}");
            std::process::exit(2);
        }
    }
}
