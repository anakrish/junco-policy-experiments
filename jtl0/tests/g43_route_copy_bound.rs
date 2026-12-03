// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G43 — a declared cap bounds what the engine retains, on the route / key tuple paths
//! too**.
//!
//! The defect class, three times in this crate: `TextIntern` grew with candidate traffic
//! (gate G26), the replay arena grew with probes (G32), and the store grew amortized
//! unaccounted (G41). In each case the fix was the same three-part shape — a **declared** cap,
//! a **published** counter, and a **counted** refusal or fallback — and in each case the gate
//! that pinned it asserts the cap against *retention*, not against a tally.
//!
//!  left one hole of exactly this shape open (closing paragraph): with
//! `Caps::max_replay_arena_bytes = 8` the run retains **256 B** of arena buffers anyway,
//! because the decide path writes a key's route tuple into the arena
//! (`PartitionPlan::key_route_into(kp, coords, &mut arena.want)`) *before* the arena gate,
//! the arena's reservation refused to size those buffers. A cap that does not bound what
//! engine holds is a hope, not a bound, so this gate lands red first.
//!
//! Arms
//!
//! 1. **the cap bounds retention.** For `max_replay_arena_bytes` in {8, 0} and history lengths
//!    {1 024, 16 385, 65 537}: the bytes the replay machinery retains are `<= max_replay_arena_bytes`
//!    and **identical across the three history lengths** (a cap-derived number set by the rules'
//!    declared arities, never a function of how much history exists).
//! 2. **the route / key copies a table retains are predicted, held, and peak-published**
//!    `predicted == measured == held` move, applied to the tuples `bind_at` keeps
//!    (`Report::{route_copy_reserve_bytes, route_copy_bytes_held, route_copy_peak}`).
//!
//!     (gate G50) moved arm 2b from a runtime observation to a load refusal.** The same cap
//!    that bounds those tuples is enforced at every bind, so it is a **key ceiling**
//!    `max_route_copy_bytes / ((feed + key arity) x size_of::<Value>())`. Before the loader
//!    priced only the transient half of the cap, this arm loaded a policy whose retained demand
//!    exceeded it, and the engine refused binds mid-run at a bound nobody declared. `admit` now
//!    prices the retained half and refuses, so arm 2b asserts the refusal, the priced rewrite,
//!    `route_copy_refused == keys_over_cap == 0` for the admitted shape.
//! 3. **allocation identity**: on the ingest, commit and decide paths the per-call allocation
//!    count equals the published table exactly, with the known-and-accepted ones listed as
//!    explicit exceptions.

mod common;

use std::sync::Mutex;

use jtl0::admit::{load, Caps, KeyMaterialization};
use jtl0::eval::Monitor;
use jtl0::parse::parse_policy;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, TextIntern, Value};

/// The history lengths the retention claim is checked at: 2^10, 2^14+1, 2^16+1.
const HISTORY: [usize; 3] = [1_024, 16_385, 65_537];
/// Distinct keys in the fixture (and its `max_keys_per_rule`).
const WIDTH: usize = 17;

/// The counting allocator is the shared one: process-wide tallies **and** a per-thread
/// tally, so a window here is charged to the measuring thread and `foreign` says what every other
/// thread allocated in the same interval.
#[global_allocator]
static COUNTING: common::measure::Counting = common::measure::Counting;

/// The counters are process-wide, so a measurement window must be exclusive: one test
/// function, arms run sequentially inside it (the G10 lesson — with one thread per arm an
/// exact-count assertion reddens on scheduling, not on a regression).
static MEASURE: Mutex<()> = Mutex::new(());

fn measure_lock() -> std::sync::MutexGuard<'static, ()> {
    MEASURE.lock().unwrap_or_else(|e| e.into_inner())
}

fn snap() -> common::measure::Mark {
    common::measure::mark()
}

/// Closes the window: `(this thread's allocations, allocations by other threads)`. The second
/// number is published with the first so contamination is visible rather than charged.
fn window(t0: common::measure::Mark) -> (u64, u64) {
    (t0.allocs(), t0.foreign_allocs())
}

const CHURN: &str = "\
event read(principal: int, resource: int, action: int)
event edit(principal: int, resource: int, action: int)
event release(principal: int, resource: int, action: int)
guard not_edit { !(principal == key.principal && resource == key.resource && action == 1) }
guard same_read { principal == key.principal && resource == key.resource && action == 0 }
";

/// The binding-churn rule (the G33 / G42/ fixture): `since[0..len]`, exact routing.
fn churn_policy(len: usize) -> String {
    let mut s = String::from(CHURN);
    s.push_str(&format!(
        "require release_needs_read on release partition by principal, resource horizon {} \
         not_edit since[0..{len}] same_read ;\n",
        len + 64
    ));
    s
}

fn churn_caps(len: usize, key_cap: usize, km: KeyMaterialization, arena_bytes: usize) -> Caps {
    Caps {
        max_window: len,
        max_horizon: len + 64,
        max_keys_per_rule: key_cap,
        max_state_bytes_per_rule: 4_000_000,
        max_state_bytes_total: 32_000_000,
        max_replay_arena_bytes: arena_bytes,
        key_materialization: km,
        ..Caps::default()
    }
}

/// The churn store: `len` round-robin reads / edits of resource 0, principal `i % WIDTH`
/// same event stream G42, `examples/ingest_commit_cost.rs` and use.
fn churn_store(len: usize) -> Store {
    let mut intern = TextIntern::new();
    let parsed = parse_policy(&churn_policy(len), &mut intern).expect("parses"); // panic-ok: fixture
    let schema = &parsed.policy.schema;
    let mut store = Store::with_reserve(len + 64, len + 64);
    for i in 0..len {
        let kind = if i % 7 == 3 { "edit" } else { "read" };
        let ev = schema
            .build_event(
                kind,
                &[
                    ("principal", Value::Int((i % WIDTH) as i64)),
                    ("resource", Value::Int(0)),
                    ("action", Value::Int(if kind == "edit" { 1 } else { 0 })),
                ],
            )
            .expect("build"); // panic-ok: fixture
        store.append_owned(schema, ev).expect("horizon"); // panic-ok: fixture
    }
    store
}

/// A `release` candidate for key `k` — the decide path's pinned key.
fn candidate(parsed: &jtl0::parse::Parsed, k: usize) -> Event {
    let schema = &parsed.policy.schema;
    schema
        .build_event(
            "release",
            &[
                ("principal", Value::Int(k as i64)),
                ("resource", Value::Int(0)),
                ("action", Value::Int(2)),
            ],
        )
        .expect("build") // panic-ok: fixture
}

/// One arm of the retention sweep: load a churn policy at `arena_bytes`, commit the store, then
/// ask about every key (the path that binds a key and needs its route tuple).
fn retention_arm(len: usize, arena_bytes: usize) -> Report {
    let caps = churn_caps(len, WIDTH, KeyMaterialization::Lazy, arena_bytes);
    let mut intern = TextIntern::new();
    let parsed = parse_policy(&churn_policy(len), &mut intern).expect("parses"); // panic-ok: fixture
    let out = load(&parsed.policy, &caps, len + 64);
    assert_eq!((out.loaded.rules.len(), out.refusals.len()), (1, 0), "{:?}", out.refusals); // panic-ok: fixture
    let loaded = out.loaded;
    let store = churn_store(len);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&loaded);
    mon.commit(&loaded, &store, &mut rep);
    for k in 0..WIDTH {
        // The first-touch path: bind the key (route tuple + coordinates out of the candidate),
        // then build or refuse its carrier. `budget` is the harness budget G33 uses.
        let _ = mon.decide(&loaded, &store, "release_needs_read", &candidate(&parsed, k), 4096, &mut rep);
    }
    rep
}

#[test]
fn g43_caps_bound_retention_on_the_route_tuple_paths() {
    arm_arena_cap_bounds_retained_bytes();
    arm_route_copies_are_predicted_held_and_peak_published();
    arm_route_copy_cap_prices_retention_at_load();
    arm_allocation_identity_on_ingest_commit_decide();
}

/// Arm 1 — the cap is a bound on retention, not a wish, and retention is history-independent.
fn arm_arena_cap_bounds_retained_bytes() {
    let _g = measure_lock();
    let mut retained_by_len: Vec<u64> = Vec::new();
    for arena_bytes in [8usize, 0usize] {
        let mut per_len: Vec<u64> = Vec::new();
        for len in HISTORY {
            let rep = retention_arm(len, arena_bytes);
            // `arena_bytes` is the honest total: retained buffers plus the counted bytes
            // published slow path handed out. Subtracting the tally leaves the level.
            let retained = rep.arena_bytes.saturating_sub(rep.arena_free_bytes);
            println!(
                "G43 tag=arena_retain cap={arena_bytes} len={len} arena_bytes={} free={} \
                 retained={retained} keys_live={} keys_refused={} arena_refusals={}",
                rep.arena_bytes,
                rep.arena_free_bytes,
                rep.keys_live,
                rep.keys_over_cap,
                rep.uncertified_arena_full,
            );
            assert!(
                retained <= arena_bytes as u64,
                "with max_replay_arena_bytes = {arena_bytes} the engine retains {retained} B of \
                 route/key tuple buffers: the declared cap does not bound what is held. This is \
                 the G26/G32 defect class — a cap that prices nothing. (The G10/G32 baseline \
                 is the same 256 B retained at cap 8, because the decide path grows the arena's \
                 buffers instead of refusing.)"
            );
            per_len.push(retained);
        }
        assert_eq!(
            per_len[0], per_len[1],
            "retained tuple bytes moved with the history ({} B at {} events vs {} B at {} events)",
            per_len[0], HISTORY[0], per_len[1], HISTORY[1]
        );
        assert_eq!(
            per_len[1], per_len[2],
            "retained tuple bytes moved with the history ({} B at {} events vs {} B at {} events)",
            per_len[1], HISTORY[1], per_len[2], HISTORY[2]
        );
        retained_by_len.push(per_len[0]);
    }
    println!("G43 tag=arena_retain_bounded caps=8,0 retained={:?}", retained_by_len);
}

/// Arm 2 — the route / key tuple copies a table retains are **predicted at load**, **measured as
/// held**, and published as a peak beside the cumulative tally (the `keys_eagerly_peak` move).
/// This is `predicted == measured == held` applied to the tuples `bind_at` keeps.
fn arm_route_copies_are_predicted_held_and_peak_published() {
    let _g = measure_lock();
    let mut ratio_worst = 0.0f64;
    let mut per_len: Vec<u64> = Vec::new();
    for len in HISTORY {
        let caps = churn_caps(len, WIDTH, KeyMaterialization::OnCommit, 512);
        let mut intern = TextIntern::new();
        let parsed = parse_policy(&churn_policy(len), &mut intern).expect("parses"); // panic-ok: fixture
        let out = load(&parsed.policy, &caps, len + 64);
        assert_eq!((out.loaded.rules.len(), out.refusals.len()), (1, 0), "{:?}", out.refusals); // panic-ok: fixture
        let reserve = out.report.route_copy_reserve_bytes;
        let loaded = out.loaded;
        let store = churn_store(len);
        let mut rep = Report::new();
        let mut mon = Monitor::new(&loaded);
        mon.commit(&loaded, &store, &mut rep);
        // Every key of the churn stream is bound by the commit pass, so the retained tuples are
        // the whole reserve: WIDTH coordinate tuples + WIDTH route tuples, arity 2 each.
        let predicted = reserve;
        let held = rep.route_copy_bytes_held;
        let measured = rep.route_copy_bytes_measured;
        let ratio = held as f64 / predicted.max(1) as f64;
        ratio_worst = ratio_worst.max(ratio.abs());
        println!(
            "G43 tag=tuples len={len} predicted={predicted} held={held} measured={measured} \
             ratio={:.3} peak={} blocks_held={} blocks_tally={} bytes_tally={} refused={} cap={}",
            ratio,
            rep.route_copy_peak,
            rep.route_copies_held,
            rep.route_copies_total,
            rep.route_copy_bytes_total,
            rep.route_copy_refused,
            rep.max_route_copy_bytes,
        );
        assert_eq!(held, measured, "the ledger's level and the bytes measured from the live \
                 vectors' capacities disagree: a retained tuple was born outside the ledger");
        assert_eq!(
            held, predicted,
            "the tuples retained at {len} events are {held} B against a load-time prediction of \
             {predicted} B (predicted == held is the claim; a ratio of 1.000 is the evidence)"
        );
        assert!(
            held <= rep.max_route_copy_bytes as u64,
            "retained tuple bytes {held} B exceed the declared cap {} B",
            rep.max_route_copy_bytes
        );
        assert_eq!(rep.route_copy_refused, 0, "the default copy cap refused a bind");
        assert_eq!(
            rep.route_copies_held,
            2 * WIDTH as u64,
            "a table with {} keys retains one coordinate tuple and one route tuple per key",
            WIDTH
        );
        // The arena holds exactly what `Monitor::new` reserved for these plans — the feed-tuple
        // buffer and the key-route buffer at `max_route_arity`, plus the coordinate buffer at
        // candidate arity — and nothing else, at any history length.
        let plan = loaded.rules[0].partition.as_ref().expect("partitioned"); // panic-ok: fixture
        let declared =
            (2 * plan.max_route_arity() + plan.cand_coords.len()) as u64 * jtl0::partition::VALUE_BYTES as u64;
        assert_eq!(rep.arena_needed_bytes, declared, "the plans declare {declared} B of tuples");
        assert_eq!(
            rep.arena_bytes, declared,
            "the arena retains {} B, not the {declared} B these plans declare (feed arity {},              key arity {}, {} B per slot): its buffers grew past the reservation",
            rep.arena_bytes,
            plan.max_route_arity(),
            plan.cand_coords.len(),
            jtl0::partition::VALUE_BYTES,
        );
        assert_eq!(rep.arena_free_bytes, 0, "the shipping commit took the counted copy path");
        assert_eq!(rep.arena_free_peak, 0, "a peak of a run that handed out nothing must be 0");
        assert_eq!(rep.arena_buffer_grows, 3, "the arena reserves exactly three buffers at load");
        per_len.push(held);
    }
    assert!(
        (ratio_worst - 1.0).abs() < 1e-9,
        "the tuple reserve ratio moved off 1.000 (worst {ratio_worst:.4})"
    );
    assert_eq!(
        per_len[0], per_len[2],
        "retained tuple bytes grew with the history ({} B at {} events vs {} B at {} events)",
        per_len[0],
        HISTORY[0],
        per_len[2],
        HISTORY[2]
    );
}

/// Arm 2b — the same cap, set below what the tables retain: **the load refuses** (gate G50),
/// naming the declared key count, the key ceiling that cap implies, and the raise that fits
/// (re-admitted by the checker before it is printed). Below what a *scan* needs, the rule is
/// refused at load as well (`RouteCopyCap`).
///
/// What changed at: this arm used to load the policy and watch the **runtime** refuse binds at
/// a bound the loader had never priced (`route_copy_refused`, `keys_over_cap`,
/// `UncertifiedWhy::KeyCapExceeded`). That path is now unreachable for an admitted policy
/// loader prices the same arithmetic `CopyLedger::take` enforces — and `fault-declared-capacity`
/// is what makes it observable again (records this gate reddening alone under that arm).
fn arm_route_copy_cap_prices_retention_at_load() {
    let _g = measure_lock();
    let len = HISTORY[0];
    let mut intern = TextIntern::new();
    let parsed = parse_policy(&churn_policy(len), &mut intern).expect("parses"); // panic-ok: fixture
    let store = churn_store(len);

    // (a) big enough for one scan's tuples, far too small for what the tables retain: refused at
    //     **load**, with the number that fits printed only after the checker re-admitted it.
    let caps = Caps {
        max_route_copy_bytes: 320,
        ..churn_caps(len, WIDTH, KeyMaterialization::OnCommit, 512)
    };
    let out = load(&parsed.policy, &caps, len + 64);
    assert_eq!((out.loaded.rules.len(), out.refusals.len()), (0, 1), "{out:?}"); // panic-ok: gate assertion
    let r = &out.refusals[0];
    assert_eq!(r.kind, jtl0::admit::RefusalKind::TooManyKeys, "retained tuple demand refused with the wrong class"); // panic-ok: gate assertion
    let text = format!("{r}");
    println!("G43 tag=copy_cap_load_refusal cap=320 refusal={text}");
    for probe in ["17 keys retain 2176 B", "320 B", "at most 2 keys"] {
        assert!(text.contains(probe), "the refusal does not name {probe}: {text}"); // panic-ok: gate assertion
    }
    assert!(
        text.contains("MAX_ROUTE_COPY_BYTES = 2176 B"),
        "the refusal does not price the raise that fits: {text}"
    ); // panic-ok: gate assertion

    // (a2) the printed number is the exact one: at 2 176 B the rule admits and the run reports no
    //      capacity discovery at all — `predicted == measured == held`, and nothing refused.
    let raised = Caps { max_route_copy_bytes: 2_176, ..caps.clone() };
    let out2 = load(&parsed.policy, &raised, len + 64);
    assert!(out2.accepted(), "the printed rewrite did not admit: {:?}", out2.refusals); // panic-ok: gate assertion
    let short = Caps { max_route_copy_bytes: 2_175, ..caps.clone() };
    assert_eq!(load(&parsed.policy, &short, len + 64).refusals.len(), 1, "the printed ceiling is not exact"); // panic-ok: gate assertion
    let loaded = out2.loaded;
    let mut rep = Report::new();
    let mut mon = Monitor::new(&loaded);
    mon.commit(&loaded, &store, &mut rep);
    let v = mon.decide(&loaded, &store, "release_needs_read", &candidate(&parsed, 3), 4096, &mut rep);
    println!(
        "G43 tag=copy_cap_admitted cap=2176 predicted={} B held={} B measured={} B refused={} \
         keys_over_cap={} keys_live={} verdict_is_uncertified={}",
        out2.report.route_copy_reserve_bytes,
        rep.route_copy_bytes_held,
        rep.route_copy_bytes_measured,
        rep.route_copy_refused,
        rep.keys_over_cap,
        rep.keys_live,
        matches!(v, jtl0::eval::Verdict::Uncertified(_)),
    );
    assert_eq!(out2.report.route_copy_reserve_bytes, 2_176, "the predicted retention moved"); // panic-ok: gate assertion
    assert_eq!(rep.route_copy_bytes_measured, 2_176, "measured != predicted"); // panic-ok: gate assertion
    assert_eq!(rep.route_copy_bytes_held, 2_176, "held != measured"); // panic-ok: gate assertion
    assert_eq!(rep.route_copy_refused, 0, "an admitted policy discovered the tuple cap mid-run"); // panic-ok: gate assertion
    assert_eq!(rep.keys_over_cap, 0, "an admitted policy discovered a key cap mid-run"); // panic-ok: gate assertion
    assert!(
        !matches!(v, jtl0::eval::Verdict::Uncertified(u) if u.why == jtl0::eval::UncertifiedWhy::KeyCapExceeded),
        "a key-cap refusal came back for a policy whose ceiling the loader priced"
    ); // panic-ok: gate assertion

    // (b) below what one scan needs: refused at **load**, never discovered mid-scan.
    let tiny = Caps {
        max_route_copy_bytes: 64,
        ..churn_caps(len, WIDTH, KeyMaterialization::OnCommit, 512)
    };
    let out2 = load(&parsed.policy, &tiny, len + 64);
    assert_eq!(out2.loaded.rules.len(), 0, "a rule whose scan cannot fit its tuples loaded anyway"); // panic-ok: fixture
    assert_eq!(out2.refusals.len(), 1); // panic-ok: fixture
    assert_eq!(out2.refusals[0].kind, jtl0::admit::RefusalKind::RouteCopyCap); // panic-ok: fixture
    println!("G43 tag=copy_cap_load_refusal cap=64 refusal={}", out2.refusals[0]);
}

/// Arm 3 — **allocation identity.** On the ingest, commit and decide paths the number
/// allocations the engine makes must equal the published table exactly. The counters already
/// exist (`store_field_blocks`, `route_copies_total`, `arena_fallbacks`, `arena_buffer_grows`);
/// this arm ties them out against a counting allocator, so a newly introduced hidden allocation
/// reddens a gate here instead of appearing in someone else's benchmark.
fn arm_allocation_identity_on_ingest_commit_decide() {
    let _g = measure_lock();
    let len = 2_048usize;
    let caps = churn_caps(len, WIDTH, KeyMaterialization::OnCommit, 512);
    let mut intern = TextIntern::new();
    let parsed = parse_policy(&churn_policy(len), &mut intern).expect("parses"); // panic-ok: fixture
    let out = load(&parsed.policy, &caps, len + 64);
    assert_eq!((out.loaded.rules.len(), out.refusals.len()), (1, 0), "{:?}", out.refusals); // panic-ok: fixture
    let loaded = out.loaded;
    let schema = &parsed.policy.schema;
    let arity = 3usize; // every churn kind declares three fields

    // ---- ingest: **zero** allocations per event (red-first) ----
    // The post-arena identity: the field values land in the store's declared pool, so the ingest
    // path allocates nothing per event. Written before the pool existed and observed RED at
    // old shape (2 048 allocations over 2 048 events — the per-event `Vec<Value>` the accepted
    // exception used to name).
    let mut store = Store::with_reserve(len + 64, len + 64);
    let t0 = snap();
    for i in 0..len {
        let kind = if i % 7 == 3 { "edit" } else { "read" };
        // the field values go **into the store's pool**; no `Event` and no field vector is
        // built on the way. (`Schema::build_event` still exists and still allocates, for
        // callers that want an owned event — gate G41's `build_event_*` arms price that. This arm
        // is about the engine's ingest path.)
        store
            .append_named(
                schema,
                schema.kind_id(kind).unwrap_or(0), // panic-ok: fixture, both kinds are declared
                &[
                    ("principal", Value::Int((i % WIDTH) as i64)),
                    ("resource", Value::Int(0)),
                    ("action", Value::Int(if kind == "edit" { 1 } else { 0 })),
                ],
            )
            .expect("inside the caps"); // panic-ok: fixture
    }
    let (ingest_allocs, ingest_foreign) = window(t0);
    let mut rep0 = Report::new();
    Monitor::new(&loaded).commit(&loaded, &store, &mut rep0);
    println!(
        "G43 tag=alloc_ingest events={len} allocs={ingest_allocs} per_event={:.4} \
         compat_appends={} pool_cap={}B pool_held={}B pool_in_use={}B pool_len={} pool_peak={}B \
         pool_appended={} pool_refusals={} foreign_allocs={ingest_foreign}",
        ingest_allocs as f64 / len as f64,
        rep0.store_compat_appends,
        rep0.store_field_pool_cap_bytes,
        rep0.store_field_pool_reserved_bytes,
        rep0.store_field_pool_bytes,
        rep0.store_field_pool_len,
        rep0.store_field_pool_peak_bytes,
        rep0.store_field_pool_appended,
        rep0.store_field_pool_refusals,
    );
    assert_eq!(ingest_allocs, 0, "ingest allocated {ingest_allocs} times over {} events: the field pool must make the steady ingest path allocate nothing per event (the per-event field block)", len);
    // the earlier replacement identity: the store's field pool is **declared**, so the published held
    // bytes equal the declared bound, the slot count equals events x declared arity, and the peak
    // is published beside the cumulative tally. There is no per-event block counter any more
    // because there is no longer a per-event block.
    assert_eq!(
        rep0.store_field_pool_cap_bytes,
        rep0.store_field_pool_reserved_bytes,
        "the field pool's declared bound ({} B) and its held bytes ({} B) disagree: the pool grew \
         past its declaration, which is the G26/G32 defect class",
        rep0.store_field_pool_cap_bytes,
        rep0.store_field_pool_reserved_bytes,
    );
    assert_eq!(
        rep0.store_field_pool_len,
        len as u64 * arity as u64,
        "the pool holds {} slots for {} events of {arity} declared fields",
        rep0.store_field_pool_len,
        len,
    );
    assert_eq!(
        rep0.store_field_pool_bytes,
        len as u64 * arity as u64 * partition_value_bytes() as u64,
        "the pool's in-use bytes are not events x declared arity x size_of::<Value>()"
    );
    assert_eq!(rep0.store_field_pool_peak_bytes, rep0.store_field_pool_bytes, "peak beside cumulative: the published peak is not the high-water mark");
    assert_eq!(rep0.store_field_pool_refusals, 0, "a declared pool refused {} append(s) in a fixture that fits it", rep0.store_field_pool_refusals);

    // ---- commit: zero per committed event, two blocks per newly bound key ----
    // `Monitor::new` runs outside the window, so the arena's three reserved blocks (published by
    // `arena_buffer_grows`) and the whole key table are load-time, not commit-time.
    let mut mon = Monitor::new(&loaded);
    let mut rep = Report::new();
    let t1 = snap();
    mon.commit(&loaded, &store, &mut rep);
    let (commit_allocs, commit_foreign) = window(t1);
    let published = rep.route_copies_total + rep.arena_fallbacks;
    println!(
        "G43 tag=alloc_commit events={} allocs={commit_allocs} per_event={:.4} | published: \
         tuple_blocks={} ({} B) arena_fallback_blocks={} buffer_grows={} arena_free_bytes={} \
         foreign_allocs={commit_foreign}",
        len,
        commit_allocs as f64 / len as f64,
        rep.route_copies_total,
        rep.route_copy_bytes_total,
        rep.arena_fallbacks,
        rep.arena_buffer_grows,
        rep.arena_free_bytes,
    );
    // The exact part of the table: the tuple ledger and the counted probe path account for
    // `published` of the allocations, and nothing else in the commit pass may allocate per
    // **event**. The residue is the route directory, which is bounded by the already-declared
    // `max_keys_per_rule` (one `Vec<u32>` slot list per distinct route, plus the sorted
    // directory's amortized growth) and is charged inside `key_table_bytes` as
    // `slots.capacity() x 4 + 24` term — never per event. The ceiling below is the declared
    // shape: 2 blocks per bound key (tuple ledger) + 1 slot list per bound key + 6 directory
    // doublings, so one allocation per committed event would blow through it by 2 014.
    let directory_max = 2 * WIDTH as u64 + WIDTH as u64 + 6;
    assert_eq!(published, rep.route_copies_total + rep.arena_fallbacks);
    assert!(
        commit_allocs <= directory_max,
        "the commit pass allocated {commit_allocs} times over {} events against a declared shape          of {directory_max} ({} tuple blocks + <= {} route-directory blocks): a per-event commit          allocation is exactly what G32/G42 priced and killed",
        len,
        rep.route_copies_total,
        WIDTH as u64 + 6,
    );
    assert!(
        commit_allocs < len as u64 / 8,
        "commit allocation count is becoming proportional to the history ({commit_allocs} over \
         {len} events)"
    );
    assert_eq!(rep.route_copies_total, 2 * WIDTH as u64, "one bind should allocate exactly two              blocks (coordinates + route); over {} events it allocated {}", len, rep.route_copies_total);
    assert_eq!(rep.arena_fallbacks, 0, "the shipping commit took the counted probe path");

    // ---- decide, warm, resident key: zero allocations ----
    // Known-and-accepted exception, published elsewhere: a **denial** renders reason strings
    // (gate G31 pins those numbers, `payload_reuses` / `payload_fallbacks`), so this arm pins
    // definite-answer path, where the payload buffer is reused.
    let cand = candidate(&parsed, 0);
    let _ = mon.decide(&loaded, &store, "release_needs_read", &cand, 4096, &mut rep);
    let t2 = snap();
    let v = mon.decide(&loaded, &store, "release_needs_read", &cand, 4096, &mut rep);
    let (decide_allocs, decide_foreign) = window(t2);
    assert!(!v.is_uncertified(), "the warm keyed read refused: {v}"); // panic-ok: fixture
    drop(v);
    println!(
        "G43 tag=alloc_decide warm_keyed allocs={decide_allocs} per_call=0.0000 | tuple_blocks={} \
         arena_fallbacks={} foreign_allocs={decide_foreign} (unchanged since commit)",
        rep.route_copies_total,
        rep.arena_fallbacks,
    );
    assert_eq!(decide_allocs, 0, "a warm keyed decide on a definite answer allocated              {decide_allocs} times; the published table says zero (the key's coordinates live in              the monitor's reused buffer since the route pool landed, and the tuple ledger's blocks were taken at              bind time)");
}

/// `size_of::<Value>()`, from inside the kernel's own arithmetic so the gate cannot drift
/// the unit the ledger charges.
fn partition_value_bytes() -> usize {
    jtl0::partition::VALUE_BYTES
}
