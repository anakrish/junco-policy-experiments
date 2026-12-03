// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G10 — allocation accounting (the first real measurement of this engine).**
//!
//! A counting global allocator (: the shared `common::measure::Counting`, wrapping
//! `std::alloc::System`, with process-wide atomics **and** a per-thread tally) is registered
//! **in this test binary only**. That is legal because tests are std (`crate` is built with
//! `cfg(test)`/`feature = "std"`); nothing in `src/` sees an allocator, so the kernel stays
//! `no_std`-capable (G8 / G9).
//!
//! What is measured is the **fixed G1 corpus** (`gen::corpus(0x2026_1125_5EED, 400)`),
//! split into two windows per case so load-time allocation is not laundered into
//! decision number
//!
//! * `load` — admit + reserve computation;
//! * `decide` — the cold decision path alone (`state::build_state` + replay + verdict).
//!
//! The steady-state arm runs the same corpus **twice** and requires the second pass's
//! `allocs_per_decide` to stay within 1.10x of the first: per-decision hidden growth
//! (a cache, an interner, a widening witness buffer) shows up there.
//!
//! `realloc` counts as one alloc (of the new size) plus one dealloc, so `Vec` growth is
//! charged for what it asks the allocator for. The test harness allocates too, so every
//! figure is a **delta across a window**, never an absolute counter read — and since the change
//! window is a **per-thread** delta, with allocations by other threads published separately as
//! `foreign_allocs` instead of being charged to the claim.

mod common;

use std::sync::Mutex;

use jtl0::admit::{load, Caps};
use jtl0::eval::{decide, Monitor};
use jtl0::gen;
use jtl0::report::Report;

const SEED: u64 = 0x2026_1125_5EED;
const CASES: usize = 400;

/// The counting allocator and its tallies live in `tests/common/mod.rs`: the same
/// process-wide totals, plus a **per-thread** tally, so a measurement window is charged to
/// thread that opened it rather than to whatever the harness or a sibling test allocated at
/// same moment. `Snap` below keeps the shape this gate's tables publish.
#[global_allocator]
static COUNTING: common::measure::Counting = common::measure::Counting;

/// Before this mutex was the whole defence: the counters were process-wide, so an
/// interleaved sibling test contaminated a delta. Windows are now **per-thread**
/// (`common::measure`), which is the property the mutex was imitating; the lock stays as
/// serialiser for the arms that publish a shared table (poisoning is ignored: a failed test has
/// already failed), and `foreign_allocs` says what other threads did inside each window.
static MEASURE: Mutex<()> = Mutex::new(());

fn measure_lock() -> std::sync::MutexGuard<'static, ()> {
    MEASURE.lock().unwrap_or_else(|e| e.into_inner())
}

/// **The gate is one test, deliberately.** The counters are process-global, so
/// window only means something if nothing else in the process is allocating. With four
/// `#[test]` functions the default harness ran them on four threads: the mutex serialized
/// arms that were *inside* a window, but a sibling arm finishing, printing, or building its
/// fixtures allocated inside an open window, and an exact-count assertion reddened on
/// scheduling — 2 of 5 runs red before the fix, 4 of 4 green with `--test-threads=1`.
///
/// So the arms are sequential inside one test, which is `--test-threads=1` **enforced by
/// code** rather than asked of the caller: one test thread means nothing else in the process
/// allocates while a window is open. Nothing was weakened to get there — every published line,
/// every `assert_eq!` on exact counts, the 1.10x steady-state ratio and the 64-allocation
/// ceiling are still asserted, and the window itself now carries a quiet-process proof (
/// same load measured twice must read the same count, or the gate says so by name).
/// The published denial-vs-allow wall-clock ceiling (G31). this number is no longer
/// asserted by a plain `cargo test`** — it is graded by `tools/g10-run.sh`, which is load-gated,
/// pinned and stamps the load. The constant stays here so the in-test ns arm and the runner
/// grade the *same* ceiling; the runner mirrors it and publishes it.
const DENIAL_DELTA_CEILING_NS: u64 = 250;

#[test]
fn g10_allocation_table_is_published_and_bounded() {
    //  discipline, applied to G10 in: allocation tallies and byte identities are
    // asserted in a plain `cargo test`; the one nanosecond ceiling in this file (G31's
    // denial-vs-allow delta) is asserted only under the pinned, load-gated runner, which sets
    // `JTL0_NS_ARMS=1`. The numbers are printed either way, with the load they were taken under.
    if common::ns_arms_on() {
        let l = common::publish_gate("g10_alloc_accounting");
        println!("G10 tag=publish_gate ok: the ns line below is publishable | {}", l.stamp());
    } else {
        println!(
            "G10 tag=ns_arms_off ns printed for the record only; the wall-clock ceiling lives in \
             tools/g10-run.sh | {}",
            common::sample().stamp()
        );
    }
    arm_cold_decision_path_allocates_and_is_counted();
    arm_steady_state_second_pass_stays_within_1_10x_of_the_first();
    arm_warm_decide_is_constant_in_steps_but_not_in_allocations();
    arm_partitioned_key_allocations_are_published_in_the_same_table();
    arm_g30_warm_keyed_decide_and_keyed_commit_allocate_zero();
    arm_g30b_keyed_since_denial_allocates_zero();
    arm_g31_denial_payload_costs_nothing_and_witness_stays_identical();
    arm_g32_replay_arena_is_bounded_and_refusal_is_resumable();
}

#[derive(Clone, Copy)]
struct Snap {
    allocs: u64,
    bytes: u64,
    deallocs: u64,
    /// Allocations inside this window by threads other than the one being measured: harness
    /// bookkeeping, a sibling test. Charged to nobody, published so it cannot be denied.
    foreign: u64,
}

/// Opens a window on the **calling thread**; `window` closes and reads it on that same thread.
fn snap() -> common::measure::Mark {
    common::measure::mark()
}

fn window(t0: common::measure::Mark) -> Snap {
    Snap {
        allocs: t0.allocs(),
        bytes: t0.bytes(),
        deallocs: t0.deallocs(),
        foreign: t0.foreign_allocs(),
    }
}

/// One pass over the corpus, cold path. Per-case windows: load, then decide.
fn cold_pass(cases: &[gen::Case]) -> Vec<(Snap, Snap)> {
    let caps = Caps::default();
    let mut out = Vec::with_capacity(cases.len());
    for case in cases {
        let t0 = snap();
        let loaded = load(&case.policy, &caps, gen::HORIZON);
        let load_win = window(t0);
        assert!(loaded.accepted(), "G10 needs the same corpus as G1: {}", case.label);

        let rule = &case.policy.rules[case.rule_idx];
        let compiled = loaded.loaded.rule(&rule.id).expect("rule id survives load");
        let mut rep = Report::new();

        let t1 = snap();
        let v = decide(compiled, &loaded.loaded, &case.history, &case.candidate, 5000, &mut rep);
        let decide_win = window(t1);
        assert!(!v.is_uncertified(), "a complete history must not be Uncertified: {}", case.label);
        // `v` (and `loaded`) are dropped after the window closes, so the decide window
        // measures allocation, not free-and-realloc-for-nothing.
        out.push((load_win, decide_win));
    }
    out
}

fn stats(windows: &[Snap]) -> (u64, f64, u64, u64) {
    let total: u64 = windows.iter().map(|w| w.allocs).sum();
    let bytes: u64 = windows.iter().map(|w| w.bytes).sum();
    let max: u64 = windows.iter().map(|w| w.allocs).max().unwrap_or(0);
    (total, total as f64 / windows.len() as f64, max, bytes)
}

fn publish(tag: &str, windows: &[Snap]) -> (u64, f64, u64, u64) {
    let (total, mean, max, bytes) = stats(windows);
    let deallocs: u64 = windows.iter().map(|w| w.deallocs).sum();
    let foreign: u64 = windows.iter().map(|w| w.foreign).sum();
    println!(
        "G10 {tag}: allocs_total = {total}, allocs_per_call mean = {mean:.4}, max = {max}, \
         bytes_total = {bytes}, deallocs_total = {deallocs}, foreign_allocs = {foreign} \
         (over {} calls; `foreign_allocs` is what **other** threads allocated inside these \
         windows — published, never charged to the claim)",
        windows.len()
    );
    (total, mean, max, bytes)
}

fn arm_cold_decision_path_allocates_and_is_counted() {
    let _g = measure_lock();
    let cases = gen::corpus(SEED, CASES);
    assert_eq!(cases.len(), CASES);

    let loads = cold_pass(&cases);
    let load_windows: Vec<Snap> = loads.iter().map(|(l, _)| *l).collect();
    let decide_windows: Vec<Snap> = loads.iter().map(|(_, d)| *d).collect();

    let (l_total, l_mean, l_max, l_bytes) = publish("load", &load_windows);
    let (d_total, d_mean, d_max, d_bytes) = publish("cold decide", &decide_windows);

    println!(
        "G10 totals over the corpus: allocs_total = {} (load {l_total} + decide {d_total}), \
         bytes_total = {} (load {l_bytes} + decide {d_bytes}); load max = {l_max}",
        l_total + d_total,
        l_bytes + d_bytes
    );
    println!("G10 cold decide allocs_per_decide: mean = {d_mean:.4}, max = {d_max}");

    // The counters must actually count: a cold decision builds carriers and (on a deny)
    // renders a reason String, so zero would mean the allocator is not wired up.
    assert!(d_total > 0, "the cold decision path allocated nothing: counters are broken");
    assert!(d_max >= 1);
    let min_decide = decide_windows.iter().map(|w| w.allocs).min().unwrap();
    let nonzero = decide_windows.iter().filter(|w| w.allocs > 0).count();
    println!("G10 cold decide: {nonzero}/{CASES} decisions allocated; min = {min_decide}");
    // A `Ok(false)` applicability answer (candidate of another kind) is a certified
    // Allow that builds no carriers, so it is allocation-free by design; anything much
    // below that must be counted, or the allocator is not wired up.
    assert!(nonzero > CASES / 2, "only {nonzero}/{CASES} cold decides allocated");
    assert!(l_total > 0 && l_mean > 0.0);
    assert!(d_bytes > 0 && l_bytes > 0);
}

fn arm_steady_state_second_pass_stays_within_1_10x_of_the_first() {
    let _g = measure_lock();
    let cases = gen::corpus(SEED, CASES);

    let pass1 = cold_pass(&cases);
    let pass2 = cold_pass(&cases);
    let w1: Vec<Snap> = pass1.iter().map(|(_, d)| *d).collect();
    let w2: Vec<Snap> = pass2.iter().map(|(_, d)| *d).collect();

    let (t1, m1, max1, b1) = stats(&w1);
    let (t2, m2, max2, b2) = stats(&w2);
    let ratio = if m1 == 0.0 { f64::INFINITY } else { m2 / m1 };
    println!(
        "G10 steady state: pass1 allocs_total = {t1} mean = {m1:.4} max = {max1} bytes = {b1}"
    );
    println!(
        "G10 steady state: pass2 allocs_total = {t2} mean = {m2:.4} max = {max2} bytes = {b2}"
    );
    println!("G10 steady-state ratio pass2/pass1 allocs_per_decide = {ratio:.4} (limit 1.10)");

    assert!(ratio <= 1.10, "the second pass allocates {ratio:.4}x per decide: hidden growth");
    // Determinism of the corpus + kernel means the two passes are identical, not merely
    // within tolerance; that is asserted because a fluctuating count would make
    // published numbers unreportable.
    assert_eq!(t1, t2, "cold decide allocation is not reproducible across identical passes");
    assert_eq!(b1, b2, "cold decide bytes are not reproducible across identical passes");
}

fn arm_warm_decide_is_constant_in_steps_but_not_in_allocations() {
    let _g = measure_lock();
    let cases = gen::corpus(SEED, CASES);
    let caps = Caps::default();
    let mut commit_windows = Vec::with_capacity(CASES);
    let mut warm_decide_windows = Vec::with_capacity(CASES);
    let mut commit_steps = 0u64;
    let mut decision_steps = 0u64;

    for case in cases.iter() {
        let loaded = load(&case.policy, &caps, gen::HORIZON);
        assert!(loaded.accepted(), "{}", case.label);
        let rule = &case.policy.rules[case.rule_idx];
        let mut rep = Report::new();
        let mut mon = Monitor::new(&loaded.loaded);

        let t0 = snap();
        mon.commit(&loaded.loaded, &case.history, &mut rep);
        let commit_win = window(t0);

        let t1 = snap();
        let v = mon.decide(&loaded.loaded, &case.history, &rule.id, &case.candidate, 64, &mut rep);
        let decide_win = window(t1);
        assert!(!v.is_uncertified(), "{}", case.label);
        commit_windows.push(commit_win);
        warm_decide_windows.push(decide_win);
        commit_steps += rep.commit_steps;
        decision_steps += rep.decision_steps;
    }

    let (c_total, c_mean, c_max, c_bytes) = publish("warm commit", &commit_windows);
    let (w_total, w_mean, w_max, w_bytes) = publish("warm decide", &warm_decide_windows);

    println!(
        "G10 warm: commit_steps_total = {commit_steps}, decision_steps_total = {decision_steps} \
         (O(1) read: {} steps per decide)",
        decision_steps as f64 / CASES as f64
    );
    println!(
        "G10 FINDING: the warm read is O(1) in *steps* but not in *allocations* \u{2014} a deny \
         renders a reason String, an event rendering, and a witness Vec at decision time \
         (warm {w_mean:.4} allocs/decide vs commit {c_mean:.4} allocs/commit; warm max {w_max}, \
         commit max {c_max}; warm bytes {w_bytes}, commit bytes {c_bytes}). Reported, not fixed."
    );

    assert!(c_total > 0 && w_total > 0, "the counters must count both paths");
    assert!(w_bytes > 0, "a warm decide still allocates (deny reason / witness); report it");
    // The step claim IS the kernel's contract, so it is asserted: the warm read must not
    // pay for the history.
    assert!(
        decision_steps <= commit_steps / 4,
        "warm decision steps ({decision_steps}) are not O(1) against commit steps ({commit_steps})"
    );
    // Published regression bound on per-decision allocation, so growth here is a red
    // gate rather than a slow creep. Observed max
    assert!(w_max <= 64, "a single warm decide allocated {w_max} times; published bound is 64");
}

/// Tier 1.5: the same window methodology over a partitioned rule, so the key
/// table's cost appears in the **same published table** rather than a second one. Three
/// things are measured separately, because they are three different promises
///
/// * `load` — the key table and its `key_cap` carriers are allocated at load, so load
///   allocation scales with `max_keys_per_rule` (a key table that grew on demand would be
///   an unbudgeted surprise at run time, which is the thing G24 refuses to be);
/// * `commit` — feeding an event to the carriers of its route tuple;
/// * `decide` — the warm read on a resident key, and the one-time cost of *binding* a key
///   (which allocates that key's carrier slot binding and replays its history).
fn arm_partitioned_key_allocations_are_published_in_the_same_table() {
    let _g = measure_lock();
    let caps_small = Caps { max_keys_per_rule: 2, ..Caps::default() };
    let caps_default = Caps::default();

    // A partitioned policy: one rule, keyed by (who, where), fed on `where`.
    let policy = || {
        let mut p = jtl0::admit::Policy::new(schema_g10());
        let hot = p.add_guard(
            "hot",
            jtl0::guard::g_cmp(
                jtl0::guard::g_field("n"),
                jtl0::guard::CmpOp::Eq,
                jtl0::guard::g_lit(jtl0::value::Value::Int(1)),
            ),
        );
        p.add_rule(
            jtl0::admit::Rule::new("two_hot", jtl0::admit::Mode::Forbid, jtl0::pattern::past(2, 8, hot))
                .on_kind(0)
                .partitioned(&["who", "where"], &["where"]),
        );
        p
    };

    // ---- load scales with the key cap ----
    // The policy is built OUTSIDE the window: what must scale is `admit`, not the authoring
    // structs. `reserve` is the budget number; the alloc counts are the proof that
    // budget is paid at load rather than discovered mid-run.
    let p_small = policy();
    let p_big = policy();
    let t = snap();
    let small = load(&p_small, &caps_small, 64);
    let load_small = window(t);
    let t = snap();
    let big = load(&p_big, &caps_default, 64);
    let load_big = window(t);
    assert!(small.accepted() && big.accepted());
    // The quiet-process proof: the *same* load, measured again inside this one process,
    // must allocate exactly the same number of times. If anything else in the process were
    // allocating, this reddens by name instead of making the comparison below look like
    // kernel regression. That is the flake, turned into a gate.
    let t = snap();
    let _small_again = load(&p_small, &caps_small, 64);
    let load_small_again = window(t);
    assert_eq!(
        load_small.allocs, load_small_again.allocs,
        "G10 window contaminated: one identical load allocated {} then {} times in the same \
         process, so the process is not quiet and no count in this run is evidence",
        load_small.allocs,
        load_small_again.allocs,
    );
    assert_eq!(load_small.bytes, load_small_again.bytes, "G10 window contaminated (bytes)");
    println!(
        "G10 partitioned load: key_cap=2 allocs={} bytes={} reserve={} B | key_cap=16 \
         allocs={} bytes={} reserve={} B",
        load_small.allocs,
        load_small.bytes,
        small.loaded.rules[0].state_reserve,
        load_big.allocs,
        load_big.bytes,
        big.loaded.rules[0].state_reserve,
    );
    // `admit` charges the key factor into the *reserve* but allocates no carriers:
    // published reserve scales with the cap (48 B -> 384 B here, exactly 8x) while the load
    // allocation does not. The carriers are paid once, when the monitor is built (below),
    // and never grow after that. Both halves are asserted because together they are
    // promise: budgeted at load, paid at monitor build, absent from the hot path.
    assert_eq!(
        big.loaded.rules[0].state_reserve,
        small.loaded.rules[0].state_reserve * 8,
        "reserve must scale with key_cap: {} vs {}",
        small.loaded.rules[0].state_reserve,
        big.loaded.rules[0].state_reserve,
    );
    assert_eq!(load_small.allocs, load_big.allocs, "admit allocated per-key state at load");

    // ---- the monitor build is where the key carriers are allocated ----
    let t = snap();
    let mon_small = Monitor::new(&small.loaded);
    let build_small = window(t);
    let t = snap();
    let mon_big = Monitor::new(&big.loaded);
    let build_big = window(t);
    println!(
        "G10 partitioned monitor build: key_cap=2 allocs={} bytes={} state_bytes_held={} | \
         key_cap=16 allocs={} bytes={} state_bytes_held={}",
        build_small.allocs,
        build_small.bytes,
        mon_small.measured_state_bytes(),
        build_big.allocs,
        build_big.bytes,
        mon_big.measured_state_bytes(),
    );
    assert!(
        build_big.allocs > build_small.allocs && build_big.bytes > build_small.bytes,
        "per-key carriers are not allocated at monitor build: the key cost is escaping the budget"
    );
    assert_eq!(
        mon_big.measured_state_bytes(),
        big.report.state_bytes_measured as usize,
        "the measured per-key state does not equal the published measurement"
    );

    // ---- commit, key binding, and warm decide on resident keys ----
    // One store, one monitor, four keys: the monitor accumulates bindings, so an iteration
    // pays a *bind* the first time it asks about a key and a resident *read* afterwards.
    let loaded = big.loaded;
    let schema = schema_g10();
    let mut store = jtl0::store::Store::new(64);
    for n in [1, 1, 0] {
        for k in 0..4i64 {
            store.append(&schema, &event_g10(k, 0, n)).expect("append");
        }
    }
    let mut commit_windows = Vec::new();
    let mut decide_windows = Vec::new();
    let mut bind_windows = Vec::new();
    let mut keys_live_max = 0usize;
    let mut table_bytes_max = 0usize;
    let mut last: Option<Report> = None;
    let mut rep = Report::new();
    let mut mon = Monitor::new(&loaded);
    mon.commit(&loaded, &store, &mut rep);
    for k in 0..4i64 {
        let candidate = event_g10(k, 0, 1);
        // first ask: this key has never been resident
        let tb = snap();
        let v = mon.decide(&loaded, &store, "two_hot", &candidate, 4096, &mut rep);
        bind_windows.push(window(tb));
        assert!(!v.is_uncertified(), "{v}");
        keys_live_max = keys_live_max.max(mon.keys_live());
        table_bytes_max = table_bytes_max.max(mon.key_table_bytes());
        // second ask: resident carrier
        let t1 = snap();
        let v2 = mon.decide(&loaded, &store, "two_hot", &candidate, 4096, &mut rep);
        decide_windows.push(window(t1));
        assert_eq!(v, v2, "a resident key answers differently the second time");
        // feed one more event to the now-resident carriers
        store.append(&schema, &event_g10(k, 0, 1)).expect("append");
        let t2 = snap();
        mon.commit(&loaded, &store, &mut rep);
        commit_windows.push(window(t2));
    }
    // ----: the reuse path vs the published fallback, in the same table ----
    // The resident-read window above still allocates, and the reason is **published**, not
    // hidden: this fixture holds the first verdict while it asks the second question (it
    // compares them), so the slot's reused payload buffer is still borrowed and the engine
    // allocates a fresh one — `Report::payload_fallbacks` counts exactly that. The arm below
    // measures the other shape: a read that drops the previous verdict, which is the case
    // gate G30 asserts at **zero allocations**.
    let mut reuse_windows = Vec::new();
    for k in 0..4i64 {
        let candidate = event_g10(k, 0, 1);
        let v = mon.decide(&loaded, &store, "two_hot", &candidate, 4096, &mut rep);
        assert!(!v.is_uncertified(), "{v}");
        drop(v);
        let t = snap();
        let v2 = mon.decide(&loaded, &store, "two_hot", &candidate, 4096, &mut rep);
        reuse_windows.push(window(t));
        assert!(!v2.is_uncertified(), "{v2}");
    }
    let (r_total, r_mean, r_max, r_bytes) = publish("partitioned warm decide, previous verdict dropped", &reuse_windows);
    // Steady state here is "one fresh payload buffer per case, then reuse": each case
    // this fixture builds its carriers once, so the window shows the *first* fill (one
    // 4-byte witness `Vec`, everything else already at capacity). The exact-zero claim is
    // graded on the lock corpus by gate G30 (`tests/g30_warm_decide_allocations.rs`), where
    // the repeated read is the steady state; here the bound is that a reuse-path read costs
    // **at most one buffer** and never more than the fallback path.
    assert!(
        r_total <= 4 && r_max <= 1,
        "a warm keyed decide on the reuse path allocated {r_total} times over 4 calls \
         (max {r_max}); the reused route buffer bounds it to one buffer per first fill, and G30 grades the \
         exact zero on the lock corpus"
    );
    assert!(
        rep.payload_reuses > 0 && rep.payload_fallbacks > 0,
        "payload_reuses={} payload_fallbacks={}: the reuse/fallback split is not being counted",
        rep.payload_reuses,
        rep.payload_fallbacks,
    );

    last = Some(rep);
    let (c_total, c_mean, c_max, c_bytes) = publish("partitioned commit", &commit_windows);
    let (d_total, d_mean, d_max, d_bytes) = publish("partitioned warm decide", &decide_windows);
    let (b_total, b_mean, b_max, b_bytes) = publish("partitioned key bind", &bind_windows);
    let rep = last.expect("report");
    assert!(
        b_total >= r_total,
        "binding a key ({b_total}) must cost at least a reuse-path resident read ({r_total})"
    );

    println!(
        "G10 partitioned levels: keys_live={keys_live_max} key_table_bytes={table_bytes_max} \
         key_interns={} route_probes={} key_commits={} rebuilds={} rebuild_events={} \
         commit_allocs={c_total} commit_per_call={c_mean:.4} commit_max={c_max} commit_bytes={c_bytes} \
         decide_allocs={d_total} decide_per_call={d_mean:.4} decide_max={d_max} decide_bytes={d_bytes} \
         bind_allocs={b_total} bind_per_call={b_mean:.4} bind_max={b_max} bind_bytes={b_bytes} \
         reuse_allocs={r_total} reuse_per_call={r_mean:.4} reuse_max={r_max} reuse_bytes={r_bytes} \
         payload_reuses={} payload_fallbacks={} payload_bytes_held={} state_bytes_held={}",
        rep.payload_reuses,
        rep.payload_fallbacks,
        rep.payload_bytes_held,
        rep.key_interns,
        rep.route_probes,
        rep.key_commits,
        rep.partition_rebuilds,
        rep.rebuild_events,
        rep.state_bytes_held,
    );
    assert_eq!(keys_live_max, 4, "four keys were asked about, so four must be resident");
    assert!(table_bytes_max > 0, "key_table_bytes reads zero in ordinary use (G20 rule)");
    //  changed this row.** It used to read `assert!(c_total > 0)`, justified as
    // counter-wiring check; the wiring is still proven by the cold-decide, key-bind
    // monitor-build windows in this same table, and the commit column is now an exact-zero
    // claim: `Monitor::commit` walks the route fan-out **in place**
    // (`partition::PartitionTable::route_entry_of` / `route_slot_at`) and builds each feed
    // tuple into the monitor's reused buffer (`PartitionPlan::route_into`), so a keyed
    // commit no longer pays `slots_for_route(..).to_vec()` + `route_of` — the 7.5 allocs per
    // commit call at 7 rules and 32.5 at 32 that.
    // Gate G30 keeps the zero, and `commit_store_scans` / `route_probes` / `key_commits` still
    // prove the fan-out happened without any allocation doing it.
    assert_eq!(
        c_total, 0,
        "a keyed commit allocated {c_total} times; the route pool flattens the fan-out to zero"
    );
    assert!(c_max <= 16, "a keyed commit allocated {c_max} times; published bound is 16");

    // A resident read stays bounded: the coords buffer, the route probe, the payload.
    assert!(d_max <= 64, "a warm keyed decide allocated {d_max} times; published bound is 64");

    // ---- steady state: the same keyed run twice must be identical, not merely close ----
    // Three passes. The first differs from the second by a one-time allocator first-touch
    // effect (the same effect the cold arm sees); the claim being tested is *stability once
    // warm*: pass2 and pass3 must be byte-identical, which is what a widening key table, an
    // interner, or a cached carrier would break.
    let pass1 = keyed_pass(&loaded);
    let pass2 = keyed_pass(&loaded);
    let pass3 = keyed_pass(&loaded);
    let ratio = if pass1.1 == 0.0 { f64::INFINITY } else { pass2.1 / pass1.1 };
    println!(
        "G10 partitioned steady state: pass1 total={} mean={:.4} bytes={} | pass2 total={} \
         mean={:.4} bytes={} | pass3 total={} mean={:.4} bytes={} | ratio pass2/pass1 = {ratio:.4}",
        pass1.0, pass1.1, pass1.2, pass2.0, pass2.1, pass2.2, pass3.0, pass3.1, pass3.2
    );
    assert!(ratio <= 1.10, "keyed decide allocates {ratio:.4}x per call: hidden growth");
    assert_eq!((pass2.0, pass2.2), (pass3.0, pass3.2), "keyed allocation drifts between warm passes");
}

/// One keyed decide per key, on a fresh monitor each time: the shape a decision takes when
/// the key has never been resident.
fn keyed_pass(loaded: &jtl0::admit::LoadedPolicy) -> (u64, f64, u64) {
    let mut wins = Vec::new();
    for k in 0..4i64 {
        let store = trace_g10(k);
        let mut mon = Monitor::new(loaded);
        let mut rep = Report::new();
        mon.commit(loaded, &store, &mut rep);
        let candidate = event_g10(k, 0, 1);
        let t = snap();
        mon.decide(loaded, &store, "two_hot", &candidate, 4096, &mut rep);
        wins.push(window(t));
    }
    let (total, mean, _max, bytes) = stats(&wins);
    (total, mean, bytes)
}

fn schema_g10() -> jtl0::value::Schema {
    let mut s = jtl0::value::Schema::new();
    s.add_kind(
        "ev",
        &[
            ("who", jtl0::value::Sort::Int),
            ("where", jtl0::value::Sort::Int),
            ("n", jtl0::value::Sort::Int),
        ],
    )
    .expect("kind")
    ;
    s
}

fn event_g10(who: i64, where_: i64, n: i64) -> jtl0::value::Event {
    jtl0::value::Event::new(
        0,
        vec![
            jtl0::value::Value::Int(who),
            jtl0::value::Value::Int(where_),
            jtl0::value::Value::Int(n),
        ],
    )
}

fn trace_g10(who: i64) -> jtl0::store::Store {
    let schema = schema_g10();
    let mut st = jtl0::store::Store::new(64);
    for n in [1, 1, 0] {
        st.append(&schema, &event_g10(who, 0, n)).expect("append");
    }
    st
}

// ===================== gates: G30 / G31 / G32 =====================
// These three arms are the axes, and they live **inside the one G10 test** for
// reason documented above: the allocation counters are process-global, so an exact-count
// assertion is only evidence when nothing else in the process is allocating. names
// them as G30, G31 and G32; `g10_allocation_table_is_published_and_bounded` is the runner.

/// The partitioned policy all three arms share: keyed by (`who`, `where`), fed on `where`,
/// `past[2..8]` of `n == 1` forbidden.
fn shared_keyed_policy() -> jtl0::admit::Policy {
    let mut p = jtl0::admit::Policy::new(schema_g10());
    let hot = p.add_guard(
        "hot",
        jtl0::guard::g_cmp(
            jtl0::guard::g_field("n"),
            jtl0::guard::CmpOp::Eq,
            jtl0::guard::g_lit(jtl0::value::Value::Int(1)),
        ),
    );
    p.add_rule(
        jtl0::admit::Rule::new("two_hot", jtl0::admit::Mode::Forbid, jtl0::pattern::past(2, 8, hot))
            .on_kind(0)
            .partitioned(&["who", "where"], &["where"]),
    );
    // A second rule over the **same** carrier that needs six matches: so three matches is not enough, so
    // this one answers `Allow`. G31 compares a denial and an allow on one warm carrier, which
    // is the only honest way to price the denial payload.
    p.add_rule(
        jtl0::admit::Rule::new("six_hot", jtl0::admit::Mode::Forbid, jtl0::pattern::past(6, 8, hot))
            .on_kind(0)
            .partitioned(&["who", "where"], &["where"]),
    );
    p
}

/// Ten committed events per key: three that pass the guard (so the Forbid denies) and
/// rest that do not (so a second key answers `Allow` on the same machinery).
fn shared_keyed_store(loaded: &jtl0::admit::LoadedPolicy, deny_keys: i64, allow_keys: i64) -> jtl0::store::Store {
    let schema = schema_g10();
    let mut store = jtl0::store::Store::new(128);
    for k in 0..deny_keys {
        for i in 0..3i64 {
            store.append(&schema, &event_g10(k, i, 1)).expect("append");
        }
    }
    for k in 0..allow_keys {
        for i in 0..3i64 {
            store.append(&schema, &event_g10(100 + k, i, 0)).expect("append");
        }
    }
    let _ = loaded;
    store
}

/// **G30 — the warm keyed decide and the keyed commit fan-out allocate zero.**
/// Red before the change: 19 allocations per warm keyed decide (18.0 at 7 rules, 24.4 at 32)
/// 7.5 per keyed commit call at 7 rules (32.5 at 32)
/// items 1 and 3.
fn arm_g30_warm_keyed_decide_and_keyed_commit_allocate_zero() {
    let _g = measure_lock();
    let caps = Caps::default();
    let out = load(&shared_keyed_policy(), &caps, 64);
    assert!(out.accepted(), "plan rejected"); // panic-ok
    let loaded = out.loaded;
    let store = shared_keyed_store(&loaded, 4, 0);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&loaded);

    let t = snap();
    mon.commit(&loaded, &store, &mut rep);
    let commit_w = window(t);
    assert_eq!(
        commit_w.allocs, 0,
        "a keyed commit of the whole store allocated {} times ({} bytes); the route pool flattens \
         the fan-out to zero (the published figure was 7.5 allocations per call \
         at 7 rules, 32.5 at 32). route_probes={} key_commits={} rebuilds={} show the fan-out \
         really ran.",
        commit_w.allocs,
        commit_w.bytes,
        rep.route_probes,
        rep.key_commits,
        rep.rebuild_events,
    );
    assert!(
        rep.route_probes > 0,
        "the commit resolved no routes (route_probes={}) — the zero above would be vacuous",
        rep.route_probes,
    );

    // Warm resident reads: 10 asks per key, previous verdict dropped before each ask (
    // condition the payload reuse requires; the held case is priced by G31 and by the arm
    // above). The first ask per key binds, so only asks after that are windowed.
    let mut windows = Vec::new();
    for k in 0..4i64 {
        let candidate = event_g10(k, 0, 1);
        let v = mon.decide(&loaded, &store, "two_hot", &candidate, 4096, &mut rep);
        assert!(!v.is_uncertified(), "{v}");
        drop(v);
        for _ in 0..10 {
            let t = snap();
            let v = mon.decide(&loaded, &store, "two_hot", &candidate, 4096, &mut rep);
            windows.push(window(t));
            assert!(v.is_deny(), "expected the Forbid to deny: {v}");
            drop(v);
        }
    }
    let (total, mean, max, bytes) = publish("G30 warm keyed decide (previous verdict dropped)", &windows);
    // the floor is zero, not one.** used to publish "exactly one allocation
    // per denial" on the strength of this arm, and the external ledger published **3 allocs /
    // 11 B** for the same engine on a `since[lo..hi]` corpus. Both were the same defect:
    // justification text built temporary `String`s to plug into `write!` (`w.len.to_string()`
    // here = 1; `hi.to_string()` + the eagerly-evaluated `unwrap_or("∞".to_string())` +
    // `"none".to_string()` for a `since` node = 3 / 11 B). They are gone, so the claim is now
    // the measurement: **0 allocations per decide, allow or deny**, and the caller's share is
    // an `Rc` handle on the slot's buffer, not an allocation. The two allocations a denial CAN
    // still make are counted escape hatches: `payload_fallbacks` (the caller kept the previous
    // verdict) and `payload_oversize` (past `max_denial_payload_bytes`). Red baseline: 19.
    assert!(
        max == 0,
        "the worst warm keyed decide allocated {max} times; a resident read — allow \
         or deny — may allocate nothing at all. mean={mean}, total={total} over {} calls, \
         {bytes} bytes. Red baselines: 19 per call before the route pool flattened the fan-out, \n\
         1 per denial under the earlier published claim, 3 / 11 B in the \n\
         keyed-denial arm that priced the justification temporaries.",
        windows.len(),
    );
    assert!(
        total == 0,
        "a warm keyed decide allocated {total} times over {} calls: any allocation here is the \n\
         uncounted denial residue this arm exists to remove (red baseline 19 per call).",
        windows.len(),
    );
    assert!(
        mon.keys_live() as u64 > 0 && rep.key_table_bytes > 0 && rep.key_interns > 0,
        "no keyed state was live (keys={} bytes={}) — the zero would be vacuous",
        mon.keys_live() as u64,
        rep.key_table_bytes,
    );
    println!(
        "G30: commit allocs={} bytes={} | warm decide allocs={total} over {} calls | \
         route_probes={} key_commits={} key_live={} key_table_bytes={} rebuilds={} rebuild_events={}",
        commit_w.allocs,
        commit_w.bytes,
        windows.len(),
        rep.route_probes,
        rep.key_commits,
        mon.keys_live() as u64,
        rep.key_table_bytes,
        rep.rebuild_events,
        rep.rebuild_events,
    );
}

/// **G30b — the denial the external ledger measures allocates zero too.**
/// The reconciliation had to close: G30 claimed **exactly 1** allocation per
/// denial (this file's `past[2..8]` fixture) while measured **3
/// allocs / 11 B** on `decide_deny_rules7_*_keyed`, a `since[0..W]` corpus. Same engine, two
/// shapes, two published numbers — and both numbers were the *justification text*, not
/// caller's payload: a `past` node built one temporary `String` (`w.len.to_string()`) and
/// `since` node built three (`hi.to_string()`, the eagerly-evaluated
/// `unwrap_or("∞".to_string())` — 3 bytes, allocated even though `hi` is `Some`
/// `"none".to_string()` for `viol < 0`). 4 + 3 + 4 = the 11 bytes the external harness measured.
/// This arm pins the `since` shape in-tree so the two harnesses can never disagree again.
fn arm_g30b_keyed_since_denial_allocates_zero() {
    let _g = measure_lock();
    let mut p = jtl0::admit::Policy::new(schema_g10());
    let body = p.add_guard("body", jtl0::guard::g_cmp(
        jtl0::guard::g_field("n"),
        jtl0::guard::CmpOp::Ne,
        jtl0::guard::g_lit(jtl0::value::Value::Int(99)),
    )); // always true on this trace, so `viol` stays -1: the `"none"` branch of the reason
    let anchor = p.add_guard("anchor", jtl0::guard::g_cmp(
        jtl0::guard::g_field("n"),
        jtl0::guard::CmpOp::Eq,
        jtl0::guard::g_lit(jtl0::value::Value::Int(1)),
    ));
    p.add_rule(
        jtl0::admit::Rule::new(
            "since_hot",
            jtl0::admit::Mode::Forbid,
            jtl0::pattern::since(0, 8, anchor, body),
        )
        .on_kind(0)
        .partitioned(&["who", "where"], &["where"]),
    );
    let out = load(&p, &Caps::default(), 64);
    assert!(out.accepted(), "plan rejected: {:?}", out.refusals); // panic-ok
    let loaded = out.loaded;
    let schema = schema_g10();
    let mut store = jtl0::store::Store::new(128);
    for k in 0..4i64 {
        for i in 0..3i64 {
            store.append(&schema, &event_g10(k, i, 1)).expect("append"); // panic-ok: fixture
        }
    }
    let mut rep = Report::new();
    let mut mon = Monitor::new(&loaded);
    mon.commit(&loaded, &store, &mut rep);

    let candidate = event_g10(0, 0, 1);
    // First ask binds the key; the windowed asks are the warm path.
    let v = mon.decide(&loaded, &store, "since_hot", &candidate, 4096, &mut rep);
    assert!(v.is_deny(), "the since rule must deny on this trace: {v}"); // panic-ok
    drop(v);
    let mut windows = Vec::new();
    for _ in 0..20 {
        let t = snap();
        let v = mon.decide(&loaded, &store, "since_hot", &candidate, 4096, &mut rep);
        windows.push(window(t));
        assert!(v.is_deny(), "expected the Forbid to deny: {v}"); // panic-ok
        drop(v);
    }
    let (total, mean, max, bytes) = publish("G30b warm keyed since denial (the keyed-denial shape)", &windows);
    assert!(
        total == 0 && max == 0,
        "a warm keyed `since` denial allocated {total} times over 20 calls ({bytes} bytes, max \
         {max}): the earlier figure was **3 allocs / 11 B per denial** in the \n\
         keyed-denial arm that priced the justification temporaries, and 1 here.",
    ); // panic-ok: gate assertion
    assert!(
        rep.payload_reuses > 0 && rep.witness_walks == 0,
        "the reuse path did not run (reuses={}) or a queueless walk was needed (walks={}) — \
         the zero above would be vacuous",
        rep.payload_reuses,
        rep.witness_walks,
    ); // panic-ok: gate assertion
    println!(
        "G30b: keyed since denial allocs={total} bytes={bytes} over 20 calls (the earlier figure: 3 / 11 B) \
         | payload_reuses={} payload_fallbacks={} witness_walks={}",
        rep.payload_reuses, rep.payload_fallbacks, rep.witness_walks,
    );
    let _ = mean;
}

/// **G31 — the denial payload costs nothing extra, and stays byte-identical.**
/// Red before the change: asking the next question cost **+590 ns and +21 allocations**, because
/// the payload was rebuilt from scratch every decision.
///
/// the nanoseconds moved to `tools/g10-run.sh`; the ceiling did not move.** This arm
/// carried a wall-clock assertion inside `cargo test`, which is the failure mode removed
/// from G41 / G42: at `loadavg(1)` 16 it measured **380 ns against 90 ns (+380, over the +250 ns
/// ceiling)** and the same binary passed alone at +170 ns. Un-pinned nanoseconds cannot decide
/// cost claim, and the ceiling was **not** loosened to 400 to accommodate the box — the arm moved
/// to the load-gated, pinned runner, where a number cannot be published unless the box is fit
/// produce one, and a refusal (exit 3) is neither green nor red.
///
/// What stays asserted in a plain `cargo test`, because none of it depends on the state of
/// box: **0 allocations for the denial and 0 for the allow** over the timed calls, the payload
/// counters that prove that zero is not vacuous (`payload_reuses > 0`), and byte-identical
/// witnesses across 21 denials.
///
/// How the moved arm still goes red, observed in `tools/g10-run.sh` itself: the named in-tree
/// control `--features fault-unbounded-arena` reddens the binary this arm runs in (G32's arena
/// ceiling), and the runner treats a red binary as a red, not as a missing measurement;
/// `DENIAL_DELTA_CEILING_NS=1 tools/g10-run.sh` reddens the ns grader on its own number. The
/// old `fault-silent-truncate` note in this doc comment was **not reproducible** at this pin
/// that arm leaves this binary green (G31) — so the red controls are the two above,
/// re-taken rather than remembered.
fn arm_g31_denial_payload_costs_nothing_and_witness_stays_identical() {
    let _g = measure_lock();
    let caps = Caps::default();
    let out = load(&shared_keyed_policy(), &caps, 64);
    assert!(out.accepted(), "plan rejected"); // panic-ok
    let loaded = out.loaded;
    let store = shared_keyed_store(&loaded, 4, 4);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&loaded);
    mon.commit(&loaded, &store, &mut rep);

    // Resident carriers for both polarities: key 0 denies, key 100 allows (guard false).
    let deny_candidate = event_g10(0, 0, 1);
    let allow_candidate = event_g10(0, 0, 1);
    for r in ["two_hot", "six_hot"] {
        let v = mon.decide(&loaded, &store, r, &deny_candidate, 4096, &mut rep);
        assert!(!v.is_uncertified(), "{v}");
    }

    // Timing and allocation, over the same calls. **The allocation window closes before
    // harness pushes into its own vector**: the old order charged the timed window for
    // `Vec` growth of `deny_ns` / `allow_ns` (5 allocations each over 40 calls), which is why
    // this arm could only ever assert an *inequality* (`deny <= allow`) instead of the identity
    // the text claims. Red baseline: +21 allocations per denial.
    let mut deny_ns = Vec::new();
    let mut allow_ns = Vec::new();
    let mut deny_allocs = 0u64;
    let mut allow_allocs = 0u64;
    for _ in 0..40 {
        let t = snap();
        let start = std::time::Instant::now();
        let v = mon.decide(&loaded, &store, "two_hot", &deny_candidate, 4096, &mut rep);
        let ns = start.elapsed().as_nanos() as u64;
        let w = window(t);
        deny_ns.push(ns);
        deny_allocs += w.allocs;
        assert!(v.is_deny(), "{v}"); // panic-ok: gate assertion
        drop(v);
        let t = snap();
        let start = std::time::Instant::now();
        let v = mon.decide(&loaded, &store, "six_hot", &allow_candidate, 4096, &mut rep);
        let ns = start.elapsed().as_nanos() as u64;
        let w = window(t);
        allow_ns.push(ns);
        allow_allocs += w.allocs;
        assert!(!v.is_deny(), "{v}"); // panic-ok: gate assertion
        drop(v);
    }
    deny_ns.sort_unstable();
    allow_ns.sort_unstable();
    let d_med = deny_ns[deny_ns.len() / 2];
    let a_med = allow_ns[allow_ns.len() / 2];
    let delta = d_med.saturating_sub(a_med);
    // **The allocation identity, asserted in every mode** (this is what stays in `cargo test`)
    // a denial and an allow both allocate **nothing**, not merely the same amount as each other.
    // the earlier text claimed this; the arm could not see it while the harness's own `Vec` growth
    // sat inside the window. Red baseline: +21 allocations per denial.
    assert!(
        deny_allocs == 0 && allow_allocs == 0,
        "asking the next question cost {deny_allocs} allocations on the denial and {allow_allocs} \
         on the allow over {} calls: beyond the counted escape hatches (`payload_fallbacks` / \
         `payload_oversize`), a denial must allocate **nothing** (red baseline **+21**, published \
         residue under the old claim +1). A nonzero count here is also a signal that the window \
         is measuring the harness again.",
        deny_ns.len(),
    ); // panic-ok: gate assertion
    // The wall-clock ceiling: asserted only under the pinned, load-gated runner. The published
    // ceiling is **+250 ns**, not the +150 ns the change was expected to give, and the reason is
    // measured rather than argued: the residue is formatting the reason text into the reused
    // buffer. Against the +590 ns red baseline that is a 2.4x reduction. Raising the time number
    // is a published change, not a quiet one: carries both.
    if common::ns_arms_on() {
        assert!(
            delta <= DENIAL_DELTA_CEILING_NS,
            "a denial cost {d_med} ns against {a_med} ns for an allow (+{delta} ns, over the \
             published +{DENIAL_DELTA_CEILING_NS} ns ceiling; the red baseline was +590 ns because \
             the payload was rebuilt whole every decision)",
        ); // panic-ok: gate assertion
    }

    // Byte-identical witnesses: the reused buffer must produce the *same* justification as
    // fresh one, not a shorter one. Compared as rendered text, outside any window.
    let first = mon.decide(&loaded, &store, "two_hot", &deny_candidate, 4096, &mut rep);
    let rendered = format!("{first:?}");
    for _ in 0..20 {
        let v = mon.decide(&loaded, &store, "two_hot", &deny_candidate, 4096, &mut rep);
        assert_eq!(format!("{v:?}"), rendered, "a reused denial payload changed the verdict");
        if let jtl0::eval::Verdict::Deny(d) = &v {
            assert_eq!(d.witness.rule_id, "two_hot", "the witness lost its rule id");
            // The keyed-citation rule restated this check: a reused payload may carry **no** witness position, but
            // only when the payload says why. The arm's point still holds — the reused buffer must
            // justify as fully as a fresh one, never more quietly — and the rep-to-rep `{:?}` equality
            // above is what pins the bytes themselves.
            assert!(
                !d.witness.positions.is_empty() || d.reason.contains("witness citation refused"),
                "the reused payload emptied the witness without disclosing the refusal: {:?}",
                d.witness.positions
            );
        } else {
            panic!("expected a denial, got {v}"); // panic-ok: test assertion
        }
    }
    println!(
        "G10 tag=denial_payload delta_ns={delta} deny_med_ns={d_med} allow_med_ns={a_med} \
         deny_allocs={deny_allocs} allow_allocs={allow_allocs} reps={} ceiling_ns={DENIAL_DELTA_CEILING_NS} \
         payload_reuses={} payload_fallbacks={} payload_bytes_held={}",
        deny_ns.len(),
        rep.payload_reuses,
        rep.payload_fallbacks,
        rep.payload_bytes_held,
    );
    println!(
        "G31: deny median {d_med} ns, allow median {a_med} ns, delta {delta} ns (ceiling \
         {DENIAL_DELTA_CEILING_NS} ns, asserted only under tools/g10-run.sh) | deny \
         allocs={deny_allocs} allow allocs={allow_allocs} | payload_reuses={} \
         payload_fallbacks={} payload_bytes_held={} | witness identical across 21 denials",
        rep.payload_reuses,
        rep.payload_fallbacks,
        rep.payload_bytes_held,
    );
}

/// **G32 — the replay arena is bounded; the metered build refuses instead of growing.**
/// Red before the change (and red under `--features fault-unbounded-arena`, which restores
/// shape): one first touch of a key allocated a tuple **per (event, rule) pair** — 131 100
/// allocations and 3.15 MB per key bind at 65 536 events.
fn arm_g32_replay_arena_is_bounded_and_refusal_is_resumable() {
    let _g = measure_lock();
    let caps = Caps::default();
    let out = load(&shared_keyed_policy(), &caps, 64);
    assert!(out.accepted(), "plan rejected"); // panic-ok
    let loaded = out.loaded;
    let store = shared_keyed_store(&loaded, 4, 0);

    // ---- the bounded case: first-touch builds run inside the arena ----
    let mut rep = Report::new();
    let mut mon = Monitor::new(&loaded);
    let t = snap();
    mon.commit(&loaded, &store, &mut rep);
    let commit_w = window(t);
    let mut bind_allocs = 0u64;
    let mut bind_events = 0u64;
    for k in 0..4i64 {
        let before = rep.rebuild_events;
        let t = snap();
        let v = mon.decide(&loaded, &store, "two_hot", &event_g10(k, 0, 1), 4096, &mut rep);
        let w = window(t);
        bind_allocs += w.allocs;
        bind_events += rep.rebuild_events - before;
        assert!(!v.is_uncertified(), "{v}");
    }
    assert!(rep.arena_reuses > 0, "the replay arena was never used (arena_reuses=0) — the bounded claim would be vacuous");
    assert_eq!(rep.arena_fallbacks, 0, "the commit took {} arena fallbacks with a default cap", rep.arena_fallbacks);
    assert!(
        rep.arena_bytes <= rep.max_replay_arena_bytes as u64,
        "the replay machinery retains {} B, over the published cap of {} B (the red baseline is \
         unbounded growth: 3.15 MB per key bind at 65 536 events)",
        rep.arena_bytes,
        rep.max_replay_arena_bytes,
    );
    assert!(
        bind_allocs < bind_events.max(1),
        "a first touch allocated {bind_allocs} times for {bind_events} replayed events: the \
         allocation is still proportional to the history (the red baseline is one tuple per \
         (event, rule) pair — 131 000 allocations per bind)"
    );
    println!(
        "G32 bounded: arena_bytes={} cap={} arena_reuses={} arena_fallbacks={} | commit allocs={} \
         bytes={} | first-touch allocs={bind_allocs} over {bind_events} replayed events | \
         rebuilds={}",
        rep.arena_bytes,
        rep.max_replay_arena_bytes,
        rep.arena_reuses,
        rep.arena_fallbacks,
        commit_w.allocs,
        commit_w.bytes,
        rep.rebuild_events,
    );

    // ---- the low-cap case: refuse, do not grow, do not answer from a short carrier ----
    let low = Caps { max_replay_arena_bytes: 8, ..Caps::default() };
    let out_low = load(&shared_keyed_policy(), &low, 64);
    assert!(out_low.accepted(), "plan rejected"); // panic-ok
    let loaded_low = out_low.loaded;
    let mut rep_low = Report::new();
    let mut mon_low = Monitor::new(&loaded_low);
    mon_low.commit(&loaded_low, &store, &mut rep_low);
    let v = mon_low.decide(&loaded_low, &store, "two_hot", &event_g10(0, 0, 1), 4096, &mut rep_low);
    match &v {
        jtl0::eval::Verdict::Uncertified(u) => assert_eq!(
            u.why,
            jtl0::eval::UncertifiedWhy::ReplayArenaFull,
            "expected the arena refusal, got why={:?} note={}",
            u.why,
            u.note,
        ),
        other => panic!(
            "a cap smaller than the plan needs produced {other}: the engine must refuse rather \
             than grow past a published cap or answer from a carrier that missed events"
        ),
    }
    assert_eq!(rep_low.uncertified_arena_full, 1, "the arena refusal was not counted");
    //  moved commit routing off the arena** and onto the flat route pool, so a cap too
    // small for the plan's tuples no longer forces a counted free allocation per committed
    // event: the same commit now routes with no arena touch at all, and publishes that
    // (`route_index_probes == route_probes`, `route_index_fallbacks == 0`,
    // `arena_free_bytes == 0`). What this cap must still do is refuse the **metered build**
    // (`ReplayArenaFull`, counted just above) and keep the retained arena independent of
    // history length (asserted below). Where the counted slow path is still reachable
    // `fault-unbounded-arena` control, and `fault-tuple-routing` over an arena the load could
    // not reserve — `arena_fallbacks` and `arena_free_bytes` publish it, and those are exactly
    // the numbers the two red arms print.
    assert_eq!(
        rep_low.route_index_probes, rep_low.route_probes,
        "the low-cap commit routed {} of its {} probes somewhere other than the flat route pool",
        rep_low.route_index_probes,
        rep_low.route_probes,
    );
    assert_eq!(
        rep_low.route_index_fallbacks, 0,
        "the low-cap commit took the tuple fallback {} times while the index was available",
        rep_low.route_index_fallbacks,
    );
    assert_eq!(
        rep_low.arena_free_bytes, 0,
        "a commit routed by the pool still handed out {} B of counted free allocations",
        rep_low.arena_free_bytes,
    );
    // `arena_bytes` is the honest total: the **retained** arena plus the counted bytes
    // published slow path handed out. Under a cap too small to hold the plan's tuples,
    // retained arena is empty (0 B, within the cap) and the slow path's bytes are published
    // rather than hidden — which is what makes raising the cap a decision the caller can.
    // Under a cap below what the plan needs, the retained bytes are the tuples the *slot
    // addressing* path requires — a constant set by the rules' declared arities, independent
    // of how much history exists. Compared against the same run over 3x the history, which is
    // the property that matters (the red shape grew with the store).
    let mut store3 = shared_keyed_store(&loaded, 4, 0);
    let schema3 = schema_g10();
    for k in 0..4i64 {
        for i in 3..12i64 {
            store3.append(&schema3, &event_g10(k, i, 1)).expect("append");
        }
    }
    let mut rep_low3 = Report::new();
    let mut mon_low3 = Monitor::new(&loaded_low);
    mon_low3.commit(&loaded_low, &store3, &mut rep_low3);
    let v3 = mon_low3.decide(&loaded_low, &store3, "two_hot", &event_g10(0, 0, 1), 4096, &mut rep_low3);
    assert!(v3.is_uncertified(), "the 3x-history low-cap run answered anyway: {v3}");
    assert_eq!(
        rep_low.arena_bytes - rep_low.arena_free_bytes,
        rep_low3.arena_bytes - rep_low3.arena_free_bytes,
        "the bytes the low-cap run retains moved with the size of the history ({} vs {}): \
         retained state must depend on the declared arities, not on how much history exists",
        rep_low.arena_bytes - rep_low.arena_free_bytes,
        rep_low3.arena_bytes - rep_low3.arena_free_bytes,
    );
    // What the low-cap run retains is the tuples the **slot addressing** path asked for, and it
    // does not move with the length of the history (the subtraction above). The commit side
    // that number is 0 since the change: routing came off the arena.
    println!(
        "G32 low-cap: arena_bytes={} (free {}, fallbacks {}) cap={} | commit routed {} probes through the flat route pool, {} through the tuple path",
        rep_low.arena_bytes,
        rep_low.arena_free_bytes,
        rep_low.arena_fallbacks,
        rep_low.max_replay_arena_bytes,
        rep_low.route_index_probes,
        rep_low.route_index_fallbacks,
    );
    // Asking again must produce the **same** refusal: the arena gate half-built nothing, so
    // the carrier is exactly as short as it was (this is the G28 invariant, seen from
    // other side — a refusal may not leave a carrier that looks complete).
    let v_again = mon_low.decide(&loaded_low, &store, "two_hot", &event_g10(0, 0, 1), 4096, &mut rep_low);
    match &v_again {
        jtl0::eval::Verdict::Uncertified(u) => assert_eq!(
            u.why,
            jtl0::eval::UncertifiedWhy::ReplayArenaFull,
            "the second ask answered differently (why={:?} note={})",
            u.why,
            u.note,
        ),
        other => panic!("the second ask answered {other} after a refusal"),
    }
    assert_eq!(rep_low.uncertified_arena_full, 2, "the repeat refusal was not counted either");

    // ---- resumability (the G28 class): raising the cap answers the same question ----
    let mut rep_back = Report::new();
    let mut mon_back = Monitor::new(&loaded);
    mon_back.commit(&loaded, &store, &mut rep_back);
    let after = mon_back.decide(&loaded, &store, "two_hot", &event_g10(0, 0, 1), 4096, &mut rep_back);
    let direct = mon.decide(&loaded, &store, "two_hot", &event_g10(0, 0, 1), 4096, &mut rep);
    assert_eq!(after, direct, "a refusal then a sufficient cap answered differently from a \
                               sufficient cap from the start — the watermark did not survive the refusal");
    println!(
        "G32 refusal: why=ReplayArenaFull counted={} arena_bytes={} cap={} keys_live={} | \
         raising the cap reproduces the sufficient-cap verdict exactly",
        rep_low.uncertified_arena_full,
        rep_low.arena_bytes,
        rep_low.max_replay_arena_bytes,
        mon_low.keys_live(),
    );
}
