// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G36 — a first touch on a key the store has already seen costs the steady path, not
//! the history.**
//!
//! The red baseline is the harness's own
//! binding-churn shape — 65 537 committed events over 17 keys, one feeder per key per round,
//! **and `window = store length`** — where first touch is **2 511 us / key** (K = 3 metered calls at
//! 4 096-step budget; a single complete call costs 1 754 us), against an external
//! bulk-maintenance bar of **526-531 us for the whole store = 8.0 ns / event**. There the
//! span bound is *vacuous*: the workload declares a window as wide as the store, so
//! `bounded_builds = 0`, `full_builds = 51`
//! and the probe count is `bindings x store length`. That is the deficit this gate owns: lazy binding makes a *new* key pay a full
//! replay at decide time, however long the store has been feeding it.
//!
//! The fix is structural and declared, not a harness trick: `Caps:key_materialization =
//! OnCommit` routes every committed event and, if its key is not resident, creates that key's
//! carrier **at commit** and folds the event into it. A key the store has already seen is then
//! answered from a covered carrier, and the decide path does no replay at all.
//!
//! **The red arm is in the same run.** The earlier behaviour is still reachable — it is
//! default, `KeyMaterialization::Lazy` — so this gate runs both arms over the identical store
//! asserts the lazy arm reproduces the red shape (`rebuild_events = bindings x store length`,
//! first touch in milliseconds) while the eager arm is at the steady-path cost. A gate whose red
//! arm only exists in a README is not a gate.
//!
//! What is asserted, beyond the timing
//!
//! * `rebuild_events == 0` and `partition_rebuilds == 0` for the eager arm's first touch:
//!   answer came from carriers built by commits, not from a scan.
//! * `keys_materialized_eagerly == KEYS` (the eager arm actually created keys)
//!   `keys_materialized_eagerly == 0` in the lazy arm (the modes cannot be confused).
//! * `partial_carrier_keys == 0` whenever a verdict is definite, and the verdicts of the two arms
//!   are **identical** — the eager arm may be cheaper, it may not be different (G37 owns
//!   corpus-wide version of that claim).
//! * `state_bytes_predicted == state_bytes_measured == state_bytes_held` exactly, in both modes
//!   (ratio 1.000): eager binding adds no carrier bytes, because every key carrier is already
//!   allocated at load (G25). The new bytes are key-table bytes, which are charged as their own
//!   declared ceiling (`Report::key_table_reserve_bytes`) and measured (`key_table_bytes`).
//!
//! the wall-clock ceiling does not live here.** This gate used to assert `eager first
//! touch <= 1.0 us / key`, `lazy first touch > 1 500 us / key`, a 10x steady-path ratio and a 100x
//! eager-vs-lazy factor inside `cargo test`. Those were the last load-sensitive ceilings in the test
//! corpus, and they behaved exactly like `g33`'s µs / key bar and `g41`'s 12 ns kind probe did at
//!  pin: a whole-suite run executes 45 test binaries concurrently, so on a busy box the eager
//! arm could miss a bar it meets pinned, and the isolation sweep collected (or lost) a `fault-*` red
//! that was not the arm's doing — the two sweeps at that build read **83** and **79** alone-reds
//! `g36_eager_first_touch_is_the_steady_path_not_a_replay` was the flip. The nanoseconds now live
//! `tools/g36-run.sh`: the same **1.0 µs / key** ceiling (1 000 ns / key), un-loosened, behind
//! `load_gate` + `run_pinned` (`tools/measure-lib.sh`), over >= 3 reps, with the load stamped. What
//! stays here is the load-independent half — the counters, the caps, the reserve arithmetic,
//! verdict classes, and the **build-shape** substitute for the old "the lazy arm is still a replay"
//! floor: `bounded_builds == 0` with `full_builds > 0` in the lazy arm, and no build of any kind
//! the eager one. Outside a pinned run the numbers are still printed, with the load they came from,
//! and asserted never.

mod common;

use jtl0::admit::{load, Caps, KeyMaterialization, Mode, Policy, Rule};
use jtl0::eval::Monitor;
use jtl0::guard::{g_and, g_cmp, g_field, g_key_field, g_lit, g_not, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, Value};

/// The harness's largest cell: 65 537 events, 17 keys, one feeder per key per
/// round.
const N: usize = 65_537;
const KEYS: usize = 17;
/// `window = store length`, exactly as the external harness declares it (`policy::emit(len, ...)`).
/// This is the shape where the earlier span bound cannot help, and therefore the shape owns.
const WINDOW: usize = N;
const BUDGET: usize = 4_096;
const READ: i64 = 0;
const EDIT: i64 = 1;
const KIND_READ: u32 = 0;
const KIND_EDIT: u32 = 1;
const KIND_RELEASE: u32 = 2;

fn schema() -> Schema {
    let mut s = Schema::new();
    for k in ["read", "edit", "release"] {
        s.add_kind(
            k,
            &[("principal", Sort::Int), ("resource", Sort::Int), ("action", Sort::Int)],
        )
        .expect("kind"); // panic-ok: fixture schema, fixed field table
    }
    s
}

fn policy() -> Policy {
    let mut p = Policy::new(schema());
    let same = g_and(
        g_cmp(g_field("resource"), CmpOp::Eq, g_key_field("resource")),
        g_cmp(g_field("principal"), CmpOp::Eq, g_key_field("principal")),
    );
    let g_read = p.add_guard(
        "same_read",
        g_and(same.clone(), g_cmp(g_field("action"), CmpOp::Eq, g_lit(Value::Int(READ)))),
    );
    let g_not_edit = p.add_guard(
        "not_edit",
        g_not(g_and(same, g_cmp(g_field("action"), CmpOp::Eq, g_lit(Value::Int(EDIT))))),
    );
    p.add_rule(
        Rule::new(
            "release_needs_read",
            Mode::Require,
            pattern::since(0, WINDOW, g_read, g_not_edit),
        )
        .on_kind(KIND_RELEASE)
        .partitioned(&["principal", "resource"], &[]),
    );
    p
}

fn ev(kind: u32, principal: i64, action: i64) -> Event {
    Event::new(kind, vec![Value::Int(principal), Value::Int(0), Value::Int(action)])
}

fn caps(mode: KeyMaterialization) -> Caps {
    Caps {
        max_state_bytes_per_rule: 4_000_000,
        max_state_bytes_total: 32_000_000,
        max_horizon: N + 64,
        max_keys_per_rule: KEYS,
        // The harness raises the window cap to the store length (declares
        // `window = len`); without that raise the shape is refused at load, which is
        // posture answer, not the speed answer this gate measures.
        max_window: WINDOW,
        key_materialization: mode,
        ..Caps::default()
    }
}

/// Build the fixture store: round-robin reads, principal `i % KEYS`, a sprinkle of edits (
/// harness's history is all reads; edits keep a `Deny` possible, which keeps the verdicts
/// being an artifact of an all-allow corpus).
fn build_store(loaded: &jtl0::admit::LoadedPolicy) -> Store {
    let mut store = Store::new(N + 64);
    for i in 0..N {
        let kind = if i % 97 == 0 { KIND_EDIT } else { KIND_READ };
        let action = if kind == KIND_EDIT { EDIT } else { READ };
        store
            .append(&loaded.schema, &ev(kind, (i % KEYS) as i64, action))
            .expect("append"); // panic-ok: fixture store, sized for every append
    }
    store
}

struct Arm {
    /// ns per key, summed over the calls first touch took (the harness's `K` convention: the first
    /// sweep in which every key answered definitely). Integer because this is the number
    /// `tools/g36-run.sh` grades; `us_per_key` is its human-readable twin.
    first_touch_ns_per_key: u128,
    /// ns per key for a steady (post-convergence) decide call.
    steady_ns_per_key: u128,
    /// ns per committed event, published; the eager arm pays here instead of at decide.
    commit_ns_per_event: u128,
    /// us per key, summed over the calls first touch took.
    us_per_key: f64,
    calls_to_converge: usize,
    steady_us_per_key: f64,
    definite: usize,
    /// Counters summed over the converging calls.
    rep: Report,
    /// The verdict *class* each key gave on its first definite call.
    first_definite: Vec<String>,
    commit_us_per_key: f64,
    /// What the commit pass itself charged (the eager arm pays here instead of at decide).
    commit_key_commits: u64,
    commit_route_probes: u64,
}

const SWEEPS: usize = 6;

fn run(loaded: &jtl0::admit::LoadedPolicy, store: &Store) -> Arm {
    let mut mon = Monitor::new(loaded);
    let mut rep = Report::new();
    // Ingestion, timed once and published, never mixed into decision numbers - exactly as
    // the external harnesses do it. **No pre-touching of keys**:
    // timed region is the first time any of these keys is ever asked about, which is the whole
    // point of the gate.
    let tc = std::time::Instant::now();
    mon.commit(loaded, store, &mut rep);
    let commit_ns = tc.elapsed().as_nanos();
    let commit_us_per_key = commit_ns as f64 / 1e3 / store.len() as f64;
    // What the monitor holds once ingestion is done and before any decision: the carrier triplet
    // must already tie out in both modes.
    let held_after_commit = mon.measured_state_bytes() as u64;
    let measured_after_commit = rep.state_bytes_held;
    assert_eq!(
        held_after_commit, measured_after_commit,
        "state bytes held != measured before any decision was taken"
    );

    let candidates: Vec<Event> = (0..KEYS as i64).map(|k| ev(KIND_RELEASE, k, 0)).collect();

    let mut first_definite: Vec<Option<String>> = vec![None; KEYS];
    let mut converged_call = 0usize;
    let mut first_touch_ns: u128 = 0;
    let mut steady_ns: u128 = 0;
    let mut steady_calls = 0usize;
    let base = rep.clone();

    for phase in 1..=SWEEPS {
        let t = std::time::Instant::now();
        for (k, c) in candidates.iter().enumerate() {
            let v = mon.decide(loaded, store, "release_needs_read", c, BUDGET, &mut rep);
            let class = match &v {
                jtl0::eval::Verdict::Allow => "allow".to_string(),
                jtl0::eval::Verdict::Deny(_) => "deny".to_string(),
                jtl0::eval::Verdict::Uncertified(u) => format!("uncertified({:?})", u.why),
            };
            if !v.is_uncertified() && first_definite[k].is_none() {
                first_definite[k] = Some(class);
            }
        }
        let this = t.elapsed().as_nanos();
        if converged_call == 0 {
            first_touch_ns += this;
            if first_definite.iter().all(Option::is_some) {
                converged_call = phase;
            }
        } else {
            steady_ns += this;
            steady_calls += 1;
        }
    }

    assert!(converged_call > 0, "no arm converged inside {SWEEPS} calls at budget {BUDGET}");
    Arm {
        first_touch_ns_per_key: first_touch_ns / KEYS as u128,
        steady_ns_per_key: if steady_calls > 0 {
            steady_ns / (steady_calls * KEYS as usize) as u128
        } else {
            0
        },
        commit_ns_per_event: commit_ns / store.len() as u128,
        us_per_key: first_touch_ns as f64 / 1e3 / KEYS as f64,
        calls_to_converge: converged_call,
        steady_us_per_key: steady_ns as f64 / 1e3 / (steady_calls * KEYS) as f64,
        definite: first_definite.iter().filter(|o| o.is_some()).count(),
        // counters over the first-touch calls only
        rep: {
            let now = rep.clone();
            let mut d = Report::new();
            d.rebuild_events = now.rebuild_events - base.rebuild_events;
            d.partition_rebuilds = now.partition_rebuilds - base.partition_rebuilds;
            d.key_commits = now.key_commits - base.key_commits;
            d.key_interns = now.key_interns - base.key_interns;
            d.route_probes = now.route_probes - base.route_probes;
            d.scan_resumes = now.scan_resumes - base.scan_resumes;
            d.bounded_builds = now.bounded_builds - base.bounded_builds;
            d.full_builds = now.full_builds - base.full_builds;
            d.keys_materialized_eagerly = now.keys_materialized_eagerly;
            d.keys_eagerly_refused = now.keys_eagerly_refused;
            d.keys_live = now.keys_live;
            d.key_table_bytes = now.key_table_bytes;
            d.state_bytes_held = now.state_bytes_held;
            d.partial_carrier_keys = now.partial_carrier_keys;
            d.budget_exhausted = now.budget_exhausted;
            d
        },
        first_definite: first_definite.into_iter().map(|o| o.unwrap_or("never".to_string())).collect(),
        commit_us_per_key,
        commit_key_commits: base.key_commits,
        commit_route_probes: base.route_probes,
    }
}

#[test]
fn g36_eager_first_touch_is_the_steady_path_not_a_replay() {
    let horizon = N + 64;
    let lazy_caps = caps(KeyMaterialization::Lazy);
    let eager_caps = caps(KeyMaterialization::OnCommit);

    let lazy_out = load(&policy(), &lazy_caps, horizon);
    assert!(lazy_out.accepted(), "lazy arm refused: {:?}", lazy_out.refusals);
    let eager_out = load(&policy(), &eager_caps, horizon);
    assert!(eager_out.accepted(), "eager arm refused: {:?}", eager_out.refusals);

    // The plan states its own mode, and the load-time fact that makes it legal.
    let plan = eager_out.loaded.rules[0].partition.as_ref().expect("partitioned rule"); // panic-ok: the fixture is partitioned
    assert!(plan.materialize_on_commit && plan.feed_determines_key, "the eager arm must be admitted as eager-on-commit with exact routing");
    assert!(!lazy_out.loaded.rules[0].partition.as_ref().expect("partitioned rule").materialize_on_commit);

    // Same store for both arms (the policies are the same text; the schema ids agree).
    let store = build_store(&lazy_out.loaded);

    let lazy = run(&lazy_out.loaded, &store);
    let eager = run(&eager_out.loaded, &store);

    // ---- the published lines ----
    println!(
        "G36 shape: {N} events x {KEYS} keys, window {WINDOW} (= store length, so the declared span \
         bound is vacuous), budget {BUDGET}, sweeps={SWEEPS}; commit (untimed, both arms) \
         lazy {:.3} us/event, eager {:.3} us/event",
        lazy.commit_us_per_key, eager.commit_us_per_key
    );
    println!(
        "G36 LAZY  first touch {:.0} us/key over K={} metered calls | definite={}/{} | \
         rebuild_events={} (baseline: bindings x store length = {}) partition_rebuilds={} \
         bounded_builds={} full_builds={} keys_materialized_eagerly={} scan_resumes={} \
         budget_exhausted={}",
        lazy.us_per_key, lazy.calls_to_converge, lazy.definite, KEYS, lazy.rep.rebuild_events,
        (KEYS as u64) * (store.len() as u64),
        lazy.rep.partition_rebuilds, lazy.rep.bounded_builds, lazy.rep.full_builds,
        lazy.rep.keys_materialized_eagerly, lazy.rep.scan_resumes, lazy.rep.budget_exhausted,
    );
    println!(
        "G36 EAGER first touch {:.3} us/key over K={} metered call(s) | definite={}/{} | \
         rebuild_events={} partition_rebuilds={} bounded_builds={} full_builds={} \
         keys_materialized_eagerly={}",
        eager.us_per_key, eager.calls_to_converge, eager.definite, KEYS, eager.rep.rebuild_events,
        eager.rep.partition_rebuilds, eager.rep.bounded_builds, eager.rep.full_builds,
        eager.rep.keys_materialized_eagerly,
    );
    println!(
        "G36 EAGER at commit: key_commits={} route_probes={} (the carrier work moved from decide \
         to commit; it did not disappear). LAZY at commit: key_commits={} route_probes={}",
        eager.commit_key_commits, eager.commit_route_probes, lazy.commit_key_commits, lazy.commit_route_probes
    );
    println!(
        "G36 steady: lazy {:.3} us/key, eager {:.3} us/key (the eager first touch must sit at this \
         cost, not at the replay cost)",
        lazy.steady_us_per_key, eager.steady_us_per_key
    );

    println!(
        "G36 reserve: predicted {} == measured {} == held {} (ratio {:.3}) in BOTH modes; \
         key_table_reserve(eager) = {} B, key_table_bytes eager = {} B, lazy = {} B",
        eager_out.report.state_bytes_predicted,
        eager_out.report.state_bytes_measured,
        eager.rep.state_bytes_held,
        eager_out.report.reserve_ratio(),
        eager_out.report.key_table_reserve_bytes,
        eager.rep.key_table_bytes,
        lazy.rep.key_table_bytes,
    );
    println!(
        "G36 posture: eager materialized {} keys at commit, {} refused at cap {}; lazy bound {} \
         keys at decide (keys_live eager={} lazy={})",
        eager.rep.keys_materialized_eagerly,
        eager.rep.keys_eagerly_refused,
        KEYS,
        lazy.rep.key_interns,
        eager.rep.keys_live,
        lazy.rep.keys_live,
    );
    // these machine-readable lines are what `tools/g36-run.sh` grades.** They print in every
    // mode, with the load they came from, and are asserted nowhere in this file: a wall-clock
    // ceiling inside `cargo test` follows the box, not the fault (gate G48's
    // `g48_no_wall_clock_ceiling_lives_outside_the_pinned_runner` is what keeps it that way).
    for (arm, a) in [("lazy", &lazy), ("eager", &eager)] {
        println!(
            "G36 tag=first_touch arm={} ns_per_key={} steady_ns_per_key={} commit_ns_per_event={} \
             calls_to_converge={} definite={}/{} sweeps={} bounded_builds={} full_builds={} \
             rebuild_events={} | {}",
            arm,
            a.first_touch_ns_per_key,
            a.steady_ns_per_key,
            a.commit_ns_per_event,
            a.calls_to_converge,
            a.definite,
            KEYS,
            SWEEPS,
            a.rep.bounded_builds,
            a.rep.full_builds,
            a.rep.rebuild_events,
            common::sample().stamp(),
        );
    }

    // ---- (1) the red baseline reproduces, in this run ----
    assert!(
        lazy.rep.rebuild_events >= (KEYS as u64) * (store.len() as u64) / 2,
        "G36: the lazy arm stopped looking like section 9 (rebuild_events {}, expected about {})",
        lazy.rep.rebuild_events,
        (KEYS as u64) * (store.len() as u64)
    );
    // The load-sensitive half of "the red baseline reproduces" - `lazy first touch > 1 500 us/key`
    // (section 9: 2 511 us / key) - is asserted pinned in tools / g36-run.sh at LAZY_FLOOR_NS_PER_KEY.
    // Its deterministic content stays here, stated more strongly: the lazy arm's first touch was
    // built from builds that had **no span to stop at**. The declared window **is** the store length,
    // so a span-bounded build is impossible in this shape by construction, and a first touch that
    // stopped being a replay would show up as `full_builds = 0` rather than as a lucky timing number.
    assert_eq!(
        lazy.rep.bounded_builds, 0,
        "G36 RED: the lazy arm ran {} span-bounded builds in a shape whose declared window is the \
         store length ({WINDOW}); the span bound is vacuous here, so a bounded build means the \
         fixture moved",
        lazy.rep.bounded_builds,
    );
    assert!(
        lazy.rep.full_builds > 0,
        "G36 RED: the lazy arm ran no full build at all (full_builds=0), so the replay this gate \
         prices is not in the run: the section 9 shape needs a build per metered call",
    );
    assert_eq!(lazy.rep.keys_materialized_eagerly, 0, "the lazy arm must not materialize at commit");

    // ---- (2) the green claim ----
    assert_eq!(eager.definite, KEYS, "G36 RED: an eager first touch left {} / {KEYS} keys unanswered", eager.definite);
    assert_eq!(eager.rep.partition_rebuilds, 0, "G36 RED: the eager arm rebuilt a carrier; first touch is still a replay");
    assert_eq!(eager.rep.rebuild_events, 0, "G36 RED: the eager arm probed the store at decide (rebuild_events)",);
    assert_eq!(
        eager.rep.keys_materialized_eagerly, KEYS as u64,
        "G36 RED: eager mode materialized {} keys, not {KEYS}: the claim would be vacuous",
        eager.rep.keys_materialized_eagerly
    );
    assert_eq!(eager.rep.keys_eagerly_refused, 0, "the fixture fits the declared cap; a refusal here means the cap moved");
    assert_eq!(eager.rep.partial_carrier_keys, 0, "a definite verdict may not come from a partial carrier (G28)");
    assert!(lazy.rep.budget_exhausted > 0, "the lazy arm must still refuse-and-charge before it converges (G29)");
    // Not one build of either kind at decide time in the eager arm: `rebuild_events == 0` above says
    // it never probed the store, and these two say it also never fell back to a whole-store build.
    // That is the shape the pinned wall-clock arm prices at 1.0 us / key against the lazy arm's 1 500+.
    assert_eq!(
        eager.rep.bounded_builds, 0,
        "G36 RED: the eager arm ran {} span-bounded builds at decide; its first touch was supposed to \
         come from the carriers its commits built",
        eager.rep.bounded_builds,
    );
    assert_eq!(
        eager.rep.full_builds, 0,
        "G36 RED: the eager arm ran {} full builds at decide; first touch is still a replay",
        eager.rep.full_builds,
    );
    // `eager first touch <= 1.0 us/key`, `<= 10x this arm's steady cost`, and `100x below
    // lazy arm` are now the pinned runner's ceilings (US_PER_KEY_CEILING_NS=1000, STEADY_FACTOR=10,
    // DIVERGENCE_FACTOR=100 in tools / g36-run.sh), carried at the same values rather than loosened.
    // Nothing load-sensitive is asserted in this file; gate G48
    // (g48_no_wall_clock_ceiling_lives_outside_the_pinned_runner) is what keeps that true.

    // ---- (3) same answers, different cost ----
    // Every key's first **definite** answer must be the same class in both arms: the eager arm is
    // allowed to get there in one call instead of K, not to get somewhere else. (G37 carries
    // corpus-wide version of this claim.)
    assert_eq!(
        lazy.first_definite, eager.first_definite,
        "G36 RED: eager binding moved a first definite verdict. lazy {:?} eager {:?}",
        lazy.first_definite, eager.first_definite
    );

    // ---- (4) the reserve arithmetic, both modes ----
    for (name, out, rep) in [
        ("lazy", &lazy_out, &lazy.rep),
        ("eager", &eager_out, &eager.rep),
    ] {
        let p = out.report.state_bytes_predicted;
        let m = out.report.state_bytes_measured;
        let h = rep.state_bytes_held;
        assert_eq!(p, m, "G36 RED ({name}): loader predicted {p} and measured {m}");
        assert_eq!(m, h, "G36 RED ({name}): monitor holds {h}, loader measured {m}");
        assert_eq!(out.report.reserve_ratio(), 1.0, "G36 RED ({name}): reserve ratio is not exactly 1.000");
    }
    assert_eq!(lazy_out.report.key_table_reserve_bytes, 0, "a lazy policy declares no eager key-table ceiling");
    assert!(eager_out.report.key_table_reserve_bytes > 0, "the eager arm must publish a key-table ceiling");
    assert!(
        eager.rep.key_table_bytes <= eager_out.report.key_table_reserve_bytes,
        "G36 RED: the eager key table holds {} B, over its declared ceiling of {} B",
        eager.rep.key_table_bytes,
        eager_out.report.key_table_reserve_bytes
    );
}

// ---- the credit, under retention: eager coverage does not survive a reset ----
//
// The eager arm's win rests on one claim: every position in the table's contiguous probed run
// was routed, so "no key was created here" proves "this event feeds no key". A retention breaks
// the run — the events below it were routed *before* the table was reset, and the reset dropped
// the bindings that proof was about. If `PartitionTable::scan_from` were maintained naively (
// single floor for the table's whole life), a key materialized after a retention would be
// credited with history it never saw, and the answer would be the shipped shape wearing the fast path's
// clothes. This test makes that shape expensive: a store that is truncated and then extended,
// decided at a budget too small to re-cover, must refuse and disclose — and must converge
// what a fresh monitor on the same retained store says.

const SMALL_N: usize = 24;
const SMALL_KEYS: usize = 4;
const SMALL_WINDOW: usize = 8;
const SMALL_BUDGET: usize = 2;

fn small_policy() -> Policy {
    let mut s = Schema::new();
    s.add_kind("ev", &[("who", Sort::Int), ("n", Sort::Int)])
        .expect("kind"); // panic-ok: fixture schema
    let mut p = Policy::new(s);
    p.add_guard(
        "hot",
        jtl0::guard::g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))),
    );
    p.add_rule(
        Rule::new("w", Mode::Forbid, pattern::past(1, SMALL_WINDOW, 0)).on_kind(0).partitioned(&["who"], &[]),
    );
    p
}

fn small_ev(who: i64, n: i64) -> Event {
    Event::new(0, vec![Value::Int(who), Value::Int(n)])
}

fn class(v: jtl0::eval::Verdict) -> String {
    match v {
        jtl0::eval::Verdict::Allow => "allow".to_string(),
        jtl0::eval::Verdict::Deny(_) => "deny".to_string(),
        jtl0::eval::Verdict::Uncertified(u) => format!("uncertified({:?})", u.why),
    }
}

fn small_caps() -> Caps {
    Caps {
        max_horizon: 4_096,
        max_window: SMALL_WINDOW,
        max_keys_per_rule: SMALL_KEYS,
        key_materialization: KeyMaterialization::OnCommit,
        ..Caps::default()
    }
}

#[test]
fn g36_eager_coverage_credit_does_not_survive_a_retention() {
    let out = load(&small_policy(), &small_caps(), 4_096);
    assert!(out.accepted(), "{:?}", out.refusals);
    let loaded = out.loaded;

    // (1) a reference run: an eager monitor that never sees a retention.
    let mut fresh_store = Store::new(4_096);
    for i in 0..SMALL_N {
        fresh_store
            .append(&loaded.schema, &small_ev((i % SMALL_KEYS) as i64, (i % 3) as i64))
            .expect("append"); // panic-ok: fixture store
    }
    let mut fresh = Monitor::new(&loaded);
    let mut fresher = Report::new();
    fresh.commit(&loaded, &fresh_store, &mut fresher);
    let reference: Vec<String> = (0..SMALL_KEYS as i64)
        .map(|k| class(fresh.decide(&loaded, &fresh_store, "w", &small_ev(k, 0), 1_000_000, &mut fresher)))
        .collect();

    // (2) the same eager monitor, then a retention, then more history.
    let mut store = Store::new(4_096);
    for i in 0..SMALL_N {
        store.append(&loaded.schema, &small_ev((i % SMALL_KEYS) as i64, (i % 3) as i64)).expect("append");
    }
    let mut mon = Monitor::new(&loaded);
    let mut rep = Report::new();
    mon.commit(&loaded, &store, &mut rep);
    let rev_after_retention = store.truncate_front(12);
    assert!(store.dropped() == 12, "the fixture must actually drop 12 of {SMALL_N} (dropped={})", store.dropped());
    // Retention repair: the keyed table is reset (bindings and watermarks gone), so the keys have
    // to be re-materialized by the commit pass that follows.
    let rb = mon.rebuild(&loaded, &store, 1_000_000, &mut rep);
    assert!(rb.is_ok(), "rebuild over a store that still retains the rule's span must succeed: {rb:?}");
    for i in SMALL_N..SMALL_N + 4 {
        store.append(&loaded.schema, &small_ev((i % SMALL_KEYS) as i64, (i % 3) as i64)).expect("append");
    }
    mon.commit(&loaded, &store, &mut rep);
    // The post-retention commit pass materialized keys again, and every one of them is short: it
    // probed only the tail of the retained store, so the credit must stop there.
    assert!(rep.keys_materialized_eagerly > 0, "no eager re-materialization after the reset, so this test proves nothing");
    assert_eq!(
        rep.partial_carrier_keys, SMALL_KEYS as u64,
        "G36 RED: after a retention the eager arm claimed {} of {SMALL_KEYS} carriers were covered",
        SMALL_KEYS as u64 - rep.partial_carrier_keys
    );
    assert!(rep.watermark_lag_max > 0, "the lag level must disclose the shortfall too");

    // (3) at a too-small budget the answer is a refusal, never a definite verdict from a carrier
    // that missed the un-probed part of the retained store.
    let mut refusals = 0usize;
    for k in 0..SMALL_KEYS as i64 {
        let v = mon.decide(&loaded, &store, "w", &small_ev(k, 0), SMALL_BUDGET, &mut rep);
        if v.is_uncertified() {
            refusals += 1;
        }
    }
    println!(
        "G36 retention: dropped {} of {SMALL_N} (revision {rev_after_retention}), then 4 more; keys_live={} keys_materialized_eagerly={} \
         partial_carrier_keys={} watermark_lag_max={} refusals_at_budget_{SMALL_BUDGET}={}/{SMALL_KEYS}",
        store.dropped(),
        rep.keys_live, rep.keys_materialized_eagerly, rep.partial_carrier_keys,
        rep.watermark_lag_max, refusals
    );
    assert!(
        refusals > 0,
        "G36 RED: a post-retention eager carrier answered all {SMALL_KEYS} keys at budget {SMALL_BUDGET}; \
         the coverage credit reached history this table never routed (the defect class this arm reddens)"
    );

    // (4) and with enough calls it converges to what a monitor that never saw the retention says.
    let mut converged: Vec<String> = Vec::new();
    for k in 0..SMALL_KEYS as i64 {
        let mut v = class(mon.decide(&loaded, &store, "w", &small_ev(k, 0), 1_000_000, &mut rep));
        for _ in 0..64 {
            if !v.starts_with("uncertified") {
                break;
            }
            v = class(mon.decide(&loaded, &store, "w", &small_ev(k, 0), 1_000_000, &mut rep));
        }
        converged.push(v);
    }
    // A fresh monitor on the *same retained store* is the oracle for what the store now means.
    let mut oracle = Monitor::new(&loaded);
    let mut orep = Report::new();
    oracle.commit(&loaded, &store, &mut orep);
    // A monitor that meets a store with retention behind it must repair first - that is G4's rule,
    // and the oracle is no exception to it.
    let orb = oracle.rebuild(&loaded, &store, 1_000_000, &mut orep);
    assert!(orb.is_ok(), "the oracle must be able to repair this store: {orb:?}");
    let oracle_verdicts: Vec<String> = (0..SMALL_KEYS as i64)
        .map(|k| class(oracle.decide(&loaded, &store, "w", &small_ev(k, 0), 1_000_000, &mut orep)))
        .collect();
    println!("G36 retention verdicts: pre-retention reference {reference:?}, post-converge {converged:?}, oracle {oracle_verdicts:?}");
    assert_eq!(
        converged, oracle_verdicts,
        "G36 RED: an eager table that went through a retention converged to different answers than a fresh one"
    );
    // The pre-retention reference may legitimately differ (the store is a different store now),
    // but it must never differ *silently*: the run above refused, disclosed the partial carriers,
    // and only then answered.
}
