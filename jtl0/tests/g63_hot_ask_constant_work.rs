// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! G63 — a hot keyed ask pays for **the key**, not for the traffic between two asks of that key.
//!
//! A windowed keyed rule carries its own expiry in the carrier's position tags
//! (`WindowState::match_positions` via `WindowState::slot_tagged`, `WindowAggState::match_pos` via
//! `WindowAggState::tagged`, published as `NodeState::window_expiry_ready`). A retention cut can
//! only remove positions below the retained floor, and a windowed read discards those anyway — so
//! the cut can keep the key's binding, its route block and its carrier
//! (`PartitionTable::reset_keep_resident`) instead of dropping them and re-deriving the key at the
//! next decide (`PartitionTable::reset`, then the metered resumable walk `replay_into`).
//!
//! Before that carry, one repair per round cost the hot ask a walk over every retained position
//! since the key's covered edge. Measured on this fixture's shape (one resident hot key, one own
//! feed per round, a repair tick per round), examined store positions per hot ask at foreign
//! traffic 24 / 240 / 2 400 per round:
//!
//! ```text
//! T=128    examined 147.5 / 184.7 / 1264.7   charged steps 8.76 / 2.00 / 2.00
//! T=512    examined 136.1 / 357.2 / 1455.7   charged steps 8.16 / 2.97 / 2.00
//! T=4096   examined  27.4 / 1318.3 / 3222.5  charged steps 2.44 / 8.28 / 2.49
//! ```
//!
//! and the wall time that the step counter was not charging: a T=4096 hot ask went
//! **440 ns → 22 680 ns** when the foreign traffic between its asks went 24 → 240. The cost was
//! real and uncounted; this arm prices the ask and the walk together so they cannot come apart,
//! and pins that the fixed cost is the key's own work.
//!
//! The laws, over the T ladder x a foreign-density ladder x a front-cut ladder:
//!
//! * a hot keyed ask costs <= 1.5 charged steps per ask at every point, and its median wall time
//!   does not move with the foreign traffic;
//! * the ask examines no unbounded stretch of the store (`replay_positions_examined` per ask);
//! * the key stays resident across cuts (`resident_carriers_kept`, `keys_live`);
//! * the cost moved, it did not disappear or change the answer: the retained run answers the same
//!   kinds, ask for ask, as the same stream in a store that never drops anything, and no ask in
//!   any row degrades to `Uncertified`;
//! * a key the monitor was never asked about still costs one probe and no walk;
//! * the carry happens only under a window whose expiry is carried by position tags: an
//!   unwindowed keyed rule keeps `resident_carriers_kept = 0` and takes the shipped repair.

mod common;

use jtl0::admit::{load, Caps, Mode, Policy, Rule};
use jtl0::eval::{Monitor, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::{self, Store};
use jtl0::value::{Event, Schema, Sort, TimeUnit, Value};
use std::time::Instant;

fn schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind(
        "ev",
        &[("who", Sort::Int), ("where", Sort::Int), ("n", Sort::Int)],
    )
    .unwrap();
    s.declare_time_unit(TimeUnit::Millis);
    s
}

/// `forbid hot_key` partitioned by `who`: one hot feed per round settles `deny` for that key.
/// `window > 0` arms the window posture through the rule's own extent; `window == 0` is the
/// unwindowed control, whose carriers expire on a scan bound rather than on position tags.
fn policy(window: i64) -> Policy {
    let mut p = Policy::new(schema());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    let mut rule = Rule::new("hot_key", Mode::Forbid, pattern::past(1, 4, hot))
        .on_kind(0)
        .partitioned(&["who", "where"], &[]);
    if window > 0 {
        rule = rule.within(window);
    }
    p.add_rule(rule);
    p
}

fn ev(who: i64, n: i64, stamp: i64) -> Event {
    Event::at(0, vec![Value::Int(who), Value::Int(0), Value::Int(n)], stamp)
}

const HOT: i64 = 100;
const ROUNDS: usize = 160;
const ASKS_PER_ROUND: usize = 4;

struct Row {
    window: i64,
    foreign: usize,
    cut: bool,
    retained: bool,
    /// Whether this run drops anything at all: a run shorter than the window never reaches the
    /// horizon, so there is no cut to carry a carrier through and `resident_carriers_kept = 0`
    /// is the honest reading, not a missing carry.
    trimmed: bool,
    truncations: u64,
    steps: f64,
    examined: f64,
    kept: u64,
    /// The wall clock of **one ask**, as percentiles over `samples` asks. `p50` is the number the
    /// ladder compares across the grid; at 640 samples the `p999` slot is the highest sample rather
    /// than an interpolated tail estimate, and `show` says so.
    p50: u128,
    p99: u128,
    p999: u128,
    samples: usize,
    live: usize,
    kinds: [usize; 3],
}

/// The resident caps from the scaling probe: the hot key is resident (a 4 096-key cap), so every
/// answer here comes from the key's own carrier and not from the over-cap directory tier (which
/// G24/G57 price).
fn caps(horizon: usize) -> Caps {
    Caps {
        max_keys_per_rule: 4_096,
        // : the per-table key-content ceiling, declared equal to what THIS
        // policy's own loader charges for the key table (`state::reserve_eager_key_table_bytes`,
        // the same function the `KeyTableCeilingIncoherent` refusal prints). Declaring it from the
        // loader's function rather than a typed byte count means the fixture can never drift from
        // the price its loader computes.
        max_key_table_bytes: jtl0::state::reserve_eager_key_table_bytes(4_096, 2),
        max_key_state_bytes_per_rule: 8_000_000,
        key_state_window: 0,
        derive_default_rate: true,
        max_fallback_scan_steps_per_rule: 1_000_000,
        max_horizon: horizon,
        max_window: horizon,
        max_state_bytes_per_rule: 262_144,
        max_state_bytes_total: 2_097_152,
        max_field_pool_bytes: store::field_pool_bytes_for(horizon, 3),
        ..Caps::default()
    }
}

/// One run: `foreign` unrelated positions then one hot feed per round, a retention path per round
/// (`retained`), a 16-position front cut every 10th round (`cut`), then four asks of the hot key.
fn run(window: i64, foreign: usize, cut: bool, retained: bool, horizon: usize) -> Row {
    let out = load(&policy(window), &caps(horizon), horizon);
    assert!(out.accepted(), "{:?}", out.refusals);
    let loaded = &out.loaded;
    let mut store = Store::new(horizon);
    let mut mon = Monitor::new(loaded);
    let mut rep = Report::new();
    let s = schema();
    let mut stamp = 0i64;
    let mut ask_ns: Vec<u128> = Vec::new();
    let mut kinds = [0usize; 3];
    let steps0 = rep.decision_steps;
    let ex0 = rep.replay_positions_examined;
    for round in 0..ROUNDS {
        if retained {
            mon.retain_window(loaded, &mut store, 8_000_000, &mut rep).ok();
        }
        if cut && round % 10 == 7 {
            store.truncate_front(16);
            mon.rebuild(loaded, &store, 8_000_000, &mut rep).ok();
        }
        for i in 0..foreign as i64 {
            let e = ev(9_000 + (i % 64), 0, stamp);
            stamp += 1;
            store.append(&s, &e).unwrap();
        }
        let e = ev(HOT, 1, stamp);
        stamp += 1;
        store.append(&s, &e).unwrap();
        mon.commit(loaded, &store, &mut rep);
        for _ in 0..ASKS_PER_ROUND {
            let t0 = Instant::now();
            let v = mon.decide(loaded, &store, "hot_key", &ev(HOT, 0, stamp), 2_000_000, &mut rep);
            ask_ns.push(t0.elapsed().as_nanos());
            match v {
                Verdict::Allow => kinds[0] += 1,
                Verdict::Deny(_) => kinds[1] += 1,
                Verdict::Uncertified(_) => kinds[2] += 1,
            }
        }
    }
    ask_ns.sort_unstable();
    let asks = (ROUNDS * ASKS_PER_ROUND) as f64;
    Row {
        window,
        foreign,
        cut,
        retained,
        trimmed: (ROUNDS * (foreign + 1)) as i64 > window,
        truncations: rep.truncations,
        steps: (rep.decision_steps - steps0) as f64 / asks,
        examined: (rep.replay_positions_examined - ex0) as f64 / asks,
        kept: rep.resident_carriers_kept,
        p50: common::percentile(&ask_ns, 1, 2),
        p99: common::percentile(&ask_ns, 99, 100),
        p999: common::percentile(&ask_ns, 999, 1000),
        samples: ask_ns.len(),
        live: mon.keys_live(),
        kinds,
    }
}

fn show(r: &Row) {
    println!(
        "G63 T={:<5} foreign={:<4} cut={:<5} retained={:<5} trimmed={:<5} steps/ask={:.3} \
         examined/ask={:.2} kept={} truncations={} keys_live={} p50={} p99={} p999={} ns (n={}) \
         allow/deny/other={}/{}/{}",
        r.window,
        r.foreign,
        r.cut,
        r.retained,
        r.trimmed,
        r.steps,
        r.examined,
        r.kept,
        r.truncations,
        r.live,
        r.p50,
        r.p99,
        r.p999,
        r.samples,
        r.kinds[0],
        r.kinds[1],
        r.kinds[2],
    );
}

/// The wall-clock legs of `a_hot_keyed_ask_pays_the_same_work_after_every_retention`: the median ask
/// may not exceed this absolute ceiling anywhere on the ladder, and the slowest cell may not cost
/// more than this factor times the fastest. Both numbers are the ones the in-suite leg carried before
/// the leg moved to the pinned runner. The walk this arm exists to catch cost **22 680 ns** at
/// T=4096 (H1's table), so the ceiling sits an order of magnitude above the measured spread rather
/// than on top of it; measured on a quiet box the spread is 270-290 ns, ratio 1.11.
const HOT_ASK_P50_CEILING_NS: u128 = 3_000;
const HOT_ASK_SPREAD_FACTOR: f64 = 2.0;

/// The ladder: a hot keyed ask on the resident surface costs the key's own work at every point,
/// and its wall time does not track the foreign traffic between two asks of that key.
///
/// The charged-step, examined-positions, carry, `keys_live` and answer-kind legs assert in every
/// run. The wall-clock leg asserts only under the pinned runner (`JTL0_NS_ARMS=1`, set by
/// `tools/keyed-ask-ns-run.sh`); outside it the percentiles are printed as an observation and the
/// arm says the leg did not run.
#[test]
fn a_hot_keyed_ask_pays_the_same_work_after_every_retention() {
    let mut rows = Vec::new();
    for window in [128i64, 512, 4_096] {
        for foreign in [4usize, 40, 400] {
            for cut in [false, true] {
                let r = run(window, foreign, cut, true, 8_448);
                show(&r);
                rows.push(r);
            }
        }
    }
    for r in &rows {
        assert!(
            r.steps <= 1.5,
            "G63 RED T={} foreign={} cut={}: a hot keyed ask cost {:.3} charged steps; a resident \
             key must pay its own work (<= 1.5) even though the store holds foreign positions \
             since that key's covered edge",
            r.window,
            r.foreign,
            r.cut,
            r.steps
        );
        assert!(
            r.examined <= 8.0,
            "G63 RED T={} foreign={} cut={}: the decide examined {:.2} store positions per ask — \
             a hot ask must not re-walk the retained range its carrier already covers",
            r.window,
            r.foreign,
            r.cut,
            r.examined
        );
        if r.trimmed {
            assert!(
                r.kept >= 1,
                "G63 RED T={} foreign={} cut={}: {} positions were truncated and no carrier \
                 survived, so the hot key was rebuilt rather than carried",
                r.window,
                r.foreign,
                r.cut,
                r.truncations
            );
        }
        assert_eq!(
            r.live, 1,
            "G63 RED T={} foreign={} cut={}: keys_live={} — the hot key must stay bound across \
             every retention instead of being re-bound by the next decide",
            r.window,
            r.foreign,
            r.cut,
            r.live
        );
        assert_eq!(
            r.kinds[2], 0,
            "G63 RED T={} foreign={} cut={}: {} asks degraded to a refusal or `Uncertified`; the \
             carry must not cost certainty",
            r.window,
            r.foreign,
            r.cut,
            r.kinds[2]
        );
    }
    let fastest = rows.iter().map(|r| r.p50).min().unwrap();
    let slowest = rows.iter().map(|r| r.p50).max().unwrap();
    let p99_slowest = rows.iter().map(|r| r.p99).max().unwrap();
    let p999_slowest = rows.iter().map(|r| r.p999).max().unwrap();
    println!(
        "G63 hot-ask ns over the whole ladder: p50fast={} p50slow={} ratio={:.2} p99max_slow={} \
         p999max_slow={} samples_per_cell={} (below 1 000 samples the p999 slot is the highest \
         sample, not a tail estimate)",
        fastest,
        slowest,
        slowest as f64 / fastest as f64,
        p99_slowest,
        p999_slowest,
        rows[0].samples,
    );
    if common::ns_arms_on() {
        let l = common::publish_gate("g63_hot_ask");
        println!(
            "G63 hot-ask NS LEG ASSERTED pinned (ceiling p50 {HOT_ASK_P50_CEILING_NS} ns, spread \
             {HOT_ASK_SPREAD_FACTOR}) | {}",
            l.stamp()
        );
        assert!(
            slowest <= HOT_ASK_P50_CEILING_NS,
            "G63 RED: the slowest hot ask median on the ladder was {slowest} ns, over the pinned \
             {HOT_ASK_P50_CEILING_NS} ns ceiling — the ask must not grow with the foreign traffic \
             between two asks of the same key (the walk this arm exists to catch cost 22 680 ns)",
        );
        assert!(
            (slowest as f64) <= (fastest as f64) * HOT_ASK_SPREAD_FACTOR,
            "G63 RED: the hot ask median moved from {fastest} ns to {slowest} ns across the ladder \
             — the ask must not grow with the foreign traffic between two asks of the same key",
        );
    } else {
        println!(
            "G63 hot-ask NS LEG DID NOT RUN (JTL0_NS_ARMS unset) — the ns line above is an \
             observation; the {HOT_ASK_P50_CEILING_NS} ns ceiling and the {HOT_ASK_SPREAD_FACTOR}x \
             spread are asserted by tools/keyed-ask-ns-run.sh"
        );
    }
}

/// The cost moved; it did not disappear, and it did not move a verdict. Every retained row is
/// compared, kind for kind, against the same stream in a store large enough to drop nothing.
#[test]
fn retention_moves_the_cost_and_not_the_answer() {
    let open = 262_144usize;
    for window in [128i64, 512, 4_096] {
        for foreign in [4usize, 400] {
            for cut in [false, true] {
                let kept = run(window, foreign, cut, true, 8_448);
                let base = run(window, foreign, false, false, open);
                show(&kept);
                show(&base);
                assert!(
                    base.kinds[1] > 0,
                    "G63 RED T={} foreign={}: the never-retained reference settled nothing, so \
                     this comparison is vacuous",
                    window,
                    foreign
                );
                assert_eq!(
                    kept.kinds, base.kinds,
                    "G63 RED T={} foreign={} cut={}: the retained run answered \
                     {}/{}/{} allow/deny/other against {}/{}/{} in the never-retained run — a cut \
                     may remove evidence the window cannot read; it may not move a settled \
                     verdict the window still covers",
                    window,
                    foreign,
                    cut,
                    kept.kinds[0],
                    kept.kinds[1],
                    kept.kinds[2],
                    base.kinds[0],
                    base.kinds[1],
                    base.kinds[2],
                );
            }
        }
    }
}

/// Two controls. A key the monitor was never asked about still costs one probe and no walk. A
/// keyed rule with no window — whose carriers therefore expire on a scan bound, not on position
/// tags — never takes the carry, and keeps the shipped repair.
#[test]
fn an_unasked_key_costs_one_probe_and_an_unwindowed_rule_keeps_nothing() {
    // (a) resident, windowed, an unseen key asked after every retention tick.
    let horizon = 2_048usize;
    let out = load(&policy(128), &caps(horizon), horizon);
    assert!(out.accepted(), "{:?}", out.refusals);
    let loaded = &out.loaded;
    let mut store = Store::new(horizon);
    let mut mon = Monitor::new(loaded);
    let mut rep = Report::new();
    let s = schema();
    let mut stamp = 0i64;
    for round in 0..64 {
        for i in 0..40i64 {
            let e = ev(9_000 + i, 0, stamp);
            stamp += 1;
            store.append(&s, &e).unwrap();
        }
        let e = ev(HOT, 1, stamp);
        stamp += 1;
        store.append(&s, &e).unwrap();
        mon.commit(loaded, &store, &mut rep);
        mon.retain_window(loaded, &mut store, 8_000_000, &mut rep).ok();
        let v = mon.decide(
            loaded,
            &store,
            "hot_key",
            &ev(777_777, 0, stamp),
            2_000_000,
            &mut rep,
        );
        assert!(
            matches!(v, Verdict::Allow),
            "G63 RED round {}: a key the monitor never saw answered {:?}",
            round,
            v
        );
    }
    let asks = 64.0;
    println!(
        "G63 unasked key: {:.3} steps/ask, {:.2} examined/ask, rebuild_events={}, kept={}",
        rep.decision_steps as f64 / asks,
        rep.replay_positions_examined as f64 / asks,
        rep.rebuild_events,
        rep.resident_carriers_kept
    );
    assert!(
        rep.decision_steps as f64 / asks <= 1.5,
        "G63 RED: an unasked key cost {:.3} steps/ask, expected one probe",
        rep.decision_steps as f64 / asks
    );
    // Absence for a key that never fed cannot be carried: its carrier holds no evidence inside
    // the retained range, so each ask re-proves it. What is pinned here is that the re-proof is
    // bounded by the DECLARED SPAN (a probe pass and a fold pass, `replay_into` phase 1 + phase
    // 2), not by the retained store, and that it is span-priced rather than charged, which is the
    // contract G57's span arm publishes through `rebuild_events`.
    assert!(
        rep.replay_positions_examined as f64 / asks <= 2.0 * 128.0,
        "G63 RED: an unasked key walked {:.1} store positions per ask, more than the two \
         span-bounded passes (2 x 128) of a first touch — the walk tracked the store, not the span",
        rep.replay_positions_examined as f64 / asks
    );

    // (b) the unwindowed control: `window_resident_exact` is false, so every retention takes
    // `reset` and no carrier is kept.
    let out = load(&policy(0), &caps(horizon), horizon);
    assert!(out.accepted(), "{:?}", out.refusals);
    let loaded = &out.loaded;
    let mut store = Store::new(horizon);
    let mut mon = Monitor::new(loaded);
    let mut rep = Report::new();
    for round in 0..64 {
        let e = ev(HOT, 1, stamp);
        stamp += 1;
        store.append(&s, &e).unwrap();
        mon.commit(loaded, &store, &mut rep);
        mon.retain_window(loaded, &mut store, 8_000_000, &mut rep).ok();
        mon.decide(loaded, &store, "hot_key", &ev(HOT, 0, stamp), 2_000_000, &mut rep);
    }
    println!(
        "G63 unwindowed rule: kept={} rebuilds={} replay_examined={}",
        rep.resident_carriers_kept, rep.partition_rebuilds, rep.replay_positions_examined
    );
    assert_eq!(
        rep.resident_carriers_kept, 0,
        "G63 RED: an unwindowed keyed rule kept {} carriers through a retention; only a window \
         whose expiry is carried by position tags may do that",
        rep.resident_carriers_kept
    );
}
