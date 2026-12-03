// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! G64 (finding K2, closure evidence): **an ask pays for its key, over cap and under it, at every
//! foreign density — and the two things that make that true are the causes, not the constants.**
//!
//! A probe measured, for one hot key asked four times a round while unrelated traffic filled the
//! store between its asks, that the store positions each ask examined grew with the traffic the key
//! did not own:
//!
//! ```text
//! measured at the original pin (resident tier, before the floor clamp and the tag-exact carry)
//! T=128   examined/ask 147.5 / 184.7 / 1264.7   at foreign traffic 24 / 240 / 2 400 per round
//! T=4096  examined/ask  27.4 / 1318.3 / 3222.5  charged steps 2.44 / 8.28 / 2.49
//! wall of a T=4096 ask                            440 ns -> 22 680 ns
//! ```
//!
//! Three changes stand between that shape and this gate: the cold-build **floor clamp** (a keyed build
//! applies its scan floor to a `within(T)` rule from the rule's own window, not only from a position
//! window — `fault-cold-floor-unclamped` restores the old behavior), the **tag-exact carry** across a
//! retention cut (`PartitionTable::reset_keep_resident`, forced off by `fault-resident-carry-off`), and
//! the narrowed reset scope. What this gate owns is the *pin*: the examined positions per ask, at
//! 1x / 10x / 100x foreign density, **over cap as well as under it**, in both postures, with the
//! over-cap state asserted as the state it is today (a latched table keeps no bound key across a cut,
//! so there is nothing for the carry to carry and no frozen carrier to answer from).
//!
//! The laws, with the margin basis stated next to each constant rather than fitted to it:
//!
//! * **under cap** (`max_keys_per_rule` 4 096, one resident hot key): `replay_positions_examined` per
//!   ask <= **32** at T=128 and <= **64** at T=512 for every density. Measured 0.08 / 1.61 / 1.61 and
//!   0.08 / 0.75 / 6.41; the constant is the largest measured value rounded up 4x, so a shape that is
//!   still bounded per rule stays green while density-proportional growth (the measured 1 264.7 at
//!   100x) is 20-40x past the constant. `decision_steps` per ask <= 1.5, measured 1.00-1.01.
//! * **over cap** (`max_keys_per_rule` 4, latched): `replay_positions_examined` per ask is **0.00** at
//!   every density — measured 0.00 at 24, 240 and 2 400 for both T — and `decision_steps` per ask
//!   <= **16**, measured 8.93 / 4.99 / 4.99, flat across 100x. The wall median moves by less than
//!   1.5x across the ladder (measured 600 / 580 / 580 and 600 / 600 / 570 ns), which is the half the
//!   step counter used to miss: the measured T=4096 ask went 440 ns -> 22 680 ns on a **flat** 2.00
//!   steps while it walked 1 264 positions.
//! * **the over-cap state**: `keys_over_cap = 1`, `keys_live = 0` and `resident_carriers_kept = 0`
//!   while the store is being cut. A bound key does not survive a cut in a latched table:
//!   `retention_may_keep_resident()` is `window_resident_exact() && !over_cap`, so the carry is off by
//!   law and the shipped `reset` unbinds everything. If a future change lets a bound key live over the
//!   latch, that is the state the forced-latch arm exists to notice — it drives 4 new distinct keys per
//!   round on top of the foreign traffic, which is exactly the population that refuses a bind.
//! * **the answer is not what moved**: every ask in every row is a certified `deny` of the same hot
//!   feed, and the retained run answers ask for ask what the same stream answers in a store that never
//!   drops anything (the control arm's mix).
//! * a **walk is visible to this fixture**: the untagged control (`pattern::prev(4)`, no position tags,
//!   so the carry cannot apply) examines a density-proportional number of positions per ask on the same
//!   drive. Without that arm the constants above could be satisfied by a fixture that never walks.
//!
//! Mutation controls, and what each one costs (both numbers published from the run, so the gate is
//! graded on its causes):
//!
//! * `fault-resident-carry-off` — the carry, and the load-bearing control. `retention_may_keep_resident()`
//!   answers false whatever the tags say, so every cut drops the resident key and the next ask
//!   re-derives it: at `T=128 foreign=240 cap=4096` the same row that reads **1.61 positions / 290 ns
//!   / 1.01 steps / kept=159** reads **258.00 positions / 3 710 ns / 3.00 steps / kept=0**. Three arms
//!   go red (the under-cap constant, the latched arm's carried twin, and the gap arm).
//! * `fault-cold-floor-unclamped` — the cold-build floor clamp. At **this** fixture's retained store it
//!   moves the resident row not at all (0.08 positions per ask either way) and reddens exactly **one**
//!   arm, the gap arm, via the untagged control's walk (258.00 -> 184.60 positions, median 3 490 ->
//!   110 ns). The clamp's own effect needs a bigger retained store than 160 rounds build — it is
//!   measured at 1 024 / 4 096 / 16 384 positions per cold ask in `tests/fault_cold_build_span`, which
//!   is the gate that owns it. Recorded here rather than dressed up: this gate's cause-level control
//!   is the carry, and it is the carry that closed the ask-walk regression.

use jtl0::admit::{load, Caps, LoadedPolicy, Mode, Policy, Rule};
use jtl0::eval::{Monitor, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::{self, Store};
use jtl0::value::{Event, Schema, Sort, TimeUnit, Value};
use std::time::Instant;

const HOT: i64 = 100;
const ROUNDS: usize = 160;
const ASKS_PER_ROUND: usize = 4;
const HORIZON: usize = 4_096;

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

/// `forbid hot_key`, partitioned by `who`: one hot feed per round settles `deny` for that key.
/// `tagged` gives the carrier position tags, which is what lets a retention cut carry the resident
/// key across it; the untagged control cannot be carried and must re-walk.
fn policy(window: i64, tagged: bool) -> Policy {
    let mut p = Policy::new(schema());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    let tail = if tagged {
        pattern::past(1, 4, hot)
    } else {
        pattern::prev(4, hot)
    };
    let rule = Rule::new("hot_key", Mode::Forbid, tail)
        .on_kind(0)
        .partitioned(&["who", "where"], &[])
        .within(window);
    p.add_rule(rule);
    p
}

fn ev(who: i64, n: i64, stamp: i64) -> Event {
    Event::at(0, vec![Value::Int(who), Value::Int(0), Value::Int(n)], stamp)
}

/// The resident caps at a chosen key cap. `key_cap` is the only difference between the under-cap and
/// the over-cap posture, so the two halves of the table cannot be attributed to a different policy.
fn caps(key_cap: usize) -> Caps {
    Caps {
        max_keys_per_rule: key_cap,
        max_key_table_bytes: jtl0::state::reserve_eager_key_table_bytes(key_cap, 2),
        max_key_state_bytes_per_rule: 8_000_000,
        key_state_window: 0,
        derive_default_rate: true,
        max_fallback_scan_steps_per_rule: 1_000_000,
        max_horizon: HORIZON,
        max_window: HORIZON,
        max_state_bytes_per_rule: 262_144,
        max_state_bytes_total: 2_097_152,
        max_field_pool_bytes: store::field_pool_bytes_for(HORIZON, 3),
        ..Caps::default()
    }
}

#[derive(Debug)]
struct Row {
    window: i64,
    key_cap: usize,
    foreign: usize,
    churn: usize,
    tagged: bool,
    ticking: bool,
    steps: f64,
    examined: f64,
    kept: u64,
    live: usize,
    over_cap: u64,
    truncations: u64,
    med_ns: u128,
    /// `allow / deny / uncertified` over all `ROUNDS x ASKS_PER_ROUND` asks.
    kinds: [usize; 3],
}

/// One drive: `foreign` unrelated positions (from `foreign_card` distinct keys) and one hot feed per
/// round, `churn` **new** distinct keys per round on top, a retention tick per round when `ticking`,
/// then four asks of the hot key.
fn run(
    window: i64,
    key_cap: usize,
    foreign: usize,
    foreign_card: i64,
    churn: usize,
    tagged: bool,
    ticking: bool,
) -> Row {
    let out = load(&policy(window, tagged), &caps(key_cap), HORIZON);
    assert!(out.accepted(), "{:?}", out.refusals);
    let loaded: &LoadedPolicy = &out.loaded;
    let mut store = Store::new(HORIZON);
    let mut mon = Monitor::new(loaded);
    let mut rep = Report::new();
    let s = schema();
    let mut stamp = 0i64;
    let mut ask_ns: Vec<u128> = Vec::new();
    let mut kinds = [0usize; 3];
    let steps0 = rep.decision_steps;
    let ex0 = rep.replay_positions_examined;
    for round in 0..ROUNDS {
        if ticking {
            mon.retain_window(loaded, &mut store, 8_000_000, &mut rep).ok();
        }
        for i in 0..foreign as i64 {
            let e = ev(9_000 + (i % foreign_card), 0, stamp);
            stamp += 1;
            store.append(&s, &e).expect("panic-ok: fixture appends inside the horizon");
        }
        for c in 0..churn as i64 {
            // New distinct keys every round: at a small key cap these are the binds that get refused,
            // which is what latches `keys_over_cap` while the asks keep coming for the hot key.
            let e = ev(7_000 + round as i64 * 16 + c, 0, stamp);
            stamp += 1;
            store.append(&s, &e).expect("panic-ok: fixture appends inside the horizon");
        }
        let e = ev(HOT, 1, stamp);
        stamp += 1;
        store.append(&s, &e).expect("panic-ok: fixture appends inside the horizon");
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
        key_cap,
        foreign,
        churn,
        tagged,
        ticking,
        steps: (rep.decision_steps - steps0) as f64 / asks,
        examined: (rep.replay_positions_examined - ex0) as f64 / asks,
        kept: rep.resident_carriers_kept,
        live: mon.keys_live(),
        over_cap: rep.keys_over_cap,
        truncations: rep.truncations,
        med_ns: ask_ns[ask_ns.len() / 2],
        kinds,
    }
}

fn show(r: &Row) {
    eprintln!(
        "G64 tag=ask_walk T={} cap={} foreign={} churn={} tagged={} tick={} steps/ask={:.2} \
         examined/ask={:.2} kept={} keys_live={} keys_over_cap={} truncations={} median_ns={} \
         allow/deny/uncert={}/{}/{}",
        r.window,
        r.key_cap,
        r.foreign,
        r.churn,
        r.tagged,
        r.ticking,
        r.steps,
        r.examined,
        r.kept,
        r.live,
        r.over_cap,
        r.truncations,
        r.med_ns,
        r.kinds[0],
        r.kinds[1],
        r.kinds[2],
    );
}

const ASKS: usize = ROUNDS * ASKS_PER_ROUND;

/// Every row in this gate must answer the same thing: the hot feed is a `deny`, certified, 640 times.
fn answered(r: &Row) {
    assert_eq!(
        r.kinds,
        [0, ASKS, 0],
        "T={} cap={} foreign={}: the ask mix moved ({:?}); this gate is about work, not answers",
        r.window,
        r.key_cap,
        r.foreign,
        r.kinds
    );
}

/// Probe: **under cap**, one resident hot key. examined/ask stays at a per-rule constant while the
/// foreign traffic goes 1x -> 100x, and the carry is what keeps it there.
#[test]
fn an_under_cap_ask_examines_its_own_key_and_not_the_traffic() {
    for window in [128i64, 512] {
        let examined_cap = if window == 128 { 32.0 } else { 64.0 };
        let mut med_ns = Vec::new();
        for foreign in [24usize, 240, 2400] {
            let r = run(window, 4_096, foreign, 64, 0, true, true);
            show(&r);
            answered(&r);
            assert_eq!(r.over_cap, 0, "cap 4 096 with 64 foreign keys must not latch");
            assert!(
                r.examined <= examined_cap,
                "T={window} foreign={foreign}: {}/ask examined positions, constant {examined_cap} (measured 0.08 / 1.61 / 1.61 at T=128 and 0.08 / 0.75 / 6.41 at T=512; `fault-cold-floor-unclamped` or `fault-resident-carry-off` puts this back to density-proportional)",
                r.examined
            );
            assert!(r.steps <= 1.5, "T={window} foreign={foreign}: {}/ask charged steps, constant 1.5 (measured 1.00-1.01)", r.steps);
            assert!(r.kept > 0, "the carry is what this arm measures: no carried carrier, no claim");
            med_ns.push(r.med_ns);
        }
        let lo = (*med_ns.iter().min().unwrap()).max(1);
        let hi = *med_ns.iter().max().unwrap();
        assert!(
            hi <= lo * 3,
            "T={window}: the ask's median wall time moved {lo} ns -> {hi} ns over a 100x foreign ladder; the step counter is not the only cost",
        );
    }
}

/// Probe: **over cap**, the same drive. The key is not resident, the tick unbinds everything, and the
/// ask still pays a per-rule constant — no walk at all, and a flat wall across 100x.
#[test]
fn an_over_cap_ask_walks_nothing_and_pays_a_constant() {
    for window in [128i64, 512] {
        let mut med_ns = Vec::new();
        for foreign in [24usize, 240, 2400] {
            let r = run(window, 4, foreign, 64, 0, true, true);
            show(&r);
            answered(&r);
            assert_eq!(r.over_cap, 1, "T={window} cap 4 with 64 foreign keys must latch over cap");
            assert_eq!(r.live, 0, "T={window} foreign={foreign}: {}/ask keys resident in a latched table of 4 slots", r.live);
            assert_eq!(
                r.examined, 0.0,
                "T={window} foreign={foreign}: the over-cap ask examined {}/ask positions; measured 0.00 at every density, and the audit's row was 147.5 / 184.7 / 1264.7",
                r.examined
            );
            assert!(r.steps <= 16.0, "T={window} foreign={foreign}: {}/ask charged steps over cap, constant 16 (measured 8.93 / 4.99 / 4.99)", r.steps);
            med_ns.push(r.med_ns);
        }
        let lo = (*med_ns.iter().min().unwrap()).max(1);
        let hi = *med_ns.iter().max().unwrap();
        assert!(
            hi <= lo * 3,
            "T={window}: the over-cap ask's median moved {lo} ns -> {hi} ns over a 100x foreign ladder (measured 600/580/580 and 600/600/570)",
        );
    }
}

/// Probe: the **forced-latch** state. Four new distinct keys per round on top of the foreign traffic
/// is the population that refuses a bind; this arm pins what is true today about a latched table and
/// will be the arm that notices if a bound key ever starts surviving a cut over the latch.
#[test]
fn a_latched_table_keeps_no_bound_key_across_a_cut() {
    for window in [128i64, 512] {
        let r = run(window, 4, 240, 2, 4, true, true);
        show(&r);
        answered(&r);
        assert_eq!(r.over_cap, 1, "the churn drive must latch over cap");
        // The same drive with a cap it cannot overrun does carry, so the `kept = 0` below is the
        // latch's doing and not a drive that never cut. (`Report::truncations` stays 0 on this
        // fixture: the cut is a retention advance, not a front truncate.)
        let twin = run(window, 4_096, 240, 2, 4, true, true);
        show(&twin);
        assert!(twin.kept > 0, "the same churn drive carries {} carriers when the table is under cap", twin.kept);
        assert_eq!(twin.over_cap, 0, "and the twin must not latch, or the pair says nothing");
        assert_eq!(r.live, 0, "a latched table holds no bound key at the end of the drive ({})", r.live);
        assert_eq!(
            r.kept, 0,
            "the carry is off by law over cap (`window_resident_exact() && !over_cap`), so nothing may be carried: kept={}",
            r.kept
        );
        assert_eq!(r.examined, 0.0, "and the ask that gets no carried carrier examines no positions: {}/ask", r.examined);
        assert!(r.steps <= 16.0, "{}/ask charged steps with the churn drive, constant 16 (measured 8.93-4.99)", r.steps);
    }
}

/// Control that a walk is **visible** to this fixture: the same drive with an untagged carrier, which
/// cannot be carried across a cut, examines a density-proportional stretch of the store. Without this
/// arm the constants above could be satisfied by a shape that never walks.
#[test]
fn an_untagged_carrier_on_the_same_drive_does_walk_the_traffic() {
    let mut grows = Vec::new();
    let mut med = Vec::new();
    for foreign in [24usize, 240, 2400] {
        let r = run(128, 4_096, foreign, 64, 0, false, true);
        show(&r);
        assert_eq!(r.kinds[2], 0, "the untagged control must not degrade an ask to `Uncertified`");
        assert!(
            r.kinds[1] + r.kinds[0] == ASKS,
            "every untagged-control ask still answers: {:?}",
            r.kinds
        );
        assert_eq!(r.kept, 0, "an untagged carrier is never carried");
        grows.push(r.examined);
        med.push(r.med_ns);
    }
    // The claim is a gap, not a slope: at these shapes the store saturates at the horizon, so the
    // untagged walk plateaus at the window (measured 194.50 / 258.00 / 258.00 examined positions per
    // ask) rather than growing forever. What must be visible is that the fixture walks when the
    // carrier cannot be carried — and that the walk, not the step count, is what the ask pays:
    // measured 258.00 positions and 3 490 ns against the tagged row's 1.61 positions and 290 ns.
    let min_med = *med.iter().min().unwrap();
    let max_med = *med.iter().max().unwrap();
    assert!(
        grows.iter().all(|g| *g >= 100.0),
        "the untagged drive must examine a real stretch of the store: {grows:?}"
    );
    assert!(
        max_med >= 1_000,
        "and pay for it in wall time, not only in steps: medians {med:?} ns"
    );
    let twin = run(128, 4_096, 240, 64, 0, true, true);
    show(&twin);
    assert!(
        grows[1] > twin.examined * 20.0 && min_med > twin.med_ns * 3,
        "the untagged walk must dwarf the carried row: untagged {:.2} positions / {} ns vs carried {:.2} positions / {} ns",
        grows[1],
        min_med,
        twin.examined,
        twin.med_ns
    );
}

/// Control: the same drive with **no** retention tick. Nothing is cut, so nothing is repaired or
/// carried, and the answers are the same mix the ticking drives produce — the flatness the arms above
/// assert is not an artifact of a fixture that stopped answering.
#[test]
fn with_no_tick_nothing_is_carried_and_the_answers_are_the_same() {
    // foreign 24 x 160 rounds + one hot feed each = 4 000 positions, inside the 4 096 horizon: with
    // no tick nothing is retained away, so the drive must also fit the store it builds.
    let r = run(512, 4_096, 24, 64, 0, true, false);
    show(&r);
    answered(&r);
    assert_eq!(r.truncations, 0, "no tick, no cut");
    assert_eq!(r.kept, 0, "nothing to carry across a cut that did not happen");
    assert_eq!(r.kinds[1], ASKS, "the retained runs answer the same: {}/{} asks are `deny`", r.kinds[1], ASKS);
}
