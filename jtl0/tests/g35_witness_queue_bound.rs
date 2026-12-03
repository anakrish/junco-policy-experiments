// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G35 — the witness queue is bounded by a declared cap, and the cap moves no witness
//! **
//!
//!  gave every bounded window a **queue of matched positions** (`WindowState::match_positions`,
//! `SinceState::anchor_positions`) so a denial names its witnesses instead of walking a bit ring
//! slot by slot (`deny_rules7_*_plain` was **4 940–5 000 ns per unpartitioned denial**, against
//! 40 ns for a plain allow). It sized that queue from the declared window: **one `u32` per ring
//! slot**. Nobody priced it. Measured with the cost-ledger memory arm
//! (`memplain_w*`), for an **unpartitioned** `since[0..W]` carrier
//!
//! | window | earlier | at that build | ratio |
//! |---:|---:|---:|---:|
//! | 64 | 97 B | 373 B | 3.85 |
//! | 1 024 | 1 057 B | 5 173 B | 4.89 |
//! | 16 384 | 16 417 B | 81 973 B | 4.99 |
//! | 65 536 | 65 569 B | **327 733 B** | **5.00** |
//!
//! That is 5 bytes per ring slot instead of 1, and it is proportional to the window — the same
//! "uncapped, unpublished table" shape G26 taught us about, inside the state reserve this
//! time. (A **keyed** carrier never paid it: `reserve_state_bytes_bounded(.., keyed = true)`
//! charges no queue, because a key-local ring names no store position. The per-key axis is
//! therefore unchanged at `window + 49` B, and that is what the first arm below asserts rather
//! than assumes.)
//!
//! the earlier fix is a declared bound: `Caps::max_witness_queue_bytes`
//! (default `state::DEFAULT_MAX_WITNESS_QUEUE_BYTES` = 8 192 B = [`DEFAULT_MAX_WITNESS_QUEUE_BYTES`],
//! deliberately equal to `max_denial_payload_bytes` — a queue may not hold more positions than
//! denial is allowed to carry). The cap is charged in the reserve, published as
//! `Report::witness_queue_bytes` / `Report::max_witness_queue_bytes`, and enforced by this gate.
//!
//! **What the cap is allowed to buy back is speed, never a witness.** When a window holds more
//! matched positions than the queue can name, `witnesses` re-derives them by walking the ring
//! counts it (`Report::witness_walks`). The second arm runs the same denial at three caps
//! roomy, tight, zero — and asserts the position list, the reason text and the verdict are
//! **identical**. A cap that shortened a witness would be the F-class under-deny this project
//! refuses, and this arm is what stops it.

use jtl0::admit::{load, Caps, Mode, Policy, Rule};
use jtl0::eval::Monitor;
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, Value};

/// The declared cap, spelled here so the gate says which number it is enforcing.
const DEFAULT_QUEUE_BYTES: usize = jtl0::state::DEFAULT_MAX_WITNESS_QUEUE_BYTES;

fn schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind("ev", &[("who", Sort::Int), ("n", Sort::Int)]).expect("kind"); // panic-ok: fixture
    s
}

fn ev(who: i64, n: i64) -> Event {
    Event::new(0, vec![Value::Int(who), Value::Int(n)])
}

/// One rule over a window of `window` positions: `past[1..window]` when unpartitioned (
/// carrier that carries the queue), `body since[0..window] anchor` when partitioned (the carrier
/// that must not).
fn policy(window: usize, keyed: bool) -> Policy {
    let mut p = Policy::new(schema());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    let body = p.add_guard("body", g_cmp(g_field("n"), CmpOp::Ne, g_lit(Value::Int(99))));
    let tail = if keyed {
        pattern::since(0, window, hot, body)
    } else {
        pattern::past(1, window, hot)
    };
    let mut rule = Rule::new("w", Mode::Forbid, tail).on_kind(0);
    if keyed {
        rule = rule.partitioned(&["who"], &["who"]);
    }
    p.add_rule(rule);
    p
}

fn caps(window: usize, queue_bytes: usize) -> Caps {
    Caps {
        max_rules: 8,
        max_pattern_nodes: 64,
        max_depth: 32,
        max_state_bytes_per_rule: 16_000_000,
        max_state_bytes_total: 128_000_000,
        max_guard_atoms_per_rule: 8,
        max_window: window,
        max_horizon: window + 64,
        max_keys_per_rule: 16,
        max_witness_queue_bytes: queue_bytes,
        ..Caps::default()
    }
}

/// **Arm 1 — the queue's bytes are bounded, published, and the reserve stays exact.**
///
/// Three claims per cell, all machine-read
/// * `state_bytes_predicted == state_bytes_measured == state_bytes_held` (ratio 1.000, exactly,
///   at every cap — the cap may not be a number the reserve forgot);
/// * `Report::witness_queue_bytes` equals the queue arithmetic and never exceeds the declared cap
///   per construct;
/// * an unpartitioned carrier costs at most `ring + bookkeeping + cap`, i.e. it is bounded by
///   **ring plus a constant**, not by 5 rings — the earlier shape is asserted impossible, at
///   every window including 65 536.
#[test]
fn g35_witness_queue_bytes_are_bounded_and_the_reserve_stays_exact() {
    for window in [64usize, 1024, 16384, 65536] {
        for keyed in [false, true] {
            for (label, cap_bytes) in [
                ("declared default", DEFAULT_QUEUE_BYTES),
                ("capped to 64 B", 64),
                ("capped to zero (always walk)", 0),
            ] {
                let c = caps(window, cap_bytes);
                let out = load(&policy(window, keyed), &c, window + 64);
                assert!(out.accepted(), "{label} w{window} keyed={keyed}: {:?}", out.refusals); // panic-ok: gate fixture
                let slots = cap_bytes / 4;
                // The queue this shape can hold: `past` reserves one u32 per ring slot, `since`
                // one per anchor-ring slot (hi + 1), and a keyed carrier holds none at all.
                let ring = if keyed { window + 1 } else { window };
                let expected_queue = if keyed { 0 } else { ring.min(slots) * 4 };

                assert_eq!(
                    out.report.witness_queue_bytes, expected_queue as u64,
                    "{label} w{window} keyed={keyed}: the published queue bytes are {}, not the \
                     {expected_queue} the declared cap implies (ring {ring} slots, cap {cap_bytes} B)",
                    out.report.witness_queue_bytes,
                );
                assert!(
                    out.report.witness_queue_bytes <= cap_bytes as u64,
                    "{label} w{window} keyed={keyed}: {} B of witness queue over a per-construct \
                     cap of {cap_bytes} B — the bound G35 exists to enforce",
                    out.report.witness_queue_bytes,
                );
                assert_eq!(out.report.max_witness_queue_bytes, cap_bytes, "the enforced cap is not the declared one");

                let total_predicted = out.report.state_bytes_predicted as usize;
                let mon = Monitor::new(&out.loaded);
                let held = mon.measured_state_bytes() as usize;
                assert_eq!(
                    out.report.state_bytes_predicted, out.report.state_bytes_measured,
                    "predicted != measured at {label} w{window} keyed={keyed}"
                ); // panic-ok: gate assertion
                assert_eq!(
                    held, total_predicted,
                    "measured != held at {label} w{window} keyed={keyed}: the cap changed what a \
                     monitor holds without changing what the loader predicted"
                ); // panic-ok: gate assertion

                // The bookkeeping a `past` / `since` carrier carries besides ring + queue
                // 16 or 32 B of scalars (`reserve_tree_bytes`) plus both coverage edges. A
                // partitioned rule holds one carrier per key slot, allocated at load (G24).
                let overhead = if keyed { 32 } else { 16 } + jtl0::state::COVERAGE_BYTES;
                let ring_bytes = if keyed { window + 1 } else { window };
                let carriers = if keyed { 16 } else { 1 };
                let upper = carriers * (ring_bytes + overhead + cap_bytes);
                assert!(
                    total_predicted <= upper,
                    "{label} w{window} keyed={keyed}: the rule reserves {total_predicted} B, over \
                     the ring-plus-cap bound {upper} B ({carriers} carriers x ring {ring_bytes} + \
                     {overhead} bookkeeping + {cap_bytes} queue). The ring posture reserved 5 B per ring \
                     slot; that is the shape this assertion exists to keep dead.",
                ); // panic-ok: gate assertion
                if !keyed {
                    // An **unpartitioned** carrier still names its witnesses from its ring, so it
                    // must keep one slot per window position: G35's cap is a ceiling on the queue,
                    // not a licence to shrink a witness-naming ring. leaves this carrier alone
                    // for exactly that reason (gate G38 publishes what it did change).
                    assert!(
                        total_predicted >= carriers * (ring_bytes + overhead),
                        "{label} w{window} keyed={keyed}: the rule reserves less than its own rings"
                    ); // panic-ok: gate assertion
                } else {
                    // the same rule **keyed** is carried by a threshold ring sized by
                    // author's threshold, so it must now reserve far less than one slot per window
                    // position at every window in the sweep. The `window + 49` B / key shape is dead;
                    // gate G38 owns the full before / after table. The bound is a constant, not
                    // window multiple: added 8 B of fixed bookkeeping to the anchor-delay
                    // carrier (its division-free ring slot, `SinceAggState::slot`), which moved
                    // widest keyed aggregate from 57 B to 65 B at window 64 — still independent
                    // the window, which is what this assertion is about.
                    let per_key = out.loaded.rules[0].partition.as_ref().expect("partitioned").per_key_reserve; // panic-ok: fixture
                    assert!(
                        per_key <= 72,
                        "{label} w{window} keyed=true: per-key reserve is {per_key} B, still \
                         window-proportional — the aggregate carrier did not engage"
                    ); // panic-ok: gate assertion
                }

                println!(
                    "G35 {label:<30} window {window:>5} keyed={keyed:<5} | reserve predicted \
                     {total_predicted:>7} == measured == held {held:>7} ({carriers} carriers) | \
                     queue {} B (cap {cap_bytes} B, ratio {:.3})",
                    out.report.witness_queue_bytes,
                    out.report.reserve_ratio(),
                );
                drop(mon);
            }
        }
    }
    // The line, stated as two numbers and one ratio.
    //
    // * the **earlier shape** (`Caps::window_repr = Ring`, the control arm G38 / G39 also run): keyed
    //   per-key state is `window + 49` B, i.e. **65 585 B / key at window 65 536** — the figure
    //   published earlier plus the earlier 8 B lower coverage edge. added nothing per key,
    //   the control arm is what keeps that number checkable;
    // * the **shipping shape** (`Aggregate`): a threshold ring of `lo` positions, so the same rule
    //   at the same window costs 60 B / key. The queue was never the per-key problem
    //   window-sized bit ring was.
    let ring_caps = Caps {
        window_repr: jtl0::pattern::WindowRepr::Ring,
        ..caps(65_536, DEFAULT_QUEUE_BYTES)
    };
    let out = load(&policy(65_536, true), &ring_caps, 65_600);
    assert!(out.accepted(), "{:?}", out.refusals); // panic-ok: gate fixture
    let per_key_ring = out.loaded.rules[0].partition.as_ref().expect("partitioned").per_key_reserve; // panic-ok: fixture
    assert_eq!(per_key_ring, 65_536 + 49, "the Ring control moved to {per_key_ring} B");
    assert_eq!(out.report.witness_queue_bytes, 0, "a keyed carrier paid for a witness queue");
    let out = load(&policy(65_536, true), &caps(65_536, DEFAULT_QUEUE_BYTES), 65_600);
    assert!(out.accepted(), "{:?}", out.refusals); // panic-ok: gate fixture
    let per_key = out.loaded.rules[0].partition.as_ref().expect("partitioned").per_key_reserve; // panic-ok: fixture
    assert_eq!(out.report.witness_queue_bytes, 0, "a keyed carrier paid for a witness queue");
    println!(
        "G35 keyed per-key reserve at window 65536: {per_key} B aggregate (queue 0 B) vs {per_key_ring} B under WindowRepr::Ring — the ring posture's 5 B/slot cost is an unpartitioned-carrier effect only"
    );
}

/// **Arm 2 — the cap costs a counted walk, never a position.**
///
/// Same policy, same 340-event store, same candidate, three caps: roomy (the queue names every
/// match), 8 B (two slots: the queue cannot name 300 matches), zero (no queue at all). The
/// denial's witness position list, reason text and verdict must be **identical** across all three,
/// and the walk counter must be 0 / non-zero / non-zero — the byte-identity is the point,
/// counter is the proof the cheap path actually ran in the first arm.
#[test]
fn g35_a_capped_witness_queue_names_the_same_positions_and_costs_a_counted_walk() {
    const WINDOW: usize = 300;
    const EVENTS: usize = 340; // > WINDOW, so the newest window holds WINDOW matches

    let mut named: Vec<Vec<u32>> = Vec::new();
    let mut reasons: Vec<String> = Vec::new();
    let mut verdicts: Vec<String> = Vec::new();
    let mut walks: Vec<u64> = Vec::new();

    for (label, cap_bytes) in [
        ("roomy", DEFAULT_QUEUE_BYTES),
        ("8 B (two slots)", 8),
        ("zero (no queue)", 0),
    ] {
        let c = caps(WINDOW, cap_bytes);
        let out = load(&policy(WINDOW, false), &c, WINDOW + 64);
        assert!(out.accepted(), "{label}: {:?}", out.refusals); // panic-ok: gate fixture
        let schema = schema();
        let mut store = Store::new(WINDOW + 64);
        for i in 0..EVENTS {
            let _ = i;
            store.append(&schema, &ev(0, 1)).expect("append"); // panic-ok: fixture
        }
        let mut rep = Report::new();
        let mut mon = Monitor::new(&out.loaded);
        mon.commit(&out.loaded, &store, &mut rep);
        let v = mon.decide(&out.loaded, &store, "w", &ev(0, 1), 4_096, &mut rep);
        let jtl0::eval::Verdict::Deny(d) = &v else {
            panic!("a Forbid rule with {WINDOW} matches in its window must deny, got {v}"); // panic-ok: gate assertion
        };
        let positions = d.witness.positions.clone();
        assert_eq!(
            positions.len(),
            WINDOW,
            "{label}: the denial named {} positions, not all {WINDOW} matches in the window — \
             the queue cap truncated a witness, which is the under-deny this project refuses",
            positions.len(),
        );
        named.push(positions);
        reasons.push(d.reason.clone());
        verdicts.push(format!("{v}"));
        walks.push(rep.witness_walks);
        println!(
            "G35 witness arm {label:<16} cap {cap_bytes:>5} B | queue {} B | named {} positions \
             (oldest {}, newest {}) | walks {} | reason {} B",
            out.report.witness_queue_bytes,
            named.last().expect("just pushed").len(), // panic-ok: just pushed
            named.last().expect("just pushed").first().expect("non-empty"), // panic-ok: asserted above
            named.last().expect("just pushed").last().expect("non-empty"), // panic-ok: asserted above
            rep.witness_walks,
            d.reason.len(),
        );
        drop(mon);
    }

    assert_eq!(named[0], named[1], "an 8 B queue named different positions than a roomy one");
    assert_eq!(named[0], named[2], "no queue at all named different positions than a roomy one");
    assert_eq!(reasons[0], reasons[1], "the cap changed the denial reason");
    assert_eq!(reasons[0], reasons[2], "the cap changed the denial reason");
    assert_eq!(verdicts, vec![verdicts[0].clone(); 3], "the cap changed the verdict");

    assert_eq!(walks[0], 0, "the roomy arm walked {} times — the queue path never ran, so the \
                             identity above would be vacuous", walks[0]); // panic-ok: gate assertion
    assert!(walks[1] > 0, "the 8 B arm did not report a walk ({}); the capped queue is being read \
                          as if it were complete", walks[1]); // panic-ok: gate assertion
    assert!(walks[2] > 0, "the zero-cap arm did not report a walk ({}); it has no queue to read", walks[2]); // panic-ok: gate assertion

    println!(
        "G35 invariance: {} positions identical across caps {{default, 8, 0}}, reason byte-identical, \
         walks = {} / {} / {} (queue path vs counted ring walk)",
        named[0].len(),
        walks[0],
        walks[1],
        walks[2],
    );
}
