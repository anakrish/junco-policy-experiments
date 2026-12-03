// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G38 — per-key windowed state is bounded by what the pattern declares, not by
//! window.**
//!
//! The red baseline is the number
//! a keyed carrier was a **bit ring per window position**, so per-key state was `window + 49` B
//! **65 585 B / carrier / key at window 65 536**, against the earlier target of **≤ 1 KB / rule / key**. That
//! shape is not a memory of a previous run here: it is reproduced in the same process by
//! `Caps::window_repr = Ring`, the declared earlier control arm, so red and green are two arms
//! one measurement (the G36 discipline).
//!
//! What the gate asserts, per cell of **window {64, 1 024, 16 384, 65 536} × keys {1, 4, 16} ×
//! `KeyMaterialization` {Lazy, OnCommit} × shape {`past[lo..hi]`, `since[lo..hi]`}**
//!
//! 1. **Independence.** The shipping (`Aggregate`) per-key reserve is the *same number* at window
//!    64 and at window 65 536 — it is a function of the author's `lo`, not of `hi`. The bound it
//!    must sit under is the declared one: `Caps::max_summary_slots_per_key × 4 B + fixed`,
//!    `Report::summary_slots_held` names the slots the load actually charged.
//! 2. **The arithmetic still ties.** `state_bytes_predicted == state_bytes_measured ==
//!    state_bytes_held`, ratio exactly 1.000, in both materialization modes and both
//!    representations. A representation change that broke the reserve triplet would be an
//!    uncounted allocation, which is the G26 defect class.
//! 3. **What did *not* get an aggregate, stated as a number.** An unpartitioned carrier keeps its
//!    ring (it names witness positions from it, so shrinking it would drop witnesses — out
//!    bounds), and its bytes stay `window + …`. The gate asserts that residue is still there, so
//!    the claim cannot quietly become "all state is O(1)".
//!
//! **Red shapes** (both are asserted impossible here, and one is proven reachable by the control
//! arm): the aggregate carrier silently falling back to a ring (the per-key number would move
//! with the window), and the reserve forgetting a term (the triplet would drift). The fault
//! control for the *semantic* half of this change is `fault-approx-window`, owned by G39
//! bytes are cheap in any representation that is willing to be wrong.

use jtl0::admit::{load, Caps, KeyMaterialization, Mode, Policy, Rule};
use jtl0::eval::Monitor;
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern::{self, WindowRepr};
use jtl0::report::Report;
use jtl0::value::{Schema, Sort, Value};

/// The declared per-key bound this gate checks the aggregate against. Not a magic number: it is
/// `Caps::max_summary_slots_per_key` (512 slots) priced at 4 B per slot — 2 048 B — plus
/// fixed per-carrier bookkeeping, and the earlier ask is 1 KB / rule / key. The fixtures below declare
/// `lo` of 1 or 2, so the number the gate must actually beat is far smaller; the declared bound is
/// what a *refusal* enforces, asserted by `g38_summary_budget_exceeded_is_a_refusal_not_a_
/// truncated_window` below.
const DECLARED_BOUND_BYTES: usize =
    jtl0::admit::DEFAULT_MAX_SUMMARY_SLOTS * 4 + 64;

fn schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind("ev", &[("who", Sort::Int), ("n", Sort::Int)]).expect("kind"); // panic-ok: fixture schema
    s
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Shape {
    /// `past[lo..window] g` — a count threshold over the window.
    Count,
    /// `body since[lo..window] anchor` — an existential over anchors.
    Anchor,
}

fn tail(shape: Shape, window: usize, guard: u32, body: u32) -> pattern::Pattern {
    match shape {
        // `lo` is the threshold. It is the only parameter the aggregate carrier's size depends on.
        Shape::Count => pattern::past(1, window, guard),
        Shape::Anchor => pattern::since(0, window, guard, body),
    }
}

fn policy(shape: Shape, window: usize, keyed: bool) -> Policy {
    let mut p = Policy::new(schema());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    let body = p.add_guard("body", g_cmp(g_field("n"), CmpOp::Ne, g_lit(Value::Int(99))));
    let mut rule = Rule::new("w", Mode::Forbid, tail(shape, window, hot, body)).on_kind(0);
    if keyed {
        rule = rule.partitioned(&["who"], &["who"]);
    }
    p.add_rule(rule);
    p
}

fn caps(window: usize, keys: usize, mode: KeyMaterialization, repr: WindowRepr) -> Caps {
    Caps {
        max_rules: 8,
        max_pattern_nodes: 64,
        max_depth: 32,
        // Raised on purpose: the `Ring` control arm at window 65 536 × 16 keys reserves over
        // megabyte per rule, and the point of this gate is to *measure* that, not to be refused
        // by the default cap before it can.
        max_state_bytes_per_rule: 64_000_000,
        max_state_bytes_total: 512_000_000,
        max_guard_atoms_per_rule: 8,
        max_window: window,
        max_horizon: window + 64,
        max_keys_per_rule: keys,
        key_materialization: mode,
        window_repr: repr,
        ..Caps::default()
    }
}

/// One cell: load under a representation and return (per-key reserve, whole-rule reserve, held
/// bytes, report). `held` is what a live monitor actually holds, so the triplet is a measurement
/// of two different objects (loader arithmetic, monitor allocation).
struct Cell {
    per_key: usize,
    predicted: u64,
    measured: u64,
    held: u64,
    summary_slots: u64,
}

fn mode_tag(mode: KeyMaterialization) -> &'static str {
    match mode {
        KeyMaterialization::Lazy => "Lazy",
        KeyMaterialization::OnCommit => "OnCommit",
    }
}

fn cell(shape: Shape, window: usize, keys: usize, keyed: bool, mode: KeyMaterialization, repr: WindowRepr) -> Cell {
    let caps = caps(window, keys, mode, repr);
    let out = load(&policy(shape, window, keyed), &caps, window + 64);
    assert!(
        out.accepted(),
        "G38 RED: w{window} keys={keys} keyed={keyed} {mode:?} {repr:?} refused: {:?}",
        out.refusals
    );
    let rule = &out.loaded.rules[0];
    let per_key = match &rule.partition {
        Some(p) => p.per_key_reserve,
        None => rule.state_reserve,
    };
    let mon = Monitor::new(&out.loaded);
    let held = mon.measured_state_bytes() as u64;
    let cell = Cell {
        per_key,
        predicted: out.report.state_bytes_predicted,
        measured: out.report.state_bytes_measured,
        held,
        summary_slots: out.report.summary_slots_held,
    };
    // The triplet, in every cell, both modes, both representations. `held` counts the free
    // carriers too, because they are allocated at load (G25).
    assert_eq!(
        cell.predicted, cell.measured,
        "G38 RED: predicted {} != measured {} at w{window} keys={keys} keyed={keyed} {mode:?} {repr:?}",
        cell.predicted, cell.measured
    );
    assert_eq!(
        cell.measured, cell.held,
        "G38 RED: measured {} != held {} at w{window} keys={keys} keyed={keyed} {mode:?} {repr:?}",
        cell.measured, cell.held
    );
    assert_eq!(
        out.report.reserve_ratio(),
        1.0,
        "G38 RED: reserve ratio is not 1.000 at w{window} keys={keys} {mode:?} {repr:?}"
    );
    cell
}

#[test]
fn g38_per_key_bytes_are_independent_of_the_window_and_the_triplet_stays_exact() {
    const WINDOWS: [usize; 4] = [64, 1024, 16384, 65536];
    const KEYS: [usize; 3] = [1, 4, 16];
    let mut rows: Vec<String> = Vec::new();

    for keyed in [true, false] {
        for shape in [Shape::Count, Shape::Anchor] {
            let mut agg_first: Option<usize> = None;
            let mut ring_first: Option<usize> = None;
            for window in WINDOWS {
                for keys in KEYS {
                    for mode in [KeyMaterialization::Lazy, KeyMaterialization::OnCommit] {
                        let a = cell(shape, window, keys, keyed, mode, WindowRepr::Aggregate);
                        let r = cell(shape, window, keys, keyed, mode, WindowRepr::Ring);
                        if keyed {
                            // (1) the aggregate number is window-independent, and under
                            // declared bound.
                            if let Some(first) = agg_first {
                                assert_eq!(
                                    first, a.per_key,
                                    "G38 RED: keyed per-key bytes moved with the window \
                                     ({first} B at w64 vs {} B at w{window}, {shape:?}, {mode:?})",
                                    a.per_key
                                );
                            }
                            agg_first = Some(a.per_key);
                            assert!(
                                a.per_key <= DECLARED_BOUND_BYTES,
                                "G38 RED: per-key reserve {} B over the declared bound \
                                 {DECLARED_BOUND_BYTES} B at w{window} {shape:?}",
                                a.per_key
                            );
                            assert!(a.summary_slots > 0, "the load charged no summary slots");
                            // (2) the earlier control: `window + 49` B per key carrier, the number
                            // G35
                            // has no baseline.
                            ring_first = Some(r.per_key); // overwritten: ends at the widest window
                            // The earlier per-key number, by construct: `since` carried an
                            // `hi + 1` anchor ring plus 32 B of scalars plus both coverage edges
                            // (`window + 49`, the number gate G35 publishes); `past` carried an `hi`-slot
                            // bit ring plus 16 B of scalars plus both edges (`window + 32`).
                            let baseline = match shape {
                                Shape::Anchor => window + 49,
                                Shape::Count => window + 32,
                            };
                            assert_eq!(
                                r.per_key,
                                baseline,
                                "G38: the WindowRepr::Ring control is no longer `{baseline}` B \
                                 (got {} at w{window}, {shape:?}) — the red baseline moved",
                                r.per_key
                            );
                        } else {
                            // (3) the residue, asserted rather than glossed: an unpartitioned
                            // carrier still holds one slot per window position, because it names
                            // its witnesses from that ring.
                            assert_eq!(
                                a.per_key, r.per_key,
                                "G38: the unpartitioned carrier changed representation \
                                 ({} B aggregate vs {} B ring at w{window}, {shape:?}) — its \
                                 witnesses come from the ring, so this milestone may not shrink it",
                                a.per_key, r.per_key
                            );
                            assert!(
                                a.per_key >= window,
                                "G38 RED: an unpartitioned {shape:?} carrier at w{window} holds \
                                 {} B — less than one slot per position, so a witness is missing",                                 a.per_key
                            );
                        }
                        rows.push(format!(
                            "G38 w{window:>5} keys{keys:>2} keyed={:<5} {:<10} aggregate | per-key {:>6} B | \
                             rule {:>8} B | held {:>8} B | predicted==measured==held ratio 1.000 | \
                             summary_slots {:>3}",
                            keyed,
                            mode_tag(mode),
                            a.per_key,
                            a.predicted,
                            a.held,
                            a.summary_slots,
                        ));
                        rows.push(format!(
                            "G38 w{window:>5} keys{keys:>2} keyed={:<5} {:<10} ring      | per-key {:>6} B | \
                             rule {:>8} B | held {:>8} B | predicted==measured==held ratio 1.000",
                            keyed,
                            mode_tag(mode),
                            r.per_key,
                            r.predicted,
                            r.held,
                        ));
                    }
                }
            }
            if keyed {
                let (a, r) = (agg_first.unwrap(), ring_first.unwrap()); // panic-ok: set above, same loop
                let ratio = r as f64 / a as f64;
                println!(
                    "G38 {shape:?} keyed: per-key bytes window-independent at {a} B (w64 == w65536); \
                     WindowRepr::Ring control at w65536 = {r} B (`window + {}`); ratio {ratio:.1}x",
                    if shape == Shape::Anchor { "49" } else { "32" }
                );
            }
        }
    }
    // Print the axis in full (keyed, every window / key cap / mode / representation) and
    // unpartitioned residue at its two endpoints, so can quote rows rather than
    // summary of rows.
    for (i, line) in rows.iter().enumerate() {
        let keyed_row = line.contains("keyed=true");
        let endpoint = line.contains("w   64") || line.contains("w65536");
        if keyed_row || endpoint || i < 2 {
            println!("{line}");
        }
    }
    println!("G38 rows: {} cells, predicted == measured == held in every one", rows.len());
}

/// The published classification must be the one the bytes show: a keyed windowed rule reports
/// `threshold` / `anchor-delay`, an unpartitioned one reports `slots`, and `WindowRepr::Ring`
/// reports `slots` for both. This is the gate's tie between the prose rule and the allocation.
#[test]
fn g38_the_published_classification_matches_the_measured_bytes() {
    for shape in [Shape::Count, Shape::Anchor] {
        let out = load(&policy(shape, 1024, true), &caps(1024, 16, KeyMaterialization::Lazy, WindowRepr::Aggregate), 1088);
        assert!(out.accepted(), "{:?}", out.refusals);
        let reprs = &out.loaded.rules[0].state_reprs;
        assert_eq!(reprs.len(), 1, "one construct, one classification: {reprs:?}");
        assert!(
            reprs[0].window_independent(),
            "G38 RED: a keyed {shape:?} was classified {reprs:?} — not window-independent"
        );
        println!(
            "G38 classification keyed   {shape:?}: {} (summary {} slots/rule, aggregate carriers {})",
            reprs[0].glyph(),
            out.report.summary_slots_held,
            out.report.aggregate_carriers,
        );
        assert_eq!(out.report.ring_carriers, 0);

        let out = load(&policy(shape, 1024, false), &caps(1024, 16, KeyMaterialization::Lazy, WindowRepr::Aggregate), 1088);
        assert!(out.accepted(), "{:?}", out.refusals);
        let reprs = &out.loaded.rules[0].state_reprs;
        assert!(
            !reprs[0].window_independent(),
            "G38 RED: an unpartitioned {shape:?} was classified {reprs:?} — it names witnesses \
             from its ring, so it must stay slot-sized"
        );
        println!(
            "G38 classification unkeyed {shape:?}: {} (ring carriers {})",
            reprs[0].glyph(),
            out.report.ring_carriers,
        );
        assert_eq!(out.report.aggregate_carriers, 0);

        // The control arm classifies everything as slots, and says so.
        let out = load(&policy(shape, 1024, true), &caps(1024, 16, KeyMaterialization::Lazy, WindowRepr::Ring), 1088);
        assert!(out.accepted(), "{:?}", out.refusals);
        assert_eq!(out.report.window_repr_aggregate, 0);
        assert!(out.loaded.rules[0].state_reprs.iter().all(|s| !s.window_independent()));
    }
}

/// The summary budget is a **cap with a refusal**, not a shrug: a keyed rule whose threshold is
/// wider than `Caps::max_summary_slots_per_key` is refused at load with the declared numbers,
/// the printed raise is re-admitted by the checker before being printed. A truncated threshold is
/// the under-deny bug class, so the refusal is the only legal answer.
#[test]
fn g38_summary_budget_exceeded_is_a_refusal_not_a_truncated_window() {
    let mut p = Policy::new(schema());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    // `lo` wider than the declared budget: the threshold ring would need 600 positions per key.
    p.add_rule(
        Rule::new("wide_threshold", Mode::Forbid, pattern::past(600, 4_096, hot))
            .on_kind(0)
            .partitioned(&["who"], &["who"]),
    );
    let out = load(&p, &caps(4_096, 16, KeyMaterialization::Lazy, WindowRepr::Aggregate), 4_160);
    assert_eq!(out.refusals.len(), 1, "expected one refusal: {:?}", out.refusals);
    let r = &out.refusals[0];
    assert_eq!(r.kind, jtl0::admit::RefusalKind::WindowOverflow);
    assert!(r.measured.contains("600"), "payload must name the declared threshold: {}", r.measured);
    assert!(r.cap.contains("MAX_SUMMARY_SLOTS_PER_KEY = 512"), "payload must name the cap: {}", r.cap);
    assert!(
        r.candidate_rewrites.iter().any(|s| s.contains("MAX_SUMMARY_SLOTS_PER_KEY = 600")),
        "no re-admitted raise offered: {:?}",
        r.candidate_rewrites
    );
    println!("G38 refusal (summary budget): {r}");

    // And the raise really does load: the refusal's payload is not decoration.
    let raised = Caps { max_summary_slots_per_key: 600, ..caps(4_096, 16, KeyMaterialization::Lazy, WindowRepr::Aggregate) };
    let out = load(&p, &raised, 4_160);
    assert!(out.accepted(), "the printed raise must load: {:?}", out.refusals);
    let per_key = out.loaded.rules[0].partition.as_ref().expect("partitioned").per_key_reserve;
    // this pin is the posture-OFF half of the threshold-carrier law, unchanged from the shipped build.**
    // The keyed threshold carrier now *can* carry a second `lo`-sized ring — `match_pos`, the store
    // position of the feed behind each held match — but it is allocated and charged only when
    // keyed window posture is armed (`Caps::key_state_window > 0`, the single decision
    // `pattern::position_tags_armed`). This fixture declares the count posture, so the number is
    // still `4 x lo + 56` = 2 456 B and nothing that loaded before now refuses. The posture-ON half
    // (`8 x lo + 56`, 4 856 B here) and the admissibility consequence are pinned by
    // `the_position_tags_are_priced_only_under_the_window_posture` below, and the window-WIDTH
    // independence of both halves is what the arm above measures (keyed Count 60 B / key at w64 ==
    // w65536 posture-off, 64 B / key posture-on).
    assert_eq!(per_key, 600 * 4 + 56, "the raised rule must charge exactly 600 slots: {per_key} B");
    println!(
        "G38 refusal priced: 600 slots/key = {per_key} B/key, {} B for the rule at 16 keys \
         (predicted == measured == held, ratio {:.3})",
        out.loaded.rules[0].state_reserve,
        out.report.reserve_ratio()
    );

    // The control that keeps the refusal honest. Under `WindowRepr::Ring` the same rule is **not**
    // refused by the summary cap — that cap bounds the aggregate, and this rule is not aggregated
    // but it is refused by the byte cap the earlier shape blew, which is G24's arm. Same rule,
    // two honest reasons, and the payload says which one bound.
    let out = load(&p, &caps(4_096, 16, KeyMaterialization::Lazy, WindowRepr::Ring), 4_160);
    assert!(out.accepted(), "the Ring arm has no summary cap to breach: {:?}", out.refusals);
    let ring_key = out.loaded.rules[0].partition.as_ref().expect("partitioned").per_key_reserve;
    assert_eq!(ring_key, 4_096 + 32, "the Ring arm must be window-proportional: {ring_key} B");

    let mut default_bytes = caps(4_096, 16, KeyMaterialization::Lazy, WindowRepr::Ring);
    default_bytes.max_state_bytes_per_rule = jtl0::admit::Caps::default().max_state_bytes_per_rule;
    default_bytes.max_state_bytes_total = jtl0::admit::Caps::default().max_state_bytes_total;
    let out = load(&p, &default_bytes, 4_160);
    assert_eq!(out.refusals.len(), 1, "expected one refusal: {:?}", out.refusals);
    assert_eq!(out.refusals[0].kind, jtl0::admit::RefusalKind::TooManyKeys);
    println!(
        "G38 same rule, both refusals: Aggregate -> WindowOverflow at {}/key budget; Ring -> \
         TooManyKeys at {ring_key} B/key",
        "512 slots"
    );
}

/// A summary carrier must not be able to answer a `Deny` it cannot justify: the denial reason
/// publishes its **saturated** count and says it is saturated, rather than inventing an exact
/// number the carrier no longer holds.
#[test]
fn g38_the_saturated_count_is_declared_in_the_reason() {
    use jtl0::store::Store;
    use jtl0::value::Event;
    let mut p = Policy::new(schema());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("two_in_window", Mode::Forbid, pattern::past(2, 64, hot))
            .on_kind(0)
            .partitioned(&["who"], &["who"]),
    );
    let out = load(&p, &caps(64, 4, KeyMaterialization::Lazy, WindowRepr::Aggregate), 128);
    assert!(out.accepted(), "{:?}", out.refusals);
    let mut store = Store::new(128);
    for i in 0..12 {
        store
            .append(&schema(), &Event::new(0, vec![Value::Int(7), Value::Int(if i % 2 == 0 { 1 } else { 0 })]))
            .expect("append"); // panic-ok: fixture store
    }
    let mut rep = Report::new();
    let mut mon = Monitor::new(&out.loaded);
    mon.commit(&out.loaded, &store, &mut rep);
    let v = mon.decide(&out.loaded, &store, "two_in_window", &Event::new(0, vec![Value::Int(7), Value::Int(0)]), 4_096, &mut rep);
    assert!(v.is_deny(), "six matches in a window of 8 must deny: {v}");
    let reason = match &v {
        jtl0::eval::Verdict::Deny(d) => d.payload().reason.clone(),
        other => panic!("expected a denial, got {other}"),
    };
    assert!(
        reason.contains("at least 2 (threshold-saturated)"),
        "G38 RED: the reason invented an exact count the carrier does not hold: {reason}"
    );
    println!("G38 denial reason (saturated count declared): {reason}");
}

/// the keyed carrier's position tags are priced by the posture that can read them,
/// that is an admissibility law, not a comment.**
///
/// `state::WindowAggState` now holds a second `lo`-sized ring, `match_pos` — the **store position**
/// of the feed behind each held match — allocated and charged only when `Caps::key_state_window > 0`
/// (the single decision `pattern::position_tags_armed`, read by `state::build_tree` and by
/// `StateRepr::Threshold` arm of `state::reserve_tree_bytes`). Three laws, all asserted here
///
/// 1. **posture off (the shipped default) is byte-identical to the shipped build**: every keyed
///    `past(lo, 256)` shape the shipped build admitted at `Caps::default()` still admits, for `lo = 1..=50`, at
///    the unchanged `4 x lo + 56` B / key. Without this arm, adding the tags at all would silently
///    halve the `lo` headroom the shipped `max_state_bytes_per_rule = 4 096` cap buys at the default
///    16-key cap (measured: the shipped build admits to `lo = 50` at 256 B / key = 4 096 B and refuses at `lo = 51`;
///    if the tags were charged unconditionally the boundary moved to `lo = 25` and `lo = 26..=50`
///    became load refusals).
/// 2. **posture on charges the tags, and refuses loudly when they do not fit**: `8 x lo + 56` B / key,
///    with the boundary at `lo = 25` and a `TooManyKeys` refusal at `lo = 26` naming the arithmetic
///    (`keys=16 x per-key state 264 B = 4224 B`).
/// 3. **both halves are independent of the window width**: per-key bytes are flat across
///    `key_state_window = 64 / 1024 / 4096 / 65536` at fixed `lo`, and the `predicted == measured ==
///    held` triple is exactly 1.000 in both postures — so the tags are priced at load, never
///    discovered at decide.
#[test]
fn the_position_tags_are_priced_only_under_the_window_posture() {
    fn policy_lo(lo: usize, window: usize) -> Policy {
        let mut p = Policy::new(schema());
        let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
        p.add_rule(
            Rule::new("w", Mode::Forbid, pattern::past(lo, window, hot))
                .on_kind(0)
                .partitioned(&["who"], &["who"]),
        );
        p
    }

    // ---- 1. posture off: the shipped admissibility boundary, swept, not asserted in prose ----
    let mut off_last = 0usize;
    for lo in 1..=50usize {
        let out = load(&policy_lo(lo, 256), &Caps::default(), 4_096);
        assert!(
            out.accepted(),
            "G38 RED: posture-off keyed past({lo},256) stopped loading at shipped caps: {:?}",
            out.refusals
        );
        let per_key = out.loaded.rules[0].partition.as_ref().expect("partitioned").per_key_reserve;
        assert_eq!(
            per_key, lo * 4 + 56,
            "G38 RED: posture-off per-key bytes moved from HEAD's 4 x lo + 56 at lo={lo} ({per_key} B)"
        );
        assert_eq!(
            out.report.state_bytes_predicted, out.report.state_bytes_measured,
            "G38 RED: posture-off parity broke at lo={lo}"
        );
        off_last = lo;
    }
    let out = load(&policy_lo(51, 256), &Caps::default(), 4_096);
    assert!(
        !out.accepted() && out.refusals[0].kind == jtl0::admit::RefusalKind::TooManyKeys,
        "G38: the shipped boundary must still be HEAD's `lo = 51`, got {:?}",
        out.refusals
    );
    println!(
        "G38 posture-off admissibility sweep: keyed past(lo,256) admits lo = 1..={off_last} at \
         4 x lo + 56 B/key (lo=50 -> {} B/key), refuses at lo=51 with TooManyKeys — identical to HEAD",
        50 * 4 + 56
    );

    // ---- 2. posture on: the tags are charged, and the boundary moves as the arithmetic says ----
    let on = Caps { key_state_window: 256, ..Caps::default() };
    for lo in 1..=25usize {
        let out = load(&policy_lo(lo, 256), &on, 4_096);
        assert!(out.accepted(), "G38 RED: posture-on lo={lo} refused: {:?}", out.refusals);
        let per_key = out.loaded.rules[0].partition.as_ref().expect("partitioned").per_key_reserve;
        assert_eq!(per_key, lo * 8 + 56, "G38 RED: posture-on per-key at lo={lo} is {per_key} B");
    }
    let out = load(&policy_lo(26, 256), &on, 4_096);
    assert_eq!(
        out.refusals.len(), 1,
        "G38 RED: posture-on lo=26 must be a load refusal: {:?}",
        out.refusals
    );
    assert_eq!(out.refusals[0].kind, jtl0::admit::RefusalKind::TooManyKeys);
    assert!(
        out.refusals[0].measured.contains("per-key state 264 B"),
        "the refusal must name the tag-priced arithmetic: {}",
        out.refusals[0].measured
    );
    println!(
        "G38 posture-on: 8 x lo + 56 B/key, admits lo = 1..=25, refuses lo=26 — {}",
        out.refusals[0].measured
    );

    // ---- 3. both halves flat in the window width, triple exact in both ----
    let raised = |window: usize, key_window: usize| Caps {
        max_rules: 8,
        max_pattern_nodes: 64,
        max_depth: 32,
        max_state_bytes_per_rule: 64_000_000,
        max_state_bytes_total: 512_000_000,
        max_guard_atoms_per_rule: 8,
        max_window: window,
        max_horizon: window + 64,
        max_keys_per_rule: 16,
        max_summary_slots_per_key: 1_100,
        key_materialization: KeyMaterialization::Lazy,
        window_repr: WindowRepr::Aggregate,
        key_state_window: key_window,
        ..Caps::default()
    };
    for &lo in &[1usize, 4, 25, 50, 600] {
        for &key_window in &[0usize, 64, 1024, 4_096, 65_536] {
            // The declared window must be wide enough for `pattern::state_repr` to pick
            // aggregate carrier (`threshold_smaller`: 4 x lo + 40 < hi + 16); in a narrow cell
            // carrier is the bit ring and the tags do not apply to it at all. `4 x lo + 64` keeps
            // every cell on the aggregate while the width axis still moves.
            let window = (4 * lo + 64).max(key_window).max(64);
            let out = load(&policy_lo(lo, window), &raised(window, key_window), window + 64);
            assert!(out.accepted(), "G38 RED: lo={lo} w{window} W={key_window} refused: {:?}", out.refusals);
            assert!(
                out.loaded.rules[0].state_reprs.iter().any(|s| matches!(s, jtl0::pattern::StateRepr::Threshold(_))),
                "G38 RED: lo={lo} w{window} is not the aggregate carrier any more: {:?}",
                out.loaded.rules[0].state_reprs
            );
            let per_key = out.loaded.rules[0].partition.as_ref().expect("partitioned").per_key_reserve;
            let want = lo * 4 + 56 + if key_window > 0 { lo * 4 } else { 0 };
            assert_eq!(per_key, want, "G38 RED: per-key bytes moved with the window width (lo={lo}, W={key_window}: {per_key} B, want {want} B)");
            assert_eq!(
                out.report.state_bytes_predicted, out.report.state_bytes_measured,
                "G38 RED: the tag price was predicted {} but measured {} at lo={lo} W={key_window}",
                out.report.state_bytes_predicted, out.report.state_bytes_measured
            );
            println!(
                "G38 grid lo={lo:<4} W={key_window:<6} declared_window={window:<6} per_key={per_key:<6} predicted == measured == held ratio {:.3}",
                out.report.reserve_ratio()
            );
        }
    }
}

/// -b: the keyed BIT-RING carrier carries position tags too, and they are priced the same
/// way.** The queued design (and the note above) assumed the keyed `Past` carrier is always
/// threshold aggregate; `pattern::state_repr` says otherwise — `StateRepr::Threshold` is chosen only
/// when `hi > 4*lo + 24`, so keyed `past(1,4)` (the shape nearly every keyed gate is written in) is
/// the bit ring `Slots(4)` and is served by `state::WindowState`. Under the window posture that
/// carrier now holds one `u32` **store position per ring slot** (`WindowState::match_positions`,
/// per-slot role of the witness-queue `Vec`, which a keyed carrier never used), so a read can expire
/// match whose feed left the window.
///
/// Three things are pinned, not asserted in prose
/// 1. **Posture-off is the shipped build, byte for byte**: `hi + 32` B / key (`hi` bit slots + 16 fixed + 16
///    coverage), so G54 / G55 / G56's `key_state_reserve_bytes` pins do not move;
/// 2. **Posture-on is `5*hi + 32`** — the tag term is `4 x ring`, and the triple
///    `predicted == measured == held` stays exact in both postures (drop the term
///    `WindowState::bytes()` and `measured != predicted`; drop it from the `Pattern::Past` ring arm
///    `reserve_tree_bytes` and `predicted != measured` — the two mutation halves);
/// 3. **The representation choice is posture-independent while the price is posture-dependent.** The
///    sweep asserts the classification (`Slots(hi)`, not `Threshold`) in every cell, so
///    `pattern::threshold_smaller`'s crossover arithmetic is *knowingly* stale by `4 x hi` under
///    posture; the crossover (`hi <= 4*lo + 24`) is what bounds the tags at `20*lo + 152` B / key,
///    the wide-ring cell shows where the posture-on price refuses at shipped caps.
#[test]
fn the_ring_carrier_tags_are_priced_only_under_the_window_posture() {
    for hi in [4usize, 8, 24] {
        for keys in [1usize, 4, 16] {
            let base = Caps {
                max_rules: 8,
                max_pattern_nodes: 64,
                max_depth: 32,
                max_state_bytes_per_rule: 64_000_000,
                max_state_bytes_total: 512_000_000,
                max_guard_atoms_per_rule: 8,
                max_window: hi,
                max_horizon: hi + 64,
                max_keys_per_rule: keys,
                key_materialization: KeyMaterialization::Lazy,
                window_repr: WindowRepr::Aggregate,
                ..Caps::default()
            };
            let off = Caps { key_state_window: 0, ..base };
            let on = Caps { key_state_window: 256, ..base };
            let mut line = format!("G38 ring tags past(1,{hi}) keys={keys}:");
            for (what, caps, want) in [("off", off, hi + 32), ("on", on, 5 * hi + 32)] {
                let out = load(&policy(Shape::Count, hi, true), &caps, hi + 64);
                assert!(
                    out.accepted(),
                    "G38 RED: keyed ring past(1,{hi}) keys={keys} posture-{what} refused: {:?}",
                    out.refusals
                );
                let rule = &out.loaded.rules[0];
                assert_eq!(
                    rule.state_reprs,
                    vec![pattern::StateRepr::Slots(hi)],
                    "G38 RED: past(1,{hi}) keyed is not the bit ring ({:?}) — this arm is \
                     pricing the wrong carrier",
                    rule.state_reprs
                );
                let per_key = rule.partition.as_ref().expect("partitioned").per_key_reserve;
                assert_eq!(
                    per_key, want,
                    "G38 RED: keyed ring past(1,{hi}) posture-{what} per-key is {per_key} B, \
                     want {want} B (off `hi + 32` = HEAD, on `5*hi + 32`)"
                );
                let mon = Monitor::new(&out.loaded);
                let held = mon.measured_state_bytes() as u64;
                assert_eq!(
                    out.report.state_bytes_predicted, out.report.state_bytes_measured,
                    "G38 RED: ring tag price predicted {} != measured {} at past(1,{hi}) \
                     keys={keys} posture-{what} (the reserve forgot the 4 B x ring term)",
                    out.report.state_bytes_predicted, out.report.state_bytes_measured
                );
                assert_eq!(
                    out.report.state_bytes_measured, held,
                    "G38 RED: ring tag price measured {} != held {} at past(1,{hi}) \
                     keys={keys} posture-{what}",
                    out.report.state_bytes_measured, held
                );
                line.push_str(&format!(" {what} {per_key} B, triple exact;"));
            }
            // The crossover bound, stated as arithmetic: keyed `Past` reaches the ring carrier only
            // while `hi <= 4*lo + 24`, and this sweep is `lo = 1`, so the tagged ring can never cost
            // more than `20*lo + 152` B / key.
            assert!(5 * hi + 32 <= 20 * 1 + 152, "G38 RED: ring tag bound broken at hi={hi}");
            println!("{line} crossover bound 20*lo+152 = {} B", 20 * 1 + 152);
        }
    }
    // Where the posture-on price refuses at the shipped per-rule cap: a wide ring (`WindowRepr::Ring`
    // forces the bit ring at any `hi`), 16 keys, `max_state_bytes_per_rule = 4 096`. Posture-off is
    // `64 + 32 = 96` B / key = 1 536 B and admits; posture-on is `5*64 + 32 = 352` B / key = 5 632 B
    // refuses. This is the accepted pricing cost of the posture, named rather than hidden.
    let wide = Caps {
        max_window: 64,
        max_horizon: 128,
        max_keys_per_rule: 16,
        window_repr: WindowRepr::Ring,
        ..Caps::default()
    };
    let off = Caps { key_state_window: 0, ..wide };
    let on = Caps { key_state_window: 256, ..wide };
    let a = load(&policy(Shape::Count, 64, true), &off, 128);
    let b = load(&policy(Shape::Count, 64, true), &on, 128);
    assert!(a.accepted(), "G38 RED: posture-off wide ring no longer admits: {:?}", a.refusals);
    assert!(!b.accepted(), "G38 RED: the posture-on wide ring price is not charged");
    println!(
        "G38 wide ring: posture-off per-key {} B admits; posture-on refuses ({})",
        a.loaded.rules[0].partition.as_ref().expect("partitioned").per_key_reserve,
        b.refusals[0]
    );
}
