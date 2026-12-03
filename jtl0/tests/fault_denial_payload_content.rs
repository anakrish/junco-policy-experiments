// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Gate: a denial's **content** is bounded by the number `Caps` publishes for it,
//! and the denial says out loud what the bound left out.
//!
//! The defect was a cap priced in the wrong unit. `Caps::max_denial_payload_bytes` bounded the rule
//! slot's *reused buffer*; the payload a caller was handed was freshly owned and horizon-sized, so
//! on the adversarial shape (`widenial 65536 300`) one denial carried **65 536 witness positions and
//! 262 427 B against a ceiling published as 8 192 B**, at **525 198 B of fresh heap per denial** —
//! the over-ceiling payload evicted the slot's buffer, so the next denial allocated a new one. The
//! only trace was the `payload_oversize` tally: the engine knew, and handed it over anyway.
//!
//! The fix enforces the ceiling on the message and keeps the disclosure checkable. Two halves:
//!
//! * `Witness::positions_elided` — a `u32` that costs no bytes (it sits in `Witness`'s existing
//!   padding; an inline `Option<struct>` of the same accounting costs 48 B per payload, 816 B across
//!   the 17 rule slots of gate G45's worst cell, whose margin is 168 B). **`0` means the payload is
//!   complete**; any other value means the ceiling cut it.
//! * the marker in the payload's own `reason`:
//!   `"; ceiling: {N} of {M} positions and {R} reason bytes elided under {C} B; content digest {16 hex}"`.
//!
//! Because the accounting is text, these arms **parse it back into numbers** and check them against
//! the run counters and against the uncapped walk the same file can produce by loading with a
//! ceiling nothing reaches: `N + carried == the uncapped position count`, and
//! `bytes() + N*4 + R == Report::denial_payload_content_true_bytes`. Text that cannot be parsed back
//! into the published numbers is decoration, so both mutation controls are needed:
//! `fault-denial-payload-content` stops the cut (6 arms red) and `fault-denial-payload-marker` keeps
//! the cut but drops the statement (5 arms red) — the modern form of "witnesses omitted in order to
//! look fast".
//!
//! Verdicts, steps and ingested history are unchanged by the ceiling — `the_ceiling_moves_no_verdict_
//! and_no_step` pins that.

use jtl0::admit::{load, Caps, Mode, Policy, Rule};
use jtl0::eval::{DenialPayload, Monitor, Verdict, PAYLOAD_MARKER_BOUND};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, Value};

const FIELDS: &[(&str, Sort)] = &[("who", Sort::Int), ("flag", Sort::Int)];
const MARKER_HEAD: &str = "; ceiling: ";

fn schema() -> Schema {
    let mut s = Schema::new();
    assert!(s.declare_time_unit(jtl0::value::TimeUnit::Millis), "panic-ok: fixture unit");
    assert!(s.declare_max_rate(1), "panic-ok: one event per unit");
    s.add_kind("t0", FIELDS).expect("panic-ok: fixture kind");
    s
}

/// What the ceiling left out, read back out of the payload's own text.
#[derive(Debug, PartialEq, Eq)]
struct Marker {
    positions_elided: usize,
    positions_total: usize,
    reason_elided: usize,
    ceiling: usize,
    digest: u64,
}

/// The parser the contract has to survive: strict about shape, so a corrupted or reordered marker
/// reddens rather than silently parsing to something plausible.
fn parse_marker(reason: &str) -> Option<Marker> {
    let at = reason.find(MARKER_HEAD)?;
    if reason[at + MARKER_HEAD.len()..].contains(MARKER_HEAD) {
        return None; // two markers in one payload is not a thing
    }
    let rest = &reason[at + MARKER_HEAD.len()..];
    let (head, tail) = rest.split_once(" positions and ")?;
    let (n_s, m_s) = head.split_once(" of ")?;
    let (r_s, c_s) = tail.split_once(" reason bytes elided under ")?;
    let (c_s, d_s) = c_s.split_once(" B; content digest ")?;
    let digest = u64::from_str_radix(d_s, 16).ok()?;
    Some(Marker {
        positions_elided: n_s.parse().ok()?,
        positions_total: m_s.parse().ok()?,
        reason_elided: r_s.parse().ok()?,
        ceiling: c_s.parse().ok()?,
        digest,
    })
}

/// One unpartitioned `past[1..window](flag == 1)` rule over a store whose every event matches —
/// the shape `examples/charged_vs_held_cost.rs` measures as `widenial`, with the ceiling as the only
/// variable (`unmatch` moves one event out of the match set, for the digest arm). `within(window)`
/// keeps the rule's span equal to the store, so the walk names every retained position.
struct Shape {
    window: usize,
    ceiling: usize,
    rep: Report,
    /// The payloads the caller was handed, in ask order (clones: the slot reuses one buffer).
    handed: Vec<DenialPayload>,
}

fn run(window: usize, ceiling: usize, asks: usize, unmatch: Option<usize>) -> Shape {
    let mut p = Policy::new(schema());
    let hot = p.add_guard("hot", g_cmp(g_field("flag"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("t0", Mode::Forbid, pattern::past(1, window, hot))
            .on_kind(0)
            .within(window as i64),
    );
    let pool = window * 8 * std::mem::size_of::<Value>();
    let caps = Caps {
        max_horizon: window,
        max_window: window,
        max_rules: 2,
        max_state_bytes_per_rule: window * 64,
        max_state_bytes_total: window * 64,
        max_field_pool_bytes: pool,
        max_denial_payload_bytes: ceiling,
        ..Caps::default()
    };
    let out = load(&p, &caps, window);
    assert!(out.accepted(), "fixture load refused: {:?}", out.refusals);
    let l = out.loaded;
    let sch = schema();
    let mut st = Store::with_pool(window, 64, pool);
    for i in 0..window {
        let flag = if Some(i) == unmatch { 0 } else { 1 };
        st.append_timed_fields(
            &sch,
            0,
            &[Value::Int((i % 64) as i64), Value::Int(flag)],
            i as i64 + 1,
        )
        .expect("panic-ok: ingest inside the declared horizon");
    }
    let mut rep = Report::default();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    let mut handed = Vec::new();
    for ask in 0..asks {
        let _ = ask;
        let v = mon.decide(
            &l,
            &st,
            "t0",
            &Event::new(0, vec![Value::Int(1), Value::Int(1)]),
            1 << 20,
            &mut rep,
        );
        match v {
            // panic-ok: gate assertion — this shape denies; an arm that stopped denying changed the
            // verdict, which is the one thing the ceiling may not do.
            Verdict::Deny(d) => handed.push(d.payload().clone()),
            other => panic!("panic-ok: gate assertion — the wide shape must deny, got {other:?}"),
        }
    }
    Shape { window, ceiling, rep, handed }
}

/// A payload printed small enough to read in a failure: a truncated one carries thousands of
/// positions, and `{p:?}` of that buries the assertion that failed.
fn brief(p: &DenialPayload) -> String {
    format!(
        "{} B carried, {} positions (elided {}), reason tail `{}`",
        p.bytes(),
        p.witness.positions.len(),
        p.witness.positions_elided,
        p.reason.chars().rev().take(90).collect::<String>().chars().rev().collect::<String>(),
    )
}

/// The same history with no ceiling in reach: what the walk builds when nothing is cut.
fn uncapped(window: usize) -> DenialPayload {
    run(window, 1 << 24, 1, None).handed.swap_remove(0)
}

/// Arm 1. The message a caller is handed sits inside the declared ceiling, and its own text says
/// what came out of it.
#[test]
fn a_wide_denial_is_cut_to_the_declared_ceiling_and_says_so() {
    let ceiling = jtl0::admit::DEFAULT_MAX_DENIAL_PAYLOAD_BYTES;
    let r = run(16_384, ceiling, 4, None);
    let full = uncapped(16_384);
    for (i, p) in r.handed.iter().enumerate() {
        assert!(
            p.bytes() <= ceiling,
            "ask {i}: the payload handed over is {} B, over the declared {} B ceiling — the cap is
     pricing the slot's buffer again, not the message",
            p.bytes(),
            ceiling
        );
        assert!(
            p.witness.positions.len() < full.witness.positions.len(),
            "ask {i}: the walk named {} positions and the payload carries {} — nothing was cut",
            full.witness.positions.len(),
            p.witness.positions.len()
        );
        assert!(
            p.witness.positions_elided > 0,
            "ask {i}: a payload this shape cut carries positions_elided = {}; it reads {}",
            p.witness.positions_elided,
            brief(p)
        );
        let m = parse_marker(&p.reason).unwrap_or_else(|| {
            panic!("panic-ok: gate assertion — ask {i}: the reason carries no parsable ceiling marker: {}", brief(p))
        });
        assert_eq!(m.positions_elided as u32, p.witness.positions_elided, "ask {i}: the field and the text must agree");
        assert_eq!(m.ceiling, ceiling, "ask {i}: the marker names the ceiling as enforced");
        assert_ne!(m.digest, 0, "ask {i}: a truncated payload never carries the zero digest");
    }
    println!(
        "G11 window={} ceiling={} B: handed over {} B (largest {} B), true content {} B (largest {} B),
     positions {}/{} carried, positions_elided {}, oversize {}",
        r.window,
        ceiling,
        r.rep.denial_payload_bytes,
        r.rep.denial_payload_bytes_max,
        r.rep.denial_payload_content_true_bytes,
        r.rep.denial_payload_content_true_bytes_max,
        r.handed[0].witness.positions.len(),
        full.witness.positions.len(),
        r.handed[0].witness.positions_elided,
        r.rep.payload_oversize,
    );
}

/// Arm 2. The elision is checkable against the uncapped walk: same total, and the carried positions
/// are the newest suffix of the list the walk produced.
#[test]
fn the_positions_a_denial_keeps_are_the_newest_of_the_walk() {
    let full = uncapped(4_096);
    let r = run(4_096, 2_048, 1, None);
    let p = &r.handed[0];
    assert!(
        p.witness.positions.len() < full.witness.positions.len(),
        "the ceiling bit: the walk named {} positions and the payload carries {}",
        full.witness.positions.len(),
        p.witness.positions.len()
    );
    let m = parse_marker(&p.reason).expect("panic-ok: gate assertion — the cut payload carries no marker");
    assert_eq!(
        m.positions_total,
        full.witness.positions.len(),
        "the total must be the count the uncapped walk named ({} vs {})",
        m.positions_total,
        full.witness.positions.len()
    );
    assert_eq!(
        p.witness.positions.len() + m.positions_elided,
        m.positions_total,
        "carried plus elided must be the whole list"
    );
    assert_eq!(
        p.witness.positions[..],
        full.witness.positions[m.positions_elided..],
        "the carried positions are the newest `{}` of the walk's list",
        p.witness.positions.len()
    );
    assert!(
        p.witness.positions.windows(2).all(|w| w[0] < w[1]),
        "and they stay strictly ascending, absolute store positions"
    );
    println!(
        "G11 ceiling 2048 B over a {}-position walk: {} carried, {} elided, digest {:016x}",
        m.positions_total,
        p.witness.positions.len(),
        m.positions_elided,
        m.digest
    );
}

/// Arm 3 (the parser is the gate). Every number in the marker, and the true length it implies,
/// equals what the run counters publish — derived independently of the engine's own bookkeeping.
#[test]
fn the_marker_parses_back_to_the_published_numbers() {
    let r = run(4_096, 2_048, 3, None);
    let ceiling = r.ceiling;
    let mut sum_from_markers = 0u64;
    let mut max_from_markers = 0u64;
    let mut sum_handed = 0u64;
    let mut labelled = 0u64;
    for p in &r.handed {
        let m = parse_marker(&p.reason).expect("panic-ok: gate assertion — a cut payload carries no marker");
        assert_eq!(m.positions_elided as u32, p.witness.positions_elided);
        assert_eq!(m.positions_total, p.witness.positions.len() + m.positions_elided);
        assert_eq!(m.ceiling, ceiling, "the ceiling the marker names is the one the run declared");
        // The true content, rebuilt from what the caller *can* see: what arrived **minus the
        // marker that is telling us about the cut**, plus the positions and reason bytes the marker
        // says came out.
        let marker_len = p.reason.len() - p.reason.find(MARKER_HEAD).unwrap();
        let true_bytes = p.bytes() - marker_len + m.positions_elided * 4 + m.reason_elided;
        sum_from_markers += true_bytes as u64;
        max_from_markers = max_from_markers.max(true_bytes as u64);
        sum_handed += p.bytes() as u64;
        labelled += 1;
    }
    assert_eq!(
        r.rep.denial_payload_content_true_bytes, sum_from_markers,
        "the engine's true-content tally must equal the sum the markers imply ({} vs {})",
        r.rep.denial_payload_content_true_bytes, sum_from_markers
    );
    assert_eq!(
        r.rep.denial_payload_content_true_bytes_max, max_from_markers,
        "and so must the level ({} vs {})",
        r.rep.denial_payload_content_true_bytes_max, max_from_markers
    );
    assert_eq!(r.rep.denial_payload_bytes, sum_handed, "the handed-bytes tally is the payload the caller got");
    assert_eq!(r.rep.payload_oversize, labelled, "one label per truncated denial");
    assert!(
        r.rep.denial_payload_bytes_max <= ceiling as u64,
        "the level stays inside the ceiling it is the ceiling of ({} B vs {} B)",
        r.rep.denial_payload_bytes_max,
        ceiling
    );
    println!(
        "G11 counters: handed {} B (max {}), true {} B (max {}), oversize {} — all reproduced from
     the markers",
        r.rep.denial_payload_bytes,
        r.rep.denial_payload_bytes_max,
        r.rep.denial_payload_content_true_bytes,
        r.rep.denial_payload_content_true_bytes_max,
        r.rep.payload_oversize
    );
}

/// Arm 4 (the contract, both directions). `positions_elided == 0` means nothing was left out and
/// there is no marker to read; anything above `0` means there is one, and it parses.
#[test]
fn zero_means_complete_and_anything_else_means_a_parsable_marker() {
    // The direction that protects the common case: a payload under the ceiling is the whole truth.
    let open = run(64, 1 << 24, 3, None);
    let full = uncapped(64);
    for (i, p) in open.handed.iter().enumerate() {
        assert_eq!(p.witness.positions_elided, 0, "ask {i}: nothing was cut, so the field must be 0");
        assert!(
            !p.reason.contains(MARKER_HEAD),
            "ask {i}: a complete payload carries a ceiling marker anyway: {p:?}"
        );
        assert_eq!(
            p.bytes(),
            full.bytes(),
            "ask {i}: the rendered payload is not the whole content the walk built ({} B vs {} B)",
            p.bytes(),
            full.bytes()
        );
    }
    assert_eq!(open.rep.payload_oversize, 0);
    assert_eq!(open.rep.denial_payload_content_true_bytes, 0);
    assert!(open.rep.denial_payload_bytes > 0, "yet the handed bytes are still tallied");

    // And the other direction, at every ceiling this shape is cut by.
    for ceiling in [512usize, 2_048, 8_192] {
        let p = &run(8_192, ceiling, 1, None).handed[0];
        assert!(
            p.witness.positions_elided > 0,
            "ceiling {ceiling}: a payload the ceiling cut carries positions_elided = 0 — the field
             stopped meaning what its doc says",
        );
        assert!(
            parse_marker(&p.reason).is_some(),
            "ceiling {ceiling}: positions_elided = {} with no parsable marker: {}",
            p.witness.positions_elided, brief(p)
        );
    }
    println!(
        "G11 contract: open run {} B handed, 0 labels; ceilings 512/2048/8192 each label the payload",
        open.rep.denial_payload_bytes
    );
}

/// Arm 5. The digest is a reference to the *history*, not to the cut: the same history under two
/// ceilings digests the same, and one event leaving the match set changes it.
#[test]
fn the_digest_names_the_history_the_payload_left_out() {
    let tight = run(4_096, 2_048, 1, None);
    let loose = run(4_096, 4_096, 1, None);
    let a = parse_marker(&tight.handed[0].reason).expect("panic-ok: gate assertion — no marker");
    let b = parse_marker(&loose.handed[0].reason).expect("panic-ok: gate assertion — no marker");
    assert_eq!(
        a.digest, b.digest,
        "the same history under a looser ceiling must digest identically ({:016x} vs {:016x})",
        a.digest,
        b.digest
    );
    assert_ne!(
        a.positions_elided, b.positions_elided,
        "while the cut itself obviously differs ({} vs {})",
        a.positions_elided,
        b.positions_elided
    );
    assert_eq!(a.positions_total, b.positions_total);

    let shifted = run(4_096, 2_048, 1, Some(0));
    let c = parse_marker(&shifted.handed[0].reason).expect("panic-ok: gate assertion — no marker");
    assert_ne!(
        a.digest, c.digest,
        "a history that names one fewer position must digest differently ({:016x} vs {:016x})",
        a.digest,
        c.digest
    );
    assert_eq!(
        c.positions_total,
        a.positions_total - 1,
        "the shifted store matches one fewer position ({} vs {})",
        c.positions_total,
        a.positions_total
    );
    println!(
        "G11 digests: same history two ceilings {:016x} = {:016x}; one event unmatched {:016x} ({} vs {} positions)",
        a.digest, b.digest, c.digest, c.positions_total, a.positions_total
    );
}

/// Arm 6. The bound costs the answer nothing: same verdict, same positions named by the walk, same
/// steps spent, whether or not it bites.
#[test]
fn the_ceiling_moves_no_verdict_and_no_step() {
    let cut = run(4_096, 2_048, 3, None);
    let open = run(4_096, 1 << 24, 3, None);
    assert!(
        cut.rep.denial_payload_bytes < open.rep.denial_payload_bytes,
        "the ceiling has to bite somewhere: {} B handed over under a 2 048 B ceiling vs {} B under a
     ceiling nothing reaches",
        cut.rep.denial_payload_bytes,
        open.rep.denial_payload_bytes
    );
    assert_eq!(cut.rep.decision_steps, open.rep.decision_steps, "the walk is the same walk");
    assert_eq!(cut.rep.payload_reuses + cut.rep.payload_fallbacks, 3);
    assert_eq!(open.rep.payload_reuses + open.rep.payload_fallbacks, 3);
    for (a, b) in cut.handed.iter().zip(open.handed.iter()) {
        assert_eq!(a.rule_id, b.rule_id, "same rule named");
        assert_eq!(a.witness.read_point, b.witness.read_point, "same read point");
        assert_eq!(
            a.witness.positions.len() + a.witness.positions_elided as usize,
            b.witness.positions.len(),
            "the walk named the same positions either way"
        );
        assert_eq!(
            b.witness.positions_elided, 0,
            "the open run's payload needed no elision and says so"
        );
    }
    println!(
        "G11 steps cut={} open={}; payload bytes cut={} open={}",
        cut.rep.decision_steps,
        open.rep.decision_steps,
        cut.rep.denial_payload_bytes,
        open.rep.denial_payload_bytes
    );
}

/// Arm 7. Neither half of the message may starve: at a ceiling that fits neither the whole reason
/// nor the whole witness, both still arrive, and the marker never voids the bound that paid for it.
#[test]
fn both_halves_of_the_message_survive_a_small_ceiling() {
    for ceiling in [512usize, 1_024, 4_096] {
        let r = run(8_192, ceiling, 1, None);
        let p = &r.handed[0];
        assert!(
            p.bytes() <= ceiling,
            "ceiling {ceiling}: {} B handed over, over budget",
            p.bytes()
        );
        assert!(
            !p.witness.positions.is_empty(),
            "ceiling {ceiling}: the witness half vanished (positions_elided = {}); it reads {}",
            p.witness.positions_elided,
            brief(p)
        );
        assert!(
            !p.reason.is_empty() && p.reason.contains("carrier state"),
            "ceiling {ceiling}: the reason half lost its own text: {}", brief(p)
        );
        let at = p.reason.find(MARKER_HEAD).expect("panic-ok: gate assertion — no marker at a cutting ceiling");
        let marker_len = p.reason.len() - at;
        assert!(
            marker_len <= PAYLOAD_MARKER_BOUND,
            "ceiling {ceiling}: the marker is {marker_len} B over the {PAYLOAD_MARKER_BOUND} B that paid for it"
        );
        let m = parse_marker(&p.reason).expect("panic-ok: gate assertion — marker does not parse");
        let kept_reason = at;
        if m.reason_elided > 0 {
            assert_eq!(
                kept_reason,
                ceiling / 2,
                "ceiling {ceiling}: when the reason is cut it keeps exactly the half of the room it is
                 reserved ({kept_reason} B kept of {} B)",
                kept_reason + m.reason_elided
            );
        }
        println!(
            "G11 ceiling {} B: {} B handed, {} positions of {} kept, {} reason B elided, marker {} B",
            ceiling,
            p.bytes(),
            p.witness.positions.len(),
            m.positions_total,
            m.reason_elided,
            marker_len
        );
    }
}
