// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G40: an unbounded-span `x*` reserve is horizon-proportional, and the refusal says
//! so with numbers.**
//!
//! The shape it was written against: `x*` reserves **48 / 272 / 4 112 / 16 400 B** at
//! store horizons 8 / 64 / 1 024 / 4 096, so a rule that is perfectly expressible is refused by
//! **byte** cap for the wrong-looking reason. the earlier aggregate carriers deliberately did **not**
//! touch this term, and the reason is a principle, not an oversight: the term is a regex subtree's
//! **witness ring** (`state::RegexState::touched`), one `u32` per position an unbounded-span
//! subtree can read. Shrinking it to a "declared block budget" would drop witness positions from
//! denial
//! denial in order to look fast"). So is **priced, not closed**, and this gate is the price
//!
//! 1. the reserve is exactly `4 B x horizon + 32 B` at every horizon, and the triplet
//!    `predicted == measured == held` still ties out (1.000) — the horizon term is *counted*, which
//!    is what distinguishes it from the G26 defect class;
//! 2. `regex_witness_bytes_total` publishes the term separately, and the refusal payload quotes it
//!    rather than just the total;
//! 3. the refusal carries a **verified** rewrite: the checker bisects for the largest store horizon
//!    at which this same rule admits, re-admits it there, and prints that number only if
//!    re-admission succeeded (`Report::suggestions_withheld` counts the case where it did not);
//! 4. the horizon term is not double-charged for `x* ; x*` (one carrier per rule subtree), which is
//!    the same observation the 115 MiB external case has no analogue for.
//!
//! **Red shape:** if the witness ring ever stops being charged — a cap applied silently
//! `RegexState::touched` — then arm 1's arithmetic breaks (`measured` no longer equals
//! `4 x horizon + 32`), and arm 3's payload stops naming the term. A cheaper star that names fewer
//! positions is the failure this gate exists to make loud.

use jtl0::admit::{load, Caps, Mode, Policy, Refusal, RefusalKind, Rule};
use jtl0::eval::Monitor;
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;

fn schema() -> Policy {
    // A policy shell only: the guard table is what the rule references.
    let mut p = Policy::new(jtl0::value::Schema::new());
    p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(jtl0::value::Value::Int(1))));
    p
}

fn star_policy() -> Policy {
    let mut p = schema();
    p.add_rule(Rule::new("star", Mode::Forbid, pattern::star(pattern::test(0))));
    p
}

fn seq_star_policy() -> Policy {
    let mut p = schema();
    p.add_rule(
        Rule::new("star2", Mode::Forbid, pattern::seq(pattern::star(pattern::test(0)), pattern::star(pattern::test(0)))),
    );
    p
}

/// The gate's own arm, at its horizons, with the watermark term spelled out. Before the
/// coverage edges were charged, the reserve was
/// `4 x horizon + 16`; added the upper coverage edge and the lower one, so today it is
/// `4 x horizon + 32`. The slope is the defect, and the slope is unchanged: **4 B per retained
/// position, forever.**
#[test]
fn g40_the_star_reserve_is_horizon_proportional_and_exactly_charged() {
    let mut rows: Vec<String> = Vec::new();
    for horizon in [8usize, 64, 1_024, 4_096] {
        let caps = Caps {
            // Raised so the rule *loads* and the arithmetic can be read directly: this arm is
            // measurement of the reserve, not of the cap.
            max_state_bytes_per_rule: 1_000_000,
            max_state_bytes_total: 4_000_000,
            max_horizon: horizon,
            ..Caps::default()
        };
        let out = load(&star_policy(), &caps, horizon);
        assert!(out.accepted(), "h{horizon}: {:?}", out.refusals);
        let predicted = out.report.state_bytes_predicted;
        let measured = out.report.state_bytes_measured;
        let mon = Monitor::new(&out.loaded);
        let held = mon.measured_state_bytes() as u64;
        let expected = 4 * horizon as u64 + 32;
        assert_eq!(
            predicted, expected,
            "G40 RED: `x*` reserves {predicted} B at horizon {horizon}, not the `{expected}` \
             (4 B per retained position + 32 B of coverage edges) that the ring's shape predicts"
        );
        assert_eq!(predicted, measured, "G40 RED: predicted/measured drift at h{horizon}");
        assert_eq!(measured, held, "G40 RED: measured/held drift at h{horizon}");
        let term = jtl0::state::regex_witness_bytes_total(&out.loaded.rules[0].tail, horizon);
        assert_eq!(term, 4 * horizon, "the published witness-ring term is {term} B, not {}", 4 * horizon);
        rows.push(format!(
            "G40 h{horizon:>5}: reserve {predicted:>6} B (the published measured figure {}; witness ring {term} B, \
             coverage edges 32 B) | predicted == measured == held, ratio {:.3}",
            4 * horizon + 16,
            out.report.reserve_ratio()
        ));
    }
    for line in &rows {
        println!("{line}");
    }
    // The redundancy observation, re-measured: two stars in sequence share one carrier subtree, so
    // the horizon term appears once per rule, not twice.
    let caps = Caps { max_state_bytes_per_rule: 1_000_000, max_state_bytes_total: 4_000_000, max_horizon: 4_096, ..Caps::default() };
    let one = load(&star_policy(), &caps, 4_096).report.state_bytes_predicted;
    let two = load(&seq_star_policy(), &caps, 4_096).report.state_bytes_predicted;
    println!("G40 `x*` reserves {one} B and `x* ; x*` reserves {two} B at horizon 4096 (no double charge)");
    assert_eq!(one, two, "G40: `x* ; x*` now reserves differently from `x*` — the `x* ; x*` redundancy note moved");
}

/// The refusal, priced. At default caps the rule is refused by `max_state_bytes_per_rule`;
/// payload must name the total, the ring term inside it, and a horizon the rule *would* load
/// against — verified by re-admitting it, not guessed.
#[test]
fn g40_the_refusal_payload_names_measured_cap_and_a_verified_rewrite() {
    let out = load(&star_policy(), &Caps::default(), 4_096);
    assert_eq!(out.refusals.len(), 1, "expected one refusal: {:?}", out.refusals);
    let r: &Refusal = &out.refusals[0];
    assert_eq!(r.kind, RefusalKind::StateBytesRule);
    assert!(
        r.measured.contains("16416"),
        "G40 RED: the payload does not name the measured reserve (16 416 B at horizon 4 096): {}",
        r.measured
    );
    assert!(
        r.measured.contains("regex witness ring 16384 B"),
        "G40 RED: the payload does not name the horizon-sized term inside the total: {}",
        r.measured
    );
    assert!(
        r.cap.contains("MAX_STATE_BYTES_PER_RULE = 4096"),
        "G40 RED: the payload does not name the cap that binds: {}",
        r.cap
    );
    // The rewrite: the largest horizon this rule admits, found by re-admitting, and the payload
    // must say so. 4h + 32 <= 4096 => h = 1016.
    let rewrite = r
        .candidate_rewrites
        .iter()
        .find(|s| s.contains("store horizon of at most"))
        .unwrap_or_else(|| panic!("G40 RED: no horizon rewrite offered: {:?}", r.candidate_rewrites));
    let fits: usize = rewrite
        .split("at most ")
        .nth(1)
        .expect("the rewrite names a number") // panic-ok: gate assertion over the payload's own format
        .split_whitespace()
        .next()
        .unwrap_or("")
        .parse()
        .expect("and it is a number"); // panic-ok: gate assertion
    assert!(
        fits >= 1_000 && fits < 4_096,
        "G40 RED: the printed horizon {fits} is not the boundary (4h + 32 <= 4096 => 1016)"
    );
    let caps = Caps { max_horizon: fits, ..Caps::default() };
    let out2 = load(&star_policy(), &caps, fits);
    assert!(out2.accepted(), "the printed horizon {fits} must actually load: {:?}", out2.refusals);
    println!("G40 refusal, priced: {r}");
    println!(
        "G40 verified rewrite: the same rule loads at horizon {fits} (reserve {} B, ratio {:.3}) \
         and is refused at 4096 — the unbounded span is priced, not closed: the ring is a witness, not a cache",
        out2.report.state_bytes_predicted,
        out2.report.reserve_ratio()
    );

    // And the boundary is honest one step up: the printed number is the largest that fits.
    let over = Caps { max_horizon: fits + 1, ..Caps::default() };
    let out3 = load(&star_policy(), &over, fits + 1);
    assert_eq!(
        out3.refusals.len(),
        1,
        "G40 RED: horizon {} also loads, so the bisected boundary {} is not the largest fit",
        fits + 1,
        fits
    );
    assert_eq!(out3.refusals[0].kind, RefusalKind::StateBytesRule);
}

/// The other half of "never lossy by default": a rule the loader is *allowed* to keep must not be
/// quietly truncated. The star that admits at a small horizon names its positions from a ring sized
/// by that horizon, and the witness bound the payload is sized from is the same number.
#[test]
fn g40_an_admitted_star_keeps_its_full_witness_bound() {
    let caps = Caps { max_horizon: 512, max_state_bytes_per_rule: 1_000_000, max_state_bytes_total: 4_000_000, ..Caps::default() };
    let out = load(&star_policy(), &caps, 512);
    assert!(out.accepted(), "{:?}", out.refusals);
    let rule = &out.loaded.rules[0];
    let bound = rule.reason_targets.witness_bound;
    assert_eq!(
        bound, 512 + 1,
        "G40 RED: an admitted `x*` at horizon 512 may name {bound} witness positions; the ring is \
         horizon-sized and the bound must match it (the +1 is the read-point fallback)"
    );
    assert_eq!(
        jtl0::state::witness_position_bound(&rule.tail, 512),
        bound,
        "the published witness bound is not the one the carriers can name"
    );
    println!(
        "G40 admitted star at horizon 512: reserve {} B, witness bound {bound} positions \
         (ring not capped)",
        rule.state_reserve
    );
}
