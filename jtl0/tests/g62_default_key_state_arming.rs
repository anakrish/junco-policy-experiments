// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G62: the `within(T)` fast path is the default, and a disarm says why.**
//!
//! Two changes are made for rules that carry `within(T)`
//!
//! * a **posture-named ceiling**, `Caps::max_key_state_bytes_per_timed_rule` (new field, shipped
//!   default `DEFAULT_MAX_KEY_STATE_BYTES_PER_TIMED_RULE = 196_608`), applied only to rules with a time
//!   extent; `Caps::max_key_state_bytes_per_rule` **keeps its 0 default**, because gate G54 pins both
//!   halves of that field at once (`Caps::default()` arms nothing; naming `196_608` arms 153 996 B)
//!   one `usize` cannot tell "left at its default" from "named 196 608";
//! * `Caps::derive_default_rate` is now **true** by default, and a derived rate **prices and arms but
//!   never refuses** — the soundness is that `Store::append` requires strictly increasing integer
//!   stamps, so a window of `T` whole time units cannot hold more than `T` events. A derived `rate x T`
//!   over the loaded horizon means the horizon is small, not that the operator contradicted themselves,
//!   so refusing there would turn policies that load today into load refusals (the earlier admissibility
//!   law). A declared rate inconsistent with the horizon is still refused, with the same wording.
//!
//! Together with (the directory is sized by `min(max_rate x T, horizon)`, not by the store horizon),
//! that is what makes the wide-horizon shape arm out of the box.
//!
//! Three laws, one per group of arms
//!
//! 1. **the default arms the shape it was chosen for** (`caps_default_arms_a_within_128_shape_at_a_wide_horizon`);
//! 2. **the default is scoped to rules that carry `within(T)`** — an unwindowed rule under a ceiling
//!    left at its default keeps the earlier 0, so the position / count postures and the G24 / G38 / G45 / G54 / G55
//!    byte pins do not move (`the_default_ceiling_reaches_only_time_extent_rules`);
//! 3. **no silent slow path** — a `within(T)` rule the ceilings leave unarmed gets a typed
//!    `Report::key_state_disarms` entry with the reason, the bytes needed, and the `max_rate` that
//!    would arm it, and its verdicts are unchanged (`within_24h_in_ms_without_a_rate_loads_and_reports_its_disarm`,
//!    `a_declared_rate_too_wide_for_the_ceiling_names_the_rate_that_would_arm_it`,
//!    `naming_both_ceilings_zero_disarms_a_time_window_rule_and_names_the_ceiling`,
//!    `the_policy_wide_ceiling_reports_its_own_cause`).

use jtl0::admit::{load, Caps, Mode, Policy, Rule};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::{KeyStateDisarmReason, Report};
use jtl0::value::{Event, Schema, Sort, TimeUnit, Value};

/// `within(T)` on a timed (ms) schema; `rate = None` means the schema declares no rate at all, so
/// only `Caps::derive_default_rate` can price the window. `t < 0` means "no extent" (the count
/// posture), which is the control the scoping arm needs.
fn policy(t: i64, timed: bool, rate: Option<i64>) -> Policy {
    let mut s = Schema::new();
    s.add_kind(
        "ev",
        &[("who", Sort::Int), ("where", Sort::Int), ("n", Sort::Int)],
    )
    .expect("kind");
    if timed {
        assert!(s.declare_time_unit(TimeUnit::Millis), "G62 setup: unit refused");
        if let Some(r) = rate {
            assert!(s.declare_max_rate(r), "G62 setup: rate refused on a timed schema");
        }
    }
    let mut p = Policy::new(s);
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    let rule = Rule::new("hot_key", Mode::Forbid, pattern::past(1, 4, hot))
        .on_kind(0)
        .partitioned(&["who", "where"], &[]);
    p.add_rule(if t < 0 { rule } else { rule.within(t) });
    p
}

fn ev(who: i64, stamp: i64) -> Event {
    Event::at(0, vec![Value::Int(who), Value::Int(0), Value::Int(1)], stamp)
}

#[test]
fn caps_default_arms_a_within_128_shape_at_a_wide_horizon() {
    /** `Caps::default()` **arms** the `within(128)` shape:
     * `key_state_reserve_bytes > 0` at a store that horizon-priced sizing could never arm.
     *
     * `max_horizon` is named (8,192) because the shipped default (4,096) refuses the store before
     * arming is ever reached — the same note the G61 arm records. Everything else is
     * `Caps::default()`: the ceiling and the derived rate are the shipped numbers, which is exactly
     * what makes this arm the red control for the mutant "put the default back at 0". */
    assert_eq!(
        Caps::default().max_key_state_bytes_per_timed_rule, 196_608,
        "G62 RED: the shipped ceiling for a `within(T)` rule is no longer 196_608 - the shipped default makes it the \
         default precisely so the fast path exists unasked"
    );
    assert_eq!(
        Caps::default().max_key_state_bytes_per_rule, 0,
        "G62 RED: the unwindowed posture's shipped ceiling moved off 0 - the 0 default is what G54's \
         byte pins (`key_table_bytes = 3 216`, 16 of 40 answers) and G24's posture pins are written in"
    );
    assert!(
        Caps::default().derive_default_rate,
        "G62 RED: `derive_default_rate` is off by default again - without a rate the window has no \
         bound to price, so this arm cannot arm anything"
    );
    let out = load(
        &policy(128, true, None),
        &Caps { max_horizon: 8_192, ..Caps::default() },
        8_001,
    );
    assert!(
        out.refusals.is_empty(),
        "G62 RED: within(128) at horizon 8,001 under the shipped defaults was refused: {:?}",
        out.refusals
    );
    assert_eq!(
        out.report.key_state_rules, 1,
        "G62 RED: the default posture armed no directory (reserve = {} B) - the shipped default posture still does not \
         exist at this horizon, which is what this gate asserts",
        out.report.key_state_reserve_bytes
    );
    assert!(
        out.report.key_state_reserve_bytes > 0,
        "G62 RED: reserve = {} B",
        out.report.key_state_reserve_bytes
    );
    assert!(
        out.report.key_state_disarms.is_empty(),
        "G62 RED: an armed rule reported a disarm: {:?}",
        out.report.key_state_disarms
    );
    println!(
        "G62 default arming: within(128) at horizon 8,001 -> reserve = {} B, armed = {}, disarmed = {}",
        out.report.key_state_reserve_bytes, out.report.key_state_rules, out.report.key_state_disarmed_rules
    );
}

#[test]
fn the_default_ceiling_reaches_only_time_extent_rules() {
    /** The default ceiling is scoped by the rule's time extent, and this arm is the control that keeps it scoped.
     * The same store, the same keyed rule, no `within(T)`: priced by the store horizon,
     * 153_996 B at 4,096 / more at 8,001), with the ceiling left at its shipped default, so the
     * posture keeps the 0 that disarms everything — the same armed / disarmed counts, the same refusal note
     * ("max_key_state_bytes_per_rule = 0 B"), and the same bytes that G24 / G38 / G45 / G54 / G55 pin.
     *
     * The other half of the scoping: a **named** ceiling means every posture. `196_608` spelled out
     * in the `Caps` arms the same unwindowed rule at a horizon it affords, which is how G54's
     * `armed_caps()` has always worked. */
    let caps = Caps { max_horizon: 8_192, ..Caps::default() };
    let win = load(&policy(128, true, None), &caps, 8_001);
    let flat = load(&policy(-1, true, None), &caps, 8_001);
    assert!(
        win.report.key_state_reserve_bytes > 0 && flat.report.key_state_reserve_bytes == 0,
        "G62 RED: windowed reserve = {} B, unwindowed reserve = {} B - the default ceiling must reach \
         the `within(T)` posture only",
        win.report.key_state_reserve_bytes,
        flat.report.key_state_reserve_bytes
    );
    assert_eq!(
        flat.report.key_state_disarmed_rules, 1,
        "G62 RED: the unwindowed rule under a default ceiling did not count as disarmed"
    );
    assert_eq!(
        flat.report.key_state_total_disarmed_rules, 0,
        "G62 RED: the unwindowed disarm was attributed to the policy-wide ceiling"
    );
    assert!(
        flat.report.key_state_disarms.is_empty(),
        "G62 RED: an unwindowed rule under a default ceiling got a typed disarm - that posture is the \
         declared opt-out, not a surprise, and its disclosure is what G45's footprint budget covers"
    );
    // The named ceiling still means every posture: same policy, same store, a spelled-out number
    // that is NOT the shipped default. (Equality with the default is how "left at its default" is
    // read, so writing 196_608 by hand means the default posture - the field doc says so.)
    let named = load(
        &policy(-1, true, None),
        &Caps { max_horizon: 2_048, max_key_state_bytes_per_rule: 200_000, ..Caps::default() },
        2_001,
    );
    assert!(
        named.report.key_state_reserve_bytes > 0,
        "G62 RED: a NAMED 200_000 ceiling no longer arms the unwindowed posture ({} B) - the \
         per-rule scoping must key on \"left at its default\", not on the number",
        named.report.key_state_reserve_bytes
    );
    // And the opt-out, spelled on the posture that now has a non-zero default: naming BOTH ceilings 0
    // is how a deployment declines the directory for a `within(T)` rule - and the disarm still gets
    // its typed explanation, because the silence is what exists to remove.
    let opt_out = load(
        &policy(128, true, None),
        &Caps {
            max_horizon: 8_192,
            max_key_state_bytes_per_rule: 0,
            max_key_state_bytes_per_timed_rule: 0,
            ..Caps::default()
        },
        8_001,
    );
    assert_eq!(
        opt_out.report.key_state_reserve_bytes, 0,
        "G62 RED: naming both ceilings 0 no longer opts a time-window rule out ({} B)",
        opt_out.report.key_state_reserve_bytes
    );
    assert_eq!(
        opt_out.report.key_state_disarms.len(), 1,
        "G62 RED: an opted-out time-window rule reported no disarm entry"
    );
    println!(
        "G62 scoping: windowed {} B armed / unwindowed {} B disarmed at one store; named 200_000 arms \
         the unwindowed posture at {} B; both-ceilings-0 opt-out disarms with {} entry",
        win.report.key_state_reserve_bytes,
        flat.report.key_state_reserve_bytes,
        named.report.key_state_reserve_bytes,
        opt_out.report.key_state_disarms.len()
    );
}

#[test]
fn naming_both_ceilings_zero_disarms_a_time_window_rule_and_names_the_ceiling() {
    /** The opt-out, spelled in full, together with the disclosure that makes it not a silent slow
     * path. A rule carrying `within(T)` is bound by the **wider** of the two ceilings, so declining the
     * directory for such a rule means naming BOTH at 0 — and the load has to say which ceiling bound
     * the decision, because that is the field the operator has to set.
     *
     * This arm is the red control for a load that reads only `max_key_state_bytes_per_rule` for a
     * timed rule, or that treats a named `0` timed ceiling as "leave it at the shipped default":
     * under either mutant the rule arms, so `key_state_rules` is 1, the reserve is non-zero, and the
     * typed entry the arm reads does not exist. */
    let caps = Caps {
        max_horizon: 8_192,
        max_key_state_bytes_per_rule: 0,
        max_key_state_bytes_per_timed_rule: 0,
        ..Caps::default()
    };
    let out = load(&policy(128, true, None), &caps, 8_001);
    assert!(
        out.refusals.is_empty(),
        "G62 RED: naming both ceilings 0 turned the opt-out into a load refusal: {:?}",
        out.refusals
    );
    assert_eq!(
        out.report.key_state_reserve_bytes, 0,
        "G62 RED: both ceilings were named 0 and the directory was paid for anyway: {} B",
        out.report.key_state_reserve_bytes
    );
    assert_eq!(
        out.report.key_state_rules, 0,
        "G62 RED: an opted-out time-window rule still counts as armed: {} armed, reserve {} B",
        out.report.key_state_rules,
        out.report.key_state_reserve_bytes
    );
    assert_eq!(
        out.report.key_state_disarmed_rules, 1,
        "G62 RED: the opted-out rule was not counted as disarmed"
    );
    let d = out.report.key_state_disarms.first().cloned().unwrap_or_else(|| {
        panic!("G62 RED: an opted-out time-window rule reported no typed disarm: {:?}", out.report.key_state_disarms)
    });
    assert_eq!(d.rule_id, "hot_key", "G62 RED: the entry names the wrong rule: {}", d.rule_id);
    assert_eq!(d.reason, KeyStateDisarmReason::PerRuleCap, "G62 RED: wrong disarm reason {:?}", d.reason);
    assert_eq!(
        d.cap_bytes, 0,
        "G62 RED: the entry does not name the zero ceiling that bound it: {} B",
        d.cap_bytes
    );
    assert_eq!(
        d.time_extent, 128,
        "G62 RED: the entry lost the window it disarmed: {}", d.time_extent
    );
    let note = format!("{}", d.note);
    assert!(
        note.contains("max_key_state_bytes_per_timed_rule"),
        "G62 RED: the disarm does not name the ceiling an opt-out has to set: {note}"
    );
    println!(
        "G62 opt-out: both ceilings named 0 -> reserve {} B, armed {}, disarmed {}; note: {note}",
        out.report.key_state_reserve_bytes,
        out.report.key_state_rules,
        out.report.key_state_disarmed_rules
    );
}

#[test]
fn a_derived_rate_wider_than_the_horizon_prices_and_arms_instead_of_refusing() {
    /** The admissibility half of , pinned as its own arm because it is the half that could have
     * gone the other way. `within(24h)` in ms against the **shipped** 4,096 horizon: the derived
     * 1 / unit rate says the window's worst case is 86.4M positions, which is 21 000x the horizon on
     * the table - and the policy still **loads**, because the derived number is a bound the schema
     * cannot rule out, not a claim the operator made. What the store can honour is what gets priced
     * and published: `min(rate x T, horizon)` positions armed, and the evidence floor at the horizon.
     *
     * The declared-rate case is the control, and it keeps today's refusal and today's words (G61's
     * arms): the same window with a DECLARED rate is the operator's inconsistency. */
    const DAY_MS: i64 = 86_400_000;
    let out = load(&policy(DAY_MS, true, None), &Caps::default(), 4_096);
    assert!(
        out.refusals.is_empty(),
        "G62 RED: a derived rate refused a policy that loads today: {:?}",
        out.refusals
    );
    assert_eq!(
        out.loaded.evidence_floor_events,
        Some(4_096),
        "G62 RED: the floor published for a derived rate is not the horizon's own bound: {:?}",
        out.loaded.evidence_floor_events
    );
    assert_eq!(
        out.report.key_state_rules, 1,
        "G62 RED: the priced posture did not arm (reserve {} B) - `min(rate x T, horizon)` at the \
         shipped ceiling is 4 096 positions, which 196_608 B affords",
        out.report.key_state_reserve_bytes
    );
    let declared = load(&policy(DAY_MS, true, Some(1)), &Caps::default(), 4_096);
    let r = declared
        .refusals
        .first()
        .cloned()
        .unwrap_or_else(|| panic!("G62 RED: a declared rate wider than the horizon loaded silently"));
    assert_eq!(r.kind, jtl0::admit::RefusalKind::TimeWindowTooWide, "G62 RED: wrong kind {:?}", r.kind);
    let text = format!("{r:?}");
    assert!(
        text.contains("declared rate") && text.contains("86400000") && text.contains("4096"),
        "G62 RED: the declared-rate refusal lost its numbers or its wording: {text}"
    );
    println!(
        "G62 no-new-refusals: derived -> loaded, floor {:?}, reserve {} B; declared 1/ms -> {:?} ({})",
        out.loaded.evidence_floor_events, out.report.key_state_reserve_bytes, r.kind, r.measured
    );
}

#[test]
fn within_24h_in_ms_without_a_rate_loads_and_reports_its_disarm() {
    /** The other half of the default: `within(24h)` in **ms** with no
     * declared rate. At the derived 1 / unit rate the window's worst case is 86_400_000 positions, so
     * the store has to be big enough for the promise to mean anything at all — and the load's own
     * refusal says so ("load a horizon of at least `max_rate x T`"). The horizon is therefore named
     * at 86_400_001 (and `max_horizon` with it); the store allocates its declared reserve, not the
     * horizon, so this is a cheap load and a real promise.
     *
     * Three things are pinned, in this order: it **loads** (no refusal — a derived rate prices the
     * worst case, it does not disqualify a policy: `rate x T` over the horizon would mean the
     * horizon is small, not that the operator contradicted themselves), it **says so** (one typed
     * entry: reason, positions, bytes, and the `max_rate` that would arm it — which at 86.4M
     * positions and a 196_608 B ceiling is *no rate at all*, and the entry says that rather than
     * inventing one), and it **answers correctly** (identical verdicts to the explicitly-disarmed
     * posture, with the fallback tier carrying the answer). */
    const DAY_MS: i64 = 86_400_000;
    let caps = Caps { max_horizon: DAY_MS as usize + 1, ..Caps::default() };
    let out = load(&policy(DAY_MS, true, None), &caps, DAY_MS as usize);
    assert!(
        out.refusals.is_empty(),
        "G62 RED: within(24h) in ms with no declared rate was refused: {:?}",
        out.refusals
    );
    assert_eq!(
        out.report.key_state_rules, 0,
        "G62 RED: the 24h window armed a directory ({} B) - 86.4M positions do not fit 196_608 B",
        out.report.key_state_reserve_bytes
    );
    assert_eq!(out.report.key_state_disarmed_rules, 1, "G62 RED: the disarm is not counted");
    let entries = out.report.key_state_disarms.clone();
    assert_eq!(
        entries.len(), 1,
        "G62 RED: the disarm produced no typed entry: {:?}",
        entries
    );
    let d = &entries[0];
    assert_eq!(d.rule_id, "hot_key", "G62 RED: the entry names the wrong rule");
    assert_eq!(d.reason, KeyStateDisarmReason::PerRuleCap, "G62 RED: wrong disarm reason {:?}", d.reason);
    assert_eq!(d.time_extent, DAY_MS, "G62 RED: the entry lost the window");
    assert_eq!(d.implied_rate, 1, "G62 RED: the entry does not say the rate was the derived 1/unit");
    assert_eq!(d.dir_entries_needed, DAY_MS as usize, "G62 RED: positions needed != 86.4M: {}", d.dir_entries_needed);
    assert_eq!(d.cap_bytes, 196_608, "G62 RED: the entry does not name the shipped ceiling");
    assert!(
        d.charge_bytes_needed > d.cap_bytes,
        "G62 RED: bytes needed {} B is not over the {} B ceiling",
        d.charge_bytes_needed, d.cap_bytes
    );
    assert!(
        d.max_rate_to_arm == Some(0),
        "G62 RED: max_rate_to_arm = {:?} - at 86.4M positions needed and 196_608 B there is no rate \
         that arms it; the entry must say that rather than recommend a number that does not exist",
        d.max_rate_to_arm
    );
    let note = format!("{}", d.note);
    assert!(
        note.contains("max_rate"),
        "G62 RED: the disarm does not state the rate remedy: {note}"
    );
    assert!(
        note.contains("no declared max_rate arms it"),
        "G62 RED: the disarm recommends a rate it has already shown cannot arm the rule: {note}"
    );
    println!("G62 24h disarm: {:?} ({} B needed vs {} B ceiling)", d.reason, d.charge_bytes_needed, d.cap_bytes);
    println!("G62 24h note: {note}");

    // The verdict half: the disarmed rule answers the same questions the explicitly-disarmed posture
    // answers, and the answers are verdicts rather than uncertainty (the earlier fallback tier is armed by
    // default, which is what keeps a disarm a cost and not an answer loss).
    let explicit = load(
        &policy(DAY_MS, true, None),
        &Caps {
            max_horizon: DAY_MS as usize + 1,
            max_key_state_bytes_per_rule: 0,
            max_key_state_bytes_per_timed_rule: 0,
            ..Caps::default()
        },
        DAY_MS as usize,
    );
    assert_eq!(out.report.key_state_disarmed_rules, explicit.report.key_state_disarmed_rules);
    let mut uncert = 0usize;
    let mut denies = 0usize;
    let mut allows = 0usize;
    let mut first_uncert: Option<String> = None;
    // 24 keys against the default `max_keys_per_rule = 16`: eight asks land on a key the residency
    // table cannot hold, which is exactly the key the disarmed directory would have answered.
    for (tag, outcome) in [("default-cap disarm", &out), ("named 0 B disarm", &explicit)] {
        let loaded = &outcome.loaded;
        let mut store = jtl0::store::Store::new(DAY_MS as usize);
        let mut mon = jtl0::eval::Monitor::new(loaded);
        let mut rep = Report::new();
        denies = 0;
        allows = 0;
        uncert = 0;
        for k in 0..24i64 {
            store.append(&loaded.schema, &ev(k, 1_000 + k)).expect("fits");
        }
        for k in 0..24i64 {
            store.append(&loaded.schema, &ev(k, 2_000 + k)).expect("fits");
        }
        mon.commit(loaded, &store, &mut rep);
        for k in 0..24i64 {
            let v = mon.decide(loaded, &store, "hot_key", &ev(k, 3_000), 4_000, &mut rep);
            match v {
                jtl0::eval::Verdict::Deny(_) => denies += 1,
                jtl0::eval::Verdict::Allow => allows += 1,
                jtl0::eval::Verdict::Uncertified(u) => {
                    uncert += 1;
                    first_uncert.get_or_insert_with(|| format!("{tag} key {k}: {u:?}"));
                }
            }
        }
        assert_eq!(rep.fallback_rules_armed, 1, "G62 RED: {tag} left the scan tier disarmed too");
        assert_eq!(uncert, 0, "G62 RED: a disarm cost an answer: {first_uncert:?}");
        assert_eq!(denies, 24, "G62 RED: {tag}: the 24 hot keys did not all deny: {denies}");
        assert_eq!(allows, 0, "G62 RED: {tag}: a hot key was allowed: {allows}");
        println!(
            "G62 24h verdicts ({tag}): deny {denies} / allow {allows} / uncertified {uncert}; \
             fallback scans {} / over-cap refusals {}",
            rep.fallback_scans, rep.key_state_dir_refusals
        );
    }
}

#[test]
fn a_declared_rate_too_wide_for_the_ceiling_names_the_rate_that_would_arm_it() {
    /** The typed entry's recommendation is only worth having if it is the number that arms the rule.
     * `within(40)` at a DECLARED 100 / ms needs 4,000 positions; against a 40_000 B ceiling that is a
     * disarm, and the entry must publish the largest rate that fits *and* the arm below must prove it:
     * the same policy reloaded at exactly that rate arms the directory. So a mutant that drops the
     * recommendation, or computes it from anything other than the charge that bound the decision,
     * reddens this arm. */
    let caps = Caps { max_key_state_bytes_per_timed_rule: 40_000, ..Caps::default() };
    let out = load(&policy(40, true, Some(100)), &caps, 4_096);
    assert!(out.refusals.is_empty(), "G62 RED: refused: {:?}", out.refusals);
    let d = out
        .report
        .key_state_disarms
        .first()
        .cloned()
        .unwrap_or_else(|| panic!("G62 RED: no typed disarm for a rule the ceiling refused"));
    assert_eq!(d.reason, KeyStateDisarmReason::PerRuleCap, "G62 RED: wrong reason {:?}", d.reason);
    assert_eq!(d.implied_rate, 100, "G62 RED: the entry lost the declared rate");
    assert_eq!(d.dir_entries_needed, 4_000, "G62 RED: 100 x within(40) is not 4,000 positions");
    assert_eq!(d.cap_bytes, 40_000, "G62 RED: the entry does not name the named ceiling");
    let n = d.max_rate_to_arm.unwrap_or(0);
    assert!(n >= 1, "G62 RED: no positive rate arms 4,000 positions under 40_000 B: {n}");
    let text = format!("{}", out.report);
    assert!(
        text.contains(&format!("declare max_rate <= {n}/unit")),
        "G62 RED: the report does not carry the recommendation (max_rate <= {n}): {text}"
    );
    // The recommendation, checked by arming at it. One higher must not arm, so the number is
    // boundary and not a guess that happens to be small enough.
    let armed = load(
        &policy(40, true, Some(n)),
        &Caps { max_key_state_bytes_per_timed_rule: 40_000, ..Caps::default() },
        4_096,
    );
    assert!(
        armed.report.key_state_reserve_bytes > 0,
        "G62 RED: declaring the recommended max_rate {n} did not arm the directory ({} B)",
        armed.report.key_state_reserve_bytes
    );
    assert!(armed.report.key_state_disarms.is_empty(), "G62 RED: the recommended rate still disarms");
    let over = load(
        &policy(40, true, Some(n + 1)),
        &Caps { max_key_state_bytes_per_timed_rule: 40_000, ..Caps::default() },
        4_096,
    );
    // The posture ceiling is the one a time-window rule reads: naming only the per-rule field is
    // global budget statement, not a narrowing of the shipped timed default (the field doc says so).
    let per_rule_only = load(
        &policy(40, true, Some(100)),
        &Caps { max_key_state_bytes_per_rule: 40_000, ..Caps::default() },
        4_096,
    );
    assert!(
        per_rule_only.report.key_state_reserve_bytes > 0,
        "G62 RED: naming `max_key_state_bytes_per_rule = 40_000` alone narrowed the timed posture \
         ({} B) - the rule is the wider of the two ceilings, so an opt-out must name the timed one",
        per_rule_only.report.key_state_reserve_bytes
    );
    assert_eq!(
        over.report.key_state_reserve_bytes, 0,
        "G62 RED: max_rate {} armed too - the published recommendation is not the boundary",
        n + 1
    );
    println!(
        "G62 recommendation: 100/ms x within(40) needs 4,000 positions = {} B > 40_000 B; max_rate \
         <= {n} arms it ({} B), {} does not",
        d.charge_bytes_needed, armed.report.key_state_reserve_bytes, n + 1
    );
}

#[test]
fn the_policy_wide_ceiling_reports_its_own_cause() {
    /** The two disarm causes are counted separately because the remedies differ, and the default makes the
     * second cause reachable by default (a `within(T)` rule can now arm, so a load can now run out of
     * `max_key_state_bytes_total`). The typed entry has to carry the same split: reason `TotalCap`,
     * the **projected sum** as the binding ceiling (not the per-rule cap this rule stayed inside),
     * and a note naming `max_key_state_bytes_total`. Two windowed rules, one total. */
    let caps = Caps {
        max_key_state_bytes_per_rule: 196_608,
        max_key_state_bytes_total: 60_000,
        ..Caps::default()
    };
    let mut p = policy(1_024, true, None);
    let hot2 = p.add_guard("hot2", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("hot_key_b", Mode::Forbid, pattern::past(1, 4, hot2))
            .on_kind(0)
            .partitioned(&["who", "where"], &[])
            .within(1_024),
    );
    let out = load(&p, &caps, 4_096);
    assert!(out.refusals.is_empty(), "G62 RED: refused: {:?}", out.refusals);
    assert_eq!(out.report.key_state_rules, 1, "G62 RED: the first rule did not arm: {:?}", out.report);
    assert_eq!(
        out.report.key_state_total_disarmed_rules, 1,
        "G62 RED: the total ceiling did not disarm the second rule"
    );
    let d = out
        .report
        .key_state_disarms
        .iter()
        .find(|d| d.reason == KeyStateDisarmReason::TotalCap)
        .cloned()
        .unwrap_or_else(|| panic!("G62 RED: no TotalCap entry in {:?}", out.report.key_state_disarms));
    assert_eq!(d.rule_id, "hot_key_b", "G62 RED: the loser is not the second rule: {}", d.rule_id);
    assert_eq!(
        d.cap_bytes, out.report.key_state_reserve_bytes as u64 + d.charge_bytes_needed,
        "G62 RED: the entry does not name the projected sum: cap {} B, reserve {} B, charge {} B",
        d.cap_bytes, out.report.key_state_reserve_bytes, d.charge_bytes_needed
    );
    assert!(
        d.note.contains("max_key_state_bytes_total"),
        "G62 RED: the note names the wrong ceiling: {}",
        d.note
    );
    assert_eq!(d.max_rate_to_arm, Some(0), "G62 RED: a rate recommendation for a total-cap disarm: {d:?}");
    println!("G62 total-cap note: {}", d.note);
}
