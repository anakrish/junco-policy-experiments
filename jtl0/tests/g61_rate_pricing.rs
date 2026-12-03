// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G61: a declared event **rate** makes `within(T)` a checkable promise.
//!
//! A time extent is a retention promise: to honour `within(T)` the store must be able to hold
//! `max_rate x T` of evidence. Until `Schema::max_rate_per_unit` existed, the load refusal for a wide
//! window *said* "the store would have to retain max_rate x T" while no rate anywhere in the policy
//! named `max_rate` — the cap on `T` was an operator's number, not one the stream implied. This gate
//! prices the promise, refuses the ones the store cannot cover, and publishes the bound the policy can
//! actually honour.

use jtl0::admit::{load, Caps, Mode, Policy, RefusalKind, Rule};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::value::{Schema, Sort, TimeUnit, Value};

fn schema(timed: bool, rate: Option<i64>) -> Schema {
    let mut s = Schema::new();
    s.add_kind(
        "ev",
        &[("who", Sort::Int), ("where", Sort::Int), ("n", Sort::Int)],
    )
    .unwrap();
    if timed {
        assert!(s.declare_time_unit(TimeUnit::Millis), "G61 RED: unit refused");
        if let Some(r) = rate {
            assert!(s.declare_max_rate(r), "G61 RED: rate refused on a timed schema");
        }
    } else {
        assert!(
            !s.declare_max_rate(rate.unwrap_or(1)),
            "G61 RED: a rate was accepted with no declared time unit"
        );
    }
    s
}

fn policy(t: i64, timed: bool, rate: Option<i64>) -> Policy {
    let mut p = Policy::new(schema(timed, rate));
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    let rule = Rule::new("hot_key", Mode::Forbid, pattern::past(1, 4, hot))
        .on_kind(0)
        .partitioned(&["who", "where"], &[]);
    p.add_rule(if t < 0 { rule } else { rule.within(t) });
    p
}

#[test]
fn a_window_the_store_cannot_hold_is_a_load_refusal_that_names_the_bound_it_can() {
    // rate = 100 events / ms, horizon = 4,096 -> the store holds 40 ms of evidence. A 60 ms window is
    // promise the store cannot keep, and the refusal must say what it CAN keep rather than just "no".
    let out = load(&policy(60, true, Some(100)), &Caps::default(), 4_096);
    let r = out
        .refusals
        .first()
        .cloned()
        .unwrap_or_else(|| panic!("G61 RED: an unholdable window loaded anyway: {:?}", out.refusals));
    assert_eq!(
        r.kind,
        RefusalKind::TimeWindowTooWide,
        "G61 RED: wrong refusal kind {:?}",
        r.kind
    );
    let text = format!("{r:?}");
    assert!(
        text.contains("6000") && text.contains("40"),
        "G61 RED: the refusal does not name both the required evidence (6,000) and the honoured bound (40): {text}"
    );
    println!("G61 rate: within(60) at rate 100 -> {:?} (needs 6000, horizon 4096 covers 40)", r.kind);
}

#[test]
fn the_boundary_rate_times_t_equal_to_the_horizon_is_accepted() {
    // Control for the arm above, so the refusal cannot be a blanket ban on wide windows: 100 x 40 =
    // 4,000 <= 4,096. One event more in the rate (103 x 40 = 4,120) must redden it.
    let ok = load(&policy(40, true, Some(100)), &Caps::default(), 4_096);
    assert!(
        ok.refusals.is_empty(),
        "G61 RED: a window the store CAN hold was refused: {:?}",
        ok.refusals
    );
    let over = load(&policy(40, true, Some(103)), &Caps::default(), 4_096);
    assert_eq!(
        over.refusals.first().map(|r| r.kind),
        Some(RefusalKind::TimeWindowTooWide),
        "G61 RED: 103 x 40 = 4,120 events over a 4,096 horizon was not refused"
    );
    println!("G61 rate: 100 x 40 = 4000 accepted; 103 x 40 = 4120 refused");
}

#[test]
fn no_declared_rate_means_no_rate_refusal() {
    // Same window, no rate: nothing in the policy implies a byte promise, so the rate check must stay
    // inert. Without this arm, "the rate check fires" and "every 60 ms window is refused" are the same
    // observation.
    let out = load(&policy(60, true, None), &Caps::default(), 4_096);
    assert!(
        out.refusals.is_empty(),
        "G61 RED: an undeclared-rate policy was refused for within(60): {:?}",
        out.refusals
    );
    assert_eq!(
        out.loaded.honoured_window(),
        None,
        "G61 RED: a policy with no declared rate published a bound it cannot derive"
    );
    println!("G61 rate: within(60) with no rate -> accepted, honoured_window = None");
}

#[test]
fn the_policy_publishes_the_window_it_can_actually_honour() {
    // The published number is derived from the schema rate and the horizon the policy was LOADED with,
    // so it cannot drift from either: two horizons, two different bounds, same policy text.
    // T small enough that BOTH horizons can hold it, so the arm measures the published bound and not
    // refusal: 100 x 20 = 2,000 events fits in 2,048 and in 4,096.
    let p = policy(20, true, Some(100));
    let wide = load(&p, &Caps::default(), 4_096);
    assert!(wide.refusals.is_empty(), "G61 RED: within(20) at rate 100 refused at horizon 4096: {:?}", wide.refusals);
    let wide = wide.loaded;
    let narrow = load(&p, &Caps { max_horizon: 2_048, ..Caps::default() }, 2_048);
    assert!(narrow.refusals.is_empty(), "G61 RED: within(20) at rate 100 refused at horizon 2048: {:?}", narrow.refusals);
    let narrow = narrow.loaded;
    assert_eq!(wide.honoured_window(), Some(40), "G61 RED: 4096/100 should publish 40");
    assert_eq!(
        narrow.honoured_window(),
        Some(20),
        "G61 RED: 2048/100 should publish 20 - the bound must follow the horizon, not the policy text"
    );
    println!("G61 rate: honoured_window = {:?} at horizon 4096, {:?} at horizon 2048", wide.honoured_window(), narrow.honoured_window());
}

#[test]
fn a_rate_declared_without_a_time_unit_is_refused_at_the_schema_level() {
    // the earlier law, extended: a rate without a unit is not arithmetic, so it must not be storable -
    // the policy must then behave exactly as the undeclared-rate case above.
    let out = load(&policy(60, false, Some(100)), &Caps::default(), 4_096);
    // `within(60)` on a unit-less schema is already a refusal of its own; the point here is that
    // schema refused the rate (`schema()` asserts it), so no rate-derived refusal can be the reason.
    let r = out
        .refusals
        .first()
        .cloned()
        .unwrap_or_else(|| panic!("G61 RED: within(T) on a unit-less schema loaded"));
    assert_eq!(
        r.kind,
        RefusalKind::TimeBasisRequired,
        "G61 RED: expected the unit refusal, got {:?}",
        r.kind
    );
    println!("G61 rate: unit-less schema -> rate declaration refused at the schema, load refusal is {:?}", r.kind);
}

#[test]
fn the_rate_check_uses_the_horizon_this_policy_was_loaded_with() {
    /** An earlier slice checked the promise against `Caps::max_horizon`, the ceiling the horizon
     * MAY reach. A policy could pass that check and then be loaded at a horizon that could not keep the
     * promise, and nothing but `honoured_window()` said so. Same policy text, two horizons: 100 x 40 =
     * 4,000 events is honoured by 4,096 and not by 3,000. */
    let p = policy(40, true, Some(100));
    let ok = load(&p, &Caps::default(), 4_096);
    assert!(
        ok.refusals.is_empty(),
        "G61 RED: 100 x 40 = 4,000 refused at horizon 4,096: {:?}",
        ok.refusals
    );
    let tight = load(&p, &Caps { max_horizon: 3_000, ..Caps::default() }, 3_000);
    let r = tight
        .refusals
        .first()
        .cloned()
        .unwrap_or_else(|| panic!("G61 RED: 100 x 40 = 4,000 loaded at horizon 3,000 without refusal"));
    assert_eq!(r.kind, RefusalKind::TimeWindowTooWide, "G61 RED: wrong kind {:?}", r.kind);
    let text = format!("{r:?}");
    assert!(
        text.contains("4000") && text.contains("3000"),
        "G61 RED: the refusal does not name the required evidence and the loaded horizon: {text}"
    );
    println!("G61 rate: same policy accepted at 4096, refused at 3000 ({:?})", r.kind);
}

#[test]
fn the_policy_publishes_the_evidence_floor_it_will_hold() {
    /** The store-side promise in events: `min(max_rate x T, horizon)` for the widest windowed rule. This
     * is the number the retention tick keeps and the number the memory cost is read from, so it must be
     * published rather than inferred from a `T` in a policy file. Both rates are gated so the formula, not
     * a constant, is what the arm pins. */
    let a = load(&policy(40, true, Some(100)), &Caps::default(), 4_096).loaded;
    assert_eq!(
        a.evidence_floor_events,
        Some(4_000),
        "G61 RED: 100 x 40 at horizon 4,096 should floor 4,000 events"
    );
    let b = load(&policy(40, true, Some(50)), &Caps::default(), 4_096).loaded;
    assert_eq!(
        b.evidence_floor_events,
        Some(2_000),
        "G61 RED: halving the rate should halve the floor - the floor is arithmetic, not a cap"
    );
    //  flipped `Caps::derive_default_rate` to on**, so "no rate implied at all" is now an
    // explicit posture rather than the default; both halves are pinned, because the point of the arm
    // is that the floor is arithmetic (it follows the rate that is actually in force) and never
    // constant the loader invents.
    let c = load(
        &policy(40, true, None),
        &Caps { derive_default_rate: false, ..Caps::default() },
        4_096,
    ).loaded;
    assert_eq!(
        c.evidence_floor_events,
        None,
        "G61 RED: a policy with no rate implied (flag named off) published an evidence floor it cannot derive"
    );
    let d = load(&policy(40, true, None), &Caps::default(), 4_096).loaded;
    assert_eq!(
        d.evidence_floor_events,
        Some(40),
        "G61 RED: with the derived 1/unit rate on by default, within(40) must floor 40 events"
    );
    println!(
        "G61 rate: evidence_floor = {:?} at rate 100, {:?} at rate 50, {:?} with no rate implied (flag off), {:?} with the derived default",
        a.evidence_floor_events,
        b.evidence_floor_events,
        c.evidence_floor_events,
        d.evidence_floor_events
    );
}

#[test]
fn the_carrier_is_sized_by_the_horizon_not_by_the_window_the_policy_declared() {
    /** Pricing, measured first: the evidence floor says a `within(20)` rule at rate 100
     * needs 2,000 events of evidence and a `within(40)` rule needs 4,000. If the carrier were sized to the
     * declared window, their state bytes would differ by that ratio. This arm loads all three postures at
     * one horizon and publishes the bytes, so the pricing decision is made against a number rather than an
     * assumption: equal bytes across `T` means the rule pays for the horizon, and the pricing half is
     * the work of making the charge follow the floor. */
    let a = load(&policy(40, true, Some(100)), &Caps::default(), 4_096);
    let b = load(&policy(20, true, Some(100)), &Caps::default(), 4_096);
    let c = load(&policy(-1, true, Some(100)), &Caps::default(), 4_096);
    for (tag, out) in [("within(40)", &a), ("within(20)", &b), ("no extent", &c)] {
        assert!(
            out.refusals.is_empty(),
            "G61 RED: {tag} refused: {:?}",
            out.refusals
        );
        println!(
            "G61 pricing {tag}: predicted={} measured={} held={} floor={:?}",
            out.report.state_bytes_predicted,
            out.report.state_bytes_measured,
            out.report.state_bytes_held,
            out.loaded.evidence_floor_events,
        );
    }
    assert_eq!(
        a.report.state_bytes_predicted,
        a.report.state_bytes_measured,
        "G61 RED: the loader's number does not match the build for a time-window rule"
    );
    assert_eq!(
        a.loaded.evidence_floor_events,
        Some(4_000),
        "G61 RED: within(40) at rate 100 should floor 4,000"
    );
    assert_eq!(
        b.loaded.evidence_floor_events,
        Some(2_000),
        "G61 RED: within(20) at rate 100 should floor 2,000"
    );
}

#[test]
fn the_evidence_floor_bounds_what_the_tick_leaves_live_not_what_the_load_reserves() {
    /** The pricing follow-up: the arm above measured 576 B of carrier at `within(40)`, at `within(20)`
     * and with no extent at all — identical. So the floor is NOT a reservation: the load pays for the
     * horizon-sized structures it always paid for. What the floor does bound is what the retention tick
     * leaves live. This arm drives a real timed stream through `retain_window` and pins both halves: the
     * live store stays at or under the published floor, and the tick really cut (live < appended), so the
     * arm cannot be satisfied by a tick that never trims nor by a store that keeps everything.
     *
     * The stream is deliberately slower than the declared rate (one event per 100 ms against a declared
     * 1 event / ms): realized retention should then be far *under* the floor, which is the honest direction
     * for a bound. A store that grew past the floor would mean the promise is not kept. */
    use jtl0::eval::Monitor;
    use jtl0::report::Report;
    use jtl0::store::Store;
    use jtl0::value::{Event, Value};

    let caps = Caps {
        max_key_state_bytes_per_rule: 512_000,
        ..Caps::default()
    };
    // rate = 1 event / ms, within(3000) -> floor = min(3000, 4096) = 3000 events.
    let out = load(&policy(3000, true, Some(1)), &caps, 4_096);
    assert!(out.refusals.is_empty(), "G61 RED: refused: {:?}", out.refusals);
    assert_eq!(out.loaded.evidence_floor_events, Some(3_000), "G61 RED: floor mispriced");
    let loaded = &out.loaded;
    let mut store = Store::new(4_096);
    let mut mon = Monitor::new(loaded);
    let mut rep = Report::new();
    let mut appended = 0usize;
    let mut peak_live = 0usize;
    for round in 0..12usize {
        for k in 0..20i64 {
            let stamp = (round as i64 * 20 + k) * 100;
            store
                .append(
                    &loaded.schema,
                    &Event::at(0, vec![Value::Int(round as i64 * 20 + k), Value::Int(0), Value::Int(1)], stamp),
                )
                .expect("fits");
            appended += 1;
        }
        mon.commit(loaded, &store, &mut rep);
        let cut = mon.retain_window(loaded, &mut store, 2_000_000, &mut rep).expect("tick runs");
        peak_live = peak_live.max(store.len());
        assert!(
            store.len() <= out.loaded.evidence_floor_events.unwrap(),
            "G61 RED: live evidence {} exceeded the published floor {} after tick {cut}",
            store.len(),
            out.loaded.evidence_floor_events.unwrap()
        );
    }
    assert!(
        peak_live < appended,
        "G61 RED: the tick never trimmed — live {peak_live} == appended {appended}"
    );
    println!(
        "G61 pricing: floor 3000 events; appended {appended}, peak live {peak_live}, time_dropped={}",
        rep.time_dropped_total
    );
}

#[test]
fn the_derived_default_rate_prices_the_worst_case_the_schema_cannot_rule_out() {
    /** `Caps::derive_default_rate`: with no rate declared, a `within(T)`
     * promise is not checkable at all, and the flag assumes the worst case the schema cannot rule out
     * one event per timestamp unit. It is the default, and pinned what it may and may not do:
     * it prices and arms, it never refuses.** A window wider than the loaded horizon under a *derived*
     * rate is not an operator's contradiction (strictly increasing integer stamps really do bound the
     * window to `T` events), it is a horizon smaller than the window's worst case, and refusing there
     * would turn policies that load today into load refusals — the admissibility law this kernel
     * writes down. So `within(5000)` against horizon 4,096 loads, prices the
     * position bound the store can actually honour (`min(rate x T, horizon)` = 4,096), arms the posture
     * the byte ceiling affords, and leaves the honesty to `honoured_window()` / the published floor.
     * The flag is still named here so the arm is about the mechanism, not the default. */
    let caps = Caps { derive_default_rate: true, ..Caps::default() };
    let ok = load(&policy(60, true, None), &caps, 4_096);
    assert!(ok.refusals.is_empty(), "G61 RED: within(60) refused under the derived rate: {:?}", ok.refusals);
    assert_eq!(
        ok.loaded.evidence_floor_events,
        Some(60),
        "G61 RED: with no rate declared and the default derived, within(60) should floor 60 events (1 per unit)"
    );
    let wide = load(&policy(5_000, true, None), &caps, 4_096);
    assert!(
        wide.refusals.is_empty(),
        "G61 RED: a derived rate turned `within(5000)` at horizon 4,096 into a load refusal: {:?}",
        wide.refusals
    );
    assert_eq!(
        wide.loaded.evidence_floor_events,
        Some(4_096),
        "G61 RED: the floor is not the bound the loaded horizon honours: {:?}",
        wide.loaded.evidence_floor_events
    );
    assert_eq!(
        wide.report.key_state_rules, 1,
        "G61 RED: the priced posture did not arm (reserve {} B, disarms {:?})",
        wide.report.key_state_reserve_bytes, wide.report.key_state_disarms
    );
    assert!(
        wide.report.key_state_reserve_bytes > 0 && wide.report.key_state_disarms.is_empty(),
        "G61 RED: armed={} reserve={} B disarms={:?}",
        wide.report.key_state_rules,
        wide.report.key_state_reserve_bytes,
        wide.report.key_state_disarms
    );
    println!(
        "G61 default rate: within(60) -> floor 60; within(5000) at horizon 4096 -> no refusal, floor \
         {:?}, reserve {} B armed",
        wide.loaded.evidence_floor_events, wide.report.key_state_reserve_bytes
    );
}

#[test]
fn the_default_rate_is_on_by_default_and_a_declared_rate_still_wins() {
    /** Controls for the arm above (the flag is now ON by default; it was flipped
     * deliberately, and this is exactly the consequence the flip was expected to have). (a) With the flag
     * **named off**, a `within(5000)` wider than the horizon loads and prices nothing — the gap the
     * flag exists to close, kept visible as an opt-out. Under the shipped default the same policy also
     * loads (a derived rate never disqualifies) but now *publishes* the bound: the flip is visible in
     * the numbers, not in admissibility. (b) With the flag on and a rate DECLARED, the declared rate is
     * used, not the gentler default: 100 x 60 = 6,000 > 4,096 is refused even though the default (1 x 60)
     * would have passed, and the refusal says the rate was **declared**. Precedence is the point. */
    let off = load(
        &policy(5_000, true, None),
        &Caps { derive_default_rate: false, ..Caps::default() },
        4_096,
    );
    assert!(
        off.refusals.is_empty(),
        "G61 RED: with the flag named off the load was refused: {:?}",
        off.refusals
    );
    assert_eq!(off.loaded.evidence_floor_events, None, "G61 RED: floor published with no rate and the flag off");
    let on = load(&policy(5_000, true, None), &Caps::default(), 4_096);
    assert!(
        on.refusals.is_empty(),
        "G61 RED: the default derived rate refused a policy that loads today: {:?}",
        on.refusals
    );
    assert_eq!(
        on.loaded.evidence_floor_events,
        Some(4_096),
        "G61 RED: the default did not publish the bound the horizon honours"
    );
    let declared = load(&policy(60, true, Some(100)), &Caps { derive_default_rate: true, ..Caps::default() }, 4_096);
    let r = declared
        .refusals
        .first()
        .cloned()
        .unwrap_or_else(|| panic!("G61 RED: declared rate 100 x within(60) = 6000 was not refused at horizon 4096"));
    let text = format!("{r:?}");
    assert!(text.contains("declared rate"), "G61 RED: refusal does not say the rate was declared: {text}");
    println!(
        "G61 default rate: flag named off -> within(5000) accepted, floor {:?}; default -> accepted, \
         floor {:?}; declared 100 beats default -> refused ({})",
        off.loaded.evidence_floor_events, on.loaded.evidence_floor_events, r.measured
    );
}

#[test]
fn a_time_window_rule_arms_the_directory_sized_by_the_rule_floor() {
    /** Speed first. Pricing the per-key directory by **store horizon** is what makes the shipped
     * `max_key_state_bytes_per_rule = 196_608` cover a horizon of 4,096 and nothing above it (and the
     * shipped default for that cap is 0, which disarms everything): on a wide store
     * (store 8,001) the armed posture does not exist at all, and that is where the fast path costs
     * several times a hot ask - 3.3x hot, 5x on never-seen keys. A `within(T)` rule never reads below its floor, so the directory only
     * needs `min(max_rate x T, horizon)` slots, and at 128 positions that fits the shipped cap at any
     * horizon this harness uses.
     *
     * Note on the requested gate: `Caps::default()` cannot be used at horizon 8,001 as written, because the
     * default `max_horizon` is 4,096 and the load refuses with `HorizonCap` first. The cap that actually
     * disarms the directory - `max_key_state_bytes_per_rule = 196_608`, the shipped number - is what this
     * arm holds at its default; only `max_horizon` is raised to admit the store. */
    // Named, not defaulted: `DEFAULT_MAX_KEY_STATE_BYTES_PER_RULE = 0`, i.e. the shipped default DISARMS
    // the directory outright (the byte cap governs arming). So "armed by default" is two decisions - size it by
    // the floor (this arm) and set a non-zero shipped default (a posture change that moves G24 / G38 / G45
    // numbers and is left as a separate call). The number named here is the one the queue cites: 196_608.
    let caps = Caps {
        max_horizon: 8_192,
        max_key_state_bytes_per_rule: 196_608,
        derive_default_rate: true,
        ..Caps::default()
    };
    //  restates this setup line, it does not weaken it.** The per-rule ceiling is still 0 by
    // default (which is what G54's byte pins are written in); the non-zero default that arms the fast
    // path is the posture-named `max_key_state_bytes_per_timed_rule`. The arm below names the per-rule
    // ceiling, so its meaning - "this store arms only because of the floor" - is unchanged.
    assert_eq!(
        Caps::default().max_key_state_bytes_per_rule, 0,
        "setup: the shipped per-rule ceiling moved off 0 - re-read gate G54 and re-check what this \
         arm means (the shipped ceiling for the time posture is a separate field, not this one)"
    );
    assert_eq!(
        Caps::default().max_key_state_bytes_per_timed_rule, 196_608,
        "setup: the shipped ceiling for a `within(T)` rule moved - see gate G62"
    );
    let win = load(&policy(128, true, None), &caps, 8_001);
    assert!(win.refusals.is_empty(), "G61 RED: within(128) at horizon 8,001 refused: {:?}", win.refusals);
    assert!(
        win.report.key_state_reserve_bytes > 0,
        "G61 RED: a `within(128)` rule at horizon 8,001 did not arm the directory under the shipped cap \
         (reserve = {} B) - the armed posture still does not exist at this horizon scale",
        win.report.key_state_reserve_bytes
    );
    // Control in the mutant direction: the same shape with NO time extent is priced by the horizon (the horizon-pricing rule)
    // and disarms at this store size. If this ever arms, the arm above stopped meaning "because of the floor".
    let flat = load(&policy(-1, true, None), &caps, 8_001);
    assert_eq!(
        flat.report.key_state_reserve_bytes, 0,
        "G61 RED: the unwindowed posture at horizon 8,001 armed ({} B) - Law A no longer disarms it, so the \
         comparison above proves nothing",
        flat.report.key_state_reserve_bytes
    );
    // And the silent case stays visible: a windowed rule with no implied rate is NOT given a guessed
    // capacity - it keeps the horizon-pricing rule pricing and disarms. `derive_default_rate` is named off to hold that
    // premise, because made the derived rate the default.
    let norate = load(
        &policy(128, true, None),
        &Caps { max_horizon: 8_192, derive_default_rate: false, ..Caps::default() },
        8_001,
    );
    assert_eq!(
        norate.report.key_state_reserve_bytes, 0,
        "G61 RED: a windowed rule with no declared rate and the default off was given a guessed directory"
    );
    println!(
        "S1: reserve at horizon 8001 = {} B windowed (armed), {} B unwindowed (disarmed by Law A), {} B windowed-with-no-rate",
        win.report.key_state_reserve_bytes,
        flat.report.key_state_reserve_bytes,
        norate.report.key_state_reserve_bytes,
    );
}
