// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Gate: **one accepted event's commit work is a published number with a declared bound**, and the
//! bound is the key cap — not a tally, not an average, and not a fiction.
//!
//! **The defect this owns.** A rule that `partition by a, b` while its kind `fed by a` routes on a
//! **partial tuple**: the coordinate the kind does not feed is
//! [`jtl0::partition::NO_COORD`], matches anything, and the event is folded into **every bound key
//! sharing `a`** (`src/partition.rs`, `PartitionPlan::coord_of_field` / `route_slot_count`). That
//! work is bounded — a key the cap refused cannot sit in a bucket and be folded — but nothing
//! published the bound or compared the measurement to it. `Report::commit_steps` was a tally, and
//! `commit_steps / events` is an average over a stream in which every event may feed the same value.
//! The measurement of the unfixed tree (`fanout 1024 2048`): one keyed rule over a
//! 1 024-key cap charges **2 steps/event at 1 bound key, 17 at 16, 257 at 256, 1 025 at 1 024** —
//! 0.11 → 14.8 µs/event, linear in keys — and `fanout_rules 16 1024 2048` measured
//! **15 875 steps/event** (this gate's re-run at the shipped tree: 20 476 steps/event, 327 µs/event,
//! 16 384 carriers for one event). No cap named that, so no caller could bound it.
//!
//! Seven claims, each with an arm that can fail:
//!
//! 1. **the fan-out is measured where it happens** — `Report::commit_fanout_max` (the widest route
//!    bucket one event folded into, for one rule) and `commit_fanout_work_max` (the same summed
//!    across the policy for one event), published by `Monitor::commit` around the fold loop.
//! 2. **the bound is the rule's own key cap** — `Report::commit_fanout_ceiling`, derived at load as
//!    `Σ over partitioned rules of PartitionPlan::key_cap` plus one carrier per unpartitioned rule.
//!    The arms assert `measured <= declared` in every shape, including one where keys are refused
//!    for being over cap.
//! 3. **the ladder is linear and inside a constant times the cap** — fan-out at 1x, 10x, 100x of
//!    the key cap, with the stated constant `STEPS_PER_CARRIER = 2`
//!    (`partition::COMMIT_FOLD_STEP_BOUND_PER_NODE` x one node of this fixture's tail).
//! 4. **the control proves it is routing, not the store** — the same fixture feeding *every*
//!    coordinate folds one carrier per event with the same 100 keys bound.
//! 5. **rules multiply it and the published ceiling says so** — hand-derived arithmetic, not the
//!    loader's formula re-read back.
//! 6. **over the per-event budget the load is refused, typed, and the rewrite is arithmetic** —
//!    `RefusalKind::CommitFanout`, naming the product, the dominating rule, and the
//!    `max_keys_per_rule = N` that fits (the arm parses N and checks it).
//! 7. **the budget moves no verdict, and a refused policy reaches no decision** — the load-time
//!    ceiling is the only enforcement point: the plans, routes and caps are frozen at load, so there
//!    is no decide-time path where a second answer could appear.
//!
//! Mutation controls, both run:
//!
//! * `fault-feed-fanout-unbound` — the finding in its original form: the per-event bound stops being
//!   derived, published, carried or enforced (`commit_fanout_ceiling` /
//!   `commit_steps_ceiling_per_event` / `commit_fanout_keyed_rules` read 0, the budget becomes
//!   `usize::MAX`, and `CommitFanout` never fires) while the fan-out itself is untouched: the same
//!   events fold into the same buckets. **7 of 8 arms red.** The one that stays green is
//!   `the_fan_out_ladder_1x_10x_100x_stays_inside_a_constant_times_the_key_cap`, and that is the
//!   honest shape of the mutation: that arm grades the engine against a constant the *test* states,
//!   never against the engine's own ledger — which is why the gate carries it, and why the finding
//!   survived every arm that only watched the answer.
//! * `fault-feed-fanout-underbound` — the more instructive shape: a bound IS derived, published and
//!   enforced, but written as if every rule routed exactly (one carrier per event instead of the
//!   rule's key cap). **6 of 8 arms red** — every one that compares a measurement to the published
//!   bound, e.g. `the_measured_fan_out_never_exceeds_the_declared_ceiling` ("measured per-event
//!   fan-out 100 over the declared ceiling 1") and `the_control_that_feeds_every_coordinate_folds_one_carrier`
//!   ("both fixtures declare the same ceiling"). The adversarial 16-rule shape loads under it, because
//!   the arithmetic never multiplied. `one_accepted_event_folds_every_bound_key_sharing_the_feed_value`
//!   and the ladder arm stay green — both read the measurement only, and the measurement never moved.
//!
//! Run: `cargo test --release --test fault_feed_fanout`
//! Red demos: `cargo test --release --features fault-feed-fanout-unbound --test fault_feed_fanout`
//! and `--features fault-feed-fanout-underbound`.

use jtl0::admit::{load, Caps, Mode, Policy, RefusalKind, Rule};
use jtl0::eval::{Monitor, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, Value};

/// The fixture's key cap. Every arm states its fan-out as a multiple of this.
const CAP: usize = 100;
/// The fan-out ladder the gate is required to price: 1x, 10x, 100x of the key cap.
const LADDER: [usize; 3] = [1, 10, 100];
/// Events committed after the keys are bound — the phase the fan-out is measured in.
const EVENTS: usize = 200;
/// The stated constant: steps one accepted event may charge per carrier in its bucket, for this
/// fixture's tail (`past(1, 8, guard)` = one node x `COMMIT_FOLD_STEP_BOUND_PER_NODE`).
const STEPS_PER_CARRIER: u64 = 2;
/// The per-event overhead the load adds to every rule's term
/// (`partition::COMMIT_EVENT_STEP_BOUND`).
const EVENT_OVERHEAD: u64 = 4;

fn schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind(
        "ev",
        &[("a", Sort::Int), ("b", Sort::Int), ("n", Sort::Int)],
    )
    .expect("panic-ok: the fixture kind is legal");
    s
}

fn ev(a: i64, b: i64, n: i64) -> Event {
    Event::new(0, vec![Value::Int(a), Value::Int(b), Value::Int(n)])
}

/// `rules` keyed rules, each `partition by a, b`, fed by `feed` — `["a"]` is the subset that makes
/// one event fan out, `["a", "b"]` the exact-routing control.
fn policy(feed: &[&str], rules: usize) -> Policy {
    let mut p = Policy::new(schema());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    for r in 0..rules {
        p.add_rule(
            Rule::new(&format!("r{r}"), Mode::Forbid, pattern::past(1, 8, hot))
                .on_kind(0)
                .partitioned(&["a", "b"], feed),
        );
    }
    p
}

fn horizon(keys: usize) -> usize {
    keys + EVENTS + 8
}

/// The posture every arm shares. `budget` is the only ceiling under test; the state caps are lifted
/// so a keyed rule at `keys` resident carriers is admitted (the same arithmetic the `fanout` probe
/// arm uses), and the directory / scan tiers stay disarmed.
fn caps(rules: usize, keys: usize, budget: usize) -> Caps {
    let h = horizon(keys);
    Caps {
        max_rules: rules + 1,
        max_keys_per_rule: keys,
        max_horizon: h,
        max_field_pool_bytes: h * 8 * core::mem::size_of::<Value>(),
        max_state_bytes_per_rule: keys * 256,
        max_state_bytes_total: rules * keys * 256,
        max_key_state_bytes_per_rule: 0,
        max_key_state_bytes_per_timed_rule: 0,
        max_fallback_scan_bytes_per_rule: 0,
        max_commit_steps_per_event: budget,
        ..Caps::default()
    }
}

/// Hand-derived per-event step bound for `rules` keyed rules at cap `keys`, written out from the
/// fixture's own shape (one node in the tail) rather than read back from the loader.
fn derived_steps(rules: usize, keys: usize) -> usize {
    rules * (keys * STEPS_PER_CARRIER as usize + EVENT_OVERHEAD as usize)
}

/// Seed `keys` bound keys (all sharing `a = 1`), then commit `EVENTS` events that feed that value.
/// Returns the run report plus what the table held.
fn run(feed: &[&str], rules: usize, keys: usize, budget: usize) -> (Report, usize, usize) {
    let p = policy(feed, rules);
    let c = caps(rules, keys, budget);
    let out = load(&p, &c, horizon(keys));
    assert!(out.accepted(), "the fixture must load: {:?}", out.refusals);
    let l = out.loaded;
    let sch = schema();
    let mut st = Store::with_pool(horizon(keys), 64, horizon(keys) * 8 * core::mem::size_of::<Value>());
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    // Ask **every** rule about the seeded events: a key becomes resident in a rule's table only
    // through that rule's own path, so seeding r0 alone would leave the other tables empty and make
    // the multiplication arm vacuous.
    for i in 0..keys {
        st.append(&sch, &ev(1, i as i64, 1))
            .expect("panic-ok: the fixture ingests inside its declared horizon");
        for r in 0..rules {
            mon.decide(&l, &st, &format!("r{r}"), &ev(1, i as i64, 1), 4096, &mut rep);
        }
    }
    let bound = mon.keys_live();
    let over = mon.keys_over_cap() as usize;
    for i in 0..EVENTS {
        st.append(&sch, &ev(1, i as i64, 1))
            .expect("panic-ok: the fixture ingests inside its declared horizon");
        mon.commit(&l, &st, &mut rep);
    }
    println!(
        "FF feed={feed:?} rules={rules} cap={keys} bound={bound} over_cap={over} | \
         fanout_max={} fanout_work={} ceiling={} | steps/event max={} avg={:.2} \
         derived={} fold_max={} us/event={:.3}",
        rep.commit_fanout_max,
        rep.commit_fanout_work_max,
        rep.commit_fanout_ceiling,
        rep.commit_steps_per_event_max,
        rep.commit_steps as f64 / EVENTS as f64,
        rep.commit_steps_ceiling_per_event,
        rep.commit_fold_charge_max,
        // no stopwatch in the suite arms beyond this line: the ladder's µs live in the probe arm
        0.0,
    );
    (rep, bound, over)
}

// --------------------------------------------------------------------------- arms

/// 1. one accepted event folds into every bound key sharing the fed value, and that width is the
/// published number.
#[test]
fn one_accepted_event_folds_every_bound_key_sharing_the_feed_value() {
    let (rep, bound, _over) = run(&["a"], 1, CAP, usize::MAX);
    assert_eq!(bound, CAP, "the fixture bound the wrong number of keys");
    assert_eq!(
        rep.commit_fanout_max as usize, CAP,
        "the widest bucket one event folded into is not the key cap: {} carriers measured, {CAP} \
         bound keys sharing the fed value — the fan-out is what this gate prices",
        rep.commit_fanout_max
    );
    assert_eq!(
        rep.commit_fanout_work_max as usize, CAP,
        "one keyed rule: the policy-wide per-event fan-out must equal its own bucket"
    );
    assert_eq!(
        rep.commit_fanout_keyed_rules, 1,
        "the load did not count the keyed rule that produced the fan-out"
    );
}

/// 2. the ladder at 1x / 10x / 100x of the key cap: linear in carriers, and every rung inside
/// `STEPS_PER_CARRIER x cap + EVENT_OVERHEAD` — the bound the load publishes, checked against the
/// measurement rather than asserted.
#[test]
fn the_fan_out_ladder_1x_10x_100x_stays_inside_a_constant_times_the_key_cap() {
    let mut prev = 0u64;
    for &f in &LADDER {
        let (rep, bound, _) = run(&["a"], 1, f, usize::MAX);
        assert_eq!(bound, f, "rung {f} did not bind {f} keys");
        assert_eq!(
            rep.commit_fanout_max as usize,
            f,
            "rung {f}: measured fan-out {} != {f} carriers",
            rep.commit_fanout_max
        );
        // The bound, stated as arithmetic the arm does itself.
        let bound_steps = f as u64 * STEPS_PER_CARRIER + EVENT_OVERHEAD;
        assert!(
            rep.commit_steps_per_event_max <= bound_steps,
            "rung {f}: one event charged {} steps against the stated bound {bound_steps} \
             (= {f} carriers x {STEPS_PER_CARRIER} + {EVENT_OVERHEAD})",
            rep.commit_steps_per_event_max
        );
        // Linearity: one fold-charged step per carrier, so the ladder must step with the rung.
        assert_eq!(
            rep.commit_steps_per_event_max, f as u64,
            "rung {f}: the worst event charged {} steps, expected one fold per carrier",
            rep.commit_steps_per_event_max
        );
        assert!(
            rep.commit_steps_per_event_max > prev,
            "the ladder is not a ladder: rung {f} charged {} steps, no more than the rung before",
            rep.commit_steps_per_event_max
        );
        prev = rep.commit_steps_per_event_max;
    }
}

/// 3. the control: feed every coordinate and the same 100 bound keys cost one carrier per event.
/// This is what makes arm 1 a measurement of routing rather than of the store.
#[test]
fn the_control_that_feeds_every_coordinate_folds_one_carrier() {
    let (rep, bound, _) = run(&["a", "b"], 1, CAP, usize::MAX);
    assert_eq!(
        bound, CAP,
        "the control must bind the same key population as the arm it controls"
    );
    assert_eq!(
        rep.commit_fanout_max as usize,
        1,
        "exact routing folded into {} carriers: an event whose feed tuple IS its route has a \
         bucket of one key, and that is the difference this gate is about",
        rep.commit_fanout_max
    );
    assert_eq!(rep.commit_fanout_work_max as usize, 1);
    assert_eq!(rep.commit_steps_per_event_max, 1);
    // Both fixtures declare the same ceiling — the cap is the bound whether or not the policy
    // reaches it, which is what makes it a bound and not a measurement.
    assert_eq!(rep.commit_fanout_ceiling as usize, CAP);
}

/// 4. rules multiply the per-event work, and the published ceiling is that product. Hand-derived
/// arithmetic, so the loader cannot be grading its own formula.
#[test]
fn rules_multiply_the_fan_out_and_the_published_ceiling_says_so() {
    const RULES: usize = 4;
    const KEYS: usize = 25;
    let (rep, bound, _) = run(&["a"], RULES, KEYS, usize::MAX);
    // `keys_live` is summed across tables: {RULES} tables x {KEYS} carriers each.
    assert_eq!(bound, RULES * KEYS, "the rules did not each bind their own {KEYS} keys");
    assert_eq!(
        rep.commit_fanout_ceiling as usize,
        RULES * KEYS,
        "the declared per-event fan-out bound is not `rules x key_cap`: {} published, {} expected",
        rep.commit_fanout_ceiling,
        RULES * KEYS
    );
    assert_eq!(
        rep.commit_fanout_work_max as usize,
        RULES * KEYS,
        "one event did not touch every keyed rule's bucket: measured {}, declared {}",
        rep.commit_fanout_work_max,
        RULES * KEYS
    );
    assert_eq!(
        rep.commit_steps_ceiling_per_event as usize,
        derived_steps(RULES, KEYS),
        "the declared step bound is not the hand arithmetic: {} published, {} expected \
         ({} rules x ({} carriers x {STEPS_PER_CARRIER} + {EVENT_OVERHEAD}))",
        rep.commit_steps_ceiling_per_event,
        derived_steps(RULES, KEYS),
        RULES,
        KEYS
    );
    // The adversarial multiplication, at suite scale: the average is the product, not the per-rule cap.
    let per_event = rep.commit_steps as f64 / EVENTS as f64;
    assert!(
        per_event > (RULES * KEYS) as f64 * 0.9,
        "the run averaged {per_event} commit steps/event for {RULES} keyed rules x {KEYS} carriers \
         — the multiplication the single-rule figure hides"
    );
}

/// 5. the measured fan-out never exceeds the declared ceiling, in every shape — including one where
/// keys are refused for being over cap, which is the mechanism that makes the cap the bound.
#[test]
fn the_measured_fan_out_never_exceeds_the_declared_ceiling() {
    for (feed, rules, keys) in [(&["a"][..], 1usize, CAP), (&["a"][..], 4, 25), (&["a", "b"][..], 1, CAP)] {
        let (rep, bound, over) = run(feed, rules, keys, usize::MAX);
        assert!(
            rep.commit_fanout_work_max <= rep.commit_fanout_ceiling,
            "measured per-event fan-out {} over the declared ceiling {} (feed {feed:?}, {rules} \
             rules, cap {keys}, {bound} keys bound, {over} refused)",
            rep.commit_fanout_work_max,
            rep.commit_fanout_ceiling
        );
        assert!(
            rep.commit_fanout_max <= rep.commit_fanout_ceiling,
            "one event folded into {} carriers against a declared ceiling of {}",
            rep.commit_fanout_max,
            rep.commit_fanout_ceiling
        );
    }
    // The cap is the bound even when keys are refused: 10 distinct keys under a cap of 4 cannot
    // widen a bucket past 4, because a refused key is never in a bucket.
    let (rep, bound, over) = run_over_cap();
    assert_eq!(bound, 4, "{bound} keys resident under a cap of 4");
    assert!(
        over > 0,
        "the over-cap fixture refused nothing, so it proves nothing about the cap"
    );
    assert!(
        rep.commit_fanout_max <= 4,
        "a bucket held {} carriers under a key cap of 4 — the cap stopped bounding the fan-out",
        rep.commit_fanout_max
    );
    assert!(
        rep.commit_fanout_work_max <= rep.commit_fanout_ceiling,
        "over-cap keys widened the measured fan-out past the declared ceiling: {} vs {}",
        rep.commit_fanout_work_max,
        rep.commit_fanout_ceiling
    );
}

/// 5b. the shape arm 5 refuses to let go of: more distinct keys than the cap holds.
fn run_over_cap() -> (Report, usize, usize) {
    let rules = 1usize;
    let keys = 4usize; // the cap
    let asked = 10usize; // distinct keys asked for, more than the cap holds
    let p = policy(&["a"], rules);
    let c = Caps {
        max_keys_per_rule: keys,
        ..caps(rules, asked, usize::MAX)
    };
    let out = load(&p, &c, horizon(asked));
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let sch = schema();
    let mut st = Store::with_pool(horizon(10), 64, horizon(10) * 8 * core::mem::size_of::<Value>());
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    for i in 0..asked {
        st.append(&sch, &ev(1, i as i64, 1))
            .expect("panic-ok: inside the declared horizon");
        mon.decide(&l, &st, "r0", &ev(1, i as i64, 1), 4096, &mut rep);
    }
    let bound = mon.keys_live();
    let over = mon.keys_over_cap() as usize;
    for i in 0..EVENTS {
        st.append(&sch, &ev(1, i as i64, 1))
            .expect("panic-ok: inside the declared horizon");
        mon.commit(&l, &st, &mut rep);
    }
    println!(
        "FF over-cap cap=4 asked=10 bound={bound} over={over} fanout_max={} ceiling={}",
        rep.commit_fanout_max, rep.commit_fanout_ceiling
    );
    (rep, bound, over)
}

/// 6. over the per-event budget the load is refused with a type, and the rewrite it offers is
/// arithmetic the arm checks.
#[test]
fn over_the_per_event_budget_the_load_is_refused_and_names_the_product() {
    let derived = derived_steps(1, CAP);
    let p = policy(&["a"], 1);
    let out = load(&p, &caps(1, CAP, derived - 1), horizon(CAP));
    assert!(!out.accepted(), "a budget of {} should refuse a policy that declares {derived}", derived - 1);
    let r = out
        .refusals
        .iter()
        .find(|r| r.kind == RefusalKind::CommitFanout)
        .expect("the refusal for this ceiling is CommitFanout");
    assert!(
        r.measured.contains(&format!("{derived}")),
        "the refusal does not name the derived per-event bound {derived}: {}",
        r.measured
    );
    assert!(
        r.measured.contains(&format!("{CAP} carriers")),
        "the refusal does not name the fan-out product (key cap x rules): {}",
        r.measured
    );
    assert!(
        r.cap.contains("max_commit_steps_per_event"),
        "the refusal does not name the ceiling it tripped: {}",
        r.cap
    );
    // The rewrite: the cap that fits the remaining room. Parsed out of the prose and re-derived.
    let fits = out
        .refusals
        .iter()
        .find_map(|r| {
            r.candidate_rewrites.iter().find_map(|w| {
                w.strip_prefix("max_keys_per_rule = ")
                    .and_then(|t| t.split_whitespace().next()?.parse::<usize>().ok())
                    .map(|n| (n, w.clone()))
            })
        })
        .expect("the refusal offers a `max_keys_per_rule = N` rewrite");
    let expected = (derived - 1 - EVENT_OVERHEAD as usize) / STEPS_PER_CARRIER as usize;
    assert_eq!(
        fits.0, expected,
        "the offered cap does not fit the arithmetic: rewrite says {}, room says {} \
         (({} - {EVENT_OVERHEAD}) / {STEPS_PER_CARRIER}); rewrite text: {:?}",
        fits.0,
        expected,
        derived - 1,
        fits.1
    );
    // And the rewrite is not advisory: loading with the cap the refusal names is accepted.
    let fit_caps = Caps {
        max_keys_per_rule: fits.0,
        ..caps(1, fits.0, derived - 1)
    };
    let retry = load(&policy(&["a"], 1), &fit_caps, horizon(fits.0));
    assert!(
        retry.accepted(),
        "the refusal's own rewrite does not get the policy admitted: {:?}",
        retry.refusals
    );
    // Exactly at the derived bound the load is accepted: the ceiling binds above it, not at it.
    let at = load(&p, &caps(1, CAP, derived), horizon(CAP));
    assert!(at.accepted(), "a budget exactly at the derived bound refused: {:?}", at.refusals);
    assert_eq!(
        at.report.commit_steps_ceiling_per_event as usize,
        derived,
        "the accepted load did not publish the bound it was measured against"
    );
    assert_eq!(
        at.report.max_commit_steps_per_event as usize,
        derived - 0,
        "the published ceiling is not the enforced one"
    );
}

/// 7. the budget is a load-time law: it moves no verdict, and a policy under it reaches no decision.
#[test]
fn the_per_event_budget_moves_no_verdict_and_a_refused_policy_reaches_no_decision() {
    let derived = derived_steps(1, CAP);
    let open = asks(usize::MAX);
    let exact = asks(derived);
    assert_eq!(
        open, exact,
        "the per-event budget changed an answer: open {open:?} vs exactly-at-bound {exact:?}"
    );
    let under = asks(derived - 1);
    assert_eq!(
        under,
        vec!['R'; 4],
        "under the budget the policy still reached a decision: {under:?} (open was {open:?})"
    );
}

/// Ask the same four questions of a policy loaded at `budget`: `D` deny, `A` allow, `U`
/// uncertified, `R` refused at load (no `LoadedPolicy`, so no decision is reachable at all).
fn asks(budget: usize) -> Vec<char> {
    let out = load(&policy(&["a"], 1), &caps(1, CAP, budget), horizon(CAP));
    if !out.accepted() {
        return vec!['R'; 4];
    }
    let l = out.loaded;
    let sch = schema();
    let mut st = Store::with_pool(horizon(CAP), 64, horizon(CAP) * 8 * core::mem::size_of::<Value>());
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    for i in 0..CAP {
        st.append(&sch, &ev(1, i as i64, 1))
            .expect("panic-ok: inside the declared horizon");
    }
    mon.commit(&l, &st, &mut rep);
    [ev(1, 0, 1), ev(1, 0, 2), ev(2, 0, 1), ev(1, 999, 1)]
        .iter()
        .map(|c| {
            let v = mon.decide(&l, &st, "r0", c, 4096, &mut rep);
            match v {
                Verdict::Deny(_) => 'D',
                Verdict::Allow => 'A',
                Verdict::Uncertified(_) => 'U',
            }
        })
        .collect()
}

/// 8. the per-fold constant the declared ceiling multiplies by is measured, not assumed: the bound
/// must be above what the engine actually charges, and the arm prints how far above.
#[test]
fn the_fold_charge_the_ceiling_multiplies_is_measured_not_assumed() {
    let (rep, _, _) = run(&["a"], 1, CAP, usize::MAX);
    // One node in this fixture's tail: the arm says it out loud so the derivation cannot rot.
    let nodes = pattern::node_count(&pattern::past(1, 8, 0));
    let fold_bound = nodes * jtl0::partition::COMMIT_FOLD_STEP_BOUND_PER_NODE;
    assert_eq!(nodes, 1, "the fixture's tail is no longer one node; the STEPS_PER_CARRIER constant in this gate and the derived ceilings in `admit::DEFAULT_MAX_COMMIT_STEPS_PER_EVENT` have to be re-derived");
    assert!(
        rep.commit_fold_charge_max <= fold_bound as u64,
        "a single fold charged {} steps against the declared bound {} for a {}-node tail — the \
         per-fold constant the ceiling multiplies is wrong",
        rep.commit_fold_charge_max,
        fold_bound,
        nodes
    );
    println!(
        "FF fold charge: measured {} step(s) against a declared bound of {fold_bound} (loose by \
         {}x); measured worst event {} steps against a derived ceiling of {}",
        rep.commit_fold_charge_max,
        fold_bound as f64 / rep.commit_fold_charge_max.max(1) as f64,
        rep.commit_steps_per_event_max,
        rep.commit_steps_ceiling_per_event
    );
    assert!(
        rep.commit_steps_per_event_max <= rep.commit_steps_ceiling_per_event,
        "the worst measured event charged {} steps, over the declared per-event ceiling {} — the \
         bound the load published is not the bound the engine honours",
        rep.commit_steps_per_event_max,
        rep.commit_steps_ceiling_per_event
    );
}
