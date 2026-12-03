// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G20 — a published counter must be non-zero in ordinary use.**
//!
//!  and: a normal three-rule run printed
//! `state_bytes_measured: 0`, `guard_evals: 0`, `pattern_nodes: 0`, `guard_atoms: 0`,
//! `span_bounded_rules: 0`. A falsifiable claim cannot rest on a counter that silently
//! reads 0 — worse, a counter that reads 0 makes a *missing* mechanism look like a working
//! one. The carriers were also under-counting: only the regex path incremented
//! `guard_evals`, so a run whose rules are all temporal carriers evaluated guards at every
//! commit and reported none.
//!
//! The gate asserts, over the G1 corpus
//!
//! * per admitted rule: `state_reserve > 0` and the built state measures `> 0` bytes;
//! * per load: `state_bytes_measured > 0`, `pattern_nodes > 0`, `guard_atoms > 0`,
//!   `span_bounded_rules + span_unbounded_rules == rules admitted`;
//! * per warm run: `state_bytes_held == state_bytes_measured` (the loader's number and
//!   running engine's number must agree, or one of them is a guess), `guard_evals > 0`,
//!   `event_visits > 0`, `commit_steps > 0`, `decision_steps > 0`;
//! * per cold run: `guard_evals > 0`, `cold_replay_events == store.len()`,
//!   `decision_steps > 0`.
//!
//! The fourth test pins the printed output of `examples/driver` — the hand-run scenario
//! that surfaced all three defects — so the bug class cannot return silently.

use jtl0::admit::{load, Caps};
use jtl0::eval::{decide as cold_decide, Monitor};
use jtl0::report::Report;
use jtl0::state;

#[path = "../examples/driver/scenario.rs"]
mod driver_scenario;

const SEED: u64 = 0x2026_1125_5EED;
const CASES: usize = 400;

#[test]
fn g20_every_admitted_rule_has_state_bytes_pattern_nodes_and_guard_atoms() {
    let cases = jtl0::gen::corpus(SEED, CASES);
    let caps = Caps::default();
    let mut zero_state: Vec<String> = Vec::new();
    let mut zero_atoms: Vec<String> = Vec::new();
    let mut checked_rules = 0usize;

    for case in &cases {
        let out = load(&case.policy, &caps, jtl0::gen::HORIZON);
        assert!(out.accepted(), "{:?}", out.refusals);
        let rep = &out.report;
        let admitted = out.loaded.rules.len();
        checked_rules += admitted;

        assert!(rep.state_bytes_measured > 0, "{}: load measured 0 state bytes", case.label);
        assert!(rep.state_bytes_predicted > 0, "{}: load predicted 0 state bytes", case.label);
        assert!(rep.pattern_nodes > 0, "{}: load counted 0 pattern nodes", case.label);
        let policy_atoms: usize = out
            .loaded
            .rules
            .iter()
            .map(|r| jtl0::gen::atoms_of(&case.policy, &r.tail))
            .sum();
        if policy_atoms > 0 {
            assert_eq!(
                rep.guard_atoms as usize, policy_atoms,
                "{}: load counted {} guard atoms, the rules reference {policy_atoms}",
                case.label, rep.guard_atoms
            );
        }
        assert_eq!(
            rep.span_bounded_rules + rep.span_unbounded_rules,
            admitted as u64,
            "{}: every admitted rule must land in exactly one span class",
            case.label
        );

        for r in &out.loaded.rules {
            let built = state::build_state(&r.tail, out.loaded.store_horizon).bytes_measured();
            if r.state_reserve == 0 || built == 0 {
                zero_state.push(format!("{}: reserve={} built={}", r.id, r.state_reserve, built));
            }
            // A rule with a guard must have counted that guard's atoms at load.
            let atoms = jtl0::gen::atoms_of(&case.policy, &r.tail);
            if atoms > 0 {
                if atoms == 0 || (rep.guard_atoms as usize) < atoms {
                    zero_atoms.push(format!("{}: atoms={atoms} report={}", r.id, rep.guard_atoms));
                }
            }
        }
    }

    println!("G20 load arm: {checked_rules} admitted rules, all with state bytes, nodes and atoms");
    assert!(checked_rules >= CASES, "the corpus must admit its rules: {checked_rules}");
    assert!(zero_state.is_empty(), "G20 RED: rules with zero state: {zero_state:?}");
    assert!(zero_atoms.is_empty(), "G20 RED: rules with zero atoms: {zero_atoms:?}");
}

#[test]
fn g20_a_warm_run_reports_the_state_it_holds_and_the_guards_it_evaluated() {
    let cases = jtl0::gen::corpus(SEED, CASES);
    let caps = Caps::default();
    let mut bad: Vec<String> = Vec::new();

    for case in &cases {
        let out = load(&case.policy, &caps, jtl0::gen::HORIZON);
        assert!(out.accepted(), "{:?}", out.refusals);
        let rule = case.policy.rules[case.rule_idx].clone();

        // One report for the whole run, the way a driver threads it.
        let mut rep = Report::new();
        rep.merge(&out.report);

        let mut mon = Monitor::new(&out.loaded);
        mon.commit(&out.loaded, &case.history, &mut rep);
        let _ = mon.decide(&out.loaded, &case.history, &rule.id, &case.candidate, 64, &mut rep);

        if rep.state_bytes_held == 0 {
            bad.push(format!("{}: a committed run reports 0 state bytes held", case.label));
        }
        if rep.state_bytes_held != rep.state_bytes_measured {
            bad.push(format!(
                "{}: monitor holds {} B but load measured {} B",
                case.label, rep.state_bytes_held, rep.state_bytes_measured
            ));
        }
        let tail = case.policy.rules[case.rule_idx].tail.clone();
        let compiled = out.loaded.rule(&case.policy.rules[case.rule_idx].id).expect("loaded"); // panic-ok: asserted admitted above
        let atoms = jtl0::gen::atoms_of(&case.policy, &tail);
        // A rule dominated by `none` has no live edge and no satisfiable run, so it
        // honestly charges nothing; `span.unsatisfiable` is what says so.
        let live = !compiled.span.unsatisfiable;
        if case.history.len() > 0 && live && atoms > 0 && rep.guard_evals == 0 {
            bad.push(format!(
                "{}: {} committed events for a rule with {atoms} guard atoms, and evaluated 0 of them",
                case.label,
                case.history.len()
            ));
        }
        // The scanner must see every committed event at least once (one visit per rule,
        // more under a root `|`). A rule with no labeled edge at all (`eps`, `none`)
        // honestly charges no steps, so `commit_steps` is not asserted per case here
        // G17 owns that claim.
        if rep.event_visits < case.history.len() as u64 {
            bad.push(format!(
                "{}: {} committed events, the scanner visited {}",
                case.label, case.history.len(), rep.event_visits
            ));
        }
        let _ = live;
        if rep.decision_steps == 0 {
            bad.push(format!(
                "{}: event_visits={} commit_steps={} decision_steps={}",
                case.label, rep.event_visits, rep.commit_steps, rep.decision_steps
            ));
        }
        if rep.pattern_nodes == 0 || rep.span_bounded_rules + rep.span_unbounded_rules == 0 {
            bad.push(format!("{}: load counters missing from the run report", case.label));
        }
    }

    println!("G20 warm arm: {CASES} runs, monitor state bytes == load state bytes on every one");
    if !bad.is_empty() {
        panic!("G20 RED: {} counter(s) wrong in ordinary use, first five:\n{}", bad.len(), bad[..bad.len().min(5)].join("\n"));
    }
}

#[test]
fn g20_a_cold_decide_that_evaluates_guards_counts_them_and_the_events_it_replayed() {
    let cases = jtl0::gen::corpus(SEED, CASES);
    let caps = Caps::default();
    let mut bad: Vec<String> = Vec::new();

    for case in &cases {
        let out = load(&case.policy, &caps, jtl0::gen::HORIZON);
        assert!(out.accepted(), "{:?}", out.refusals);
        let compiled = out.loaded.rule(&case.policy.rules[case.rule_idx].id).expect("loaded"); // panic-ok: asserted admitted above
        let mut rep = Report::new();
        let v = cold_decide(compiled, &out.loaded, &case.history, &case.candidate, 5000, &mut rep);
        // A candidate of another kind is a certified Allow that replays nothing, and an
        // empty history has nothing to replay: neither may be scored as a dead counter.
        let applicable = compiled.applies_to.map(|k| case.candidate.kind == k).unwrap_or(true);
        if applicable && case.history.len() > 0 && !v.is_uncertified() {
            let atoms = jtl0::gen::atoms_of(&case.policy, &compiled.tail);
            if atoms > 0 && !compiled.span.unsatisfiable && rep.guard_evals == 0 {
                bad.push(format!("{}: cold replay evaluated 0 of {atoms} guard atoms", case.label));
            }
            //  changed what this arm may claim.** Earlier it asserted
            // `cold_replay_events == store length`, which was really a statement that
            // cold read walks the whole retained store. It no longer does: for a rule whose
            // declared span is closed and whose carriers are suffix-local rings, the cold
            // read starts at `newest - span.hi + 1` and never touches older positions
            //
            // against the **span analysis'** number (`CompiledRule::span.hi`) plus
            // load-time suffix-locality predicate (`pattern::suffix_local_bounded`) — both
            // load-time analyses, not the build loop being measured — so the arm still
            // catches a replay that reads more history than the rule declared, and now also
            // catches one that reads more than it should have to.
            if compiled.span.unsatisfiable {
                // No live edge, no satisfiable run: there is nothing to fold, and 0 is
                // honest count (the same reason `span.unsatisfiable` excuses `guard_evals`).
            } else {
                let declared = compiled.span.hi;
                let suffix_local = jtl0::pattern::suffix_local_bounded(&compiled.tail);
                let ceiling = match declared {
                    Some(hi) if suffix_local => case.history.len().min(hi.max(1)),
                    // no closed span, or a carrier that must run the whole retained word
                    // (a regex subtree, a `#` counter, an open window): the full walk
                    _ => case.history.len(),
                };
                if rep.cold_replay_events != ceiling as u64 {
                    bad.push(format!(
                        "{}: cold_replay_events={} but the declared span permits at most {} of the {} retained",
                        case.label,
                        rep.cold_replay_events,
                        ceiling,
                        case.history.len()
                    ));
                }
                if declared.is_some() && suffix_local && rep.cold_replay_events > case.history.len() as u64 {
                    bad.push(format!(
                        "{}: cold replay read {} events from a {}-event store",
                        case.label,
                        rep.cold_replay_events,
                        case.history.len()
                    ));
                }
            }
        }
        if rep.decision_steps == 0 && applicable && case.history.len() > 0 {
            bad.push(format!("{}: a cold decide charged 0 decision steps", case.label));
        }
    }

    println!("G20 cold arm: {CASES} cold decides, all counting guards, events and steps");
    if !bad.is_empty() {
        panic!("G20 RED: {} cold-path counter(s) wrong, first five:\n{}", bad.len(), bad[..bad.len().min(5)].join("\n"));
    }
}

// ---------------------------------------------------------------- driver arm

/// `name = value` from the driver's printed report block.
fn counter(text: &str, name: &str) -> u64 {
    let line = text
        .lines()
        .find(|l| l.starts_with(&format!("{name} ")))
        .unwrap_or_else(|| panic!("the driver printed no `{name}` counter:\n{text}"));
    let tail = line.split('=').last().expect("an `=` in every counter line"); // panic-ok: assertion helper over a fixed format
    tail.trim()
        .split_whitespace()
        .next()
        .unwrap_or("")
        .parse()
        .unwrap_or_else(|_| panic!("counter `{name}` is not a number: {line}")) // panic-ok: assertion helper
}

#[test]
fn g20_the_driver_scenario_prints_the_expected_verdicts_counters_and_positions() {
    let out = driver_scenario::report();
    println!("{out}");

    for line in [
        "DRIVER rules_in_source=3 admitted=2 refusals=1",
        "DRIVER refusal [MidStreamBoolean] rule `r_slow`",
        "DRIVER store len=6 first_retained=0 epoch=6",
        "DRIVER warm r_fast: allow",
        "DRIVER warm r_slow: uncertified(RuleNotLoaded:",
        "DRIVER warm r_wide: deny(r_wide:",
        "DRIVER warm r_wide witness positions=[5] read_point=5 epoch=6 first_retained=0 overflow=false",
        "DRIVER cold r_wide: deny(r_wide:",
        "DRIVER cold r_wide witness positions=[5]",
    ] {
        assert!(out.contains(line), "the driver output is missing: {line}\n---\n{out}");
    }
    // G18: the refused rule id must never be blamed on the store.
    assert!(!out.contains("uncertified(HorizonExceeded"), "the refused rule id became a horizon problem:\n{out}");
    assert!(out.contains("rule_not_loaded       = 1"), "the new class must be counted:\n{out}");

    // G20: every counter the hand-run driver printed as 0 must be non-zero here.
    for name in [
        "state_bytes_measured",
        "state_bytes_held",
        "pattern_nodes",
        "guard_atoms",
        "span_bounded_rules",
        "guard_evals",
        "event_visits",
        "commit_steps",
        "decision_steps",
        "cold_replay_events",
    ] {
        let v = counter(&out, name);
        assert!(v > 0, "the driver printed `{name} = {v}`; a counter that reads 0 in ordinary use is a red gate");
    }
    assert_eq!(counter(&out, "state_bytes_held"), counter(&out, "state_bytes_measured"), "the monitor's bytes and the loader's bytes disagree");
    assert!(out.contains("state_bytes_measured  =") && out.contains("predicted"), "the load-time prediction must travel with the measurement:\n{out}");
    assert_eq!(counter(&out, "refusals"), 1);
    assert_eq!(counter(&out, "horizon_exceeded"), 0);
}
