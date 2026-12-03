// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **Verdict monotonicity in budget.** A larger step allowance may turn `Uncertified` into a verdict.
//! It may never turn one definite verdict into the other, and it may never take a verdict away.
//!
//! **The property, and why it is not the convergence gate.** `tests/budget_verdict_convergence` pins that
//! a small budget, **retried**, converges to the large-budget answer. That is a statement about the limit.
//! The statement this gate makes is about the ladder itself — the shape an actual host sees when it raises
//! its own allowance after a refusal:
//!
//! ```text
//! b1 < b2  =>  NOT ( verdict(b1) = deny  and  verdict(b2) = allow )
//!            NOT ( verdict(b1) = allow and  verdict(b2) = deny  )
//!            NOT ( verdict(b1) definite and verdict(b2) = Uncertified )
//! ```
//!
//! The reason those three are the law is that a definite verdict in this engine is a **proof**: a `forbid`
//! `Deny` is a witness set that satisfies the pattern inside the declared span, and an `Allow` is a claim
//! that the window was walked completely and no witness set satisfies it. Both claims are about the store,
//! not about the allowance. Charging more steps cannot un-find a witness, and cannot make a complete walk
//! incomplete. So an inversion is not "two views of the same policy at different fidelity" — one of the two
//! answers is wrong, and the caller has no way to know which, because the larger budget looks like the more
//! careful one. This is the same failure shape as the retention-carry bug fixed earlier: a
//! claim of completeness that the state did not support.
//!
//! **Why the middle line matters as much as the first two.** The naive statement of monotonicity is
//! "`Deny` must not become `Allow`". The reverse inversion is equally a bug: an `Allow` at a small budget
//! means the fold was complete enough to settle, and a `Deny` at a larger budget means the first answer was
//! reached without the whole window. The third line is the one a fixer is most tempted to allow, because it
//! looks conservative — losing an answer is not a safety hole in isolation — but it breaks the caller's
//! contract in the other direction: a host that already acted on a definite verdict watches it vanish when
//! it offers more steps.
//!
//! **Mutation control: `fault-budget-settles-partial`.** At the two cold-replay loops (`eval.rs`, the
//! unpartitioned and the keyed fold), the budget-exhaustion arm returns
//! `Uncertified(BudgetExhausted)` — and nothing else. The mutant replaces that `return` with a `break`: keep
//! the partially folded carrier, evaluate it, and answer. That is the smallest realistic version of the
//! bug the property forbids: the fold ran out of steps, and the code answered as if it had not. It touches
//! only the budget-exhausted route (every other refusal path is untouched), so a gate that stays green under
//! it is not watching that route — and a gate must go red under a fault on the route it claims to watch.
//!
//! Run: `cargo test --release --offline --test fault_budget_monotone_polarity`
//! Red demo: `cargo test --release --offline --features fault-budget-settles-partial --test fault_budget_monotone_polarity`

use jtl0::admit::{load, Caps, LoadedPolicy, Mode, PartitionDecl, Policy};
use jtl0::eval::{decide, Monitor, Verdict};
use jtl0::gen;
use jtl0::report::Report;

const SEED: u64 = 0x2026_1125_5EED; // the G1 / G10 / G20 / G27 / budget-convergence corpus seed
const CASES: usize = 400;
const HORIZON: usize = 512;
const HISTORY: usize = 512;

/// The ladder. The bottom rung (1 step) cannot finish any fold, so it always refuses; the top rung is the
/// reference. Between them the rungs cross the point where the cold fold stops being able to finish, and it
/// is the *order* of the crossings that this gate is about.
const LADDER: [usize; 8] = [1, 8, 64, 256, 1_024, 4_096, 16_384, 1_000_000];

/// The keyed variant of a case: same policy, same rule, partitioned on `n` (declared by every kind in the
/// generated schema, so the key resolves; exact routing, no `fed by`). Copied from the convergence gate on
/// purpose: the two gates must disagree only about the property, never about the fixture.
fn keyed_policy(case: &gen::Case) -> Option<Policy> {
    if case.policy.rules[case.rule_idx].applies_to.is_none() {
        return None; // a partitioned rule must name its candidate kind (admit::PartitionScope)
    }
    let mut p = case.policy.clone();
    let r = &mut p.rules[case.rule_idx];
    r.partition = Some(PartitionDecl { keys: vec!["n".to_string()], feeds: Vec::new() });
    Some(p)
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
enum Class {
    Allow,
    Deny,
    Uncert,
}

fn class(v: &Verdict) -> Class {
    match v {
        Verdict::Allow => Class::Allow,
        Verdict::Deny(_) => Class::Deny,
        Verdict::Uncertified(_) => Class::Uncert,
    }
}

fn show(v: &Verdict) -> String {
    match v {
        Verdict::Allow => "allow".to_string(),
        Verdict::Deny(_) => "deny".to_string(),
        Verdict::Uncertified(u) => format!("uncert({:?})", u.why),
    }
}

/// The labelled cap raise the convergence gate uses, for the same reason: the wide corpus keeps the
/// generator's rule shapes but widens the store horizon, and an unbounded-span regex subtree reserves
/// `horizon` witness slots x 4 B per subtree (`state::reserve_state_bytes`, G3's arithmetic); the keyed arm
/// multiplies that by `key_cap`. Memory caps, nowhere in a verdict, and every case still has to load.
fn wide_caps() -> Caps {
    Caps { max_state_bytes_per_rule: 65_536, max_state_bytes_total: 4_194_304, ..Caps::default() }
}
fn keyed_caps() -> Caps {
    Caps { max_state_bytes_per_rule: 131_072, max_state_bytes_total: 4_194_304, ..Caps::default() }
}

/// What one ladder walk produced.
#[derive(Debug, Default)]
struct Walk {
    /// earlier definite, later definite and different — the inversion class, both directions in one count
    inversions: usize,
    /// earlier definite, later `Uncertified` — a bigger allowance taking an answer away
    certainty_loss: usize,
    /// at least one rung refused and a later rung answered: the rung where the law becomes non-vacuous
    regained: usize,
    /// rungs spent in the `Uncertified` region
    refused_rungs: usize,
    classes: Vec<Class>,
    texts: Vec<String>,
    /// definite verdicts observed on the way up, for the vacuity tallies
    saw_definite_deny: bool,
    saw_definite_allow: bool,
}

/// Walk the ladder on a **fresh monitor per rung**: each rung answers the question from scratch, so the
/// verdict is a pure function of the allowance. `shared` instead drives one monitor up the ladder, which is
/// what a host that raises its own budget after a refusal actually does.
fn walk(loaded: &LoadedPolicy, rule_id: &str, case: &gen::Case, shared: bool) -> Walk {
    let mut w = Walk::default();
    let mut shared_mon = Monitor::new(loaded);
    let mut shared_rep = Report::new();
    for (i, &budget) in LADDER.iter().enumerate() {
        let v = if shared {
            shared_mon.decide(loaded, &case.history, rule_id, &case.candidate, budget, &mut shared_rep)
        } else {
            let mut mon = Monitor::new(loaded);
            let mut rep = Report::new();
            mon.decide(loaded, &case.history, rule_id, &case.candidate, budget, &mut rep)
        };
        let c = class(&v);
        w.texts.push(format!("b{budget}={}", show(&v)));
        w.classes.push(c);
        match c {
            Class::Deny => w.saw_definite_deny = true,
            Class::Allow => w.saw_definite_allow = true,
            Class::Uncert => w.refused_rungs += 1,
        }
        // The law, applied to every earlier rung against every later rung (not just neighbours): a
        // neighbour-only check can be satisfied by a rung that flips back on the way up, and the pair that
        // matters to a host is "the answer I acted on" vs "the answer I got after paying more".
        for j in 0..i {
            let a = w.classes[j];
            if a == c {
                continue;
            }
            match (a, c) {
                (Class::Allow, Class::Deny) | (Class::Deny, Class::Allow) => w.inversions += 1,
                (Class::Allow, Class::Uncert) | (Class::Deny, Class::Uncert) => w.certainty_loss += 1,
                (Class::Uncert, Class::Allow) | (Class::Uncert, Class::Deny) => w.regained += 1,
                _ => {}
            }
        }
    }
    w
}

struct Tallies {
    inversions: usize,
    certainty_loss: usize,
    regained: usize,
    arms: usize,
    keyed_arms: usize,
    keyed_skips: usize,
    deny_arms: usize,
    allow_arms: usize,
    require_cases: usize,
    forbid_cases: usize,
    ladder_bit_arms: usize,
    first: Vec<String>,
}

impl Tallies {
    fn new() -> Self {
        Tallies {
            inversions: 0, certainty_loss: 0, regained: 0, arms: 0, keyed_arms: 0, keyed_skips: 0,
            deny_arms: 0, allow_arms: 0, require_cases: 0, forbid_cases: 0, ladder_bit_arms: 0, first: Vec::new(),
        }
    }
    fn absorb(&mut self, label: &str, w: &Walk) {
        self.arms += 1;
        self.inversions += w.inversions;
        self.certainty_loss += w.certainty_loss;
        self.regained += w.regained;
        if w.regained > 0 {
            self.ladder_bit_arms += 1;
        }
        if *w.classes.last().unwrap() == Class::Deny {
            self.deny_arms += 1;
        }
        if *w.classes.last().unwrap() == Class::Allow {
            self.allow_arms += 1;
        }
        if (w.inversions > 0 || w.certainty_loss > 0) && self.first.len() < 8 {
            self.first.push(format!("{label}: {}", w.texts.join(" ")));
        }
    }
}

/// The property over the shared corpus, one rung-per-rung ladder, fresh monitor per rung, both the
/// unpartitioned and the keyed route of every case.
#[test]
fn a_larger_budget_never_flips_or_withdraws_a_verdict_across_the_corpus() {
    let cases = gen::corpus_wide(SEED, CASES, HORIZON, HISTORY);
    assert_eq!(cases.len(), CASES);
    let mut t = Tallies::new();

    for case in &cases {
        match case.policy.rules[case.rule_idx].mode {
            Mode::Require => t.require_cases += 1,
            Mode::Forbid => t.forbid_cases += 1,
        }
        let rule_id = case.policy.rules[case.rule_idx].id.clone();

        let out = load(&case.policy, &wide_caps(), HORIZON);
        assert!(out.accepted(), "{}: the corpus policy must load: {:?}", case.label, out.refusals);
        let loaded = out.loaded;
        t.absorb(&format!("{} plain", case.label), &walk(&loaded, &rule_id, case, false));

        if let Some(kp) = keyed_policy(case) {
            let out = load(&kp, &keyed_caps(), HORIZON);
            assert!(out.accepted(), "{}: the keyed variant must load: {:?}", case.label, out.refusals);
            t.keyed_arms += 1;
            t.absorb(&format!("{} keyed", case.label), &walk(&out.loaded, &rule_id, case, false));
        } else {
            t.keyed_skips += 1;
        }
    }

    println!(
        "G-budget-mono fresh: arms={} keyed={} keyed_skips={} inversions={} certainty_loss={} regained_rungs={} \
         ladder_bit_arms={} deny_top={} allow_top={} require={} forbid={}",
        t.arms, t.keyed_arms, t.keyed_skips, t.inversions, t.certainty_loss, t.regained, t.ladder_bit_arms,
        t.deny_arms, t.allow_arms, t.require_cases, t.forbid_cases,
    );
    for line in &t.first {
        println!("G-budget-mono violation: {line}");
    }
    assert_eq!(t.inversions, 0, "a bigger allowance turned one definite verdict into the other: {} arms, first: {}",
        t.inversions, t.first.join(" | "));
    assert_eq!(t.certainty_loss, 0, "a bigger allowance withdrew a verdict the smaller budget had proven: {} rungs",
        t.certainty_loss);
}

/// The host pattern: one monitor, the allowance raised after each refusal. The answer a host already holds
/// must survive the raise.
#[test]
fn raising_the_allowance_on_one_monitor_never_changes_an_answer() {
    let cases = gen::corpus_wide(SEED, CASES, HORIZON, HISTORY);
    let mut t = Tallies::new();
    for case in &cases {
        let rule_id = case.policy.rules[case.rule_idx].id.clone();
        let out = load(&case.policy, &wide_caps(), HORIZON);
        assert!(out.accepted(), "panic-ok: corpus invariant, pinned in the arm above: {:?}", out.refusals);
        t.absorb(&format!("{} plain/shared", case.label), &walk(&out.loaded, &rule_id, case, true));

        if let Some(kp) = keyed_policy(case) {
            let out = load(&kp, &keyed_caps(), HORIZON);
            assert!(out.accepted(), "panic-ok: corpus invariant, pinned in the arm above: {:?}", out.refusals);
            t.keyed_arms += 1;
            t.absorb(&format!("{} keyed/shared", case.label), &walk(&out.loaded, &rule_id, case, true));
        }
    }
    println!(
        "G-budget-mono shared: arms={} inversions={} certainty_loss={} regained_rungs={} ladder_bit_arms={}",
        t.arms, t.inversions, t.certainty_loss, t.regained, t.ladder_bit_arms
    );
    for line in &t.first {
        println!("G-budget-mono violation: {line}");
    }
    assert_eq!(t.inversions, 0, "raising the budget on a warm monitor flipped an answer: {}", t.first.join(" | "));
    assert_eq!(t.certainty_loss, 0, "raising the budget on a warm monitor withdrew an answer");
}

/// The vacuity guard, as its own arm: the ladder has to bite, and the corpus has to contain both
/// polarities. If this reddens, the two arms above are comparing `Uncertified` with `Uncertified` and the
/// property is untested, not satisfied.
#[test]
fn the_ladder_actually_truncates_and_both_polarities_appear() {
    let cases = gen::corpus_wide(SEED, CASES, HORIZON, HISTORY);
    let mut t = Tallies::new();
    for case in &cases {
        let rule_id = case.policy.rules[case.rule_idx].id.clone();
        let out = load(&case.policy, &wide_caps(), HORIZON);
        assert!(out.accepted(), "panic-ok: corpus invariant: {:?}", out.refusals);
        t.absorb(&format!("{} plain", case.label), &walk(&out.loaded, &rule_id, case, false));
    }
    println!(
        "G-budget-mono vacuity: arms={} arms_where_the_ladder_bit={} total_regained_rungs={} top_deny={} top_allow={}",
        t.arms, t.ladder_bit_arms, t.regained, t.deny_arms, t.allow_arms
    );
    assert!(t.ladder_bit_arms > 0, "no arm on this corpus was refused at a small budget and answered at a \
                                     larger one: the monotonicity arms are vacuous");
    assert!(t.regained >= 100, "the ladder bit in only {} rungs across {} arms; that is not a ladder",
        t.regained, t.arms);
    assert!(t.deny_arms > 0 && t.allow_arms > 0, "the corpus must contain both definite polarities at the \
                                                  top rung, or one half of the inversion class is untested \
                                                  (deny={} allow={})", t.deny_arms, t.allow_arms);
}

/// Monotonicity on the **cold** route, and agreement with the warm route wherever both answer. The cold
/// `decide` is a second, independent implementation of the same question (G1 pins the two agree at a large
/// allowance); this arm asks whether each route stays honest with itself as the allowance moves, and whether
/// they ever disagree **about a verdict** rather than about certainty.
///
/// What it deliberately does **not** assert: that the two routes have the same *capability* at the same
/// declared number. They do not, and the tally says so (`cold_answered_warm_refused` /
/// `warm_answered_cold_refused`). The cold replay loop charges one step per replayed event; the monitor
/// path charges for the carrier walk, the settle and the guard programs on top. Same knob, different unit —
/// the cap-model question of which unit each knob counts in. What *is*
/// a hole is a route answering definitely at a rung with a verdict its own top rung contradicts, or the two
/// routes giving different definite verdicts at the same rung; both are asserted at zero.
#[test]
fn the_cold_route_is_monotone_in_budget_and_agrees_with_the_warm_route_where_both_answer() {
    let cases = gen::corpus_wide(SEED, CASES, HORIZON, HISTORY);
    let mut cold_wrong = 0usize;
    let mut polarity_disagreements = 0usize;
    let mut compared = 0usize;
    let mut cold_answered_warm_refused = 0usize;
    let mut warm_answered_cold_refused = 0usize;
    let mut first: Vec<String> = Vec::new();
    for case in cases.iter().take(120) {
        let rule_id = case.policy.rules[case.rule_idx].id.clone();
        let out = load(&case.policy, &wide_caps(), HORIZON);
        assert!(out.accepted(), "panic-ok: corpus invariant: {:?}", out.refusals);
        let loaded = out.loaded;
        let compiled = loaded.rule(&rule_id).expect("panic-ok: rule id survives load, pinned by G1");

        // The cold route's own reference: the same route, top of the ladder.
        let mut top_rep = Report::new();
        let top = decide(compiled, &loaded, &case.history, &case.candidate, *LADDER.last().unwrap(), &mut top_rep);
        let top_class = class(&top);
        assert_ne!(top_class, Class::Uncert, "panic-ok: the top rung must settle, or the cold reference for
            {} is a shrug", case.label);

        for &budget in &LADDER {
            let mut cold_rep = Report::new();
            let cold = decide(compiled, &loaded, &case.history, &case.candidate, budget, &mut cold_rep);
            let mut mon = Monitor::new(&loaded);
            let mut rep = Report::new();
            let warm = mon.decide(&loaded, &case.history, &rule_id, &case.candidate, budget, &mut rep);
            compared += 1;
            let (cc, wc) = (class(&cold), class(&warm));
            match (cc, wc) {
                (Class::Uncert, Class::Uncert) => {}
                // (cold, warm): the cold replay route settling where the monitor's first call, which has a
                // carrier to build, ran out — and the mirror case. Not a law: a capability asymmetry,
                // counted so it is visible rather than averaged away.
                (Class::Uncert, Class::Allow) | (Class::Uncert, Class::Deny) => warm_answered_cold_refused += 1,
                (Class::Allow, Class::Uncert) | (Class::Deny, Class::Uncert) => cold_answered_warm_refused += 1,
                (a, b) if a != b => polarity_disagreements += 1,
                _ => {}
            }
            // The safety halves. A definite cold answer at any rung must be the cold route's own answer at
            // the top rung; and where both routes answer, they must answer the same way.
            if cc != Class::Uncert && cc != top_class {
                cold_wrong += 1;
                if first.len() < 6 {
                    first.push(format!("{} b{budget}: cold {cold:?} at the rung vs {top_class:?} at the top", case.label));
                }
            }
            if cc != Class::Uncert && wc != Class::Uncert && cc != wc {
                if first.len() < 6 {
                    first.push(format!("{} b{budget}: cold {cold:?} vs warm {warm:?}", case.label));
                }
            }
        }
    }
    println!(
        "G-budget-mono cold/warm: compared={compared} cold_wrong_at_a_rung={cold_wrong} \
         polarity_disagreements={polarity_disagreements} cold_answered_warm_refused={cold_answered_warm_refused} \
         warm_answered_cold_refused={warm_answered_cold_refused}"
    );
    for line in &first {
        println!("G-budget-mono disagreement: {line}");
    }
    assert_eq!(cold_wrong, 0, "the cold route answered differently at a rung than at the top of its own ladder: {}", first.join(" | "));
    assert_eq!(polarity_disagreements, 0, "two routes, one rung, two different definite verdicts: {}", first.join(" | "));
}
