// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **Budget-vs-verdict differential: repeated small budgets must converge to
//! large-budget answer — keyed and unpartitioned, both polarities.**
//!
//! This is the corpus-wide half of this slice fix. put it as
//! third required gate: *"for each case, `verdict(budget=k)` after enough calls ==
//! `verdict(budget=huge)` for `k ∈ {200, 1024, 4096}`. Any divergence is a correctness bug."*
//! G28 pins the one reproducer shape; this pins the whole generated corpus, so the watermark
//! rule cannot be an accident of that shape.
//!
//! Corpus: `gen::corpus_wide` — the same generator as the G1 / G10 / G20 / G27 corpus (same policy,
//! guard and pattern draws per case index, same alphabet spelling) over a **wide store**: 128
//! events retained under horizon 128. The wide store is what makes the small budgets bite
//! with the plain corpus's 0.12-event stores a 200-step call never truncates, and
//! differential that never truncates proves nothing. The non-vacuity tallies at the bottom
//! the output are therefore part of the gate, not decoration.
//!
//! Four arms per case
//!
//! | arm | what it exercises |
//! |---|---|
//! | `plain@huge` | the reference verdict for an unpartitioned rule, one big call |
//! | `plain@k` | a fresh monitor, no `commit`: the decision itself builds the carrier, under budget `k`, repeated until definite |
//! | `keyed@huge` / `keyed@k` | the same for the **keyed** variant of the same policy (`partition by n`, exact routing), i.e. bind + resumable replay |
//!
//! Both polarities come out of the generator (`Mode::Require` / `Mode::Forbid` are drawn per
//! case) and the mix is asserted, because a one-sided corpus would let an under-deny hide
//! the half that never denies. Keyed arms exist only for cases with an `on KIND` clause (
//! partitioned rule must name its candidate kind — `admit::PartitionScope`), and the skips are
//! counted and printed.
//!
//! Both arms run with `max_state_bytes_per_rule` 4 096 → 65 536 (keyed arm: 131 072)
//! `max_state_bytes_total` 128 KiB → 4 MiB, **labelled rather than smuggled**: the store
//! horizon is 512, an unbounded-span regex subtree reserves `horizon` witness slots (4 B
//! each) per subtree under G3's published arithmetic, and a partitioned rule multiplies
//! per-key reserve by `key_cap`. Every case is asserted to load, the caps are memory caps
//! that appear nowhere in a verdict, and the posture is G25's and G28's: raise, say so,
//! keep the refusal machinery intact.

use jtl0::admit::{load, Caps, Mode, PartitionDecl, Policy};
use jtl0::eval::{decide, Monitor, Verdict};
use jtl0::gen;
use jtl0::report::Report;

const SEED: u64 = 0x2026_1125_5EED; // the G1 / G10 / G20 / G27 corpus seed
const CASES: usize = 400;
const HORIZON: usize = 512;
const HISTORY: usize = 512;
const SMALL: [usize; 3] = [200, 1_024, 4_096];
const HUGE: usize = 1_000_000;
/// A small-budget run must converge in this many calls. Progress per call is guaranteed
/// (each call folds at least one more retained position), so a run that does not converge is
/// a bug, not a missing feature — and it is reported as a divergence.
const MAX_CALLS: usize = 400;

/// The keyed variant of a case: the same policy, the same rule, partitioned on `n` (declared
/// by every kind in the generated schema, so the key resolves; exact routing, no `fed by`).
fn keyed_policy(case: &gen::Case) -> Option<Policy> {
    let applies = case.policy.rules[case.rule_idx].applies_to?;
    let mut p = case.policy.clone();
    let r = &mut p.rules[case.rule_idx];
    r.partition = Some(PartitionDecl { keys: vec!["n".to_string()], feeds: Vec::new() });
    let _ = applies;
    Some(p)
}

/// One arm's result: the verdict it converged to (or the last one it said), plus the ledger
/// evidence that the small budget genuinely truncated.
#[derive(Debug)]
struct Run {
    verdict: String,
    calls: usize,
    truncations: u64,
    resumes: u64,
    visits: u64,
    /// Event visits of the **first** call only: the non-vacuity measure. A run that truncates
    /// and then converges ends with more total visits than the big-budget reference, so
    /// honest question is whether the truncated call saw strictly less of the store than
    /// reference did.
    first_visits: u64,
    steps: u64,
    partial_seen: u64,
    lag_seen: i64,
}

fn verdict_key(v: &Verdict) -> String {
    match v {
        Verdict::Allow => "allow".to_string(),
        Verdict::Deny(_) => "deny".to_string(),
        Verdict::Uncertified(u) => format!("uncertified:{:?}", u.why),
    }
}

/// Warm run: fresh monitor, **no commit**, repeated decisions at `budget`. The first decision
/// has to build the carrier, which is exactly where lived. `keyed` selects which rule id /
/// policy shape the caller loaded.
fn run_warm(loaded: &jtl0::admit::LoadedPolicy, rule_id: &str, case: &gen::Case, budget: usize) -> Run {
    let mut mon = Monitor::new(loaded);
    let mut rep = Report::new();
    let mut verdict: String = String::new();
    let mut calls = 0usize;
    let mut partial_seen = 0u64;
    let mut lag_seen = 0i64;
    let mut first_visits = 0u64;
    loop {
        calls += 1;
        let before_visits = rep.event_visits;
        let v = mon.decide(loaded, &case.history, rule_id, &case.candidate, budget, &mut rep);
        if calls == 1 {
            first_visits = rep.event_visits - before_visits;
        }
        verdict = verdict_key(&v);
        partial_seen = partial_seen.max(rep.partial_carrier_keys);
        lag_seen = lag_seen.max(rep.watermark_lag_max);
        if !v.is_uncertified() || calls >= MAX_CALLS {
            break;
        }
    }
    Run {
        verdict,
        calls,
        truncations: rep.budget_exhausted,
        resumes: rep.scan_resumes,
        visits: rep.event_visits,
        first_visits,
        steps: rep.decision_steps,
        partial_seen,
        lag_seen,
    }
}

/// One big-budget warm decision: the reference for this case and arm.
fn run_huge(loaded: &jtl0::admit::LoadedPolicy, rule_id: &str, case: &gen::Case) -> Run {
    run_warm(loaded, rule_id, case, HUGE)
}

#[test]
fn small_budgets_converge_to_the_large_budget_verdict_across_the_corpus() {
    let cases = gen::corpus_wide(SEED, CASES, HORIZON, HISTORY);
    assert_eq!(cases.len(), CASES);

    let mut divergences = 0usize;
    let mut keyed_cases = 0usize;
    let mut keyed_skips = 0usize;
    let mut truncating_arms = 0usize;
    let mut truncating_plain = 0usize;
    let mut truncating_keyed = 0usize;
    let mut truncating_cases_budget200 = 0usize;
    let mut visits_shorter = 0usize;
    let mut resumed_arms = 0usize;
    let mut resumed_plain = 0usize;
    let mut resumed_keyed = 0usize;
    let mut partial_arms = 0usize;
    let mut max_lag_seen = 0i64;
    let mut require_cases = 0usize;
    let mut forbid_cases = 0usize;
    let mut mix = std::collections::BTreeMap::<String, usize>::new();
    // Labelled cap raise, for **both** arms: the wide corpus keeps the generator's rule shapes
    // but widens the store horizon to 512, and an unbounded-span regex subtree reserves
    // `witness_cap = horizon` slots x 4 B per subtree (`state::reserve_state_bytes`, the same
    // arithmetic G3 pins), which is over the 4 096 B default per-rule cap. This is a memory
    // cap, not a semantic one: it changes no verdict, every case still has to load (asserted
    // below), and the keyed arm's extra factor is `key_cap x per-key` as in G25 / G28.
    let wide_caps = Caps { max_state_bytes_per_rule: 65_536, max_state_bytes_total: 4_194_304, ..Caps::default() };
    let default_caps = wide_caps.clone();
    // The keyed arm multiplies that reserve by `key_cap` (16 by default), so its labelled
    // per-rule cap is larger: 16 x ~4.2 KB = ~67 KB, against a raised 131 072 B.
    let keyed_caps = Caps { max_state_bytes_per_rule: 131_072, max_state_bytes_total: 4_194_304, ..Caps::default() };

    for case in &cases {
        let mode = case.policy.rules[case.rule_idx].mode;
        match mode {
            Mode::Require => require_cases += 1,
            Mode::Forbid => forbid_cases += 1,
        }

        // ---- unpartitioned arm ----
        let out = load(&case.policy, &default_caps, HORIZON);
        assert!(out.accepted(), "{}: the corpus policy must load: {:?}", case.label, out.refusals);
        let loaded = out.loaded;
        let rule_id = case.policy.rules[case.rule_idx].id.clone();
        let reference = run_huge(&loaded, &rule_id, case);
        // The cold path is the third opinion on the same case (G1's warm == cold claim, now on
        // a wide store): if it disagrees, the corpus is not a valid reference.
        let mut cold_rep = Report::new();
        let compiled = loaded.rule(&rule_id).expect("rule id survives load"); // panic-ok: corpus invariant, pinned by G1
        let cold = decide(compiled, &loaded, &case.history, &case.candidate, HUGE, &mut cold_rep);
        mix.entry(reference.verdict.clone()).and_modify(|n| *n += 1).or_insert(1);
        assert_eq!(
            verdict_key(&cold),
            reference.verdict,
            "{}: cold and warm disagree at a huge budget on the wide corpus",
            case.label
        );
        for budget in SMALL {
            let got = run_warm(&loaded, &rule_id, case, budget);
            if got.verdict != reference.verdict {
                divergences += 1;
                if divergences <= 10 {
                    println!(
                        "BUDGET DIVERGENCE plain budget={budget} {}: huge={} after {} calls, small arm = {} \
                         (calls={}, truncations={}, resumes={}, visits={})",
                        case.label,
                        reference.verdict,
                        reference.calls,
                        got.verdict,
                        got.calls,
                        got.truncations,
                        got.resumes,
                        got.visits,
                    );
                }
            }
            if got.truncations > 0 {
                truncating_arms += 1;
                truncating_plain += 1;
                if budget == 200 {
                    truncating_cases_budget200 += 1;
                }
                if got.first_visits < reference.visits {
                    visits_shorter += 1;
                }
            }
            if got.resumes > 0 {
                resumed_arms += 1;
                resumed_plain += 1;
            }
            if got.partial_seen > 0 {
                partial_arms += 1;
            }
            max_lag_seen = max_lag_seen.max(got.lag_seen);
        }

        // ---- keyed arm: the same case, partitioned ----
        let kp = match keyed_policy(case) {
            Some(p) => p,
            None => {
                keyed_skips += 1;
                continue;
            }
        };
        let kout = load(&kp, &keyed_caps, HORIZON);
        assert!(
            kout.accepted(),
            "{}: the keyed variant must load at the labelled caps: {:?}",
            case.label,
            kout.refusals
        );
        keyed_cases += 1;
        let kloaded = kout.loaded;
        let kref = run_huge(&kloaded, &rule_id, case);
        for budget in SMALL {
            let got = run_warm(&kloaded, &rule_id, case, budget);
            if got.verdict != kref.verdict {
                divergences += 1;
                if divergences <= 10 {
                    println!(
                        "BUDGET DIVERGENCE keyed budget={budget} {}: huge={} after {} calls, small arm = {} \
                         (calls={}, truncations={}, resumes={}, visits={})",
                        case.label,
                        kref.verdict,
                        kref.calls,
                        got.verdict,
                        got.calls,
                        got.truncations,
                        got.resumes,
                        got.visits,
                    );
                }
            }
            if got.truncations > 0 {
                truncating_arms += 1;
                truncating_keyed += 1;
                if budget == 200 {
                    truncating_cases_budget200 += 1;
                }
                if got.first_visits < kref.visits {
                    visits_shorter += 1;
                }
            }
            if got.resumes > 0 {
                resumed_arms += 1;
                resumed_keyed += 1;
            }
            if got.partial_seen > 0 {
                partial_arms += 1;
            }
            max_lag_seen = max_lag_seen.max(got.lag_seen);
        }
    }

    println!(
        "budget differential: cases={CASES} budgets={SMALL:?} arms=2 (plain + keyed) keyed_cases={keyed_cases} \
         keyed_skips_no_candidate_kind={keyed_skips} divergences={divergences}"
    );
    println!(
        "non-vacuity: truncating_arms={truncating_arms} (of {} small arms; plain={} keyed={}) \
         truncating_at_budget_200={truncating_cases_budget200} \
         arms_whose_first_call_saw_fewer_visits={visits_shorter} arms_with_scan_resumes={resumed_arms} \
         arms_with_partial_carriers={partial_arms} worst_watermark_lag_seen={max_lag_seen} positions \
         (resumes: plain={resumed_plain} keyed={resumed_keyed})",
        CASES * SMALL.len() * 2,
        truncating_plain,
        truncating_keyed,
    );
    println!("verdict mix at huge budget: {mix:?} polarity mix: require={require_cases} forbid={forbid_cases}");

    assert_eq!(divergences, 0, "a budget moved an answer: {divergences} divergences");
    // Polarity and verdict non-vacuity.
    assert!(require_cases > 0 && forbid_cases > 0, "both polarities must be in the corpus");
    assert!(
        mix.values().sum::<usize>() == CASES && mix.len() >= 2,
        "a single-verdict corpus proves nothing: {mix:?}"
    );
    // The small budgets must genuinely truncate, and must do so with fewer visits than
    // large-budget run needed — otherwise "they converge" is vacuous.
    assert!(
        truncating_arms >= CASES / 2,
        "only {truncating_arms} small-budget arms ran out of budget: the differential is vacuous"
    );
    assert!(
        truncating_cases_budget200 >= CASES / 4,
        "budget 200 truncated in only {truncating_cases_budget200} of {} cases (both arms)",
        CASES * 2
    );
    assert!(visits_shorter > 0, "no truncated arm saw strictly fewer event visits in its first \
            call than the reference: the truncation was not real");
    assert!(truncating_keyed > 0, "the keyed arm never truncated, so the keyed half of \
            this differential would be vacuous");
    assert!(max_lag_seen > 0, "the published watermark lag must move on a corpus that truncates");
    assert!(resumed_plain > 0 && resumed_keyed > 0, "convergence must be powered by resumed \
            scans on **both** build paths (plain={resumed_plain}, keyed={resumed_keyed})");
    assert!(partial_arms > 0, "the partial-carrier counter must move on a corpus that truncates");
}

/// The committed warm shape: `commit` first, so the carriers already cover the store, then
/// decide at a small budget. Nothing should truncate here, and the warm read must stay a warm
/// read — this is the "the fix did not turn warm decide into a rescan storm" cross-check on
/// corpus, not just on G28's one shape.
#[test]
fn a_committed_carrier_needs_no_resume_and_a_small_budget_still_answers() {
    let cases = gen::corpus_wide(SEED, CASES, HORIZON, HISTORY);
    // Same labelled caps as the differential arm (see the note there).
    let caps = Caps { max_state_bytes_per_rule: 65_536, max_state_bytes_total: 4_194_304, ..Caps::default() };
    let mut divergences = 0usize;
    let mut truncations = 0u64;
    let mut resumes = 0u64;
    let mut steps_total = 0u64;
    for case in &cases {
        let out = load(&case.policy, &caps, HORIZON);
        assert!(out.accepted(), "{}: {:?}", case.label, out.refusals);
        let loaded = out.loaded;
        let rule_id = case.policy.rules[case.rule_idx].id.clone();
        let mut mon = Monitor::new(&loaded);
        let mut rep = Report::new();
        mon.commit(&loaded, &case.history, &mut rep);
        let v = mon.decide(&loaded, &case.history, &rule_id, &case.candidate, 1, &mut rep);
        if rep.budget_exhausted > 0 {
            truncations += rep.budget_exhausted;
        }
        resumes += rep.scan_resumes;
        steps_total += rep.decision_steps;
        if rep.partial_carrier_keys != 0 {
            panic!("{}: a committed carrier must not be partial: {:?}", case.label, rep);
        }
        if rep.decision_steps != 1 {
            divergences += 1;
            if divergences <= 5 {
                println!("warm-decide cost: {} charged {} steps", case.label, rep.decision_steps);
            }
        }
        assert!(!v.is_uncertified(), "{}: a covered carrier must answer at budget 1: {v}", case.label);
    }
    println!(
        "committed warm arm: cases={CASES} truncations={truncations} resumes={resumes} \
         decision_steps_total={steps_total} (= {} steps/case)",
        steps_total / CASES as u64
    );
    assert_eq!(truncations, 0, "a committed carrier covers the store, so nothing should truncate");
    assert_eq!(resumes, 0, "a committed carrier must not need a resumed scan");
    assert_eq!(divergences, 0, "warm decide must stay one step per decision on a covered carrier");
}
