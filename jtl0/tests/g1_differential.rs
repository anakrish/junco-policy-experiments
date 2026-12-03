// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G1 — differential vs the reference oracle.**
//!
//! A deterministic xorshift corpus of random (policy, history, candidate) triples over
//! this slice fragment. For every triple, the kernel's two decision paths (cold replay
//! warm maintained state) must agree with each other and with `oracle::decide`, which
//! is a naive recursive word interpreter with no state reuse.
//!
//! Generator invariants are part of the gate: a case that `admit` refuses is
//! **failure**, not a skip, because a corpus that mostly refuses exercises nothing.

use jtl0::admit::{load, Caps};
use jtl0::eval::{decide, Monitor};
use jtl0::gen;
use jtl0::oracle::{decide as oracle_decide, OracleVerdict};

const SEED: u64 = 0x2026_1125_5EED;
const CASES: usize = 400;

#[test]
fn g1_kernel_matches_the_oracle_on_the_generated_corpus() {
    let cases = gen::corpus(SEED, CASES);
    assert_eq!(cases.len(), CASES);

    let caps = Caps::default();
    let mut refusals = 0usize;
    let mut denials = 0usize;
    let mut allow = 0usize;
    let mut uncertified = 0usize;
    let mut warm_agrees = 0usize;
    let mut total_report = jtl0::report::Report::new();
    let mut warm_commit_steps = 0u64;
    let mut mismatches: Vec<String> = Vec::new();

    for case in &cases {
        let out = load(&case.policy, &caps, gen::HORIZON);
        if !out.accepted() {
            refusals += 1;
            eprintln!("REFUSED (generator invariant violated): {}: {}", case.label, out.refusals[0]);
            continue;
        }
        total_report.merge(&out.report);

        let rule = &case.policy.rules[case.rule_idx];
        let compiled = out.loaded.rule(&rule.id).expect("rule id survives load");

        // reference answer
        let expect = oracle_decide(&case.policy, rule, &case.history, &case.candidate);

        // cold kernel path
        let mut rep = jtl0::report::Report::new();
        let cold = decide(compiled, &out.loaded, &case.history, &case.candidate, 5000, &mut rep);
        if cold.is_uncertified() {
            uncertified += 1;
            if mismatches.is_empty() {
                mismatches.push(format!("cold path refused a complete history: {} | {}", case.label, cold));
            }
        } else {
            verdict_agreement(&expect, &cold, &case.label, &mut mismatches);
        }

        // warm kernel path: same semantics, maintained state
        let mut mon = Monitor::new(&out.loaded);
        mon.commit(&out.loaded, &case.history, &mut rep);
        let warm = mon.decide(&out.loaded, &case.history, &rule.id, &case.candidate, 64, &mut rep);
        verdict_agreement(&expect, &warm, &case.label, &mut mismatches);
        if warm == cold {
            warm_agrees += 1;
        }
        warm_commit_steps += rep.commit_steps;
        total_report.merge(&rep);

        match expect {
            OracleVerdict::Deny => denials += 1,
            OracleVerdict::Allow => allow += 1,
        }
    }

    println!("G1 corpus seed = {SEED:#x}, cases = {CASES}");
    println!("G1 verdicts: deny = {denials}, allow = {allow}");
    println!("G1 kernel refusals over the corpus = {refusals} (must be 0)");
    println!("G1 warm/cold identical = {warm_agrees}/{CASES}; warm commit_steps = {warm_commit_steps}");
    println!("{total_report}");

    if !mismatches.is_empty() {
        panic!(
            "G1 RED: {} disagreement(s) with the oracle, first three:\n{}",
            mismatches.len(),
            mismatches[..mismatches.len().min(3)].join("\n")
        );
    }
    assert_eq!(refusals, 0, "the generator must stay inside the admitted fragment");
    assert_eq!(uncertified, 0, "a complete history must never be Uncertified");
    assert_eq!(warm_agrees, CASES, "warm and cold paths must agree everywhere");
    assert!(denials >= CASES / 8, "a corpus that never denies proves nothing: {denials}");
    assert!(allow >= CASES / 8, "a corpus that never allows proves nothing: {allow}");
    assert!(total_report.event_visits > 0);
    assert!(total_report.guard_evals > 0);
    assert!(total_report.commit_steps > 0);
}

fn verdict_agreement(
    expect: &OracleVerdict,
    got: &jtl0::eval::Verdict,
    label: &str,
    out: &mut Vec<String>,
) {
    let want_deny = matches!(expect, OracleVerdict::Deny);
    let got_deny = got.is_deny();
    if want_deny != got_deny {
        out.push(format!("oracle says {expect:?}, kernel says `{got}` | case: {label}"));
    }
}
