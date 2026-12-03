// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G14 — the semantics-preservation differential: a policy written as source
//! the same policy built with the Rust builders must produce *identical verdicts* on
//! same cases.**
//!
//! This is the gate that proves the parser did not change meaning. G11 can't do it alone
//! a parser and a renderer that agree with *each other* round-trip perfectly while meaning
//! something else, which is exactly what `--features fault-precedence` produces. Here
//! reference is the **builder-built AST** — the same tree G1 diffs against the naive
//! oracle — so the parser has nothing to agree with itself about
//!
//! * `render(policy)` → `parse` → `load`: must load, and every per-rule compiled number
//!   (`mode`, `span`, `state_reserve`, `applies_to`, `min_lookback`) must be equal;
//! * `eval::decide` on the parsed rule vs on the builder rule, same store, same candidate
//!   the verdict must be equal, including the rendered deny reason (which embeds
//!   pattern, its span and the candidate, so a subtle shape change shows up too);
//! * and both must equal `oracle::decide`, the naive interpreter G1 already trusts — so
//!   divergence cannot be blamed on the oracle and a coincidental double-error is caught.
//!
//! The corpus, seed and case count are the same as G1 (`0x2026_1125_5EED`, 400) so
//! two gates are looking at the same 400 decisions. Divergence counts are printed at every
//! stage; the gate asserts they are all zero, which is why G15's precedence fault turns
//! this gate red.
//!
//! Run: `CARGO_TARGET_DIR=~/.cache/jtl0-target cargo test --test g14_semantics -- --nocapture`
//! Red demo (gate machinery): `cargo test --features fault-precedence --test g14_semantics`.

use jtl0::admit::{load, Caps, Mode};
use jtl0::eval::{decide, Verdict};
use jtl0::gen;
use jtl0::oracle::{decide as oracle_decide, OracleVerdict};
use jtl0::parse::parse_policy;
use jtl0::pattern;
use jtl0::render::render_policy;
use jtl0::value::TextIntern;

const SEED: u64 = 0x2026_1125_5EED;
const CASES: usize = 400;

/// Removed on purpose: a second pool that interns `gen::texts()` in the same order is
/// **not** the table the corpus literals came from, and handing it to the renderer used to pass only
/// because a bare `Symbol` id let the two tables stand in for each other. Use
/// [`gen::corpus_with_table`], which hands back the minting table.

/// Same requirement as `g11_roundtrip`'s helper of the same name: the parsed half of this gate renders
/// and re-parses corpus policies, so the render must go through **their** table.
/// `--features fault-roundtrip-second-pool` restores the old second-pool shape, which was green only
/// because two fresh tables number the generated alphabet identically (329 verdict
/// divergences appear once the disclosure is honest).
#[cfg(not(feature = "fault-roundtrip-second-pool"))]
fn render_through_minting_table(p: &jtl0::admit::Policy, minting: &mut TextIntern) -> String {
    render_policy(p, minting)
}

/// The mutant half: render through a fresh table.
#[cfg(feature = "fault-roundtrip-second-pool")]
fn render_through_minting_table(p: &jtl0::admit::Policy, _minting: &mut TextIntern) -> String {
    let mut second = TextIntern::new();
    render_policy(p, &mut second)
}

#[test]
fn g14_parsed_policies_decide_identically_to_builder_built_ones() {
    // The corpus and **its** text table: the parsed half of this gate renders and re-parses corpus
    // policies, so it has to speak the table their literals were minted in.
    let (cases, corpus_intern) = gen::corpus_with_table(SEED, CASES);
    assert_eq!(cases.len(), CASES);
    let caps = Caps::default();
    let mut intern = corpus_intern;

    let mut parse_failures = 0usize;
    let mut parsed_load_refusals = 0usize;
    let mut compiled_divergences = 0usize;
    let mut verdict_divergences = 0usize;
    let mut oracle_disagreements = 0usize;
    let mut denials = 0usize;
    let mut allows = 0usize;
    let mut identical = 0usize;
    let mut first: Vec<String> = Vec::new();

    for case in &cases {
        let rule = &case.policy.rules[case.rule_idx];
        let text = render_through_minting_table(&case.policy, &mut intern);
        assert!(
            !text.contains("text#"),
            "G14 RED: a corpus policy rendered through a table that did not mint its literals              (text-table identity) — the parse below cannot recover the value. Use the table              `gen::corpus_with_table` hands back: {}",
            text.lines().next().unwrap_or("")
        );

        // the reference answers: builder-built policy through the kernel, and the oracle
        let out_b = load(&case.policy, &caps, gen::HORIZON);
        assert!(out_b.accepted(), "G1 invariant broken: the corpus policy is refused: {:?}", out_b.refusals);
        let rb = out_b.loaded.rule(&rule.id).expect("rule id survives load");
        let expect = oracle_decide(&case.policy, rule, &case.history, &case.candidate);

        // the same policy, as source text, through the parser
        let parsed = match parse_policy(&text, &mut intern) {
            Ok(p) => p,
            Err(e) => {
                parse_failures += 1;
                if first.len() < 3 {
                    first.push(format!("PARSE: {}\n{text}\n{e}", case.label));
                }
                continue;
            }
        };
        let out_p = match load(&parsed.policy, &caps, gen::HORIZON) {
            o if o.accepted() => o,
            o => {
                parsed_load_refusals += 1;
                if first.len() < 3 {
                    first.push(format!(
                        "LOAD: {} | parsed source refused: {}\n{text}",
                        case.label, o.refusals[0]
                    ));
                }
                continue;
            }
        };
        let rp = out_p.loaded.rule(&rule.id).expect("the parsed rule keeps its id");

        // compiled numbers, rule by rule
        if rb.mode != rp.mode
            || rb.author_mode != rp.author_mode
            || rb.span != rp.span
            || rb.state_reserve != rp.state_reserve
            || rb.min_lookback != rp.min_lookback
            || rb.applies_to != rp.applies_to
            || rb.tail != rp.tail
        {
            compiled_divergences += 1;
            if first.len() < 3 {
                first.push(format!(
                    "COMPILE: {}\n  builder: mode={:?} span=({},{}) reserve={} tail=`{}`\n  parsed:  mode={:?} span=({},{}) reserve={} tail=`{}`\n{text}",
                    case.label,
                    rb.author_mode,
                    rb.span.lo,
                    rb.span.hi.map(|h| h.to_string()).unwrap_or("∞".to_string()),
                    rb.state_reserve,
                    pattern::render(&rb.tail),
                    rp.author_mode,
                    rp.span.lo,
                    rp.span.hi.map(|h| h.to_string()).unwrap_or("∞".to_string()),
                    rp.state_reserve,
                    pattern::render(&rp.tail),
                ));
            }
        }

        // decisions
        let mut rep_b = jtl0::report::Report::new();
        let vb = decide(rb, &out_b.loaded, &case.history, &case.candidate, 5000, &mut rep_b);
        let mut rep_p = jtl0::report::Report::new();
        let vp = decide(rp, &out_p.loaded, &case.history, &case.candidate, 5000, &mut rep_p);
        if !same_verdict(&vb, &vp) || format!("{vb}") != format!("{vp}") {
            verdict_divergences += 1;
            if first.len() < 3 {
                first.push(format!(
                    "VERDICT: {}\n  builder: {vb}\n  parsed:  {vp}\ntext: {text}",
                    case.label
                ));
            }
        }
        if vb != Verdict::Allow && !vb.is_uncertified() {
            denials += 1;
        } else if vb == Verdict::Allow {
            allows += 1;
        }
        if same_verdict(&vb, &vp) && verdict_matches_oracle(&expect, &vb) && verdict_matches_oracle(&expect, &vp) {
            identical += 1;
        } else {
            oracle_disagreements += 1;
        }
    }

    println!("G14 corpus seed = {SEED:#x}, cases = {CASES}");
    println!(
        "G14 divergences: parse_failures = {parse_failures}, parsed_load_refusals = {parsed_load_refusals}, \
         compiled = {compiled_divergences}, verdicts = {verdict_divergences}, oracle-disagreement = {oracle_disagreements}"
    );
    println!("G14 identical triples (builder == parsed == oracle) = {identical}/{CASES}; builder denials = {denials}, allows = {allows}");

    let total = parse_failures + parsed_load_refusals + compiled_divergences + verdict_divergences + oracle_disagreements;
    if total > 0 {
        panic!(
            "G14 RED: {total} divergence(s) between the builder AST and the parsed source; total verdict divergences = {verdict_divergences}\n{}",
            first.join("\n")
        );
    }
}

/// The corpus is small enough to also check the *refusal* side: a shape the parser can
/// express but `admit` refuses must be refused identically from both origins, with
/// same payload — otherwise the parser would be changing which rules survive load.
#[test]
fn g14_refusals_are_identical_from_both_origins() {
    let mut intern = TextIntern::new();
    let shapes: Vec<(&str, Vec<(&str, jtl0::pattern::Pattern)>)> = vec![
        ("mid-stream `~`", vec![("m1", pattern::seq3(pattern::test(0), pattern::not(pattern::test(1)), pattern::test(2)))]),
        ("`&` anywhere", vec![("m2", pattern::intersect(pattern::test(0), pattern::test(1)))]),
        ("`~~P`", vec![("m3", pattern::not(pattern::not(pattern::seq(pattern::all(), pattern::test(0)))))]),
        ("temporal under `;`", vec![("m4", pattern::seq(pattern::test(0), pattern::past(1, 2, 1)))]),
        ("degenerate window", vec![("m5", pattern::past(5, 2, 0))]),
    ];
    let caps = Caps::default();
    for (label, tails) in shapes {
        let mut s = jtl0::value::Schema::new();
        let _ = s.add_kind("k", &[("n", jtl0::value::Sort::Int)]);
        let mut p = jtl0::admit::Policy::new(s);
        p.add_guard("g0", jtl0::guard::g_cmp(jtl0::guard::g_field("n"), jtl0::guard::CmpOp::Ge, jtl0::guard::g_lit(jtl0::value::Value::Int(1))));
        p.add_guard("g1", jtl0::guard::g_cmp(jtl0::guard::g_field("n"), jtl0::guard::CmpOp::Le, jtl0::guard::g_lit(jtl0::value::Value::Int(4))));
        p.add_guard("g2", jtl0::guard::g_cmp(jtl0::guard::g_field("n"), jtl0::guard::CmpOp::Eq, jtl0::guard::g_lit(jtl0::value::Value::Int(2))));
        for (id, t) in &tails {
            p.add_rule(jtl0::admit::Rule::new(id, Mode::Forbid, t.clone()));
        }
        let text = render_policy(&p, &mut intern);
        let parsed = match parse_policy(&text, &mut intern) { Ok(p) => p, Err(e) => panic!("{label}: the refusal shape must parse: {e}\n{text}") };
        assert_eq!(parsed.policy, p, "{label}: the policy did not survive render->parse");
        let ob = load(&p, &caps, 32);
        let op = load(&parsed.policy, &caps, 32);
        let kinds = |o: &jtl0::admit::LoadOutcome| -> Vec<(String, String)> {
            o.refusals.iter().map(|r| (r.rule_id.clone(), format!("{:?}", r.kind))).collect()
        };
        assert_eq!(ob.refusals.len(), 1, "{label}: the builder policy must be refused");
        assert_eq!(kinds(&ob), kinds(&op), "{label}: the refusal differs by origin");
        assert_eq!(
            ob.refusals[0].measured, op.refusals[0].measured,
            "{label}: the measured payload differs by origin"
        );
        assert_eq!(ob.refusals[0].candidate_rewrites, op.refusals[0].candidate_rewrites, "{label}: the offered rewrites differ by origin");
        println!("G14 refusal identical from both origins: {label} -> {:?}", ob.refusals[0].kind);
    }
}

fn same_verdict(a: &Verdict, b: &Verdict) -> bool {
    match (a, b) {
        (Verdict::Allow, Verdict::Allow) => true,
        (Verdict::Deny(x), Verdict::Deny(y)) => {
            x.rule_id == y.rule_id && x.author_mode == y.author_mode && x.compiled_mode == y.compiled_mode && x.witness.positions == y.witness.positions
        }
        (Verdict::Uncertified(x), Verdict::Uncertified(y)) => x.why == y.why,
        _ => false,
    }
}

fn verdict_matches_oracle(expect: &OracleVerdict, got: &Verdict) -> bool {
    matches!(expect, OracleVerdict::Deny) == got.is_deny()
}
