// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G7 — the law layer, spot-checked verdict-by-verdict on the G1 corpus.**
//!
//! this slice's complement story is not machinery, it is laws
//!
//! * **L1 polarity lifting**: `forbid: t` ≡ `require: ~t`, and `require: t` ≡
//!   `forbid: ~t`. The kernel implements this by eliminating the root `~` into the mode
//!   at load, so the equivalence is *what the kernel does* — this gate checks it is
//!   also *what the kernel means*, case by case.
//! * **L5 absence-as-star**: `~(Σ* · X · Σ*)` ≡ `Star(Test ¬X)` for single-event `X`.
//!   This is the rewrite that removes the shipped complement sites without any
//!   complement at all.
//!
//! Both arms are checked against the reference oracle too, and each has a control with
//! deliberately wrong rewrite that must diverge — otherwise the equivalence is vacuous.

use jtl0::admit::{load, Caps, LoadedPolicy, Mode, Policy, Rule};
use jtl0::guard::g_not;
use jtl0::pattern::{self, Pattern};
use jtl0::eval::{decide, Verdict};
use jtl0::gen;
use jtl0::oracle::{decide as oracle_decide, OracleVerdict};

const SEED: u64 = 0x2026_1125_5EED;
const CASES: usize = 400;

fn contains(g: u32) -> Pattern {
    // Σ* · Test(g) · Σ* — the `contains` shape
    pattern::seq3(pattern::all(), pattern::test(g), pattern::all())
}

fn add_rule(p: &mut Policy, id: &str, mode: Mode, tail: Pattern) {
    p.add_rule(Rule::new(id, mode, tail));
}

/// The decision, stripped of its reason payload. G7 compares decisions: two equivalent
/// rules may deny for different-sounding reasons (the reason names the rule and
/// rewrite law L1 applied), but they may not disagree about Allow / Deny / Uncertified.
#[derive(PartialEq, Eq, Debug)]
enum Dec {
    Allow,
    Deny,
    Uncertified(String),
}

impl std::fmt::Display for Dec {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Dec::Allow => write!(f, "allow"),
            Dec::Deny => write!(f, "deny"),
            Dec::Uncertified(w) => write!(f, "uncertified({w})"),
        }
    }
}

fn cold(loaded: &LoadedPolicy, id: &str, case: &gen::Case) -> (Dec, String) {
    let mut rep = jtl0::report::Report::new();
    let v = decide(loaded.rule(id).expect(id), loaded, &case.history, &case.candidate, 5000, &mut rep);
    let reason = match &v {
        Verdict::Deny(d) => d.reason.clone(),
        Verdict::Uncertified(u) => u.note.clone(),
        Verdict::Allow => String::new(),
    };
    let d = match &v {
        Verdict::Deny(_) => Dec::Deny,
        Verdict::Allow => Dec::Allow,
        Verdict::Uncertified(u) => Dec::Uncertified(format!("{:?}", u.why)),
    };
    (d, reason)
}

#[test]
fn law_l1_polarity_flip_is_verdict_identical_on_the_whole_corpus() {
    let caps = Caps::default();
    let cases = gen::corpus(SEED, CASES);
    let mut flips = 0u64;
    let mut compared = 0usize;
    let mut skipped_already_complemented = 0usize;
    let mut denials = 0usize;
    let mut bad: Vec<String> = Vec::new();

    for case in &cases {
        let author = &case.policy.rules[case.rule_idx];
        if matches!(author.tail, Pattern::Not(_)) {
            // its complement form would be `~~P`, which this slice refuses (L2 not implemented)
            skipped_already_complemented += 1;
            continue;
        }
        let base = load(&case.policy, &caps, gen::HORIZON);
        assert!(base.accepted(), "{:?}", base.refusals);

        // twin: mode flipped, tail wrapped in `~`, no declared horizon (span(~P) = ∞)
        let mut twin = case.policy.clone();
        let mut t = Rule::new("twin", author.mode.flip(), pattern::not(author.tail.clone()));
        t.applies_to = author.applies_to;
        twin.add_rule(t);
        let tl = load(&twin, &caps, gen::HORIZON);
        assert!(tl.accepted(), "twin refused: {:?} | {}", tl.refusals, case.label);
        flips += tl.report.polarity_flips_applied;
        let tr = tl.loaded.rule("twin").unwrap();
        assert_eq!(tr.author_mode, author.mode.flip(), "author mode must be kept as written");
        assert_eq!(tr.mode, author.mode, "the compiled mode must be the flip of the flip");
        assert!(!matches!(tr.tail, Pattern::Not(_)), "the root `~` must be gone from the tail");

        let (da, ra) = cold(&base.loaded, &author.id, case);
        let (db, rb) = cold(&tl.loaded, "twin", case);
        if da != db {
            bad.push(format!("{}: {da} vs twin {db}", case.label));
        }
        if da == Dec::Deny {
            // the twin authored `~T` must *say* the mode was flipped: law L1 is
            // disclosed in the payload, not silently applied (anti-lie)
            assert!(rb.contains("law L1"), "twin deny reason must disclose the flip: {rb}");
            assert!(!ra.is_empty() && !rb.is_empty(), "a deny carries a reason payload");
        }
        // and the oracle, which evaluates the author forms literally (its `Not` arm is
        // `!lang(...)`, an independent route to the same answer)
        let twin_rule = twin.rules.last().unwrap().clone();
        let o1 = oracle_decide(&case.policy, author, &case.history, &case.candidate);
        let o2 = oracle_decide(&twin, &twin_rule, &case.history, &case.candidate);
        if o1.is_deny() != o2.is_deny() || (o1.is_deny() != (da == Dec::Deny)) {
            bad.push(format!("{}: oracle/kernel disagree: {o1:?} {o2:?} kernel {da}", case.label));
        }
        if matches!(o1, OracleVerdict::Deny) {
            denials += 1;
        }
        compared += 1;
    }
    println!("G7 L1: compared {compared} rule pairs, twin refusals skipped {skipped_already_complemented}, polarity_flips_applied {flips}, denials {denials}");
    assert!(bad.is_empty(), "G7 RED: {} divergences, first: {}", bad.len(), bad.first().map(|s| s.as_str()).unwrap_or(""));
    assert_eq!(flips, compared as u64, "every twin must be normalized by exactly one L1 flip");
    assert!(compared >= CASES - 60, "too few pairs compared: {compared}");
    assert!(denials >= compared / 8, "not vacuous: {denials}/{compared}");
}

#[test]
fn law_l1_both_directions_on_hand_built_rules() {
    // `forbid ~T` ≡ `require T`, checked on every word of length <= 3 over 2 classes.
    let mut p = Policy::new(gen::schema());
    let g = p.add_guard("hit", jtl0::guard::g_cmp(jtl0::guard::g_field("ok"), jtl0::guard::CmpOp::Eq, jtl0::guard::g_lit(jtl0::value::Value::Bool(true))));
    add_rule(&mut p, "forbid_not_t", Mode::Forbid, pattern::not(contains(g)));
    add_rule(&mut p, "require_t", Mode::Require, contains(g));
    let out = load(&p, &Caps::default(), 16);
    assert!(out.accepted(), "{:?}", out.refusals);
    assert_eq!(out.report.polarity_flips_applied, 1);
    let l = out.loaded;

    // One text table for every value in this arm. The policy's guards are on `ok`, so no literal is
    // involved, but the store and the candidate still have to agree on which table minted their `act`
    // values, or the ask spans tables and is refused instead of answered.
    let mut pool = jtl0::value::TextIntern::new();
    let act = jtl0::value::Value::Text(
        pool.intern("open")
            .expect("intern pool: fixture text stays inside Caps::max_intern_*"),
    ); // panic-ok: fixture, one literal
    let mut diverged = 0;
    for bits in 0..8u32 {
        let mut store = jtl0::store::Store::new(16);
        for i in 0..3 {
            let bit = (bits >> i) & 1 == 1;
            store
                .append(&gen::schema(), &gen_event("call", bit, act.clone()))
                .expect("append");
        }
        let cand = gen_event("call", false, act.clone());
        let a = cold(&l, "forbid_not_t", &case_with(store.clone(), cand.clone())).0;
        let b = cold(&l, "require_t", &case_with(store.clone(), cand.clone())).0;
        if a != b {
            diverged += 1;
        }
    }
    assert_eq!(diverged, 0, "`forbid ~T` and `require T` must agree on every word");
}

fn gen_event(kind: &str, ok: bool, act: jtl0::value::Value) -> jtl0::value::Event {
    let s = gen::schema();
    s.build_event(
        kind,
        &[
            ("act", act),
            ("n", jtl0::value::Value::Int(1)),
            ("amt", jtl0::value::Value::dec(1)),
            ("ok", jtl0::value::Value::Bool(ok)),
        ],
    )
    .expect("event")
}

fn case_with(history: jtl0::store::Store, candidate: jtl0::value::Event) -> gen::Case {
    gen::Case {
        policy: Policy::new(gen::schema()),
        rule_idx: 0,
        history,
        candidate,
        label: "hand".to_string(),
    }
}

#[test]
fn law_l5_absence_as_star_is_verdict_identical_on_the_whole_corpus() {
    let caps = Caps::default();
    let cases = gen::corpus(SEED, CASES);
    let mut compared = 0usize;
    let mut denials = 0usize;
    let mut allows = 0usize;
    let mut bad: Vec<String> = Vec::new();
    let mut wrong_rewrite_divergences = 0usize;
    let mut forgot_negation_divergences = 0usize;

    for case in &cases {
        // A: require the trace to contain an X (i.e. forbid ~Σ*XΣ*, the complement form)
        // B: forbid Star(Test ¬X) (the L5 rewrite: no complement anywhere)
        let mut p = case.policy.clone();
        // X and ¬X must be the *same* predicate, negated: that is what L5 says, and
        // mismatch here would silently test a different pair of rules.
        let x_root = jtl0::guard::g_cmp(jtl0::guard::g_field("n"), jtl0::guard::CmpOp::Ge, jtl0::guard::g_lit(jtl0::value::Value::Int(2)));
        let gx = p.add_guard("x", x_root.clone());
        let gneg = p.add_guard("!x", g_not(x_root));
        add_rule(&mut p, "A_require_contains", Mode::Require, contains(gx));
        add_rule(&mut p, "B_forbid_star_not", Mode::Forbid, pattern::star(pattern::test(gneg)));
        // controls: two wrong rewrites that must NOT be equivalent
        add_rule(&mut p, "C_wrong_drop_star", Mode::Forbid, pattern::test(gneg));
        add_rule(&mut p, "D_wrong_no_negation", Mode::Forbid, pattern::star(pattern::test(gx)));
        let out = load(&p, &caps, gen::HORIZON);
        assert!(out.accepted(), "{:?}", out.refusals);
        let l = out.loaded;

        let (a, ra) = cold(&l, "A_require_contains", case);
        let (b, rb) = cold(&l, "B_forbid_star_not", case);
        if a != b {
            println!("DIVERGE {} len={} dropped={} A={a} B={b}", case.label, case.history.len(), case.history.dropped());
            bad.push(format!("{}: A {a} vs B {b}", case.label));
        }
        match &a {
            Dec::Deny => {
                denials += 1;
                assert!(!ra.is_empty() && !rb.is_empty(), "both deny arms carry reasons: A=[{ra}] B=[{rb}] label={}", case.label);
            }
            Dec::Allow => allows += 1,
            Dec::Uncertified(u) => bad.push(format!("{}: uncertified {u}", case.label)),
        }
        if cold(&l, "C_wrong_drop_star", case).0 != a {
            wrong_rewrite_divergences += 1;
        }
        if cold(&l, "D_wrong_no_negation", case).0 != a {
            forgot_negation_divergences += 1;
        }
        compared += 1;
    }

    println!("G7 L5: {compared} pairs; deny = {denials}, allow = {allows}; wrong-rewrite divergences = {wrong_rewrite_divergences}; forgot-to-negate divergences = {forgot_negation_divergences}");
    assert!(bad.is_empty(), "G7 RED: {} divergences, first: {}", bad.len(), bad.first().map(|s| s.as_str()).unwrap_or(""));
    assert!(denials > 0 && allows > 0, "both verdicts must occur, else the pair proves nothing");
    // controls: the equivalence is content, not a coincidence of the corpus. A wrong
    // rewrite must change the decision on a real share of the corpus, or "verified
    // equivalent" would be vacuous (both arms constant is the failure mode).
    assert!(wrong_rewrite_divergences >= compared / 10, "the `drop the star` mutant must diverge on at least 10%: {wrong_rewrite_divergences}/{compared}");
    assert!(forgot_negation_divergences >= compared / 10, "the `forgot to negate` mutant must diverge on at least 10%: {forgot_negation_divergences}/{compared}");
}

#[test]
fn the_duality_is_a_table_not_an_incantation() {
    use jtl0::oracle::violated_by;
    for mode in [Mode::Require, Mode::Forbid] {
        for inside in [true, false] {
            assert_eq!(mode.violated_by(inside), violated_by(mode, inside));
            assert_ne!(mode.violated_by(inside), mode.flip().violated_by(inside));
        }
    }
}
