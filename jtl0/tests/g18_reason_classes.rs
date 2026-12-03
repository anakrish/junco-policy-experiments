// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G18 — one `why` class per failure mode, with the number that proves it.**
//!
//! F-defect: deciding a rule the loader refused answered
//! `Uncertified { why: HorizonExceeded, note: "rule id is not in the loaded policy" }`.
//! The note was right and the class was wrong: `HorizonExceeded` tells a caller "the store
//! is too small for this rule", which invites them to raise a horizon or retain more
//! history — work that cannot possibly help, because there is no carrier for that rule at
//! any price. A caller branches on `why`, so two causes must not share a class.
//!
//! The gate also pins that the other three classes stay distinct and now carry
//! `measured`/`cap` payloads: an uncertification that names no number is barely more
//! checkable than an error string.

use jtl0::admit::{load, Caps, RefusalKind};
use jtl0::eval::{decide as cold_decide, Monitor, UncertifiedWhy, Verdict};
use jtl0::parse::parse_policy;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Schema, TextIntern, Value};

const SRC: &str = "event login(u: text, ok: bool, n: int)\n\
     guard ok_guard { ok == true }\n\
     guard sign_out { ok == false }\n\
     require r_fast on login prev[1] ok_guard ;\n\
     forbid r_slow on login ok_guard ; ~sign_out ; ok_guard ;\n\
     forbid r_wide on login past[1..4] sign_out ;\n";

fn load_src(horizon: usize) -> (jtl0::admit::LoadOutcome, Schema, TextIntern) {
    let mut intern = TextIntern::new();
    let parsed = parse_policy(SRC, &mut intern).expect("must parse"); // panic-ok: constant source, also parsed by G11 / G12
    let schema = parsed.policy.schema.clone();
    let out = load(&parsed.policy, &Caps { max_rules: 8, ..Caps::default() }, horizon);
    // The fixture policy has exactly one refusal (`r_slow`, a mid-stream `~`) and two
    // admitted rules; every G18 arm depends on that shape.
    assert_eq!(out.refusals.len(), 1, "fixture: {:?}", out.refusals);
    assert_eq!(out.refusals[0].rule_id, "r_slow");
    assert_eq!(out.loaded.rules.len(), 2);
    (out, schema, intern)
}

fn event(intern: &mut TextIntern, schema: &Schema, who: &str, ok: bool) -> jtl0::value::Event {
    schema
        .build_event(
            "login",
            &[
                ("u", Value::Text(intern.intern(who).expect("intern pool: fixture text stays inside Caps::max_intern_*"))),
                ("ok", Value::Bool(ok)),
                ("n", Value::Int(1)),
            ],
        )
        .expect("event") // panic-ok: gate fixture over a constant schema
}

fn store_of(schema: &Schema, intern: &mut TextIntern, horizon: usize, who: &str, ok: bool) -> Store {
    let mut st = Store::new(horizon);
    let ev = event(intern, schema, who, ok);
    st.append(schema, &ev).expect("append");
    st
}

#[test]
fn g18_an_unknown_rule_id_is_its_own_class_and_says_what_it_measured() {
    let (loaded, schema, mut intern) = load_src(64);
    let st = store_of(&schema, &mut intern, 64, "alice", true);
    let cand = event(&mut intern, &schema, "bob", true);

    let mut mon = Monitor::new(&loaded.loaded);
    mon.commit(&loaded.loaded, &st, &mut Report::new());
    let mut rep = Report::new();
    let v = mon.decide(&loaded.loaded, &st, "never_declared", &cand, 64, &mut rep);

    let u = match &v {
        Verdict::Uncertified(u) => u,
        other => panic!("an unknown rule id must be uncertified, got {other}"),
    };
    println!("G18 unknown id -> {v}");
    assert_eq!(u.why, UncertifiedWhy::RuleNotLoaded, "the class must not blame the store");
    assert!(!u.note.contains("horizon"), "the note must not claim a horizon problem: {}", u.note);
    assert!(u.note.contains("never_declared"), "the note must name the id asked for: {}", u.note);
    assert!(u.note.contains("r_fast") && u.note.contains("r_wide"), "the note must list the loaded ids: {}", u.note);
    assert!(!u.measured.is_empty() && u.measured.contains("rules loaded = 2"), "measured payload: {}", u.measured);
    assert!(!u.cap.is_empty(), "a refusal without a cap is not a payload: {}", u.cap);
    assert_eq!(rep.rule_not_loaded, 1, "the class must be counted as itself");
    assert_eq!(rep.horizon_exceeded, 0, "it must not be counted as a horizon problem");
    assert_eq!(rep.uncertified_truncated, 0);
    assert_eq!(rep.budget_exhausted, 0);
}

#[test]
fn g18_a_rule_refused_at_load_stays_refused_on_the_decide_path() {
    let (loaded, schema, mut intern) = load_src(64);
    // The same fact, twice: the loader refused `r_slow`, and the decider cannot answer
    // for it. Both halves must agree on *why* — a load-time refusal, not a history gap.
    let rf = &loaded.refusals[0];
    assert_eq!(rf.kind, RefusalKind::MidStreamBoolean);

    let st = store_of(&schema, &mut intern, 64, "alice", false);
    let cand = event(&mut intern, &schema, "bob", true);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&loaded.loaded);
    mon.commit(&loaded.loaded, &st, &mut rep);
    let v = mon.decide(&loaded.loaded, &st, "r_slow", &cand, 64, &mut rep);
    println!("G18 refused id -> {v}");
    match &v {
        Verdict::Uncertified(u) => {
            assert_eq!(u.why, UncertifiedWhy::RuleNotLoaded, "a refused rule is not a horizon problem: {v}");
            assert!(u.measured.contains("rules loaded = 2"), "{}", u.measured);
        }
        other => panic!("a refused rule id must be uncertified, got {other}"),
    }
    assert_eq!(rep.rule_not_loaded, 1);
    assert_eq!(rep.horizon_exceeded, 0);
    // The cold path cannot even be asked: there is no compiled rule to replay.
    assert!(loaded.loaded.rule("r_slow").is_none(), "a refused rule must not be compiled");
    // while the two admitted rules still answer normally.
    let ok = mon.decide(&loaded.loaded, &st, "r_wide", &cand, 64, &mut rep);
    assert!(ok.is_deny(), "the surviving rules must be unaffected: {ok}");
}

#[test]
fn g18_the_other_why_classes_keep_their_own_kinds_and_payloads() {
    let (loaded, schema, mut intern) = load_src(8);

    // (a) HorizonExceeded: the store cannot physically hold the lookback the rule needs
    // (`prev[1]` needs 2 positions; this store's horizon is 1).
    let tiny = Store::new(1);
    let cand = event(&mut intern, &schema, "bob", true);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&loaded.loaded);
    mon.commit(&loaded.loaded, &tiny, &mut rep);
    let horizon_case = mon.decide(&loaded.loaded, &tiny, "r_fast", &cand, 64, &mut rep);

    // (b) Truncated: retention removed history the rule needs.
    let mut big = Store::new(8);
    for i in 0..8 {
        let ev = event(&mut intern, &schema, if i % 2 == 0 { "alice" } else { "bob" }, i % 3 == 0);
        big.append(&schema, &ev).expect("append");
    }
    big.truncate_front(7); // one event retained, `past[1..4]` needs 4
    let mut mon2 = Monitor::new(&loaded.loaded);
    mon2.commit(&loaded.loaded, &big, &mut rep);
    let truncated_case = mon2.decide(&loaded.loaded, &big, "r_wide", &cand, 64, &mut rep);

    // (c) BudgetExhausted: the cold replay meter ran out over an intact history.
    let mut full = Store::new(8);
    for i in 0..8 {
        let ev = event(&mut intern, &schema, "carol", i % 2 == 0);
        full.append(&schema, &ev).expect("append");
    }
    let compiled = loaded.loaded.rule("r_wide").expect("loaded"); // panic-ok: asserted admitted above
    let budget_case = cold_decide(compiled, &loaded.loaded, &full, &cand, 1, &mut rep);

    let whys = [why(&horizon_case), why(&truncated_case), why(&budget_case)];
    println!(
        "G18 ladder: horizon={:?} truncated={:?} budget={:?}",
        whys[0], whys[1], whys[2]
    );
    assert_eq!(whys[0], Some(UncertifiedWhy::HorizonExceeded), "{horizon_case}");
    assert_eq!(whys[1], Some(UncertifiedWhy::Truncated), "{truncated_case}");
    assert_eq!(whys[2], Some(UncertifiedWhy::BudgetExhausted), "{budget_case}");
    // All four classes distinct, pairwise.
    let all = [
        UncertifiedWhy::Truncated,
        UncertifiedWhy::HorizonExceeded,
        UncertifiedWhy::BudgetExhausted,
        UncertifiedWhy::RuleNotLoaded,
    ];
    for i in 0..all.len() {
        for j in i + 1..all.len() {
            assert_ne!(all[i], all[j]);
        }
    }
    // Each of the three measured here carries the number that binds.
    for v in [&horizon_case, &truncated_case, &budget_case] {
        if let Verdict::Uncertified(u) = v {
            assert!(!u.measured.is_empty(), "{:?} has no measured payload: {v}", u.why);
            assert!(!u.cap.is_empty(), "{:?} has no cap payload: {v}", u.why);
        } else {
            panic!("expected an uncertification: {v}");
        }
    }
    assert_eq!(rep.horizon_exceeded, 1, "one per class: {rep}");
    assert_eq!(rep.uncertified_truncated, 1);
    assert_eq!(rep.budget_exhausted, 1);
    assert_eq!(rep.rule_not_loaded, 0);
}

fn why(v: &Verdict) -> Option<UncertifiedWhy> {
    match v {
        Verdict::Uncertified(u) => Some(u.why),
        _ => None,
    }
}
