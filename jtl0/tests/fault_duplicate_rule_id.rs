// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Gate: two rules that share an id are refused at load, at **both** layers, and the refusal says
//! which two rules collided.
//!
//! **The defect (class D1 — identity).** Rule identity is a free-form string, and every
//! route to a rule resolves it by position: `LoadedPolicy::rule(id)`, the ask path in
//! `Monitor::decide` (`rules.iter().position(|r| r.id == rule_id)`, and the same lookup shape in
//! `rebuild` / `sweep`), and the `rule_id` carried by every denial and uncertification. So a second
//! rule with an id is not shadowed-but-usable — it is **unreachable**: the ask answers the first
//! match and nothing in the report says so. When the shadowed rule is a `forbid` or a `require`, the
//! policy the engine enforces is weaker than the policy text, which is a **false allow** — the one
//! failure mode this engine does not fail closed on — and policy text is in the threat model, so a
//! hostile policy can do it deliberately. A probe measured it (`duplicateids`: `accepted=true`,
//! `rules_loaded=2`, the answer is rule A's).
//!
//! **Two layers, because there are two front doors.**
//!
//! * `parse::Parser::rule` refuses the authored shape at the declaration. It is the only place the
//!   **byte span** of the offending id is known, so this is where the caller gets pointed at the
//!   text — the same treatment the parser gives a duplicate guard name, a duplicate field, or a
//!   duplicate binder, and it predates this gate (`src/parse.rs`).
//! * `admit::load` refuses it too (`RefusalKind::DuplicateRuleId`). By this loader's own tier law —
//!   "the parser refuses only what the AST cannot represent; everything the AST can represent is
//!   refused by `admit`" — the collision belongs here, because the AST *can* hold two rules with one
//!   id. It is also the only layer that sees a policy assembled through the Rust builders, which is
//!   the route the original probe used.
//!
//! The original report's premise was partly stale and that is worth recording: it states the parser does not
//! refuse duplicate rule ids. It has always refused them (checked at several earlier revisions);
//! what was missing was the load layer, plus a gate for either. Both are now pinned.
//!
//! **Mutation control: `fault-duplicate-rule-id`** removes both refusals and nothing else — no rule,
//! no pattern, no carrier, no verdict of an admitted policy. Under it the collision loads
//! (`accepted=true`, both rules present, no refusal and no warning), the parser accepts the authored
//! shape, and this gate goes red on every arm that depends on the refusal.
//!
//! Run: `cargo test --release --test fault_duplicate_rule_id`
//! Red demo: `cargo test --release --features fault-duplicate-rule-id --test fault_duplicate_rule_id`

use jtl0::admit::{load, Caps, Mode, Policy, Refusal, RefusalKind, Rule};
use jtl0::eval::{Monitor, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::parse::parse_policy;
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, TextIntern, Value};

/// One int field, so both fixture rules can be guarded on it.
const FIELDS: &[(&str, Sort)] = &[("n", Sort::Int)];

fn schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind("e", FIELDS).expect("panic-ok: fixture kind");
    s
}

fn caps() -> Caps {
    Caps {
        max_rules: 8,
        max_window: 64,
        ..Caps::default()
    }
}

/// `hot` = `n == 1`, `anc` = `n == 7`. The first fires on the fixture trace, the second never does.
fn guards(p: &mut Policy) -> (u32, u32) {
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    let anc = p.add_guard("anc", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(7))));
    (hot, anc)
}

/// The reported shape, built through the Rust builders: two rules, one id, different tails.
fn policy_two_rules_one_id() -> Policy {
    let mut p = Policy::new(schema());
    let (hot, anc) = guards(&mut p);
    p.add_rule(Rule::new("dup", Mode::Forbid, pattern::past(1, 1, hot)).on_kind(0));
    p.add_rule(Rule::new("dup", Mode::Forbid, pattern::past(1, 8, anc)).on_kind(0));
    p
}

/// The remedy the refusal tells the caller to apply: the same two claims, two ids.
fn policy_two_rules_two_ids() -> Policy {
    let mut p = Policy::new(schema());
    let (hot, anc) = guards(&mut p);
    p.add_rule(Rule::new("dup_a", Mode::Forbid, pattern::past(1, 1, hot)).on_kind(0));
    p.add_rule(Rule::new("dup_b", Mode::Forbid, pattern::past(1, 8, anc)).on_kind(0));
    p
}

/// Two colliding ids plus one clean rule: the refusal has to report per id, not once per policy.
fn policy_two_collisions() -> Policy {
    let mut p = Policy::new(schema());
    let (hot, anc) = guards(&mut p);
    p.add_rule(Rule::new("first", Mode::Forbid, pattern::past(1, 1, hot)).on_kind(0));
    p.add_rule(Rule::new("first", Mode::Require, pattern::past(1, 2, hot)).on_kind(0));
    p.add_rule(Rule::new("second", Mode::Forbid, pattern::past(1, 4, anc)).on_kind(0));
    p.add_rule(Rule::new("second", Mode::Forbid, pattern::past(1, 8, anc)).on_kind(0));
    p.add_rule(Rule::new("clean", Mode::Forbid, pattern::prev(1, hot)).on_kind(0));
    p
}

/// Ids that are *near* each other: not equal, byte for byte. A check that case-folded or prefix
/// matched would be an over-refusal, and this engine treats an over-refusal as a lie too.
fn policy_near_miss_ids() -> Policy {
    let mut p = Policy::new(schema());
    let (hot, anc) = guards(&mut p);
    for (i, id) in ["dup", "Dup", "dUp", "dup2", "du", "dup_a"].iter().enumerate() {
        let tail = if i % 2 == 0 {
            pattern::past(1, 1, hot)
        } else {
            pattern::past(1, 8, anc)
        };
        p.add_rule(Rule::new(id, Mode::Forbid, tail).on_kind(0));
    }
    p
}

fn refusal_for<'a>(rs: &'a [Refusal], kind: RefusalKind) -> Option<&'a Refusal> {
    rs.iter().find(|r| r.kind == kind)
}

// ------------------------------------------------------------------ load layer ----

/// The route the original probe used, and the one no other layer sees: a policy assembled through the
/// Rust builders. Before this finding was closed the load said nothing — `accepted=true`, both rules
/// loaded, and every ask for `dup` answered rule A.
#[test]
fn load_refuses_two_rules_built_through_the_rust_builders() {
    let out = load(&policy_two_rules_one_id(), &caps(), 32);
    assert!(
        !out.accepted(),
        "two rules with one id must not load; the load reported {:?} and loaded {} rules",
        out.refusals,
        out.loaded.rules.len()
    );
    let r = refusal_for(&out.refusals, RefusalKind::DuplicateRuleId)
        .expect("panic-ok: the refusal's own payload is asserted below; a missing one is the finding");
    assert_eq!(r.rule_id, "dup", "the refusal names the id that collided");
    assert_eq!(out.refusals.len(), 1, "one refusal, for the one colliding id");

    // The payload has to let the operator find the two rules without re-reading the policy: both
    // positions, both modes, both rendered tails.
    assert!(
        r.measured.contains("rules[0]") && r.measured.contains("rules[1]"),
        "the refusal must give both rule positions: {r:?}"
    );
    assert!(
        r.measured.contains("forbid `past[1..1] g0`")
            && r.measured.contains("forbid `past[1..8] g1`"),
        "the refusal must render both tails: {}",
        r.measured
    );
    assert!(
        r.measured.contains("declared 2 times"),
        "the refusal must count the declarations: {}",
        r.measured
    );
    println!("G-dup-rule-id load: {:?}", r.measured);
}

/// What the refused load leaves behind, pinned rather than assumed: like every other load refusal,
/// `loaded` is still populated — `accepted()` is the caller's signal, and nothing here silently
/// drops a rule to make a bad policy fit. An arm so the contract is a measurement, not a rumour.
#[test]
fn a_refused_load_still_reports_what_it_would_have_served() {
    let p = policy_two_rules_one_id();
    let out = load(&p, &caps(), 32);
    assert!(!out.accepted(), "the shape must be refused");
    assert_eq!(
        out.loaded.rules.len(),
        p.rules.len(),
        "rules are never dropped to fit; the refusal is the signal, not a silent repair"
    );
    assert_eq!(
        out.loaded.rules.len(),
        2,
        "both authored rules are still in the outcome, which is why `accepted()` is the caller's signal"
    );
    println!(
        "G-dup-rule-id contract: accepted=false, authored rules = {}, loaded rules = {}",
        p.rules.len(),
        out.loaded.rules.len()
    );
}

/// Both collisions in one policy are reported, once per id, with the positions of that id. A report
/// that stops at the first collision would leave the operator fixing one pair and still carrying a
/// shadowed `forbid`.
#[test]
fn every_colliding_id_is_reported_once_with_its_positions() {
    let out = load(&policy_two_collisions(), &caps(), 32);
    let dups: Vec<&Refusal> = out
        .refusals
        .iter()
        .filter(|r| r.kind == RefusalKind::DuplicateRuleId)
        .collect();
    assert_eq!(
        dups.len(),
        2,
        "two colliding ids, two refusals: {:?}",
        out.refusals
    );
    assert_eq!(dups[0].rule_id, "first");
    assert_eq!(dups[1].rule_id, "second");
    assert!(
        dups[0].measured.contains("rules[0]")
            && dups[0].measured.contains("rules[1]")
            && dups[0].measured.contains("require"),
        "the first refusal names both positions and both modes: {}",
        dups[0].measured
    );
    assert!(
        dups[1].measured.contains("rules[2]") && dups[1].measured.contains("rules[3]"),
        "the second refusal names its own positions, not the first pair's: {}",
        dups[1].measured
    );
    // The clean rule is not reported, and is not dropped either.
    assert!(
        !out.refusals.iter().any(|r| r.rule_id == "clean"),
        "a rule with a unique id is nobody's business: {:?}",
        out.refusals
    );
    println!(
        "G-dup-rule-id per-id reporting: {} refusals for ids {}",
        dups.len(),
        dups.iter().map(|r| r.rule_id.as_str()).collect::<Vec<_>>().join(", ")
    );
}

/// The check is equality on the id, byte for byte. Case folding, trimming or prefix matching would
/// refuse policies the author wrote correctly, and a false refusal costs the operator a policy they
/// cannot load.
// Not run under the mutant, and here is why that is honest rather than a dodge: this arm is the
// over-refusal control, and the mutant disables a refusal. Asking "does a clean policy still load?"
// of a build whose whole purpose is to refuse things tests no longer expect is not a measurement of
// the fix; the answer is a fixture artifact. The arm would PASS under the mutant (the mutant refuses
// nothing, so near-miss ids load fine) -- it is excluded so the count of red arms reads as
// "the five arms that pin the refusal", with the two controls (this one and the parse arm's control
// half) carrying the over-refusal claim in the default build, where they mean something.
#[cfg(not(feature = "fault-duplicate-rule-id"))]
#[test]
fn ids_are_compared_byte_for_byte() {
    let out = load(&policy_near_miss_ids(), &caps(), 32);
    assert!(
        out.accepted(),
        "near-miss ids are not collisions: {:?}",
        out.refusals
    );
    assert_eq!(out.loaded.rules.len(), 6);
    assert!(
        !out.refusals.iter().any(|r| r.kind == RefusalKind::DuplicateRuleId),
        "no duplicate refusal for distinct ids: {:?}",
        out.refusals
    );
    println!("G-dup-rule-id control: 6 near-miss ids load clean");
}

// ---------------------------------------------------------------- parse layer ----

/// The authored shape, refused where the span is known. `forbid dup …` twice: the error has to point
/// at the **second** id, and the two byte offsets have to address that id in the source text — an
/// error that names the right rule and points at the wrong bytes sends the operator to the wrong
/// line.
#[test]
fn the_parser_refuses_the_authored_shape_and_points_at_the_second_id() {
    let src = "event e (n: int)\nguard hot { n == 1 }\nguard anc { n == 7 }\n\
               forbid dup on e past[1..1] hot;\n\
               forbid dup on e past[1..8] anc;\n";
    let mut intern = TextIntern::new();
    let err = parse_policy(src, &mut intern)
        .err()
        .expect("panic-ok: a duplicate rule id is refused by the parser; the Ok case is the finding");
    let pointed = &src[err.span.0..err.span.1];
    assert_eq!(
        pointed, "dup",
        "the span must address the offending id in the source text, not a nearby token: {err:?}"
    );
    assert!(
        err.expected.contains("dup"),
        "the error names the id: {:?}",
        err.expected
    );
    assert!(
        err.note.contains("rule id"),
        "the error says why an id is identity: {}",
        err.note
    );
    println!(
        "G-dup-rule-id parse: span {:?} line {} col {} expected `{}`",
        err.span, err.line, err.col, err.expected
    );

    // Control: the same text with distinct ids parses.
    let fixed = src.replace("forbid dup on e past[1..8]", "forbid dup_b on e past[1..8]");
    let mut intern2 = TextIntern::new();
    let ok = parse_policy(&fixed, &mut intern2).expect("panic-ok: distinct ids are legal text");
    assert_eq!(ok.policy.rules.len(), 2);
    let out = load(&ok.policy, &caps(), 32);
    assert!(out.accepted(), "the authored remedy loads: {:?}", out.refusals);
    println!("G-dup-rule-id parse control: distinct ids parse and load, rules=2");
}

// ------------------------------------------------- what the refusal protects ----

/// The consequence, made visible rather than argued: with distinct ids **both** claims are reachable
/// by id and answer differently; with one id, the second claim is unreachable, so the policy that
/// gets enforced is the weaker one. The refused shape must never reach an ask.
#[test]
fn a_shadowed_forbid_is_the_false_allow_this_refusal_prevents() {
    // First: the refused shape cannot get as far as an ask.
    let bad = load(&policy_two_rules_one_id(), &caps(), 32);
    assert!(
        !bad.accepted(),
        "the shadowing shape must be refused before any ask is served from it: {:?}",
        bad.refusals
    );

    // Then: the remedy is expressible and both rules answer for real. One event with `n = 1`: the
    // `past[1..1] hot` claim denies, the `past[1..8] anc` claim allows (no `n == 7` in the trace).
    let out = load(&policy_two_rules_two_ids(), &caps(), 32);
    assert!(out.accepted(), "panic-ok: fixture: {:?}", out.refusals);
    let sch = schema();
    let mut st = Store::new(32);
    let ev = sch
        .build_event("e", &[("n", Value::Int(1))])
        .expect("panic-ok: fixture event over a constant schema");
    st.append(&sch, &ev).expect("panic-ok: fixture append");
    let mut mon = Monitor::new(&out.loaded);
    let mut rep = Report::default();
    mon.commit(&out.loaded, &st, &mut rep);
    let cand = Event::new(0, vec![Value::Int(1)]);
    let a = mon.decide(&out.loaded, &st, "dup_a", &cand, 1 << 20, &mut rep);
    let b = mon.decide(&out.loaded, &st, "dup_b", &cand, 1 << 20, &mut rep);
    println!(
        "G-dup-rule-id routing: dup_a -> {} , dup_b -> {}",
        label(&a),
        label(&b)
    );
    assert!(matches!(a, Verdict::Deny(_)), "the first claim fires: {a:?}");
    assert!(matches!(b, Verdict::Allow), "the second claim is reachable and answers: {b:?}");
}

fn label(v: &Verdict) -> String {
    match v {
        Verdict::Allow => "allow".to_string(),
        Verdict::Deny(_) => "deny".to_string(),
        Verdict::Uncertified(u) => format!("uncertified({:?})", u.why),
    }
}
