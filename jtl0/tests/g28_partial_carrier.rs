// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G28 — no definite verdict from an incomplete carrier this slice.**
//!
//! The shape is the published reproducer verbatim: one key, 900
//! `read`s and then one `edit` **as the newest event**, `window = 1 024`, `horizon = 4 096`,
//! one rule
//!
//! ```text
//! require release_needs_read on release partition by principal, resource
//!         not_edit since[0.1024] same_read;
//! ```
//!
//! so the truth over the retained store is **Deny** (a Read exists and an Edit follows it),
//! while a carrier that never walked the newest positions holds Reads without the Edit
//! would answer **Allow**. At the shipped build before the change the arm pair was
//! `Uncertified(BudgetExhausted)` (first touch, budget 200) followed by **`Allow`** (same
//! key, same budget, 1 step / 0 event visits), against `Deny` from a fresh monitor at budget
//! 100 000 — one store, one rule, one candidate, two answers.
//!
//! What the gate asserts
//!
//! * (a) the first decision at budget 200 is `Uncertified(BudgetExhausted)`, and its payload
//!   names the coverage watermark and the shortfall;
//! * (b) **no arm of the run ever returns `Allow`** — that is the assertion, and it is
//!   one `--features fault-partial-carrier` turns red;
//! * (c) verdicts **converge**: repeated 200-step decisions on the same key end at the same
//!   answer as one 100 000-step decision (the scans resume from the watermark, which is
//!   mechanism will build on — the reverse scan is *not* part of this change);
//! * (d) the coverage cost is published (`partial_carrier_keys`, `scan_resumes`,
//!   `watermark_lag_max`) and the watermark's bytes are in the state reserve, so
//!   `predicted == measured == held` still holds exactly (G3 / G19 / G25's ratio 1.000).
//!
//! The cap raise is the probe's and is labelled: only `max_state_bytes_per_rule` moves
//! (4 096 → 65 536), because a 1 025-slot `since` ring × 16 key carriers does not fit
//! default per-rule cap. Every other cap, and both window and horizon, stay at their
//! published defaults.

use jtl0::admit::{load, Caps, Mode, Policy, Rule};
use jtl0::eval::{Monitor, UncertifiedWhy, Verdict};
use jtl0::guard::{g_and, g_cmp, g_field, g_key_field, g_lit, g_not, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, Value};

const RULE_ID: &str = "release_needs_read";
const N_READS: usize = 900;
const WINDOW: usize = 1_024;
const HORIZON: usize = 4_096;
const READ: i64 = 0;
const EDIT: i64 = 1;
const KIND_READ: u32 = 0;
const KIND_EDIT: u32 = 1;
const KIND_RELEASE: u32 = 2;

fn schema() -> Schema {
    let mut s = Schema::new();
    for k in ["read", "edit", "release"] {
        s.add_kind(k, &[("principal", Sort::Int), ("resource", Sort::Int), ("action", Sort::Int)])
            .expect("kind"); // panic-ok: fixture schema, fixed field table
    }
    s
}

fn policy() -> Policy {
    let mut p = Policy::new(schema());
    // The `same_read` anchor and the `not_edit` body, keyed on the candidate's
    // own (principal, resource) — exact routing, no `fed by` clause.
    let same = g_and(
        g_cmp(g_field("principal"), CmpOp::Eq, g_key_field("principal")),
        g_cmp(g_field("resource"), CmpOp::Eq, g_key_field("resource")),
    );
    let same_read = g_and(same.clone(), g_cmp(g_field("action"), CmpOp::Eq, g_lit(Value::Int(READ))));
    let same_edit = g_and(same, g_cmp(g_field("action"), CmpOp::Eq, g_lit(Value::Int(EDIT))));
    let g_read = p.add_guard("same_read", same_read);
    let g_not_edit = p.add_guard("not_edit", g_not(same_edit));
    p.add_rule(
        Rule::new(RULE_ID, Mode::Require, pattern::since(0, WINDOW, g_read, g_not_edit))
            .on_kind(KIND_RELEASE)
            .partitioned(&["principal", "resource"], &[]),
    );
    p
}

/// Caps: the probe's single raise, labelled in the module header. Everything else default.
fn caps() -> Caps {
    Caps { max_state_bytes_per_rule: 65_536, ..Caps::default() }
}

fn mk(s: &Schema, kind: u32, action: i64) -> Event {
    s.build_event(
        ["read", "edit", "release"][kind as usize],
        &[
            ("principal", Value::Int(7)),
            ("resource", Value::Int(0)),
            ("action", Value::Int(action)),
        ],
    )
    .expect("event") // panic-ok: fixture event against the fixture schema above
}

/// 900 Reads by key (7, 0), then the invalidating Edit as the newest event.
fn store_with_trailing_edit() -> Store {
    let p = policy();
    let s = p.schema.clone();
    let mut st = Store::new(HORIZON);
    for _ in 0..N_READS {
        st.append(&s, &mk(&s, KIND_READ, READ)).expect("append read"); // panic-ok: 901 < horizon 4096
    }
    st.append(&s, &mk(&s, KIND_EDIT, EDIT)).expect("append edit"); // panic-ok: 901 < horizon 4096
    st
}

fn verdict_key(v: &Verdict) -> String {
    match v {
        Verdict::Allow => "allow".to_string(),
        Verdict::Deny(_) => "deny".to_string(),
        Verdict::Uncertified(u) => format!("uncertified:{:?}", u.why),
    }
}

#[test]
fn g28_no_definite_verdict_from_an_incomplete_carrier_and_small_budgets_converge() {
    let out = load(&policy(), &caps(), HORIZON);
    assert!(out.accepted(), "the probe's policy must load: {:?}", out.refusals);
    let loaded = out.loaded;
    let st = store_with_trailing_edit();
    assert_eq!(st.len(), N_READS + 1, "store must be 901 events, as in the probe");
    let cand = mk(&policy().schema, KIND_RELEASE, 2);

    // ---- arm A: first touch at budget 200, then repeated 200-step decisions ----
    let mut mon = Monitor::new(&loaded);
    let mut rep = Report::new();
    let before = rep.clone();
    let first = mon.decide(&loaded, &st, RULE_ID, &cand, 200, &mut rep);
    let charged = rep.decision_steps - before.decision_steps;
    let visits = rep.event_visits - before.event_visits;
    println!(
        "G28 A1 first touch budget=200: verdict={} decision_steps={charged} event_visits={visits} \
         partial_carrier_keys={} watermark_lag_max={} scan_resumes={}",
        verdict_key(&first),
        rep.partial_carrier_keys,
        rep.watermark_lag_max,
        rep.scan_resumes,
    );
    // (a) the first decision is a refusal, and it says so by class.
    assert!(
        matches!(
            &first,
            Verdict::Uncertified(u) if u.why == UncertifiedWhy::BudgetExhausted
        ),
        "G28(a): a 200-step first touch on 901 retained events must refuse, not answer: {first}"
    );
    // The remedy names the watermark and the shortfall, so the caller can see the hole.
    if let Verdict::Uncertified(u) = &first {
        assert!(u.measured.contains("covered_through"), "payload must name the watermark: {u:?}");
        assert!(u.measured.contains("required_through"), "payload must name the required span: {u:?}");
        assert!(u.note.contains("resumable"), "payload must state that the build resumes: {u:?}");
    }
    // The partial carrier is a published number, not a surprise (the operator blind spot).
    assert!(rep.partial_carrier_keys >= 1, "a short carrier must be counted: {rep:?}");
    assert!(rep.watermark_lag_max > 0, "the watermark lag must be published: {rep:?}");
    assert_eq!(rep.budget_exhausted, 1);

    // (b) no arm returns `Allow`, ever. (c) the repeated small budgets converge.
    let mut calls = 1usize;
    let mut converged: Option<Verdict> = None;
    while calls < 200 {
        calls += 1;
        let v = mon.decide(&loaded, &st, RULE_ID, &cand, 200, &mut rep);
        if matches!(v, Verdict::Allow) {
            panic!("G28(b) RED: decision #{calls} on the same key answered Allow from a carrier \
                    that had not walked the invalidating Edit");
        }
        if !v.is_uncertified() {
            converged = Some(v);
            break;
        }
    }
    let small_budget_verdict = converged.expect("G28(c): repeated 200-step decisions never converged");
    println!(
        "G28 A-converged: calls_to_converge={calls} verdict={} scan_resumes={} rebuild_events={} \
         partial_carrier_keys={} watermark_lag_max={}",
        verdict_key(&small_budget_verdict),
        rep.scan_resumes,
        rep.rebuild_events,
        rep.partial_carrier_keys,
        rep.watermark_lag_max,
    );
    assert!(rep.scan_resumes > 0, "convergence must come from resumed scans, not restarts: {rep:?}");

    // (b) again for the arms the finding reported as `Allow`: the second and third decision
    // on the same key, taken from a *fresh* monitor each time with the same budget, and
    // big-budget arm, which is the control that pins the truth as `Deny`.
    let mut arms = vec![verdict_key(&first)];
    for i in 0..3 {
        let mut m = Monitor::new(&loaded);
        let mut r = Report::new();
        let v = m.decide(&loaded, &st, RULE_ID, &cand, 200, &mut r);
        println!("G28 A'{} fresh-monitor budget=200: verdict={}", i, verdict_key(&v));
        assert!(!matches!(v, Verdict::Allow), "G28(b) RED: fresh monitor, arm {i}, answered Allow");
        arms.push(verdict_key(&v));
    }
    let mut mon2 = Monitor::new(&loaded);
    let mut rep2 = Report::new();
    let big = mon2.decide(&loaded, &st, RULE_ID, &cand, 100_000, &mut rep2);
    println!(
        "G28 B1 fresh monitor budget=100000: verdict={} decision_steps={} event_visits={}",
        verdict_key(&big),
        rep2.decision_steps,
        rep2.event_visits,
    );
    assert!(matches!(big, Verdict::Deny(_)), "the truth over the retained store is Deny: {big}");

    // Control 2: full commit first, then decide — the shape the finding labelled C1.
    let mut mon3 = Monitor::new(&loaded);
    let mut rep3 = Report::new();
    mon3.commit(&loaded, &st, &mut rep3);
    let after_commit = mon3.decide(&loaded, &st, RULE_ID, &cand, 100_000, &mut rep3);
    println!("G28 C1 after full commit budget=100000: verdict={}", verdict_key(&after_commit));
    assert!(matches!(after_commit, Verdict::Deny(_)), "commit-then-decide must be Deny: {after_commit}");

    // (c) the converged small-budget answer equals the large-budget answer, in both shapes.
    assert_eq!(
        verdict_key(&small_budget_verdict),
        verdict_key(&big),
        "G28(c) RED: small-budget convergence disagrees with the large-budget verdict"
    );
    assert_eq!(verdict_key(&big), verdict_key(&after_commit));
    assert_eq!(rep2.partial_carrier_keys, 0, "a complete carrier must not count as partial");
    assert_eq!(rep2.watermark_lag_max, 0, "a complete carrier has no watermark lag");

    // (d) the watermark's bytes are state: predicted == measured == held, exactly.
    let predicted = out.report.state_bytes_predicted;
    let measured = out.report.state_bytes_measured;
    let held = mon3.measured_state_bytes() as u64;
    println!(
        "G28 reserve: predicted = measured = held = {held} B (predicted {predicted} measured {measured})"
    );
    assert_eq!(predicted, measured, "the reserve must predict the watermark bytes too");
    assert_eq!(measured, held, "and the running monitor must hold exactly that");
    let ratio = out.report.reserve_ratio();
    assert!((ratio - 1.0).abs() < 1e-9, "G3/G25's ratio must stay 1.000, got {ratio}");

    // Non-degeneracy: a complete carrier still answers on the warm path, in one step. This is
    // the "we did not turn every warm decide into a rescan" check.
    let mut rep4 = Report::new();
    let warm = mon3.decide(&loaded, &st, RULE_ID, &cand, 1, &mut rep4);
    println!(
        "G28 warm decide on a covered carrier, budget=1: verdict={} decision_steps={} event_visits={}",
        verdict_key(&warm),
        rep4.decision_steps,
        rep4.event_visits,
    );
    assert!(matches!(warm, Verdict::Deny(_)), "a covered carrier must still answer: {warm}");
    assert_eq!(rep4.decision_steps, 1, "warm decide must stay one step: {rep4}");
    assert_eq!(rep4.event_visits, 0, "warm decide must not walk the store: {rep4}");
}

/// The store grew after the carrier was complete: the newest event is an Edit the carrier has
/// not considered. Answering from the covered-but-now-stale carrier is the same bug with
/// different door, so the gate covers it too: a definite answer requires covering
/// **store**, not merely the prefix the carrier last walked.
#[test]
fn g28_a_carrier_that_misses_the_newest_events_is_partial_even_after_a_full_commit() {
    let out = load(&policy(), &caps(), HORIZON);
    assert!(out.accepted(), "{:?}", out.refusals); // panic-ok: fixture policy
    let loaded = out.loaded;
    let p = policy();
    let s = p.schema.clone();
    let mut st = Store::new(HORIZON);
    for _ in 0..50 {
        st.append(&s, &mk(&s, KIND_READ, READ)).expect("append"); // panic-ok: fixture store
    }
    let mut mon = Monitor::new(&loaded);
    let mut rep = Report::new();
    mon.commit(&loaded, &st, &mut rep);
    let before = mon.decide(&loaded, &st, RULE_ID, &mk(&s, KIND_RELEASE, 2), 4_096, &mut rep);
    // 50 Reads and no Edit: the requirement holds, and this is a *certified* Allow
    // carrier covers every retained position, so `Allow` here is what the store says.
    println!("G28 covered carrier, 50 Reads no Edit: verdict={}", verdict_key(&before));
    assert!(matches!(before, Verdict::Allow), "50 Reads with no later Edit must Allow: {before}");

    // Append the invalidating Edit and decide **without** committing. Earlier this answered
    // from the committed prefix; a carrier that has not considered the newest position is
    // short by construction, whatever `dirty` says.
    st.append(&s, &mk(&s, KIND_EDIT, EDIT)).expect("append edit"); // panic-ok: fixture store
    let stale = mon.decide(&loaded, &st, RULE_ID, &mk(&s, KIND_RELEASE, 2), 100_000, &mut rep);
    println!("G28 stale-carrier arm after an uncommitted Edit: verdict={}", verdict_key(&stale));
    assert!(
        matches!(stale, Verdict::Deny(_)),
        "the store now ends in an Edit, so Allow is wrong and uncertified is a hole: {stale}"
    );
    assert_eq!(rep.partial_carrier_keys, 0, "the resume finished the carrier, so nothing is partial");
}

/// `Uncertified(Truncated)` keeps its precedence: a store that no longer retains the span is
/// a retention problem, not a budget one (G18's one-class-per-cause rule survives).
#[test]
fn g28_retention_still_reports_truncated_not_budget_exhaustion() {
    let out = load(&policy(), &caps(), HORIZON);
    assert!(out.accepted(), "{:?}", out.refusals); // panic-ok: fixture policy
    let loaded = out.loaded;
    let mut st = store_with_trailing_edit();
    // Retain far fewer events than the rule's 1 024-position span.
    let drop = st.len() - 10;
    st.truncate_front(drop);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&loaded);
    let v = mon.decide(&loaded, &st, RULE_ID, &mk(&policy().schema, KIND_RELEASE, 2), 100_000, &mut rep);
    match &v {
        Verdict::Uncertified(u) => assert_eq!(
            u.why,
            UncertifiedWhy::Truncated,
            "retention must stay `Truncated`, never laundered into budget exhaustion: {u:?}"
        ),
        other => panic!("a store that lost the span must not answer definitely: {other}"),
    }
    assert_eq!(rep.uncertified_truncated, 1);
}
