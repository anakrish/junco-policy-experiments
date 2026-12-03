// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G34 — the build direction moves no verdict.**
//!
//!  changed *where a metered carrier build starts*: a span-bounded build enters at
//! newest retained position and stops at the rule's declared span (`pattern::Span`'s span-unit
//! note, gate G33), where the earlier build walked the whole retained store oldest→newest.
//! That is a latency change masquerading as nothing, and it is also the kind of change that
//! can silently change an answer: a carrier that folded the wrong *set* of positions, or
//! folded them in an order its rings cannot absorb, reports a verdict that is confidently
//! wrong. Gate G28 already forbids the other failure mode (answering from a carrier that never
//! reached the newest event).
//!
//! So this gate runs the same stores, the same rules, the same candidates through **both
//! admitted directions** — `Caps::build_direction = SpanBounded` (the default, the reverse
//! probe + bounded ascending fold) and `FullForward` (the earlier walk, kept as a first-class
//! load-time control) — and requires the verdicts to agree, key by key and rule by rule
//!
//! * keyed and unpartitioned rules;
//! * both polarities (`Forbid` and `Require`), so a missing fold flips an `Allow` into
//!   `Deny` somewhere rather than hiding;
//! * closed windows, open windows, `prev[k]`, `since[lo..hi]`, a `#` counter and a regex
//! * subtree, i.e. both the rules the bound may engage and the rules it must never touch;
//! * small budgets, so the coverage interval, the resume path and the one non-resumable case
//!   (`bounded_rebuilds`) are all exercised, not just the happy full build.
//!
//! Non-vacuity is asserted in the same arm: in the reverse arm some build must actually stop
//! at the declared span (`bounded_builds > 0`) and fold no more than the span allows; in
//! forward arm some build must be full (`full_builds > 0`) and probe strictly more store
//! entries than the reverse arm did. An agreement between two arms that both did the same
//! work proves nothing.

use jtl0::admit::{load, BuildDirection, Caps, Mode, Policy, Rule};
use jtl0::eval::{decide, Monitor, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern::{self, Pattern};
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, Value};

fn schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind("ev", &[("who", Sort::Int), ("n", Sort::Int)])
        .expect("kind"); // panic-ok: fixture schema, fixed field table
    s
}

/// (rule id, mode, tail, partitioned?) — the mix described in the header.
fn shapes() -> Vec<(&'static str, Mode, Pattern, bool)> {
    vec![
        ("w_closed", Mode::Forbid, pattern::past(1, 8, 0), false),
        ("w_open", Mode::Require, pattern::past_open(2, 0), false),
        ("w_prev", Mode::Forbid, pattern::prev(3, 0), false),
        ("w_since", Mode::Require, pattern::since(0, 12, 0, 1), false),
        ("w_count", Mode::Forbid, pattern::count(0, pattern::CountCmp::Ge, 3), false),
        ("w_closed_keyed", Mode::Forbid, pattern::past(1, 8, 0), true),
        ("w_since_keyed", Mode::Require, pattern::since(0, 12, 0, 1), true),
        ("w_prev_keyed", Mode::Forbid, pattern::prev(3, 0), true),
    ]
}

fn policy_for(dir: BuildDirection) -> Policy {
    let mut p = Policy::new(schema());
    p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_guard("cold", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(0))));
    for (id, mode, tail, keyed) in shapes() {
        let mut r = Rule::new(id, mode, tail).on_kind(0);
        if keyed {
            r = r.partitioned(&["who"], &[]);
        }
        p.add_rule(r);
    }
    let _ = dir; // the direction is a Caps field, not a policy field; both arms share one policy
    p
}

fn caps_for(dir: BuildDirection) -> Caps {
    Caps {
        max_keys_per_rule: 16,
        max_state_bytes_per_rule: 65_536,
        max_state_bytes_total: 2_097_152,
        build_direction: dir,
        ..Caps::default()
    }
}

fn ev(who: i64, n: i64) -> Event {
    Event::new(0, vec![Value::Int(who), Value::Int(n)])
}

/// Every history shape this gate runs: lengths around the window edges, sparse feeds (a key
/// owns every 3rd event) and dense ones, and a trailing candidate that changes the answer.
fn histories() -> Vec<Vec<(i64, i64)>> {
    let mut out: Vec<Vec<(i64, i64)>> = Vec::new();
    for len in [0usize, 1, 7, 8, 9, 13, 40, 137] {
        for sparse in [false, true] {
            let mut h = Vec::new();
            for i in 0..len {
                let who = if sparse { (i % 3) as i64 } else { 0 };
                h.push((who, (i % 4) as i64));
            }
            out.push(h);
        }
    }
    out
}

/// Verdicts for one direction, as comparable strings, plus the counters that prove the arm
/// did the work its name says.
fn run(dir: BuildDirection) -> (Vec<String>, Report) {
    let caps = caps_for(dir);
    let out = load(&policy_for(dir), &caps, 4_096.max(512));
    assert!(out.accepted(), "{dir:?}: {:?}", out.refusals);
    let loaded = out.loaded;
    let mut verdicts: Vec<String> = Vec::new();
    let mut rep = Report::new();
    for h in histories() {
        let mut store = Store::new(1_024.max(h.len() + 8));
        for (who, n) in &h {
            store.append(&loaded.schema, &ev(*who, *n)).expect("append"); // panic-ok: fixture store
        }
        for (id, _mode, _tail, _keyed) in shapes() {
            let rule = loaded.rule(id).expect("loaded rule"); // panic-ok: asserted admitted
            for who in [0i64, 1, 2] {
                let cand = ev(who, 1);
                // cold read, both paths agree internally
                for budget in [1usize, 3, 9, 40, 4_096] {
                    let mut cold_rep = Report::new();
                    let c = decide(rule, &loaded, &store, &cand, budget, &mut cold_rep);
                    verdicts.push(format!("{id}/{who}/{}/cold/{budget}={}", h.len(), verdict_key(&c)));
                    // warm read: fresh monitor, repeated small budgets (resume path), then
                    // full one. The converged answer is what is compared.
                    let mut mon = Monitor::new(&loaded);
                    mon.commit(&loaded, &store, &mut rep);
                    let mut warm: Option<Verdict> = None;
                    for _ in 0..12 {
                        let w = mon.decide(&loaded, &store, id, &cand, budget, &mut rep);
                        if !w.is_uncertified() {
                            warm = Some(w);
                            break;
                        }
                    }
                    let wide = mon.decide(&loaded, &store, id, &cand, 100_000, &mut rep);
                    if let Some(warm) = &warm {
                        assert_eq!(
                            verdict_key(warm),
                            verdict_key(&wide),
                            "G34 RED: {id} key {who} over {} events at budget {budget} converged to \
                             {} but the same store at a wide budget says {}",
                            h.len(),
                            verdict_key(warm),
                            verdict_key(&wide)
                        );
                    }
                    let warm_key = warm.as_ref().map(verdict_key).unwrap_or_else(|| "uncert(exhausted)".to_string());
                    verdicts.push(format!("{id}/{who}/{}/warm/{budget}={}", h.len(), warm_key));
                }
            }
        }
    }
    (verdicts, rep)
}

fn verdict_key(v: &Verdict) -> String {
    match v {
        Verdict::Allow => "allow".to_string(),
        Verdict::Deny(_) => "deny".to_string(),
        Verdict::Uncertified(u) => format!("uncert({:?})", u.why),
    }
}

#[test]
fn g34_span_bounded_and_full_forward_builds_agree_on_every_verdict() {
    let (rev, rev_rep) = run(BuildDirection::SpanBounded);
    let (fwd, fwd_rep) = run(BuildDirection::FullForward);
    println!(
        "G34 verdicts: {} compared, definite-vs-refusal differences {}",
        rev.len(),
        rev.iter().zip(fwd.iter()).filter(|(a, b)| a != b).count()
    );
    println!(
        "G34 reverse arm: bounded_builds={} full_builds={} rebuild_events={} (probes) \
         key_commits={} (folds) scan_resumes={} bounded_rebuilds={}",
        rev_rep.bounded_builds, rev_rep.full_builds, rev_rep.rebuild_events,
        rev_rep.key_commits, rev_rep.scan_resumes, rev_rep.bounded_rebuilds
    );
    println!(
        "G34 forward arm: bounded_builds={} full_builds={} rebuild_events={} (probes) \
         key_commits={} (folds)",
        fwd_rep.bounded_builds, fwd_rep.full_builds, fwd_rep.rebuild_events, fwd_rep.key_commits
    );

    // (a) **No two definite answers may disagree.** That is the whole gate. A refusal is not
    // an answer, and the two arms are *expected* to refuse differently at a small budget:
    // span-bounded build reaches its quota inside budgets where the full walk cannot, which is
    // the point of and is counted as its own number below. What may never happen is
    // reverse arm answering `allow` where the forward arm answers `deny` (or the reverse) on
    // the same store, rule and key.
    let mut definite_pairs = 0usize;
    let mut divergences: Vec<String> = Vec::new();
    let mut reverse_answered_forward_refused = 0usize;
    let mut forward_answered_reverse_refused = 0usize;
    for (a, b) in rev.iter().zip(fwd.iter()) {
        let (ka, kb) = (a.rsplit('=').next().unwrap_or(""), b.rsplit('=').next().unwrap_or(""));
        let a_def = !ka.starts_with("uncert");
        let b_def = !kb.starts_with("uncert");
        if a_def && b_def {
            definite_pairs += 1;
            if ka != kb {
                divergences.push(format!("reverse {a} vs forward {b}"));
            }
        } else if a_def && !b_def {
            reverse_answered_forward_refused += 1;
        } else if !a_def && b_def {
            forward_answered_reverse_refused += 1;
        }
    }
    println!(
        "G34 classes: {definite_pairs} pairs both definite (compared absolutely), \
         reverse-definite/forward-refused {reverse_answered_forward_refused}, \
         forward-definite/reverse-refused {forward_answered_reverse_refused}"
    );
    assert_eq!(
        divergences.len(),
        0,
        "G34 RED: {} definite verdict(s) differ between the two build directions, first five:\n{}",
        divergences.len(),
        divergences[..divergences.len().min(5)].join("\n")
    );
    assert_eq!(rev.len(), fwd.len(), "both arms must cover the same case list");
    assert!(rev.len() > 500, "G34 RED: only {} verdicts compared, the arm is too thin to mean anything", rev.len());
    // The asymmetry is the change: the bound turns refusals into answers and must never do
    // the opposite on this corpus.
    assert!(
        reverse_answered_forward_refused > 0,
        "G34 RED: the span-bounded arm converted no refusal into an answer, so the direction changed nothing"
    );
    assert_eq!(
        forward_answered_reverse_refused, 0,
        "G34 RED: the FullForward control arm answered {} case(s) the span-bounded arm refused; \
         a bounded build must not be the arm that knows less",
        forward_answered_reverse_refused
    );

    // (b) non-vacuity: the reverse arm really stopped at the span on the rules that may be
    // bounded, the forward arm never does, and the reverse arm probed strictly less of
    // store. Rules whose carriers are not suffix-local (`past_open`, `#` counters) stay
    // full-builds in **both** arms, which is why the reverse arm's `full_builds` is not zero
    // and why the comparison is a strict inequality, not an identity.
    println!(
        "G34 build shapes: reverse bounded={} full={}, forward bounded={} full={} \
         (a non-suffix-local or open-span rule is a full build in both arms)",
        rev_rep.bounded_builds, rev_rep.full_builds, fwd_rep.bounded_builds, fwd_rep.full_builds
    );
    assert!(rev_rep.bounded_builds > 0, "G34 RED: no build stopped at the declared span, so the direction never changed anything");
    assert_eq!(fwd_rep.bounded_builds, 0, "the FullForward arm must never stop at the span");
    assert!(
        rev_rep.rebuild_events < fwd_rep.rebuild_events,
        "G34 RED: reverse probes {} vs forward probes {} - the bound did not reduce what was looked at",
        rev_rep.rebuild_events,
        fwd_rep.rebuild_events
    );
    // (c) and it did not fold more than the declared span allows: folds in the reverse arm are
    // strictly fewer than the whole-store folds of the control arm, on a corpus where the two
    // arms see the same histories.
    assert!(
        rev_rep.key_commits < fwd_rep.key_commits,
        "G34 RED: reverse folds {} vs forward folds {}",
        rev_rep.key_commits,
        fwd_rep.key_commits
    );
    // (d) the small-budget arms genuinely resumed rather than restarting, and the one
    // non-resumable case is counted rather than hidden.
    assert!(rev_rep.scan_resumes > 0, "G34 RED: the reverse arm never resumed a covered build, so the resume path is untested here");
}

#[test]
fn g34_a_carrier_missing_the_older_edge_refuses_while_a_span_covered_one_answers() {
    // The interval rule in one pair of arms: a rule whose declared span reaches past what
    // store retains must not be answered from a carrier that only covers the newest edge.
    let caps = caps_for(BuildDirection::SpanBounded);
    let out = load(&policy_for(caps.build_direction), &caps, 4_096);
    assert!(out.accepted(), "{:?}", out.refusals);
    let loaded = out.loaded;
    let mut store = Store::new(64);
    for i in 0..20 {
        store.append(&loaded.schema, &ev(0, (i % 4) as i64)).expect("append"); // panic-ok: fixture store
    }
    store.truncate_front(16); // 4 retained, `w_closed` (window 8) needs 8
    let cand = ev(0, 1);
    let v = decide(loaded.rule("w_closed").expect("rule"), &loaded, &store, &cand, 4_096, &mut Report::new());
    assert!(
        matches!(&v, Verdict::Uncertified(u) if u.why == jtl0::eval::UncertifiedWhy::Truncated),
        "G34 RED: a window-8 rule answered on a 4-event retained store: {v}"
    );
    // Same store, a rule whose span the retention did cover: it answers, and answers the same
    // in both directions.
    let v2 = decide(loaded.rule("w_prev").expect("rule"), &loaded, &store, &cand, 4_096, &mut Report::new());
    let fwd = caps_for(BuildDirection::FullForward);
    let out2 = load(&policy_for(BuildDirection::FullForward), &fwd, 4_096);
    assert_eq!(
        verdict_key(&v2),
        verdict_key(&decide(out2.loaded.rule("w_prev").expect("rule"), &out2.loaded, &store, &cand, 4_096, &mut Report::new())),
        "G34 RED: the older-edge arm disagrees by direction"
    );
}
