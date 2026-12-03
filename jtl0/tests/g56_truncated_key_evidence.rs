// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! G56 — a truncated keyed window must refuse, never allow (review 2026-11-28).
//!
//! A keyed window counts the key's **own** events; the store's floor says nothing about where
//! key's own history begins. Once retention has dropped positions, a walk that reaches the floor
//! without finding evidence proves only that the *retained* suffix has no evidence — so an `Allow`
//! from that walk is an under-deny: the full history says `Deny`.
//!
//! The red arms below reproduce the review's probe: 40 keys, retention drops the first 15 positions
//! (keys 0.6 lose everything, key 7 loses its hot feed), `rebuild` then `commit` recompute carriers
//! **from the truncated store**, and the overflow keys fall to a store walk. Before the fix both
//! warm path and the cold path answer **`Allow`** where the full history answers `Deny`.
//!
//! The contract: a verdict over a keyed window needs *per-key* completeness. Reaching the store floor
//! is not completeness once the store has dropped history, so those keys must come back
//! `Uncertified(Truncated)` — or `Deny` if the retained evidence settles it. `Allow` is never
//! admissible from a walk that hit the floor with an incomplete window.

use jtl0::admit::{load, Caps, Mode, Policy, Rule};
use jtl0::eval::{decide as cold_decide, Monitor, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, Value};

fn schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind("ev", &[("who", Sort::Int), ("where", Sort::Int), ("n", Sort::Int)])
        .unwrap();
    s
}

fn policy() -> Policy {
    let mut p = Policy::new(schema());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("hot_key", Mode::Forbid, pattern::past(1, 4, hot))
            .on_kind(0)
            .partitioned(&["who", "where"], &[]),
    );
    p
}

fn ev(who: i64, n: i64) -> Event {
    Event::new(0, vec![Value::Int(who), Value::Int(0), Value::Int(n)])
}

fn why(v: &Verdict) -> String {
    match v {
        Verdict::Allow => "allow".to_string(),
        Verdict::Deny(_) => "deny".to_string(),
        Verdict::Uncertified(u) => format!("uncert({:?})", u.why),
    }
}

/// 40 keys, two feeds each; then retention drops the first `cut` positions, `rebuild` recomputes
/// carriers from what the store still holds, and a commit pass runs.
fn truncated(cut: usize) -> (Monitor, Store, Report) {
    let loaded = load(
        &policy(),
        &Caps {
            max_key_state_bytes_per_rule: 196_608,
            ..Caps::default()
        },
        4_096,
    )
    .loaded;
    let mut store = Store::new(4_096);
    for k in 0..40i64 {
        store.append(&schema(), &ev(k, 1)).unwrap();
        store.append(&schema(), &ev(k, 0)).unwrap();
    }
    let mut mon = Monitor::new(&loaded);
    let mut rep = Report::new();
    mon.commit(&loaded, &store, &mut rep);
    if cut > 0 {
        store.truncate_front(cut);
        mon.rebuild(&loaded, &store, 1_000_000, &mut rep)
            .expect("rebuild over the retained store");
    }
    mon.commit(&loaded, &store, &mut rep);
    (mon, store, rep)
}

#[test]
fn a_key_whose_evidence_was_dropped_must_not_answer_allow() {
    let (mut mon, store, mut rep) = truncated(15);
    let loaded = load(
        &policy(),
        &Caps {
            max_key_state_bytes_per_rule: 196_608,
            ..Caps::default()
        },
        4_096,
    )
    .loaded;
    // Ask retained keys first, so the dropped ones overflow the table and answer from a walk.
    for k in 8..40i64 {
        let _ = mon.decide(&loaded, &store, "hot_key", &ev(k, 0), 1_000_000, &mut rep);
    }
    let mut allows = Vec::new();
    for k in [0i64, 3, 6, 7] {
        let warm = mon.decide(&loaded, &store, "hot_key", &ev(k, 0), 1_000_000, &mut rep);
        let cold = cold_decide(loaded.rule("hot_key").unwrap(), &loaded, &store, &ev(k, 0), 1_000_000, &mut rep);
        for (lane, v) in [("warm", &warm), ("cold", &cold)] {
            if matches!(v, Verdict::Allow) {
                allows.push(format!("{lane} key {k}"));
            }
        }
        println!(
            "G56 drop key {k}: warm {} cold {} (full-history truth: deny)",
            why(&warm),
            why(&cold)
        );
    }
    assert!(
        allows.is_empty(),
        "UNDER-DENY: an Allow for a keyed window whose own evidence was truncated: {}",
        allows.join(", ")
    );
}

#[test]
fn the_refusal_is_truncated_not_a_missing_key_verdict() {
    let (mut mon, store, mut rep) = truncated(15);
    let loaded = load(
        &policy(),
        &Caps {
            max_key_state_bytes_per_rule: 196_608,
            ..Caps::default()
        },
        4_096,
    )
    .loaded;
    for k in 8..40i64 {
        let _ = mon.decide(&loaded, &store, "hot_key", &ev(k, 0), 1_000_000, &mut rep);
    }
    for k in [0i64, 3, 6, 7] {
        let warm = mon.decide(&loaded, &store, "hot_key", &ev(k, 0), 1_000_000, &mut rep);
        let cold = cold_decide(loaded.rule("hot_key").unwrap(), &loaded, &store, &ev(k, 0), 1_000_000, &mut rep);
        assert_eq!(
            why(&warm).starts_with("uncert(Truncated"),
            why(&cold).starts_with("uncert(Truncated"),
            "warm {k} = {} but cold {k} = {}",
            why(&warm),
            why(&cold)
        );
        assert!(
            matches!(warm, Verdict::Deny(_)) || why(&warm).starts_with("uncert(Truncated"),
            "key {k}: warm = {} — a dropped-evidence window must answer Deny or Truncated",
            why(&warm)
        );
    }
}

#[test]
fn a_store_that_never_dropped_history_still_answers_deny() {
    // Control: same shape, no truncation. The floor is then the beginning of everything, so an
    // incomplete-window walk is sound and the deny must survive. This arm fails if the fix refuses
    // unconditionally at the floor.
    let (mut mon, store, mut rep) = truncated(0);
    let loaded = load(
        &policy(),
        &Caps {
            max_key_state_bytes_per_rule: 196_608,
            ..Caps::default()
        },
        4_096,
    )
    .loaded;
    for k in 8..40i64 {
        let _ = mon.decide(&loaded, &store, "hot_key", &ev(k, 0), 1_000_000, &mut rep);
    }
    for k in [0i64, 3, 6, 7] {
        let warm = mon.decide(&loaded, &store, "hot_key", &ev(k, 0), 1_000_000, &mut rep);
        assert!(
            matches!(warm, Verdict::Deny(_)),
            "key {k} without truncation: got {}",
            why(&warm)
        );
    }
}

#[test]
fn retained_evidence_still_answers_deny_after_truncation() {
    // Control against over-refusal: keys 8 and 20 kept both feeds, so the answer must stay Deny.
    let (mut mon, store, mut rep) = truncated(15);
    let loaded = load(
        &policy(),
        &Caps {
            max_key_state_bytes_per_rule: 196_608,
            ..Caps::default()
        },
        4_096,
    )
    .loaded;
    for k in 8..40i64 {
        let _ = mon.decide(&loaded, &store, "hot_key", &ev(k, 0), 1_000_000, &mut rep);
    }
    for k in [8i64, 20] {
        let warm = mon.decide(&loaded, &store, "hot_key", &ev(k, 0), 1_000_000, &mut rep);
        assert!(
            matches!(warm, Verdict::Deny(_)),
            "key {k} kept its evidence: got {}",
            why(&warm)
        );
    }
}
