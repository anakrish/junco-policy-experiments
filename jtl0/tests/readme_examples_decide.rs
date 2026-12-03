// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! G66 — the README's keyed example means what the README says it means.
//!
//! `readme_examples_parse` proves the README's policy blocks parse and load. That is necessary and
//! not sufficient: a block can load and still decide something other than its name and its prose
//! claim (a bare sequence under a keyed rule is a whole-history claim, so a `forbid` written that
//! way almost never fires). This gate reads the keyed block **out of the README** and pins, for
//! each rule, the allow/deny rows of the README's table — warm (monitor) and cold (one-shot) both.

use jtl0::admit::{load, Caps};
use jtl0::eval::{decide as cold_decide, Monitor, Verdict};
use jtl0::parse::parse_policy;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, TextIntern, Value};

const README: &str = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/README.md"));

/// The fenced block that declares `event api(`.
fn keyed_block() -> String {
    let mut open: Option<Vec<&str>> = None;
    for line in README.lines() {
        if line.trim_start().starts_with("```") {
            if let Some(body) = open.take() {
                let src = body.join("\n");
                if src.trim_start().starts_with("event api(") {
                    return src;
                }
            } else {
                open = Some(Vec::new());
            }
            continue;
        }
        if let Some(body) = open.as_mut() {
            body.push(line);
        }
    }
    panic!("the README must carry the keyed `event api(` example block");
}

fn readme_caps() -> Caps {
    Caps {
        max_rules: 16,
        max_keys_per_rule: 64,
        max_state_bytes_per_rule: 32_768,
        max_key_state_bytes_per_rule: 16_384,
        max_state_bytes_total: 262_144,
        ..Caps::default()
    }
}

/// (principal, resource, action, whole amount, ok)
type Ev = (&'static str, &'static str, &'static str, i64, bool);

fn build(schema: &Schema, intern: &mut TextIntern, e: Ev) -> Event {
    schema
        .build_event(
            "api",
            &[
                ("principal", Value::Text(intern.intern(e.0).expect("intern"))),
                ("resource", Value::Text(intern.intern(e.1).expect("intern"))),
                ("action", Value::Text(intern.intern(e.2).expect("intern"))),
                ("amount", Value::decimal(e.3 * 1000)),
                ("ok", Value::Bool(e.4)),
            ],
        )
        .expect("api event")
}

fn class(v: &Verdict) -> &'static str {
    match v {
        Verdict::Allow => "allow",
        Verdict::Deny(_) => "deny",
        Verdict::Uncertified(_) => "uncertified",
    }
}

/// Decide `rule` for `cand` after committing `hist`; returns (warm, cold).
fn decide(rule: &str, hist: &[Ev], cand: Ev) -> (&'static str, &'static str) {
    let src = keyed_block();
    let mut intern = TextIntern::new();
    let parsed = parse_policy(&src, &mut intern).expect("README keyed block parses");
    let policy = parsed.policy;
    let schema = policy.schema.clone();
    let loaded = load(&policy, &readme_caps(), 4_096);
    assert!(loaded.refusals.is_empty(), "README keyed block loads without refusal");
    let mut store = Store::new(4_096);
    for e in hist {
        let ev = build(&schema, &mut intern, *e);
        store.append(&schema, &ev).expect("append");
    }
    let mut rep = Report::new();
    let mut mon = Monitor::new(&loaded.loaded);
    mon.commit(&loaded.loaded, &store, &mut rep);
    let c = build(&schema, &mut intern, cand);
    let warm = mon.decide(&loaded.loaded, &store, rule, &c, 1 << 20, &mut rep);
    let compiled = loaded
        .loaded
        .rules
        .iter()
        .find(|r| r.id == rule)
        .expect("rule is loaded");
    let cold = cold_decide(compiled, &loaded.loaded, &store, &c, 1 << 20, &mut rep);
    (class(&warm), class(&cold))
}

const A: &str = "alice";
const B: &str = "bob";
const D: &str = "doc";
const W: &str = "write";
const R: &str = "read";
const AP: &str = "approve";
const RV: &str = "revoke";

#[test]
fn every_readme_keyed_rule_decides_what_its_table_row_says() {
    let approve_then_70_reads: Vec<Ev> = std::iter::once((A, D, AP, 1, true))
        .chain(std::iter::repeat((A, D, R, 1, true)).take(70))
        .collect();
    let cases: Vec<(&str, &str, Vec<Ev>, Ev, &str)> = vec![
        ("change_needs_approval", "no approval", vec![], (A, D, W, 1, true), "deny"),
        ("change_needs_approval", "approved", vec![(A, D, AP, 1, true)], (A, D, W, 1, true), "allow"),
        ("change_needs_approval", "approved, then reads", vec![(A, D, AP, 1, true), (A, D, R, 1, true), (A, D, R, 1, true)], (A, D, W, 1, true), "allow"),
        ("change_needs_approval", "approved then revoked", vec![(A, D, AP, 1, true), (A, D, RV, 1, true)], (A, D, W, 1, true), "deny"),
        ("change_needs_approval", "another principal's approval", vec![(B, D, AP, 1, true)], (A, D, W, 1, true), "deny"),
        ("change_needs_approval", "approval more than 64 events back", approve_then_70_reads, (A, D, W, 1, true), "deny"),
        ("read_after_recent_write", "write then read", vec![(A, D, W, 1, true)], (A, D, R, 1, true), "deny"),
        ("read_after_recent_write", "another principal's read in between", vec![(A, D, W, 1, true), (B, D, R, 1, true)], (A, D, R, 1, true), "deny"),
        ("read_after_recent_write", "no write", vec![(A, D, R, 1, true)], (A, D, R, 1, true), "allow"),
        ("read_after_recent_write", "a non-read after the write", vec![(A, D, W, 1, true), (A, D, AP, 1, true)], (A, D, R, 1, true), "allow"),
        ("write_burst", "two writes", vec![(A, D, W, 1, true), (A, D, W, 1, true)], (A, D, W, 1, true), "allow"),
        ("write_burst", "three writes", vec![(A, D, W, 1, true), (A, D, W, 1, true), (A, D, W, 1, true)], (A, D, W, 1, true), "deny"),
        ("write_burst", "three writes, interleaved", vec![(A, D, W, 1, true), (A, D, R, 1, true), (A, D, W, 1, true), (A, D, R, 1, true), (A, D, W, 1, true)], (A, D, R, 1, true), "deny"),
        ("write_burst", "other principal's writes", vec![(A, D, W, 1, true), (B, D, W, 1, true), (B, D, W, 1, true)], (A, D, W, 1, true), "allow"),
        ("lockout", "two failures", vec![(A, D, R, 1, false), (A, D, R, 1, false)], (A, D, R, 1, true), "allow"),
        ("lockout", "three failures, no success yet", vec![(A, D, R, 1, false), (A, D, R, 1, false), (A, D, R, 1, false)], (A, D, R, 1, true), "deny"),
        ("lockout", "three failures, then a success", vec![(A, D, R, 1, false), (A, D, R, 1, false), (A, D, R, 1, false), (A, D, R, 1, true)], (A, D, R, 1, true), "allow"),
        ("lockout", "a success, then three failures", vec![(A, D, R, 1, true), (A, D, R, 1, false), (A, D, R, 1, false), (A, D, R, 1, false)], (A, D, R, 1, true), "deny"),
        ("cooldown_after_large", "newest event large", vec![(A, D, W, 5_000, true)], (A, D, W, 1, true), "deny"),
        ("cooldown_after_large", "large, then another event", vec![(A, D, W, 5_000, true), (A, D, R, 1, true)], (A, D, W, 1, true), "allow"),
        ("cooldown_after_large", "small", vec![(A, D, W, 1, true)], (A, D, W, 1, true), "allow"),
    ];
    let mut bad = Vec::new();
    for (rule, label, hist, cand, want) in cases {
        let (warm, cold) = decide(rule, &hist, cand);
        if warm != want || cold != want {
            bad.push(format!("{rule} / {label}: want {want}, warm {warm}, cold {cold}"));
        }
    }
    assert!(bad.is_empty(), "README keyed example decides something its table does not say:\n{}", bad.join("\n"));
}
