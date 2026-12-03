// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! G65 — the README's policy examples are parsed **and loaded**, so documentation cannot rot
//! into pseudo-code.
//!
//! Why this is a gate and not a vibe check: every other claim in this crate is tied to a build
//! (the parser's grammar comment, the precedence table shared with `render`, the printed byte
//! arithmetic). A README policy block is the one place where a reader learns the language by
//! copying it, and a block that does not parse — or parses and is then refused at load — teaches
//! a language this engine does not accept. Both halves are checked here: `parse_policy` must
//! succeed, and `load` must return **no refusals** for the block.
//!
//! The budgets below are the ones the README states next to the example. They are deliberately
//! restated here rather than read from the prose: if someone widens the example (a bigger
//! `since[..]` window, another keyed rule) without thinking about what it costs, this arm reddens
//! and the README has to say what the new ceiling is. At the shipped defaults the second block is
//! refused with `TooManyKeys` — that is the behaviour the README quotes, and it is why the block
//! needs the wider `max_state_bytes_per_rule` to load at all.

use jtl0::admit::{load, Caps};
use jtl0::parse::parse_policy;
use jtl0::value::TextIntern;

const README: &str = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/README.md"));

/// Every fenced block whose first content line starts with `event ` is a policy example.
fn policy_blocks() -> Vec<String> {
    let mut out = Vec::new();
    let mut open: Option<Vec<String>> = None;
    for line in README.lines() {
        if line.trim_start().starts_with("```") {
            if let Some(body) = open.take() {
                let src = body.join("\n");
                if src.trim_start().starts_with("event ") {
                    out.push(src);
                }
            } else {
                open = Some(Vec::new());
            }
            continue;
        }
        if let Some(body) = open.as_mut() {
            body.push(line.to_string());
        }
    }
    out
}

/// The posture the README documents next to the keyed example.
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

#[test]
fn every_readme_policy_example_parses_and_loads_without_refusal() {
    let blocks = policy_blocks();
    assert!(
        blocks.len() >= 2,
        "the README must carry at least a plain and a keyed policy example; found {}",
        blocks.len()
    );
    for (i, src) in blocks.iter().enumerate() {
        let mut intern = TextIntern::new();
        let parsed = match parse_policy(src, &mut intern) {
            Ok(parsed) => parsed,
            Err(err) => panic!(
                "README policy block {i} must parse; the reader is being shown a language this \
                 engine does not accept. {err:?}"
            ),
        };
        assert!(
            !parsed.policy.rules.is_empty(),
            "README policy block {i} declares no rules"
        );
        let outcome = load(&parsed.policy, &readme_caps(), 4_096);
        let why: Vec<String> = outcome
            .refusals
            .iter()
            .map(|r| format!("{}: {} — {}", r.rule_id, r.cap, r.note))
            .collect();
        assert!(
            outcome.refusals.is_empty(),
            "README policy block {i} parses but is refused at load ({} rule(s)): {}",
            outcome.refusals.len(),
            why.join(" | ")
        );
    }
}
