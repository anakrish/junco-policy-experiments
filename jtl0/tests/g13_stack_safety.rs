// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G13 — stack safety: the hostile inputs are refused under a 256 KiB stack.**
//!
//! A recursive-descent parser is only safe if the recursion is *bounded before it
//! happens*. This gate runs the deep inputs on a thread with a **256 KiB** stack
//! stack a naive parser would blow up on — and requires a clean, structured refusal
//! (an `Err` naming a cap) rather than a crash. If the depth cap ever moves after
//! recursion, or if a chain built by a loop stops charging depth, the process dies here
//! and the suite is red, not green-and-lying.
//!
//! The heap is *not* capped in this test (the token vector for the 100 000-paren input is
//! ~2 MiB, measured in G12); only the stack is, because the stack is the resource
//! grammar can exhaust silently.
//!
//! Run: `CARGO_TARGET_DIR=~/.cache/jtl0-target cargo test --test g13_stack_safety -- --nocapture`

use jtl0::parse::{parse_policy, ParseError, MAX_DEPTH};
use jtl0::value::TextIntern;
use std::thread;

/// The stack the parser is allowed to use. 256 KiB is small enough that an uncapped
/// recursion on these inputs cannot survive it, and large enough that the capped parser
/// (≤ 64 levels of descent, a few hundred bytes per frame) plus its `Drop` walk fit with
/// an order of magnitude to spare.
const SMALL_STACK: usize = 256 * 1024;

const HEAD: &str = "event k(n: int)\nguard a { n >= 1 }\n";

fn cases() -> Vec<(&'static str, String, &'static str)> {
    vec![
        // the token cap fires during lexing: the parser never descends at all
        (
            "nesting-100k",
            format!("{HEAD}require r1 {}a{};\n", "(".repeat(100_000), ")".repeat(100_000)),
            "MAX_TOKENS",
        ),
        // inside the token cap, so the depth cap has to catch it, in the parser
        (
            "nesting-40k",
            format!("{HEAD}require r1 {}a{};\n", "(".repeat(40_000), ")".repeat(40_000)),
            "MAX_DEPTH",
        ),
        // a 100 000-long `*` chain: built by a *loop*, so nothing recursed — the depth
        // charge is on the AST, which is also what `Drop`/`span`/`render` later walk
        (
            "star-chain-100k",
            format!("{HEAD}require r1 a{};\n", "*".repeat(100_000)),
            "MAX_DEPTH",
        ),
        // the guard ladder is capped the same way
        (
            "guard-negation-100k",
            format!("{HEAD}guard b {{ {}n >= 1 }}\nrequire r1 b ;\n", "!".repeat(100_000)),
            "MAX_DEPTH",
        ),
        // a long `;` spine: left-associative and built by the infix loop, so this is
        // case that proves the depth charge is on the *built chain*, not on call frames.
        // Sized to stay inside MAX_SOURCE_BYTES and MAX_TOKENS so depth must be what fires.
        (
            "seq-spine-60k",
            format!("{HEAD}require r1 {};\n", vec!["a"; 60_000].join(" ; ")),
            "MAX_DEPTH",
        ),
        // macro nesting, capped before any expansion is re-parsed
        (
            "def-chain-40-deep",
            {
                let mut chain = String::from("def c0(?x) { ?x }\n");
                for i in 1..40 {
                    chain.push_str(&format!("def c{i}(?x) {{ c{}(?x) }}\n", i - 1));
                }
                format!("{HEAD}{chain}require r1 c39(a) ;\n")
            },
            "MAX_DEF_DEPTH",
        ),
    ]
}

#[test]
fn g13_the_parser_refuses_cleanly_on_a_256kib_stack() {
    let mut rows: Vec<String> = Vec::new();
    for (name, src, want_cap) in cases() {
        let srclen = src.len();
        // Every case runs inside the small-stack thread, including the drop of whatever
        // the parse left behind: a deep tree that survives the caps would blow the stack
        // on the way out instead.
        let handle = thread::Builder::new()
            .name(format!("g13-{name}"))
            .stack_size(SMALL_STACK)
            .spawn(move || {
                let mut intern = TextIntern::new();
                parse_policy(&src, &mut intern)
            })
            .expect("spawn");
        let joined = handle.join();
        assert!(
            joined.is_ok(),
            "G13 RED: the parse thread for `{name}` died (stack overflow on a {SMALL_STACK} B stack)"
        );
        let res: Result<jtl0::parse::Parsed, ParseError> = joined.unwrap();
        let e = match res {
            Ok(p) => panic!("G13 RED: `{name}` parsed on a {SMALL_STACK} B stack: {:?}", p.stats),
            Err(e) => e,
        };
        assert!(
            e.expected.contains(want_cap),
            "`{name}`: expected the payload to name {want_cap}, got {:?}",
            e.expected
        );
        assert!(!e.note.is_empty(), "`{name}`: the refusal has no note: {e}");
        rows.push(format!("{name:<20} src {:>7} B -> `{}` at byte {}", srclen, e.expected, e.span.0));
    }
    println!("G13 stack bound: {} bytes; depth cap {MAX_DEPTH}; {} cases, all clean refusals", SMALL_STACK, rows.len());
    for r in &rows {
        println!("  {r}");
    }
}

/// A control that keeps G13 honest: a *legal* deep-ish policy parses on the same small
/// stack, so the gate is not simply "everything fails on a small stack".
#[test]
fn g13_a_legal_deep_policy_still_parses_on_the_small_stack() {
    let src = format!("{HEAD}require r1 {};\n", vec!["a"; 40].join(" ; "));
    let handle = thread::Builder::new()
        .name("g13-control".to_string())
        .stack_size(SMALL_STACK)
        .spawn(move || {
            let mut intern = TextIntern::new();
            parse_policy(&src, &mut intern).map(|p| (p.stats.nodes, p.stats.max_depth))
        })
        .expect("spawn");
    let got = handle.join().ok().expect("control parse must not crash").ok().expect("control parse must succeed");
    println!("G13 control: a 40-deep spine parses on a {SMALL_STACK} B stack (nodes {}, depth {})", got.0, got.1);
    assert_eq!(got.1, 40);
}
