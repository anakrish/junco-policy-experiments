// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G12 — the hostile-input corpus: every input is refused *structurally*, within
//! declared caps, in bounded time and with bounded allocation.**
//!
//! Twenty cases, each built to bind a *different* cap or lexical rule. The claims are
//! measured, not asserted in prose
//!
//! * every input yields a [`ParseError`] with a span, a line / col, an `expected`,
//!   `found`, and a non-empty `note` — and the span must **address the offending token**,
//!   checked by slicing the source at the reported span. (That last check is what makes
//!   gate G15's `fault-span` control go red: an off-by-one in a span is a bug you cannot
//!   see unless the gate looks at the span's *content*.)
//! * the parse never succeeds on a hostile input;
//! * allocation stays under `MAX_ALLOC_PER_PARSE` / `MAX_ALLOC_BYTES_PER_PARSE` for every
//!   case, measured with the G10 counting-allocator harness (a counting
//!   `#[global_allocator]` in *this test binary*; `src/` never sees an allocator);
//! * wall-clock stays under `MAX_PARSE_MS` per case and the whole corpus under
//!   `MAX_CORPUS_MS`.
//!
//! Cap violations are reported *with the cap name, the measured value and the limit*, so
//! "we stopped it" is inspectable rather than implied by absence of a crash.
//!
//! Run: `CARGO_TARGET_DIR=~/.cache/jtl0-target cargo test --test g12_hostile -- --nocapture`
//! Red demo (gate machinery): `cargo test --features fault-span --test g12_hostile`.

use jtl0::admit::{load, Caps, Mode, Policy, RefusalKind, Rule};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::parse::{
    parse_policy, ParseError, MAX_DEF_DEPTH, MAX_DEPTH, MAX_EXPANSION_UNITS, MAX_NODES,
    MAX_SOURCE_BYTES, MAX_TOKENS,
};
use jtl0::pattern;
use jtl0::value::{Schema, Sort, TextIntern, Value};
use std::sync::Mutex;
use std::time::Instant;

mod common;

// ---- the counting allocator: the shared, **per-thread** one -------------------
//
// This binary used to own its counting `#[global_allocator]` and to close every window against
// process-wide `AtomicU64` counters. That is the defect: a window then meant "everything this
// process allocated while it was open", so libtest's per-test bookkeeping and a sibling test's
// parses were charged against `MAX_ALLOC_PER_PARSE`. `g12_hostile` has four `#[test]` functions
// `g12_caps_fire_at_the_declared_numbers` parses the **same corpus** the ceiling test parses, so on
// the default multi-thread harness the two sets of windows overlap and each inflates the other. The
// tallies now come from `common::measure`: a window is charged to the thread that opened it,
// what every other thread allocated inside the same interval is published next to it as
// `foreign_allocs` instead of being folded into the claim. Gate G48
// (`g48_every_allocation_window_is_per_thread_and_publishes_foreign_allocs`) is what stops this
// binary growing a process-wide window again.
#[global_allocator]
static COUNTING: common::measure::Counting = common::measure::Counting;

/// Serialises the arms that publish a shared table (poisoning ignored: a failed test has already
/// failed). Since the *windows* are per-thread, which is the property this mutex used to be
/// imitating; it stays because the printed corpus table is one table, and `foreign_allocs` says
/// what other threads did inside each window.
static MEASURE: Mutex<()> = Mutex::new(());

fn measure_lock() -> std::sync::MutexGuard<'static, ()> {
    MEASURE.lock().unwrap_or_else(|e| e.into_inner())
}

/// The declared ceilings for **one** hostile parse. Deliberately far below "whatever
/// machine has": a 131 072-token vector is ~2 MiB, the node cap bounds the AST to a few
/// hundred KiB, and every hostile input here is > 100 KiB of source.
const MAX_ALLOC_PER_PARSE: u64 = 20_000;
const MAX_ALLOC_BYTES_PER_PARSE: u64 = 32 * 1024 * 1024;
const MAX_PARSE_MS: u128 = 900;
const MAX_CORPUS_MS: u128 = 4_000;

struct Outcome {
    err: ParseError,
    /// Allocations this thread made inside the window (: the per-thread tally, not
    /// process-wide one).
    allocs: u64,
    bytes: u64,
    live: u64,
    /// Allocations by other threads inside the same interval: harness bookkeeping, a sibling test's
    /// parse. Published, never charged to the ceiling.
    foreign: u64,
    ms: u128,
}

/// Parse `src` inside a **per-thread** allocation window (`common::measure::mark`), dropping
/// result inside the window too, so `live` is what the parse leaves behind rather than what it
/// borrows.
fn measure_parse(src: &str) -> Outcome {
    let _g = measure_lock();
    let w = common::measure::mark();
    let t0 = Instant::now();
    let res = {
        let mut intern = TextIntern::new();
        parse_policy(src, &mut intern)
    };
    // Read the tallies before anything else this thread does, so the window is not charged for
    // harness's own work (the lesson, applied here too).
    let ms = t0.elapsed().as_millis();
    let allocs = w.allocs();
    let bytes = w.bytes();
    let freed = w.freed_bytes();
    let foreign = w.foreign_allocs();
    let err = match res {
        Ok(p) => panic!(
            "G12 RED: a hostile input parsed cleanly ({} tokens, {} nodes): {:?}",
            p.stats.tokens,
            p.stats.nodes,
            &src[..64.min(src.len())]
        ),
        Err(e) => e,
    };
    Outcome { err, allocs, bytes, live: bytes.saturating_sub(freed), foreign, ms }
}

// ---- the corpus --------------------------------------------------------------------

struct Case {
    name: &'static str,
    /// A substring that `expected` must contain (the cap name or the construct wanted).
    expected: &'static str,
    /// The exact text the reported span must address (`None` = span length not pinned).
    found: Option<&'static str>,
    src: String,
}

const HEAD: &str = "event k(n: int, t: text)\nguard a { n >= 1 }\nguard b { n <= 4 }\n";

/// `n` `all` leaves in a *balanced* `;` tree: depth `O(log n)`, nodes `2n-1`. A flat
/// chain would hit `MAX_DEPTH` (64) long before `MAX_NODES` (4 096), which would make
/// these cases measure the wrong cap.
fn balanced_all(n: usize) -> String {
    if n <= 1 {
        "all".to_string()
    } else {
        let left = n / 2;
        format!("({} ; {})", balanced_all(left), balanced_all(n - left))
    }
}

fn rule(pat: &str) -> String {
    format!("{HEAD}require r1 {pat};\n")
}

fn corpus() -> Vec<Case> {
    let mut c: Vec<Case> = Vec::new();

    // 1. 100 000-deep nesting: the token cap fires during lexing, before a single node
    //    exists, so the parser never recurses at all on this input.
    c.push(Case {
        name: "deep-nesting-100k",
        expected: "MAX_TOKENS",
        found: Some(")"),
        src: format!("{HEAD}require r1 {}a{};\n", "(".repeat(100_000), ")".repeat(100_000)),
    });
    // 2. deep enough for the token cap to miss it, so the *depth* cap must fire: inside
    //    the parser, before the node exists, and therefore before any recursion that
    //    `Drop`, `pattern::span` or `render` would have to survive.
    c.push(Case {
        name: "deep-nesting-40k",
        expected: "MAX_DEPTH",
        found: Some("("),
        src: format!("{HEAD}require r1 {}a{};\n", "(".repeat(40_000), ")".repeat(40_000)),
    });
    // 3. a 1 MiB literal: refused by the source cap, before the lexer runs.
    c.push(Case {
        name: "literal-1MiB",
        expected: "MAX_SOURCE_BYTES",
        found: None,
        src: format!("{HEAD}guard c {{ t == \"{}\" }}\nrequire r1 a ;\n", "x".repeat(1_048_576)),
    });
    // 4. `def` fan-out bomb: dies at the call site that overpays its expansion budget.
    let wide_body = balanced_all(300);
    c.push(Case {
        name: "def-fanout-bomb",
        expected: "MAX_EXPANSION_UNITS",
        found: Some("w2"),
        src: format!(
            "{HEAD}def w2() {{ {wide_body} }}\ndef big() {{ w2() ; w2() ; w2() ; w2() }}\nrequire r1 big() ;\n"
        ),
    });
    // 5. the same weight written by hand: the node cap catches it, at expansion time
    //    the body itself.
    let huge_body = balanced_all(4_200);
    c.push(Case {
        name: "node-bomb-4200-nodes",
        expected: "MAX_NODES",
        found: None,
        src: format!("{HEAD}def wide() {{ {huge_body} }}\nrequire r1 wide() ;\n"),
    });
    // 6. `def` chain 12 deep.
    let mut chain = String::new();
    chain.push_str("def c0(?x) { ?x }\n");
    for i in 1..12 {
        chain.push_str(&format!("def c{i}(?x) {{ c{}(?x) }}\n", i - 1));
    }
    c.push(Case {
        name: "def-chain-12-deep",
        expected: "MAX_DEF_DEPTH",
        found: None,
        src: format!("{HEAD}{chain}require r1 c11(a) ;\n"),
    });
    // 7. a self-recursive def: a name error (a def body may only call earlier defs), with
    //    a note that says which cap would have caught it anyway.
    c.push(Case {
        name: "def-self-recursive",
        expected: "declared def",
        found: Some("f"),
        src: format!("{HEAD}def f(?x) {{ f(?x) }}\nrequire r1 a ;\n"),
    });
    // 8. unterminated string literal.
    c.push(Case {
        name: "unterminated-string",
        expected: "a closing",
        found: Some("\"open"),
        src: format!("{HEAD}guard c {{ t == \"open\nrequire r1 a ;\n"),
    });
    // 9. a glyph the language does not have.
    c.push(Case {
        name: "stray-glyph-dollar",
        expected: "a pattern or guard primary",
        found: Some("$"),
        src: rule("$x"),
    });
    // 10. a unicode confusable in an identifier (`gо` with a Cyrillic `о`).
    c.push(Case {
        name: "unicode-confusable-identifier",
        expected: "an ASCII identifier character",
        found: Some("о"),
        src: format!("{HEAD}guard gо {{ n >= 1 }}\nrequire r1 a ;\n"),
    });
    // 11. duplicate field declaration in one event kind.
    c.push(Case {
        name: "duplicate-field",
        expected: "fresh field name",
        found: Some("n"),
        src: "event k(n: int, n: bool)\nguard a { n >= 1 }\nrequire r1 a ;\n".to_string(),
    });
    // 12. event arity above MAX_FIELDS_PER_KIND.
    c.push(Case {
        name: "too-many-fields",
        expected: "MAX_FIELDS_PER_KIND",
        found: Some("f9"),
        src: "event k(f1: int, f2: int, f3: int, f4: int, f5: int, f6: int, f7: int, f8: int, f9: int)\nrequire r1 all ;\n".to_string(),
    });
    // 13. def arity mismatch.
    c.push(Case {
        name: "def-arity-mismatch",
        expected: "1 def argument(s)",
        found: Some("one"),
        src: format!("{HEAD}def one(?x) {{ ?x }}\nrequire r1 one(a, a) ;\n"),
    });
    // 14. an empty rule (no pattern at all).
    c.push(Case {
        name: "empty-rule",
        expected: "a pattern after `;`",
        found: Some(";"),
        src: format!("{HEAD}require r1 ;\n"),
    });
    // 15. trailing garbage after a complete policy. An *identifier* after a rule's `;`
    //     is read as a pattern continuation (`a ; b` is a sequence), so it lands in
    //     unknown-guard payload instead; garbage that cannot continue a pattern reaches
    //     the item loop, which is the case pinned here.
    c.push(Case {
        name: "trailing-garbage",
        expected: "a declaration",
        found: Some(")"),
        src: format!("{HEAD}require r1 a ;\nrequire r2 b ;\n)\n"),
    });
    // 16. an unbalanced brace.
    c.push(Case {
        name: "unbalanced-brace",
        expected: "`}`",
        found: Some(";"),
        src: format!("{HEAD}guard c {{ n >= 1 ;\nrequire r1 a ;\n"),
    });
    // 17. a missing operator between two primaries.
    c.push(Case {
        name: "missing-operator",
        expected: "`;` to terminate the rule",
        found: Some("b"),
        src: rule("a b"),
    });
    // 18. 100 000 postfix stars: a chain built by a *loop*, so this case is the proof
    //     that the depth cap counts built depth and not C-stack frames.
    c.push(Case {
        name: "deep-star-chain-100k",
        expected: "MAX_DEPTH",
        found: Some("*"),
        src: rule(&format!("a{}", "*".repeat(100_000))),
    });
    // 19. bounded star `P[2..4]`: no AST node in this slice.
    c.push(Case {
        name: "bounded-star-no-node",
        expected: "the end of the pattern",
        found: Some("["),
        src: rule("a[2..4]"),
    });
    // 20. sliding count `#(a)[1..4] <= 2`: Tier 2, not the certified core.
    c.push(Case {
        name: "sliding-count-tier2",
        expected: "`==`, `<=` or `>=`",
        found: Some("["),
        src: rule("#(a)[1..4] <= 2"),
    });
    // 21. a deep guard tree (100 000 `!`): the guard ladder is capped too.
    c.push(Case {
        name: "deep-guard-negation-100k",
        expected: "MAX_DEPTH",
        found: Some("!"),
        src: format!("event k(n: int)\nguard a {{ {}n >= 1 }}\nrequire r1 a ;\n", "!".repeat(100_000)),
    });
    c
}

// ---- the gate ----------------------------------------------------------------------

#[test]
fn g12_every_hostile_input_is_refused_within_the_caps() {
    let cases = corpus();
    assert!(cases.len() >= 10, "the corpus must be at least 10 cases: {}", cases.len());
    let mut rows: Vec<String> = Vec::new();
    let mut worst_allocs = 0u64;
    let mut worst_bytes = 0u64;
    let mut worst_live = 0u64;
    let mut worst_ms = 0u128;
    let mut foreign_total = 0u64;
    // the wall-clock ceilings are asserted only under the pinned runner.** `MAX_PARSE_MS`
    // (900 ms / case) and `MAX_CORPUS_MS` (4 000 ms / corpus) are load-sensitive, and a whole-suite run
    // executes 45 test binaries concurrently; gate G48 forbids a wall-clock ceiling outside
    // `JTL0_NS_ARMS`-gated code. `tools/g12-run.sh` sets that variable behind `load_gate` +
    // `run_pinned`, which is where these two bars are actually graded; outside it the milliseconds
    // are printed with the load they came from and asserted never. The **allocation** ceilings are
    // not load-sensitive, so they stay asserted in every mode.
    let ns_arms = common::ns_arms_on();
    if ns_arms {
        let l = common::publish_gate("g12_hostile");
        println!("G12 tag=publish_gate ok: the ms arms below are publishable | {}", l.stamp());
    } else {
        println!(
            "G12 tag=ns_arms_off ms printed for the record; the ms ceilings live in tools/g12-run.sh | {}",
            common::sample().stamp(),
        );
    }
    let t_all = Instant::now();
    for case in &cases {
        let o = measure_parse(&case.src);
        // structured: span, line, col, expected, found, note
        assert!(o.err.span.0 <= o.err.span.1, "{}: reversed span {:?}", case.name, o.err.span);
        assert!(o.err.span.1 <= case.src.len(), "{}: span past end of input: {:?}", case.name, o.err.span);
        assert!(o.err.line >= 1 && o.err.col >= 1, "{}: line/col not computed: {:?}", case.name, o.err);
        assert!(!o.err.expected.is_empty() && !o.err.found.is_empty(), "{}: empty payload field: {}", case.name, o.err);
        assert!(!o.err.note.is_empty(), "{}: a refusal with no note is an error string, not a payload: {}", case.name, o.err);
        assert!(
            o.err.expected.contains(case.expected),
            "{}: expected `{}` in the payload: {:#?}",
            case.name,
            case.expected,
            o.err
        );
        // the span must address the offending token, not something near it
        if let Some(want) = case.found {
            assert_eq!(
                o.err.slice(&case.src),
                Some(want),
                "{}: the reported span does not address `{want}`: {:?}",
                case.name,
                o.err.span
            );
        }
        // measured bounds: allocation, in every mode, against the **per-thread** tally
        assert!(o.allocs <= MAX_ALLOC_PER_PARSE, "{}: {} allocations, ceiling {MAX_ALLOC_PER_PARSE}", case.name, o.allocs);
        assert!(o.bytes <= MAX_ALLOC_BYTES_PER_PARSE, "{}: {} bytes allocated, ceiling {MAX_ALLOC_BYTES_PER_PARSE}", case.name, o.bytes);
        if ns_arms {
            assert!(o.ms <= MAX_PARSE_MS, "{}: {} ms, ceiling {MAX_PARSE_MS} ms", case.name, o.ms);
        }
        worst_allocs = worst_allocs.max(o.allocs);
        worst_bytes = worst_bytes.max(o.bytes);
        worst_live = worst_live.max(o.live);
        worst_ms = worst_ms.max(o.ms);
        foreign_total += o.foreign;
        rows.push(format!(
            "{:<28} src {:>7} B  {:>6} allocs  {:>9} B  live {:>7} B  foreign {:>4}  {:>3} ms  expected {:?}",
            case.name,
            case.src.len(),
            o.allocs,
            o.bytes,
            o.live,
            o.foreign,
            o.ms,
            o.err.expected
        ));
    }
    let corpus_ms = t_all.elapsed().as_millis();
    println!("G12 hostile corpus: {} cases (caps: MAX_SOURCE_BYTES={MAX_SOURCE_BYTES} MAX_TOKENS={MAX_TOKENS} MAX_NODES={MAX_NODES} MAX_DEPTH={MAX_DEPTH} MAX_DEF_DEPTH={MAX_DEF_DEPTH} MAX_EXPANSION_UNITS={MAX_EXPANSION_UNITS})", cases.len());
    for r in &rows {
        println!("  {r}");
    }
    println!(
        "G12 worst case: {worst_allocs} allocs, {worst_bytes} B allocated, {worst_live} B live, {worst_ms} ms; corpus total {corpus_ms} ms"
    );
    // The machine-readable line `tools/g12-run.sh` grades: per-thread tallies plus the foreign
    // tally, so a published allocation number cannot be read as exclusive.
    println!(
        "G12 tag=windows cases={} worst_allocs={worst_allocs} worst_bytes={worst_bytes} \
         worst_live={worst_live} worst_ms={worst_ms} corpus_ms={corpus_ms} \
         foreign_allocs_total={foreign_total} ns_arms={}",
        cases.len(),
        ns_arms as u8,
    );
    if ns_arms {
        assert!(corpus_ms <= MAX_CORPUS_MS, "G12 RED: the corpus took {corpus_ms} ms, ceiling {MAX_CORPUS_MS} ms");
    }
}

#[test]
fn g12_caps_fire_at_the_declared_numbers() {
    // Each cap must actually bind at its own number, not at a neighbouring one, or
    // published table in `parse.rs` is a guess.
    let cases = corpus();
    let named = |needle: &str| -> Vec<String> {
        cases
            .iter()
            .filter(|c| c.expected.contains(needle))
            .map(|c| c.name.to_string())
            .collect()
    };
    for cap in [
        "MAX_SOURCE_BYTES",
        "MAX_TOKENS",
        "MAX_NODES",
        "MAX_DEPTH",
        "MAX_DEF_DEPTH",
        "MAX_EXPANSION_UNITS",
    ] {
        let bound = named(cap);
        assert!(!bound.is_empty(), "no corpus case binds {cap}: the cap is untested");
        println!("G12 cap {cap} bound by: {}", bound.join(", "));
    }
    // and the payload states the limit it hit
    for cap in corpus() {
        let limit = [("MAX_SOURCE_BYTES", MAX_SOURCE_BYTES), ("MAX_TOKENS", MAX_TOKENS),
                     ("MAX_NODES", MAX_NODES), ("MAX_DEPTH", MAX_DEPTH),
                     ("MAX_DEF_DEPTH", MAX_DEF_DEPTH), ("MAX_EXPANSION_UNITS", MAX_EXPANSION_UNITS)]
            .iter()
            .find(|(n, _)| cap.expected == *n)
            .map(|(_, v)| *v);
        if let Some(limit) = limit {
            let o = measure_parse(&cap.src);
            assert!(
                o.err.expected.contains(&format!("<= {limit}")),
                "{}: the payload must name the limit {limit}: {}",
                cap.name,
                o.err.expected
            );
            assert!(
                !o.err.found.is_empty() && o.err.found != "0",
                "{}: the payload must state what was measured: {}",
                cap.name,
                o.err.found
            );
        }
    }
}

// ---- the refusals that are *not* parse errors --------------------------------------

/// Two hostile shapes are **not** syntax faults: they build an AST, and `admit` refuses
/// them with the full payload. The parser's job in that case is to leave a trail:
/// span of the rule that `admit` will name.
#[test]
fn g12_semantic_faults_are_admit_refusals_located_by_a_parse_span() {
    let mut intern = TextIntern::new();

    // unknown field reference: the resolvability side condition, not a syntax error
    let src = "event k(n: int)\nguard a { missing > 3 }\nrequire r1 a ;\n";
    let p = parse_policy(src, &mut intern).ok().expect("an unknown field is not a syntax error");
    let out = load(&p.policy, &Caps::default(), 32);
    assert_eq!(out.refusals.len(), 1, "{:?}", out.refusals);
    let r = &out.refusals[0];
    assert_eq!(r.kind, RefusalKind::UnresolvedField);
    assert_eq!(r.rule_id, "r1");
    assert!(r.measured.contains("missing"), "payload names the field: {r}");
    assert!(r.cap.contains("every guard must resolve"), "payload names the law: {r}");
    let sp = p.spans.rule("r1").expect("rule span");
    assert_eq!(&src[sp.0..sp.1], "require r1 a ;");
    let gsp = p.spans.guard("a").expect("guard span");
    assert_eq!(&src[gsp.0..gsp.1], "guard a { missing > 3 }");

    // degenerate window parameters (`lo > hi`): parsed, then refused at load
    let src2 = rule("past[5..2] a");
    let p2 = parse_policy(&src2, &mut intern).ok().expect("lo > hi is a load refusal, not a syntax error");
    let out2 = load(&p2.policy, &Caps::default(), 32);
    assert_eq!(out2.refusals.len(), 1, "{:?}", out2.refusals);
    assert_eq!(out2.refusals[0].kind, RefusalKind::WindowParams);
    assert!(out2.refusals[0].cap.contains("lo <= hi"));
    let sp2 = p2.spans.rule("r1").expect("rule span");
    assert_eq!(&src2[sp2.0..sp2.1], "require r1 past[5..2] a;");

    // an atom of two literals: parsed (the AST holds it), refused at load
    let src3 = "event k(n: int)\nguard a { 1 == 2 }\nrequire r1 a ;\n";
    let p3 = parse_policy(src3, &mut intern).ok().expect("two literals parse");
    let out3 = load(&p3.policy, &Caps::default(), 32);
    assert_eq!(out3.refusals[0].kind, RefusalKind::GuardTyping, "{:?}", out3.refusals);
    assert!(out3.refusals[0].measured.contains("two literals"), "{}", out3.refusals[0]);

    // and a policy-wide `~` at the tail root is *accepted* (law L1 lifts it), so
    // corpus above cannot be read as "`~` is banned everywhere"
    let src4 = rule("~ a");
    let p4 = parse_policy(&src4, &mut intern).ok().expect("`~` at the tail root parses");
    let out4 = load(&p4.policy, &Caps::default(), 32);
    assert!(out4.accepted(), "{:?}", out4.refusals);
    assert_eq!(out4.loaded.rules[0].author_mode, Mode::Require);
    assert_eq!(out4.loaded.rules[0].mode, Mode::Forbid, "law L1 lifted the complement into the mode");
    let _ = (p, pattern::Pattern::All);
}

/// A policy built by the API and one built by the parser must be the same policy: this is
/// the shape every later gate (G14) relies on, stated here in one line.
#[test]
fn g12_builder_and_parser_agree_on_the_shape_of_a_refusal() {
    let mut s = Schema::new();
    let _ = s.add_kind("k", &[("n", Sort::Int)]);
    let mut p = Policy::new(s);
    let g = p.add_guard("a", g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1))));
    let mut r = Rule::new("r1", Mode::Require, pattern::past(5, 2, g));
    r.horizon_declared = Some(4);
    p.add_rule(r);
    let out = load(&p, &Caps::default(), 32);
    assert_eq!(out.refusals[0].kind, RefusalKind::WindowParams);
    let mut intern = TextIntern::new();
    let text = jtl0::render::render_policy(&p, &intern);
    let parsed = parse_policy(&text, &mut intern).ok().expect("the same shape as source");
    assert_eq!(parsed.policy, p, "render -> parse is identity on this shape");
    let out2 = load(&parsed.policy, &Caps::default(), 32);
    assert_eq!(out2.refusals[0].kind, out.refusals[0].kind);
    assert_eq!(out2.refusals[0].measured, out.refusals[0].measured, "the refusal payload must not depend on how the policy was written");
}
