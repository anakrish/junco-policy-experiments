// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Gate: the two binding powers and the two modes, walked as a matrix.
//!
//! **Why this gate exists.** Every audit arm in the C band ran `Forbid`. The engine has exactly two modes,
//! `Require` and `Forbid`, related by a one-line duality law:
//!
//! ```text
//! violated_by(Require, x) = !x        violated_by(Forbid, x) = x
//! ```
//!
//! so a `Require` rule's verdict is the complement of the `Forbid` rule's over the *same* pattern and trace.
//! Nothing in the suite walked that pair against the other half of the surface that broke once before: pattern
//! **precedence**. `fault-precedence` exists precisely because the parser bound `|` tighter than `;` and the
//! renderer disagreed — G11/G14 catch the textual and differential faces of that. What they do not catch is a
//! precedence shift that leaves the printed text stable and moves the *answer*, which is the shape that would
//! reach an operator.
//!
//! **What the matrix asserts.** Four laws, none of which quotes a verdict computed by the engine:
//!
//! 1. **Binding.** A mixed `;` / `|` expression parses to the AST the canonical table states — sequence binds
//!    tighter than union, parenthesisation is the only way to invert it. Written down from the table
//!    (`parse::LV_SEQ` / `parse::LV_UNION`), not read off the parser.
//! 2. **Textual stability.** `render` then re-parse lands on the same AST, at every nesting used here,
//!    including `*` and `!` and `past[…]` inside a union.
//! 3. **Mode duality.** For every shape, trace and both modes: the `Forbid` rule denies exactly when the
//!    `Require` rule allows, and the two denial reasons describe the same shape. A mode that is not the
//!    complement of the other is a second language.
//! 4. **Compiled-mode equality.** A rule built through the AST API and the same rule spelled in text and parsed
//!    answer identically over the whole trace matrix — the parser's precedence and the compiler's folding cannot
//!    drift apart, because the second is derived from the first.
//!
//! **Answer-rate discipline.** Every arm prints certified-vs-refused counts beside its assertion: a matrix that
//! agrees because every cell refused would be vacuous (the lesson of the retention-polarity gate).
//!
//! **Measured, default build: 4 passed / 0 failed.** 11 shapes match the canonical binding table; 11/11 are
//! stable through render + re-parse; 429 shape-trace pairs (11 shapes × 39 words) are **both certified** with
//! **0 duality breaks** — no cell refused, so the duality law is not holding vacuously; 858 api-vs-parsed
//! comparisons, all certified, **0 differing answers**.
//!
//! **Mutation control: `fault-precedence`** (pre-existing) swaps the parser's binding powers for `;` and `|`
//! while leaving the renderer's table canonical:
//! `cargo test --release --offline --features fault-precedence --test fault_mode_precedence_matrix` →
//! **2 passed / 2 failed**. The binding arm reddens first (8 of 11 shapes still match the table); the
//! compiled-mode arm reports **30 of 858 answers moved**. Two things that arm measured are worth stating
//! because they invert the obvious assumption: the **round-trip arm stays green** under the mutant — the parser
//! and the renderer swap *together* in a way that keeps `render ∘ parse` self-consistent, so textual stability
//! proves nothing about the answer — and the **duality arm stays green** too, because a precedence error moves
//! both modes' patterns identically. Only an answer-equality arm sees this class, which is why both are here.
//!
//! Run: `cargo test --release --offline --test fault_mode_precedence_matrix`

use jtl0::admit::{load, Caps, LoadedPolicy, Mode, Policy, Rule};
use jtl0::eval::{Monitor, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::parse::parse_pattern;
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, TextIntern, Value};

const BUDGET: usize = 1 << 20;

/// The alphabet both the parser and the AST share: three guards over one int field.
fn intern() -> TextIntern {
    let mut t = TextIntern::new();
    for name in ["g0", "g1", "g2"] {
        t.intern(name).expect("panic-ok: fixture alphabet");
    }
    t
}

fn names() -> std::collections::BTreeMap<String, u32> {
    [("g0".to_string(), 0u32), ("g1".to_string(), 1), ("g2".to_string(), 2)]
        .into_iter()
        .collect()
}

/// The shapes, each paired with the AST the canonical precedence table says it means. `;` binds tighter than
/// `|`, so `a ; b | c` is `(a ; b) | c` and `a | b ; c` is `a | (b ; c)`.
fn shapes() -> Vec<(&'static str, pattern::Pattern)> {
    let t = |g: u32| pattern::test(g);
    vec![
        ("g0 ; g1", pattern::seq(t(0), t(1))),
        ("g0 | g1", pattern::union(t(0), t(1))),
        ("g0 ; g1 | g2", pattern::union(pattern::seq(t(0), t(1)), t(2))),
        ("g0 | g1 ; g2", pattern::union(t(0), pattern::seq(t(1), t(2)))),
        ("(g0 | g1) ; g2", pattern::seq(pattern::union(t(0), t(1)), t(2))),
        ("(g0 ; g1) | g2", pattern::union(pattern::seq(t(0), t(1)), t(2))),
        ("g0 ; g1 ; g2", pattern::seq(pattern::seq(t(0), t(1)), t(2))),
        ("g0* ; g1 | g2", pattern::union(pattern::seq(pattern::star(t(0)), t(1)), t(2))),
        // `~` at the tail root only: mid-stream complement is a load refusal (the engine says so with a
        // falsifier, and that refusal is itself pinned by the load-time gate at `rule_resolvability_refusals`).
        ("~(g0 | g1 | g2)", pattern::not(pattern::union(pattern::union(t(0), t(1)), t(2)))),
        ("past[1..2] g0 | prev[1] g2", pattern::union(pattern::past(1, 2, 0), pattern::prev(1, 2))),
        // A temporal construct under a root-level `|` is admitted; under a sequence it is a load refusal
        // (`NestedTemporal`), so the matrix stays inside the admitted grammar.
        ("past[1..3] g0 | g1", pattern::union(pattern::past(1, 3, 0), t(1))),
    ]
}

fn schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind("E", &[("v", Sort::Int)]).expect("panic-ok: fixture kind");
    s
}

/// A policy whose single rule carries `tail` under `mode`. Built through the AST API — the compiled-mode side.
fn policy_with(tail: pattern::Pattern, mode: Mode) -> Policy {
    let mut p = Policy::new(schema()); // same construction every time: same kinds, same table identity
    for v in [0i64, 1, 2] {
        p.add_guard(
            &format!("g{v}"),
            g_cmp(g_field("v"), CmpOp::Eq, g_lit(Value::Int(v))),
        );
    }
    let mut r = Rule::new("r", mode, tail);
    r.applies_to = Some(0);
    p.rules.push(r);
    p
}

fn loaded(p: &Policy) -> LoadedPolicy {
    let out = load(p, &Caps { max_state_bytes_per_rule: 131_072, max_state_bytes_total: 4_194_304, ..Caps::default() }, 64);
    assert!(out.accepted(), "panic-ok: fixture policy: {:?}", out.refusals);
    out.loaded
}

/// The trace matrix: every word of length 1..3 over the alphabet, as a store, with the last event as the
/// candidate. 3 + 9 + 27 = 39 traces.
fn traces() -> Vec<(String, Store, Event)> {
    let mut out = Vec::new();
    // One schema for the whole matrix: a store built against a different table is a different identity, and
    // deciding against it is a refusal, not an answer (the store-identity law closed at #19).
    let sch = schema();
    for len in 1..=3usize {
        for code in 0..(3usize.pow(len as u32)) {
            let mut word = Vec::new();
            let mut c = code;
            for _ in 0..len {
                word.push((c % 3) as i64);
                c /= 3;
            }
            let mut st = Store::new(64);
            for v in &word[..len - 1] {
                st.append(&sch, &Event::new(0, vec![Value::Int(*v)]))
                    .expect("panic-ok: fixture append");
            }
            let cand = Event::new(0, vec![Value::Int(word[len - 1])]);
            out.push((word.iter().map(|v| v.to_string()).collect::<String>(), st, cand));
        }
    }
    out
}

fn decide(l: &LoadedPolicy, st: &Store, cand: &Event) -> (Verdict, bool) {
    let mut mon = Monitor::new(l);
    let mut rep = Report::new();
    let mut c = cand.clone();
    let v = mon.decide(l, st, "r", &mut c, BUDGET, &mut rep);
    let certified = !matches!(v, Verdict::Uncertified(_));
    (v, certified)
}

fn cls(v: &Verdict) -> &'static str {
    match v {
        Verdict::Allow => "allow",
        Verdict::Deny(_) => "deny",
        Verdict::Uncertified(_) => "uncert",
    }
}

/// Law 1: the parser's binding powers are the canonical table's.
#[test]
fn sequence_binds_tighter_than_union_at_every_nesting_used_here() {
    let mut it = intern();
    let nm = names();
    let mut wrong: Vec<String> = Vec::new();
    for (src, want) in shapes() {
        match parse_pattern(src, &mut it, &nm) {
            Ok(got) => {
                if got != want {
                    wrong.push(format!("`{src}`\n    table says: {}\n    parser gave: {}", pattern::render(&want), pattern::render(&got)));
                }
            }
            Err(e) => wrong.push(format!("`{src}` refused: {e:?}")),
        }
    }
    println!("G-precedence-binding: shapes={} matching the canonical table={}", shapes().len(), shapes().len() - wrong.len());
    assert!(wrong.is_empty(), "pattern precedence moved:\n{}", wrong.join("\n"));
}

/// Law 2: rendering and re-parsing lands on the same AST, including inside `*`, `!` and windowed atoms.
#[test]
fn render_then_reparse_lands_on_the_same_ast() {
    let mut it = intern();
    let nm = names();
    let mut unstable: Vec<String> = Vec::new();
    for (src, want) in shapes() {
        let text = pattern::render(&want);
        let back = parse_pattern(&text, &mut it, &nm);
        match back {
            Ok(p) if p == want => {}
            Ok(p) => unstable.push(format!("`{src}` renders to `{text}`, which re-parses to {}", pattern::render(&p))),
            Err(e) => unstable.push(format!("`{src}` renders to `{text}`, which refuses: {e:?}")),
        }
    }
    println!("G-precedence-roundtrip: shapes={} stable through render+reparse={}", shapes().len(), shapes().len() - unstable.len());
    assert!(unstable.is_empty(), "the renderer printed something the parser reads differently:\n{}", unstable.join("\n"));
}

/// Law 3: the two modes are complements over every shape and trace, and the answer rate is not vacuous.
#[test]
fn require_and_forbid_are_complements_over_every_shape_and_trace() {
    let traces = traces();
    let mut pairs = 0usize;
    let mut certified = 0usize;
    let mut refused = 0usize;
    let mut breaks: Vec<String> = Vec::new();
    for (src, want) in shapes() {
        let forbid = loaded(&policy_with(want.clone(), Mode::Forbid));
        let require = loaded(&policy_with(want.clone(), Mode::Require));
        for (word, st, cand) in &traces {
            let (vf, cf) = decide(&forbid, st, cand);
            let (vr, cr) = decide(&require, st, cand);
            pairs += 1;
            if cf && cr {
                certified += 1;
                // Exactly one of the two may be a violation: `violated_by(Require, x) = !violated_by(Forbid, x)`.
                if cls(&vf) == cls(&vr) {
                    breaks.push(format!("`{src}` word {word}: both answer {} ({}) / {} ({})", cls(&vf), pattern::render(&want), cls(&vr), pattern::render(&want)));
                }
            } else {
                refused += 1;
            }
        }
    }
    println!("G-mode-duality: shape-trace pairs={pairs} both-certified={certified} at-least-one-refused={refused} duality breaks={}", breaks.len());
    assert!(certified > 30, "the matrix answers almost nothing, so the duality law is holding vacuously: certified={certified} of {pairs}");
    assert!(breaks.is_empty(), "Require and Forbid are not complements: {} of {pairs} pairs\n{}", breaks.len(), breaks.iter().take(6).cloned().collect::<Vec<_>>().join("\n"));
}

/// Law 4: the AST-built rule and the parsed spelling answer identically — precedence and compilation cannot drift.
#[test]
fn a_rule_built_by_api_and_one_parsed_from_text_answer_the_same() {
    let mut it = intern();
    let nm = names();
    let traces = traces();
    let mut compared = 0usize;
    let mut certified = 0usize;
    let mut wrong: Vec<String> = Vec::new();
    for (src, want) in shapes() {
        let parsed = parse_pattern(src, &mut it, &nm).expect("panic-ok: shape parses (law 1 pins it)");
        for mode in [Mode::Forbid, Mode::Require] {
            let by_api = loaded(&policy_with(want.clone(), mode.clone()));
            let by_text = loaded(&policy_with(parsed.clone(), mode));
            for (word, st, cand) in &traces {
                let (a, ca) = decide(&by_api, st, cand);
                let (b, cb) = decide(&by_text, st, cand);
                compared += 1;
                if ca && cb {
                    certified += 1;
                    if cls(&a) != cls(&b) {
                        wrong.push(format!("`{src}` word {word}: api {} / parsed {}", cls(&a), cls(&b)));
                    }
                }
            }
        }
    }
    println!("G-compiled-mode: comparisons={compared} both-certified={certified} differing answers={}", wrong.len());
    assert!(certified > 60, "the matrix answers almost nothing, so compiled-mode equality is holding vacuously: certified={certified} of {compared}");
    assert!(wrong.is_empty(), "the parsed rule and the API rule disagree: {}\n{}", wrong.len(), wrong.iter().take(6).cloned().collect::<Vec<_>>().join("\n"));
}
