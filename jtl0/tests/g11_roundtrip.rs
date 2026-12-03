// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G11 — round-trip: `parse(render(ast)) == ast`, and the parser's output is
//! fixed point of the renderer.**
//!
//! Two directions, both required
//!
//! * **AST → text → AST** for a corpus that includes every policy shape used by G1 (
//!   400-case differential corpus), G2 (the span-liars), G3 (the reserve corpus), G4
//!   (truncation), G5 (the refusal shapes) and G7 (the law pairs). Structural equality,
//!   `Policy == Policy` — not an approximate or printed comparison.
//! * **text → AST → text** for a table of sources: the rendered text is *canonical*, so
//!   `render(parse(src))` equals a hand-written normalized form. That is what pins
//!   associativity, precedence and sugar (`since` with an omitted window, `and`/`or`/`not`
//!   spellings, redundant parentheses) to exactly one spelling each.
//!
//! Why the renderer prints *minimal* parentheses rather than fully parenthesizing:
//! fully parenthesised printer would make the round-trip immune to a precedence bug,
//! gate G15 exists to show that a precedence bug must be visible somewhere. Under
//! `--features fault-precedence` this gate goes red (transcript in), and G14
//! shows the same fault changing *verdicts* — the builder AST is the reference the parser
//! cannot move.
//!
//! Run: `CARGO_TARGET_DIR=~/.cache/jtl0-target cargo test --test g11_roundtrip`

use jtl0::admit::{load, Caps, Mode, Policy, RefusalKind, Rule};
use jtl0::guard::{g_and, g_cmp, g_field, g_lit, g_not, g_or, CmpOp, GuardNode};
use jtl0::parse::{parse_pattern, parse_policy, MAX_DEPTH};
use jtl0::pattern::{self, CountCmp, Pattern};
use jtl0::render::render_policy;
use jtl0::value::{Schema, Sort, TextIntern, Value};
use std::collections::BTreeMap;

const SEED: u64 = 0x2026_1125_5EED;
const CASES: usize = 400;

/// The corpus alphabet, interned in the order `gen::Texts::indexed` mints it, so the symbol for
/// `texts()[i]` is the same identity on both sides. This slice interns at load time only, and the
/// *caller* owns mapping, so a round-trip has to hold the **table** fixed in both directions:
/// re-parsing through a different `TextIntern` is a different set of identities, not the same policy
/// (the text-identity fix closed the point where two tables' ids were interchangeable).
fn alphabet() -> TextIntern {
    let mut t = TextIntern::new();
    for s in jtl0::gen::texts() {
        t.intern(s).expect("intern pool: fixture text stays inside Caps::max_intern_*");
    }
    t
}

fn gnames(p: &Policy) -> BTreeMap<String, u32> {
    p.guards.iter().map(|g| (g.name.clone(), g.id)).collect()
}

// ---- the corpora -------------------------------------------------------------------

/// Every policy the G1 differential runs on.
/// The G1 corpus policies **and the text table their literals were minted by**. The second half is not
/// a convenience: rendering or re-parsing one of these policies with a different `TextIntern` used to
/// look fine, because a bare `Symbol` id let any coincidentally-similar table stand in for the minting
/// one — and the renderer then printed spellings that table never minted.
fn g1_policies() -> (Vec<Policy>, TextIntern) {
    let (cases, intern) = jtl0::gen::corpus_with_table(SEED, CASES);
    (cases.iter().map(|c| c.policy.clone()).collect(), intern)
}

/// G2's eight span-liars plus its control.
fn g2_policy() -> Policy {
    let mut s = Schema::new();
    let _ = s.add_kind("k", &[("n", Sort::Int)]);
    let mut p = Policy::new(s);
    let g = p.add_guard("g0", g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1))));
    let _h = p.add_guard("g1", g_cmp(g_field("n"), CmpOp::Le, g_lit(Value::Int(3))));
    let _ = g;
    let liars: Vec<(&str, Pattern, Option<usize>)> = vec![
        ("star_epsilon", pattern::star(pattern::epsilon()), Some(8)),
        ("star_nullable", pattern::star(pattern::all()), Some(8)),
        ("star_test", pattern::star(pattern::test(0)), Some(8)),
        ("all_in_seq", pattern::seq3(pattern::test(0), pattern::all(), pattern::test(0)), Some(8)),
        ("open_window", pattern::past_open(1, 0), Some(8)),
        ("open_since", pattern::since_open(0, 0, 1), Some(8)),
        ("count_root", pattern::count(1, CountCmp::Le, 2), Some(8)),
        ("star_of_star", pattern::star(pattern::star(pattern::epsilon())), Some(8)),
        ("bounded_control", pattern::past(1, 4, 0), Some(8)),
    ];
    for (id, tail, h) in liars {
        let mut r = Rule::new(id, Mode::Forbid, tail);
        r.horizon_declared = h;
        p.add_rule(r);
    }
    p
}

/// G3's 16-rule reserve corpus.
fn g3_policy() -> Policy {
    let mut s = Schema::new();
    let _ = s.add_kind("k", &[("n", Sort::Int), ("ok", Sort::Bool)]);
    let mut p = Policy::new(s);
    let g = p.add_guard("big", g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1))));
    let h = p.add_guard("ok", g_cmp(g_field("ok"), CmpOp::Eq, g_lit(Value::Bool(true))));
    let tails: Vec<(&str, Pattern)> = vec![
        ("win_tight", pattern::past(1, 4, g)),
        ("win_wide", pattern::past(1, 40, g)),
        ("win_open", pattern::past_open(2, h)),
        ("prev0", pattern::prev(0, g)),
        ("prev_deep", pattern::prev(30, h)),
        ("since_closed", pattern::since(1, 6, g, h)),
        ("since_open", pattern::since_open(3, g, h)),
        ("count_whole", pattern::count(g, CountCmp::Le, 3)),
        ("count_ge_big", pattern::count(h, CountCmp::Ge, 5000)),
        ("count_anchored", pattern::count_since(g, CountCmp::Eq, 2, h)),
        ("regex_test", pattern::test(g)),
        ("regex_seq3", pattern::seq3(pattern::all(), pattern::test(g), pattern::all())),
        ("regex_star", pattern::star(pattern::test(g))),
        (
            "regex_nested",
            pattern::seq(
                pattern::union(pattern::test(g), pattern::epsilon()),
                pattern::star(pattern::test(h)),
            ),
        ),
        ("union_carriers", pattern::union(pattern::past(1, 12, g), pattern::prev(4, h))),
        ("union_mixed", pattern::union(pattern::star(pattern::test(g)), pattern::past(1, 9, h))),
    ];
    for (id, t) in tails {
        p.add_rule(Rule::new(id, Mode::Forbid, t));
    }
    p
}

/// G4's truncation rules.
fn g4_policy() -> Policy {
    let mut s = Schema::new();
    let _ = s.add_kind("k", &[("n", Sort::Int)]);
    let mut p = Policy::new(s);
    let g = p.add_guard("big", g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(5))));
    p.add_rule(Rule::new("ever_big", Mode::Require, pattern::star(pattern::test(g))));
    p.add_rule(Rule::new("recent_big", Mode::Require, pattern::past(1, 3, g)));
    p.add_rule(Rule::new("tiny_window", Mode::Require, pattern::past(1, 1, g)));
    p.add_rule(Rule::new("deep_prev", Mode::Require, pattern::prev(6, g)));
    p
}

/// G5's refusal shapes. They **parse** — the AST represents them — and `admit` is what
/// refuses them, which is exactly the tier discipline G11 is here to keep honest.
///
/// The one G5 shape that is *not* source-representable is the dangling `GuardId`:
/// source references guards by name, so an unknown name never reaches the AST (
/// [`g11_a_dangling_guard_id_is_not_expressible_in_source`]).
fn g5_policy() -> Policy {
    let mut s = Schema::new();
    let _ = s.add_kind("k", &[("n", Sort::Int)]);
    let mut p = Policy::new(s);
    let a = p.add_guard("a", g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1))));
    let b = p.add_guard("b", g_cmp(g_field("n"), CmpOp::Le, g_lit(Value::Int(4))));
    let c = p.add_guard("c", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(2))));
    // G5 names this guard "!b"; the surface requires identifiers, so the round-trip
    // corpus renames it. The rename is declared, not hidden.
    let nb = p.add_guard("not_b", g_not(g_cmp(g_field("n"), CmpOp::Le, g_lit(Value::Int(4)))));
    let _ = (a, b, c, nb);
    let shapes: Vec<(&str, Pattern)> = vec![
        ("mid_not_one_event", pattern::seq3(pattern::test(0), pattern::not(pattern::test(1)), pattern::test(2))),
        ("mid_not_pair", pattern::seq(pattern::test(0), pattern::not(pattern::seq(pattern::test(1), pattern::test(2))))),
        ("inter_nested", pattern::seq(pattern::test(0), pattern::intersect(pattern::test(1), pattern::test(2)))),
        ("inter_root", pattern::intersect(pattern::test(0), pattern::test(1))),
        ("temporal_in_seq", pattern::seq(pattern::test(0), pattern::past(1, 2, 1))),
        ("double_not", pattern::not(pattern::not(pattern::seq(pattern::all(), pattern::test(0))))),
        ("l5_rewrite", pattern::seq3(pattern::test(0), pattern::star(pattern::test(3)), pattern::test(2))),
        ("temporal_at_root", pattern::past(1, 2, 1)),
        ("temporal_under_root_union", pattern::union(pattern::past(1, 2, 1), pattern::prev(1, 0))),
    ];
    for (id, t) in shapes {
        p.add_rule(Rule::new(id, Mode::Forbid, t));
    }
    p
}

/// G7's law pairs (L1 polarity lifting, L5 absence-as-star, and the two wrong rewrites).
fn g7_policy() -> Policy {
    let mut s = Schema::new();
    let _ = s.add_kind("k", &[("n", Sort::Int)]);
    let mut p = Policy::new(s);
    let g = p.add_guard("x", g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1))));
    let gn = p.add_guard("not_x", g_not(g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1)))));
    let contains = |gid: u32| pattern::seq3(pattern::all(), pattern::test(gid), pattern::all());
    p.add_rule(Rule::new("forbid_not_t", Mode::Forbid, pattern::not(contains(g))));
    p.add_rule(Rule::new("require_t", Mode::Require, contains(g)));
    p.add_rule(Rule::new("A_forbid_star_not", Mode::Forbid, pattern::star(pattern::test(gn))));
    p.add_rule(Rule::new("C_wrong_drop_star", Mode::Forbid, pattern::test(gn)));
    p.add_rule(Rule::new("D_wrong_no_negation", Mode::Forbid, pattern::star(pattern::test(g))));
    let mut r = Rule::new("on_read_horizon_9", Mode::Require, pattern::past(1, 9, g));
    r.applies_to = Some(0);
    r.horizon_declared = Some(9);
    p.add_rule(r);
    p
}

fn all_shape_policies() -> Vec<(&'static str, Policy)> {
    vec![
        ("G2 span-liars", g2_policy()),
        ("G3 reserve", g3_policy()),
        ("G4 truncation", g4_policy()),
        ("G5 refusal shapes", g5_policy()),
        ("G7 law pairs", g7_policy()),
    ]
}

// ---- direction 1: ast -> text -> ast ----------------------------------------------

/// The corpus round-trip has to render and re-parse through **the table the corpus literals were
/// minted in**, and this function exists to prove the gate means that rather than merely doing it.
/// `--features fault-roundtrip-second-pool` swaps in a second `TextIntern`, which is the shape this
/// file had before the text-identity fix: it passed 329 of 400 cases because two fresh tables happen to number
/// `gen::texts()` in the same order, so the property was being tested by a coincidence of numbering
/// rather than by the code. Under that feature the render emits `text#<id>@<table>` (the honest
/// disclosure of a symbol the table did not mint) and the re-parse loses the literal, which is what
/// the arm is claiming. `render_through_minting_table` is deliberately named for the requirement.
#[cfg(not(feature = "fault-roundtrip-second-pool"))]
fn render_through_minting_table(p: &jtl0::admit::Policy, minting: &mut TextIntern) -> String {
    render_policy(p, minting)
}

/// The mutant half: render through a fresh table, i.e. the old coincidence.
#[cfg(feature = "fault-roundtrip-second-pool")]
fn render_through_minting_table(p: &jtl0::admit::Policy, _minting: &mut TextIntern) -> String {
    let mut second = TextIntern::new();
    render_policy(p, &mut second)
}

/// A render through the minting table never prints the foreign-symbol marker. Checking it here, rather
/// than only in the identity gate, is what makes the round-trip arm non-accidental: if the render ever
/// goes through another table again, the arm says so directly instead of failing three steps later on
/// a parse error.
fn assert_rendered_in_its_own_table(text: &str, case: usize) {
    assert!(
        !text.contains("text#"),
        "G11 RED: case #{case} rendered through a table that did not mint its literals          (text-table identity): a foreign symbol is disclosed as `text#<id>@<table>`, so the re-parse below          cannot recover it. Render through the minting table — `gen::corpus_with_table` returns it.          First line of the render: {}",
        text.lines().next().unwrap_or("")
    );
}

#[test]
fn g11_every_g1_corpus_policy_round_trips() {
    let (policies, mut intern) = g1_policies();
    assert_eq!(policies.len(), CASES);
    let mut failures: Vec<String> = Vec::new();
    let mut rules = 0usize;
    let mut guards = 0usize;
    for (i, p) in policies.iter().enumerate() {
        let text = render_through_minting_table(p, &mut intern);
        assert_rendered_in_its_own_table(&text, i);
        let back = match parse_policy(&text, &mut intern) {
            Ok(b) => b,
            Err(e) => {
                failures.push(format!("#{i}: parse error: {e}\nsource:\n{text}"));
                continue;
            }
        };
        if back.policy != *p {
            failures.push(format!(
                "#{i}: policy mismatch\n--- rendered source ---\n{text}\n--- re-rendered ---\n{}\n--- parsed tail ---\n{}\n--- original tail ---\n{}",
                render_policy(&back.policy, &intern),
                pattern::render(&back.policy.rules[0].tail),
                pattern::render(&p.rules[0].tail),
            ));
        }
        rules += p.rules.len();
        guards += p.guards.len();
    }
    println!("G11 G1 corpus: {CASES} policies, {rules} rules, {guards} guards round-tripped structurally");
    assert!(failures.is_empty(), "G11 RED: {} corpus policy(ies) did not round-trip; first:\n{}", failures.len(), failures[0]);
}

#[test]
fn g11_every_gate_shape_round_trips() {
    let mut intern = alphabet();
    let mut rows: Vec<String> = Vec::new();
    let mut failures: Vec<String> = Vec::new();
    for (label, p) in all_shape_policies() {
        let text = render_policy(&p, &intern);
        let back = match parse_policy(&text, &mut intern) {
            Ok(b) => b,
            Err(e) => {
                failures.push(format!("{label}: parse error: {e}\n{text}"));
                continue;
            }
        };
        if back.policy != p {
            failures.push(format!("{label}: policy mismatch\n--- text ---\n{text}\n--- re-rendered ---\n{}", render_policy(&back.policy, &intern)));
            continue;
        }
        // and the text is a fixed point: render(parse(render(ast))) == render(ast)
        let text2 = render_policy(&back.policy, &intern);
        assert_eq!(text, text2, "{label}: rendering is not idempotent");
        rows.push(format!("{label}: {} rules, {} guards, {} bytes", p.rules.len(), p.guards.len(), text.len()));
    }
    for r in &rows {
        println!("G11 shape: {r}");
    }
    assert!(failures.is_empty(), "G11 RED: {} shape policy(ies) did not round-trip; first:\n{}", failures.len(), failures[0]);
}

#[test]
fn g11_a_dangling_guard_id_is_not_expressible_in_source() {
    // G5's dangling-`GuardId` refusal is a builder-only shape: a source names guards, so
    // the closest source-level fault is an unknown name, which is a structured parse
    // error. Declared absence, asserted rather than assumed.
    let mut intern = alphabet();
    let src = "event k(n: int)\nguard a { n >= 1 }\nrequire r1 nope ;\n";
    let e = parse_policy(src, &mut intern).err().expect("an unknown guard name must not parse");
    assert!(e.expected.contains("nope"), "payload names the unknown guard: {e}");
    assert!(e.note.contains("UnresolvedField"), "the note points at the load-time refusal for unknown *fields*: {e}");
    assert_eq!(e.slice(src), Some("nope"), "the span must address the offending name: {e:?}");
}

// ---- direction 2: text -> ast -> canonical text -----------------------------------

const HEAD: &str = "event k(n: int, ok: bool)\nguard g0 { n >= 1 }\nguard g1 { n <= 4 }\nguard g2 { n == 2 }\nguard g3 { ok == true }\n";

fn src_of(pat: &str) -> String {
    format!("{HEAD}require r1 {pat};\n")
}

#[test]
fn g11_source_normalizes_to_the_canonical_form() {
    let cases: Vec<(&str, &str)> = vec![
        // associativity: `;` and `|` are left-associative
        ("g0 ; g1 ; g2", "g0 ; g1 ; g2"),
        ("(g0 ; g1) ; g2", "g0 ; g1 ; g2"),
        ("g0 ; (g1 ; g2)", "g0 ; (g1 ; g2)"),
        ("g0 | g1 | g2", "g0 | g1 | g2"),
        ("(g0 | g1) | g2", "g0 | g1 | g2"),
        ("g0 | (g1 | g2)", "g0 | (g1 | g2)"),
        // precedence: `;` binds tighter than `|`, `&` sits between them
        ("(g0 ; g1) | g2", "g0 ; g1 | g2"),
        ("g0 | (g1 ; g2)", "g0 | g1 ; g2"),
        ("g0 ; g1 & g2", "g0 ; g1 & g2"),
        ("(g0 ; g1) & g2", "g0 ; g1 & g2"),
        ("g0 & (g1 ; g2)", "g0 & g1 ; g2"),
        ("(g0 | g1) & g2", "(g0 | g1) & g2"),
        // `~` and `*`
        ("~(g0)", "~g0"),
        ("~~g0", "~~g0"),
        ("~(g0 ; g1)", "~(g0 ; g1)"),
        ("~g0*", "~g0*"),
        ("(~g0)*", "(~g0)*"),
        ("g0**", "g0**"),
        ("(g0*)*", "g0**"),
        ("(g0 ; g1)*", "(g0 ; g1)*"),
        ("~ ~ g0", "~~g0"),
        // leaves and carriers
        ("all", "all"),
        ("eps", "eps"),
        ("none", "none"),
        ("past[1..2] g0", "past[1..2] g0"),
        ("past[1..] g0", "past[1..] g0"),
        ("prev[0] g1", "prev[0] g1"),
        ("g0 since[1..3] g1", "g0 since[1..3] g1"),
        // sugar: an omitted `since` window normalizes to the explicit open window
        ("g0 since g1", "g0 since[0..] g1"),
        ("g0 since[0..] g1", "g0 since[0..] g1"),
        ("#(g0) == 2", "#(g0) == 2"),
        ("#(g1) since g0 <= 3", "#(g1) since g0 <= 3"),
        ("past[1..2] g0 | prev[1] g1", "past[1..2] g0 | prev[1] g1"),
        ("(past[1..2] g0 | prev[1] g1) ; g2", "(past[1..2] g0 | prev[1] g1) ; g2"),
        ("past[1..2] g0 | prev[1] g1 ; g2", "past[1..2] g0 | prev[1] g1 ; g2"),
        // comments and whitespace are not part of the canonical form
        ("g0 ; g1 // trailing comment\n", "g0 ; g1"),
        ("  g0   ;\t g1  ", "g0 ; g1"),
    ];
    let mut intern = alphabet();
    let mut failures: Vec<String> = Vec::new();
    for (pat, want) in &cases {
        let src = src_of(pat);
        let parsed = match parse_policy(&src, &mut intern) {
            Ok(p) => p,
            Err(e) => {
                failures.push(format!("`{pat}`: parse error: {e}"));
                continue;
            }
        };
        let got = render_policy(&parsed.policy, &intern);
        let want_src = src_of(want);
        if got != want_src {
            failures.push(format!("`{pat}`\n  want: {}\n  got:  {}", want_src.trim_end(), got.trim_end()));
        }
        // and the normalized text parses back to the same AST
        let again = parse_policy(&got, &mut intern);
        match again {
            Ok(b) => {
                if b.policy != parsed.policy {
                    failures.push(format!("`{pat}`: canonical text re-parses to a different AST"));
                }
            }
            Err(e) => failures.push(format!("`{pat}`: canonical text does not parse: {e}")),
        }
    }
    println!("G11 canonical-form cases: {}", cases.len());
    assert!(failures.is_empty(), "G11 RED: {} normalization case(s):\n{}", failures.len(), failures.join("\n"));
}

#[test]
fn g11_rule_clauses_round_trip() {
    let mut intern = alphabet();
    let srcs = [
        "require r1 on k g0 ;",
        "forbid r1 horizon 8 g0 | g1 ;",
        "require r1 on k horizon 12 past[1..9] g0 ;",
        "forbid r1 ~ g0 ;",
    ];
    for src in srcs {
        let full = format!("{HEAD}{src}\n");
        let p = match parse_policy(&full, &mut intern) {
            Ok(p) => p,
            Err(e) => panic!("`{src}` must parse: {e}"),
        };
        let r = &p.policy.rules[0];
        let back = parse_policy(&render_policy(&p.policy, &intern), &mut intern).ok();
        assert!(back.is_some(), "rendered rule must parse: {}", render_policy(&p.policy, &intern));
        assert_eq!(back.unwrap().policy, p.policy, "rule clause round-trip: {src}");
        let _ = r;
    }
    // and the clauses mean what they say
    let mut intern = alphabet();
    let p = parse_policy(&format!("{HEAD}require r1 on k horizon 12 past[1..9] g0 ;\n"), &mut intern).ok();
    let r = &p.unwrap().policy.rules[0];
    assert_eq!(r.mode, Mode::Require);
    assert_eq!(r.applies_to, Some(0));
    assert_eq!(r.horizon_declared, Some(12));
}

// ---- the precedence table, case by case -------------------------------------------

/// The name table the precedence cases are parsed against.
fn precedence_guards() -> Policy {
    let mut s = Schema::new();
    let _ = s.add_kind("k", &[("n", Sort::Int)]);
    let mut p = Policy::new(s);
    for i in 0..4u32 {
        p.add_guard(
            &format!("g{i}"),
            g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(i as i64))),
        );
    }
    p
}

#[test]
fn g11_pattern_precedence_table() {
    let p = precedence_guards();
    let names = gnames(&p);
    let mut intern = alphabet();
    let cases: Vec<(&str, Pattern)> = vec![
        ("g0", pattern::test(0)),
        ("g0 ; g1", pattern::seq(pattern::test(0), pattern::test(1))),
        ("g0 ; g1 ; g2", pattern::seq3(pattern::test(0), pattern::test(1), pattern::test(2))),
        ("g0 | g1 | g2", pattern::union(pattern::union(pattern::test(0), pattern::test(1)), pattern::test(2))),
        ("g0 | g1 ; g2", pattern::union(pattern::test(0), pattern::seq(pattern::test(1), pattern::test(2)))),
        ("g0 ; g1 | g2", pattern::union(pattern::seq(pattern::test(0), pattern::test(1)), pattern::test(2))),
        ("g0 & g1", pattern::intersect(pattern::test(0), pattern::test(1))),
        ("g0 ; g1 & g2", pattern::intersect(pattern::seq(pattern::test(0), pattern::test(1)), pattern::test(2))),
        ("g0 & g1 ; g2", pattern::intersect(pattern::test(0), pattern::seq(pattern::test(1), pattern::test(2)))),
        ("g0 | g1 & g2", pattern::union(pattern::test(0), pattern::intersect(pattern::test(1), pattern::test(2)))),
        ("g0 & g1 | g2", pattern::union(pattern::intersect(pattern::test(0), pattern::test(1)), pattern::test(2))),
        ("~g0", pattern::not(pattern::test(0))),
        ("~~g0", pattern::not(pattern::not(pattern::test(0)))),
        ("~g0 | g1", pattern::union(pattern::not(pattern::test(0)), pattern::test(1))),
        ("~g0 ; g1", pattern::seq(pattern::not(pattern::test(0)), pattern::test(1))),
        ("~g0*", pattern::not(pattern::star(pattern::test(0)))),
        ("(~g0)*", pattern::star(pattern::not(pattern::test(0)))),
        ("g0**", pattern::star(pattern::star(pattern::test(0)))),
        ("~(g0 ; g1)", pattern::not(pattern::seq(pattern::test(0), pattern::test(1)))),
        ("(g0 | g1) ; g2", pattern::seq(pattern::union(pattern::test(0), pattern::test(1)), pattern::test(2))),
        ("all ; g0 ; all", pattern::seq3(pattern::all(), pattern::test(0), pattern::all())),
        ("eps", pattern::epsilon()),
        ("none", pattern::empty()),
        ("past[1..2] g0", pattern::past(1, 2, 0)),
        ("past[1..] g0", pattern::past_open(1, 0)),
        ("prev[0] g1", pattern::prev(0, 1)),
        ("g0 since[1..3] g1", pattern::since(1, 3, 1, 0)),
        ("g0 since[0..] g1", pattern::since_open(0, 1, 0)),
        ("g0 since g1", pattern::since_open(0, 1, 0)),
        ("#(g0) == 2", pattern::count(0, CountCmp::Eq, 2)),
        ("#(g0) >= 0", pattern::count(0, CountCmp::Ge, 0)),
        ("#(g1) since g0 <= 3", pattern::count_since(1, CountCmp::Le, 3, 0)),
        ("past[1..2] g0 | prev[1] g1", pattern::union(pattern::past(1, 2, 0), pattern::prev(1, 1))),
        ("past[1..2] g0 | prev[1] g1 ; g2", pattern::union(pattern::past(1, 2, 0), pattern::seq(pattern::prev(1, 1), pattern::test(2)))),
        ("(past[1..2] g0 | prev[1] g1) ; g2", pattern::seq(pattern::union(pattern::past(1, 2, 0), pattern::prev(1, 1)), pattern::test(2))),
        ("g0*", pattern::star(pattern::test(0))),
    ];
    let mut failures: Vec<String> = Vec::new();
    for (src, want) in &cases {
        let got = parse_pattern(src, &mut intern, &names);
        match got {
            Ok(p) => {
                if &p != want {
                    failures.push(format!(
                        "`{src}`\n  want: {}\n  got:  {}",
                        pattern::render(want),
                        pattern::render(&p)
                    ));
                }
            }
            Err(e) => failures.push(format!("`{src}`: parse error: {e}")),
        }
    }
    println!("G11 precedence cases: {}", cases.len());
    assert!(failures.is_empty(), "G11 RED: precedence divergence in {} case(s):\n{}", failures.len(), failures.join("\n"));
}

#[test]
fn g11_guard_precedence_table() {
    // The pool comes before the table: the `act == "open"` case has to carry the **same identity** the
    // parser mints for `"open"` below, and a hand-built `Symbol(0)` was a guessed one.
    // Interning a spelling the alphabet already holds mints nothing, so no counter moves.
    let mut intern = alphabet();
    let open = intern.intern("open").expect("intern pool: fixture text stays inside Caps::max_intern_*"); // panic-ok: fixture, alphabet word already present
    let cases: Vec<(&str, GuardNode)> = vec![
        ("n >= 1", g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1)))),
        ("1 >= n", g_cmp(g_lit(Value::Int(1)), CmpOp::Ge, g_field("n"))),
        ("true", GuardNode::True),
        ("false", GuardNode::False),
        ("! n >= 1", g_not(g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1))))),
        ("not n >= 1", g_not(g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1))))),
        (
            "n >= 1 && ok == true",
            g_and(
                g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1))),
                g_cmp(g_field("ok"), CmpOp::Eq, g_lit(Value::Bool(true))),
            ),
        ),
        (
            // `&&` binds tighter than `||`
            "n >= 1 || ok == true && n <= 4",
            g_or(
                g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1))),
                g_and(
                    g_cmp(g_field("ok"), CmpOp::Eq, g_lit(Value::Bool(true))),
                    g_cmp(g_field("n"), CmpOp::Le, g_lit(Value::Int(4))),
                ),
            ),
        ),
        (
            // left-associative, so the grouping is visible without parentheses
            "n >= 1 && ok == true || n <= 4",
            g_or(
                g_and(
                    g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1))),
                    g_cmp(g_field("ok"), CmpOp::Eq, g_lit(Value::Bool(true))),
                ),
                g_cmp(g_field("n"), CmpOp::Le, g_lit(Value::Int(4))),
            ),
        ),
        (
            // the words and the glyphs are the same tree
            "not n >= 1 and ok == true",
            g_and(
                g_not(g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1)))),
                g_cmp(g_field("ok"), CmpOp::Eq, g_lit(Value::Bool(true))),
            ),
        ),
        (
            "!(n >= 1 || ok == true)",
            g_not(g_or(
                g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1))),
                g_cmp(g_field("ok"), CmpOp::Eq, g_lit(Value::Bool(true))),
            )),
        ),
        (
            // `!` binds tighter than `&&`
            "! n >= 1 && ok == true",
            g_and(
                g_not(g_cmp(g_field("n"), CmpOp::Ge, g_lit(Value::Int(1)))),
                g_cmp(g_field("ok"), CmpOp::Eq, g_lit(Value::Bool(true))),
            ),
        ),
        (
            "act == \"open\" && n != -2",
            g_and(
                g_cmp(g_field("act"), CmpOp::Eq, g_lit(Value::Text(open))),
                g_cmp(g_field("n"), CmpOp::Ne, g_lit(Value::Int(-2))),
            ),
        ),
        ("amt >= 1.500", g_cmp(g_field("amt"), CmpOp::Ge, g_lit(Value::Decimal(1500)))),
        ("amt <= -0.001", g_cmp(g_field("amt"), CmpOp::Le, g_lit(Value::Decimal(-1)))),
        ("who == @acct1", g_cmp(g_field("who"), CmpOp::Eq, g_lit(Value::Entity("acct1".into())))),
    ];
    // `intern` comes from above, so the parse side and the built side share one table.
    // these cases need a wider schema than the shipped build; the guard body is what is under test
    let head = "event k(n: int, ok: bool, act: text, amt: decimal, who: entity)\n";
    let mut failures: Vec<String> = Vec::new();
    for (body, want) in &cases {
        let src = format!("{head}guard g0 {{ {body} }}\nrequire r1 g0 ;\n");
        let got = parse_policy(&src, &mut intern);
        match got {
            Ok(p) => {
                let root = &p.policy.guards[0].root;
                if root != want {
                    failures.push(format!(
                        "`{body}`\n  want: {}\n  got:  {}",
                        jtl0::guard::render_guard(want),
                        jtl0::guard::render_guard(root)
                    ));
                }
                // the canonical rendering re-parses to the same node
                let canon = jtl0::render::render_cond(root, &intern);
                let src2 = format!("{head}guard g0 {{ {canon} }}\nrequire r1 g0 ;\n");
                let p2 = parse_policy(&src2, &mut intern);
                assert!(p2.is_ok(), "canonical guard `{canon}` must parse: {:?}", p2.err());
                assert_eq!(&p2.unwrap().policy.guards[0].root, root, "guard normalization is not a fixed point: `{body}` -> `{canon}`");
            }
            Err(e) => failures.push(format!("`{body}`: parse error: {e}")),
        }
    }
    println!("G11 guard-precedence cases: {}", cases.len());
    assert!(failures.is_empty(), "G11 RED: guard precedence divergence in {} case(s):\n{}", failures.len(), failures.join("\n"));
}

// ---- defs ----

#[test]
fn g11_def_splice_expands_to_the_built_ast() {
    let mut intern = alphabet();
    // `def` is a surface construct: the AST has no def node, so what round-trips is
    // *expansion*. This test is the proof that expansion is expansion-by-substitution
    // not something that quietly changes the tree.
    let src = "event k(n: int)\nguard a { n >= 1 }\nguard b { n <= 4 }\n\
               def twice(?x) { ?x ; ?x }\n\
               def wrap(?y) { a ; twice(?y) ; b }\n\
               require r1 wrap(a | b) ;\n";
    let p = match parse_policy(src, &mut intern) { Ok(p) => p, Err(e) => panic!("the def corpus must parse: {e}") };
    let want = pattern::seq3(
        pattern::test(0),
        pattern::seq(
            pattern::union(pattern::test(0), pattern::test(1)),
            pattern::union(pattern::test(0), pattern::test(1)),
        ),
        pattern::test(1),
    );
    assert_eq!(pattern::render(&p.policy.rules[0].tail), pattern::render(&want));
    assert_eq!(p.policy.rules[0].tail, want, "splice expansion diverged from the builder AST");
    assert!(p.stats.expansions > 0, "the expansion budget must be charged");
    // and the expanded text carries no def
    let text = render_policy(&p.policy, &intern);
    assert!(!text.contains("def "), "the rendered policy is the expansion: {text}");
    assert_eq!(parse_policy(&text, &mut intern).ok().unwrap().policy, p.policy);
}

// ---- the parser is deliberately more permissive than `admit` ----------------------

#[test]
fn g11_the_parser_allows_what_admit_refuses_with_a_payload() {
    let mut intern = alphabet();
    // A Seq spine 40 deep: inside MAX_DEPTH (64), outside admit's max_depth (32). The
    // refusal must come from `admit`, with a payload, not from the parser.
    // 39 postfix stars: 40 AST levels for 40 nodes, so admit's node cap (64) cannot
    // fire before its depth cap (32) does.
    let deep = format!("g0{}", "*".repeat(39));
    let src = src_of(&deep);
    let p = parse_policy(&src, &mut intern).ok().expect("depth 40 is inside the parse cap");
    assert_eq!(pattern::depth(&p.policy.rules[0].tail), 40);
    let out = load(&p.policy, &Caps::default(), 64);
    assert_eq!(out.refusals.len(), 1, "admit must refuse the deep tail");
    assert_eq!(out.refusals[0].kind, RefusalKind::Depth);
    assert!(out.refusals[0].cap.contains("MAX_DEPTH=32"), "{}", out.refusals[0]);
    // The refusal is locatable in the source even though `admit` has no idea a source
    // exists.
    let sp = p.spans.rule("r1").expect("rule span recorded");
    assert_eq!(&src[sp.0..sp.1], format!("require r1 {deep};"));

    // One level past the *parse* cap: now it is a structured parse error, capped during
    // the parse rather than after the tree exists.
    let too_deep = format!("g0{}", "*".repeat(MAX_DEPTH + 2));
    let e = parse_policy(&src_of(&too_deep), &mut intern).err().expect("depth 66 must be refused");
    assert!(e.expected.contains("MAX_DEPTH"), "{e}");
}

#[test]
fn g11_mid_stream_complement_is_parsed_then_refused_by_admit_with_a_payload() {
    // The task's glyph discipline: the parser must not silently reject `~`; `admit` owns
    // that refusal, and its payload carries rule_id / measured / cap / candidate_rewrites.
    let mut intern = alphabet();
    let src = "event k(n: int)\nguard a { n >= 1 }\nguard b { n <= 4 }\nguard c { n == 2 }\nrequire r1 a ; ~b ; c ;\n";
    let p = parse_policy(src, &mut intern).ok().expect("mid-stream `~` must parse");
    assert!(matches!(
        p.policy.rules[0].tail,
        Pattern::Seq(_, _)
    ));
    let out = load(&p.policy, &Caps::default(), 32);
    assert_eq!(out.refusals.len(), 1);
    let r = &out.refusals[0];
    assert_eq!(r.rule_id, "r1");
    assert_eq!(r.kind, RefusalKind::MidStreamBoolean);
    assert!(r.measured.contains("tail = "));
    assert!(r.cap.contains("a later tier"));
    assert_eq!(r.candidate_rewrites.len(), 1, "the L5 rewrite is offered because it re-admits");
    let sp = p.spans.rule("r1").expect("span");
    assert_eq!(&src[sp.0..sp.1], "require r1 a ; ~b ; c ;");
    // and the rewrite the payload prints is itself parseable source
    let rewrite = &r.candidate_rewrites[0];
    assert!(rewrite.contains("Star") || rewrite.contains('*'), "the printed rewrite is surface text: {rewrite}");
}

#[test]
fn g11_partition_clause_is_source_text_and_round_trips() {
    // Tier 1.5 must be *writable*, not only buildable: `partition by` parses, renders back,
    // re-parses to the same key space, and the rule span still covers the whole declaration.
    let mut intern = alphabet();
    let one = "event k(a: int, b: int, n: int)\nguard g0 { n >= 1 }\nforbid r1 on k partition by a, b fed by b horizon 8 g0 ;\n";
    let p = parse_policy(one, &mut intern).ok().expect("`partition by` must parse");
    let decl = p.policy.rules[0].partition.clone().expect("partition clause parsed");
    assert_eq!(decl.keys, vec!["a".to_string(), "b".to_string()]);
    assert_eq!(decl.feeds, vec!["b".to_string()]);
    let sp = p.spans.rule("r1").expect("span");
    assert_eq!(
        &one[sp.0..sp.1],
        "forbid r1 on k partition by a, b fed by b horizon 8 g0 ;",
        "the span must cover the key clause, or a refusal payload points at the wrong text"
    );

    // render -> parse -> render is a fixed point, and the key space survives the trip.
    let rendered = jtl0::render::render_policy(&p.policy, &intern);
    assert!(rendered.contains("partition by a, b fed by b"), "{rendered}");
    let mut reintern = jtl0::value::TextIntern::new();
    let again = parse_policy(&rendered, &mut reintern)
        .ok()
        .expect("rendered partitioned rule must re-parse");
    let decl2 = again.policy.rules[0].partition.clone().expect("key space survives render");
    assert_eq!(decl, decl2, "render dropped or reordered the key");
    let rendered2 = jtl0::render::render_policy(&again.policy, &intern);
    assert_eq!(rendered, rendered2, "render is not a fixed point");

    // Exact routing is the omitted clause: no `fed by` means every coordinate routes.
    let exact = "event k(a: int, b: int, n: int)\nguard g0 { n >= 1 }\nrequire r2 on k partition by a g0 ;\n";
    let p2 = parse_policy(exact, &mut intern).ok().expect("`partition by` without `fed by` must parse");
    let d2 = p2.policy.rules[0].partition.clone().expect("clause");
    assert!(d2.feeds.is_empty(), "empty feeds = exact routing, not \"no event feeds\"");
    assert!(!jtl0::render::render_policy(&p2.policy, &intern).contains("fed by"));

    // admit is still the authority on scope: the parse does not check the schema,
    // refusal names the undeclared coordinate.
    let bad = "event k(a: int, n: int)\nguard g0 { n >= 1 }\nforbid r3 on k partition by a, zz horizon 8 g0 ;\n";
    let p3 = parse_policy(bad, &mut intern).ok().expect("an undeclared key field is an admit question, not a parse error");
    let out = load(&p3.policy, &Caps::default(), 8);
    assert_eq!(out.refusals.len(), 1, "{:?}", out.refusals);
    let r = &out.refusals[0];
    assert!(r.measured.contains("zz"), "{r}");
    // A duplicated coordinate is refused at the parse: the key is an ordered tuple, so
    // repeat adds no distinctness and would halve the key's reach.
    let dup = "event k(a: int, n: int)\nguard g0 { n >= 1 }\nforbid r4 on k partition by a, a g0 ;\n";
    let e = parse_policy(dup, &mut intern).err().expect("a repeated coordinate must be refused");
    assert!(e.expected.contains("fresh coordinate"), "{e}");
    // And the key atom in the guard renders as written (`key.b`), so the whole clause plus
    // its guards is source text end to end.
    let keyed = "event k(a: int, b: int, n: int)\nguard g1 { a == key.a }\nrequire r5 on k partition by a, b g1 ;\n";
    let p4 = match parse_policy(keyed, &mut intern) {
        Ok(p) => p,
        Err(e) => panic!("`key.<field>` must parse: {e}"),
    };
    let r4 = jtl0::render::render_policy(&p4.policy, &intern);
    assert!(r4.contains("a == key.a") && r4.contains("partition by a, b"), "{r4}");
    let out4 = load(&p4.policy, &Caps::default(), 8);
    assert!(out4.accepted(), "{:?}", out4.refusals);
    println!("G11 partition clause round-trips: {rendered}");
}
