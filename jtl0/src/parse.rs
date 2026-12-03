// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! The textual front end: a hand-written lexer plus a **depth-capped recursive
//! descent** parser producing the *same* AST the Rust builders in `admit`/`pattern`/
//! `guard` produce. No external crates,
//! no `std`: `alloc` and `core` only (gates G8 / G9).
//!
//! The parser is a **surface for the existing kernel and nothing else**: it emits
//! [`Pattern`] / [`GuardNode`] / [`Policy`], so every proof and every gate below it
//! (`admit`, `state`, `eval`, `oracle`) is inherited unchanged
//! "parser emits the existing AST"). Gate G14 is the differential that proves that.
//!
//! # grammar (surface, as implemented)
//!
//! ```text
//! policy:= item*
//! item:= eventdecl | guarddecl | def | rule
//! eventdecl:= "event" IDENT "(" field ("," field)* ")"
//! field:= IDENT ":" ("entity" | "text" | "decimal" | "int" | "bool")
//! guarddecl:= "guard" IDENT "{" cond "}"
//! def:= "def" IDENT "(" ("?" IDENT ("," "?" IDENT)*)? ")" "{" pattern "}"
//! rule:= ("require" | "forbid") IDENT ("on" IDENT)?
//!               ("partition" "by" NAME ("," NAME)* ("fed" "by" NAME ("," NAME)*)?)?
//!               ("horizon" n)? pattern ";"
//!
//! pattern:= pat [ "|" pat ]* // LV_UNION, left
//! pat:= prim [ "*" ]* // LV_STAR, postfix loop
//!           | "~" pat // LV_NOT, prefix
//! prim:= IDENT // a declared guard -> Test
//!           | IDENT "(" [ pattern ("," pattern)* ] ")" // a def call, expanded now
//!           | "?" IDENT // a splice, inside a def body
//!           | "all" | "eps" | "none"
//!           | "(" pattern ")"
//!           | "past" "[" n "." [ n ] "]" gref // Past{lo, hi: None = open}
//!           | "prev" "[" n "]" gref // Prev
//!           | gref "since" "[" n "." [ n ] "]" gref // Since (body left, anchor right)
//!           | gref "since" gref // sugar for since[0.]
//!           | "#" "(" gref ")" cmp n // Count, whole history
//!           | "#" "(" gref ")" since gref cmp n // Count, anchored
//! cmp:= "==" | "<=" | ">=" // CountCmp only
//! gref:= IDENT // a declared guard -> GuardId
//!
//! cond:= cit [ ( "||" | "or" ) cit ]* // GV_OR, left
//! cit:= cait [ ( "&&" | "and" ) cait ]* // GV_AND, left
//! cait:= "!" cond | "not" cond // GV_NOT, prefix
//!           | "true" | "false" | "(" cond ")"
//!           | operand cmp operand // one Atom, GV_CMP
//! operand:= IDENT | "key" "." IDENT | lit // `key.<field>` = this rule's own key coordinate
//! lit:= int | decimal | '"' text '"' | '@' IDENT | "true" | "false"
//! ```
//!
//! # Precedence (the table both `parse` and `render` are written against)
//!
//! Binding power **increases downward**; every binary operator is **left associative**,
//! which is why `a ; b ; c` builds `Seq(Seq(a,b),c)` and `a | b | c` builds
//! `Union(Union(a,b),c)`. `render` omits a pair of parentheses around a child exactly
//! when the child's level is `>=` the level its parent requires at that position
//! (left child of a left-associative operator: the operator's own level; right child
//! one higher), so `parse(render(ast)) == ast` by construction (gate G11).
//!
//! | level | glyph(s) | node | fixity | assoc | notes |
//! |---|---|---|---|---|---|
//! | `LV_UNION` = 1 | `\|` | `Pattern::Union` | infix | left | loosest pattern operator |
//! | `LV_INTER` = 2 | `&` | `Pattern::Intersect` | infix | left | **parses**; `admit` refuses it everywhere (this slice buys no position product) |
//! | `LV_SEQ` = 3 | `;` | `Pattern::Seq` | infix | left | bare-word factorization, oldest → newest |
//! | `LV_NOT` = 4 | `~` | `Pattern::Not` | prefix | n / a | whole-language complement; **parses anywhere**, `admit` refuses below the tail root |
//! | `LV_STAR` = 5 | `*` | `Pattern::Star` | postfix | n / a | binds tighter than `~`: `~p*` is `~(p*)` |
//! | `LV_PRIM` = 6 | `( )`, `past[..]`, `prev[..]`, `since[..]`, `#(..)`, guard ref, def call, `all`/`eps`/`none` | — | primary | n / a | a temporal carrier is a *primary*: its operands are guards, never patterns |
//!
//! Inside a guard ([`guard::GuardNode`]), a separate ladder, because a guard is
//! per-event Boolean expression and not a word pattern
//!
//! | level | glyph(s) | node | fixity | assoc |
//! |---|---|---|---|---|
//! | `GV_OR` = 1 | `\|\|` or `or` | `Or` | infix | left |
//! | `GV_AND` = 2 | `&&` or `and` | `And` | infix | left |
//! | `GV_NOT` = 3 | `!` or `not` | `Not` | prefix | n / a | per-event negation — sound here (see `guard.rs`), a different thing from `~` |
//! | `GV_CMP` = 4 | `== != < <= > >=` | `Atom` | infix | n / a (non-associative: `a == b == c` is a parse error) |
//! | `GV_ATOM` = 5| field ref, literal, `( )` | — | primary | n / a |
//!
//! The glyph discipline of: `!` is per-event
//! negation (`GuardNode::Not`), `~` is whole-language complement (`Pattern::Not`). The
//! parser **accepts both and never conflates them**; `!` is rejected in pattern
//! position and `~` in guard position, each with a note naming the other glyph.
//!
//! # what the parser refuses, and what it hands to `admit`
//!
//! The rule: **the parser refuses only what the AST cannot represent.** Everything
//! AST *can* represent is parsed and then refused by `admit`, with a `Refusal` payload
//! (`rule_id`/`measured`/`cap`/`note`/`candidate_rewrites`) — the tier boundary is an
//! admission decision, not a syntax decision. So
//!
//! * parsed, then **refused by `admit`**: mid-stream `~`, `&` anywhere, `~~P`, temporal
//!   carriers nested inside `;`/`*`, `lo > hi` windows, a `horizon` the span exceeds,
//!   an atom of two literals, an over-deep or over-large pattern, a guard field that no
//!   event kind declares (the resolvability side condition).
//! * refused by **the parser** (no AST for it): unknown guard / event kind / def name,
//!   duplicate names, def arity mismatch, a windowed `#(g)[a..b]` count (there is no
//!   sliding-counter node — `P[a..b]` (no native
//!   counter node), `$x` pins and `exists` binders (rulings B1–B3 are not in this
//!   slice), lexical errors, cap violations.
//!
//! [`Parsed::spans`] maps every declared rule and guard to its byte span, so an
//! `admit` refusal can be *located in the source* even though `admit` itself has no
//! idea that a source file exists.
//!
//! # caps: enforced **during** the parse, never after
//!
//! | cap | value | enforced at |
//! |---|---|---|
//! | `MAX_SOURCE_BYTES` | 262 144 | before the first `charAt`: [`parse_policy`] |
//! | `MAX_TOKENS` | 131 072 | per token, inside [`lex`] — the token vector is the first large allocation, so this bounds it |
//! | `MAX_NODES` | 4 096 | per AST node built, [`P::charge_node`] — including def-body validation and every splice clone |
//! | `MAX_DEPTH` | 64 | **twice, on purpose**: before every recursive descent ([`P::enter_descent`]) — which is what protects the C stack, since `((((a))))` and `!!!!a` recurse before any node exists — and again on the **AST** depth of each node built ([`P::nest`]), which is what protects every later tree walk (`pattern::span`, `render`, `Drop`). A chain built by a loop (`;`, `\|`, `*`) is caught by the second |
//! | `MAX_DEF_DEPTH` | 8 | at each def call site, before the body is re-parsed |
//! | `MAX_EXPANSION_UNITS` | 1 024 | at each def call site, **pre-charged** `W(body)` before expanding: a fan-out bomb dies at the call site that overpays, not after 2^30 nodes exist |
//!
//! `MAX_EXPANSION_UNITS` is deliberately **below** `MAX_NODES`: reaching 1 024 units
//! macro work is refused while the nodes it would build (up to 4 096) still fit. That gap
//! is the whole point — a `def` bomb is stopped *at expansion*, whereas a hand-written
//! pattern of the same size is stopped only once its nodes exist. Gate G12 measures both
//! paths separately.
//!
//! Recursion in this parser is bounded by construction: every recursive call either
//! descends the 6-level pattern ladder (a constant), or builds a node whose depth is
//! checked against `MAX_DEPTH` *before* the call returns a value that can recurse
//! again. Postfix `*` and the left-associative `;`/`|`/`&&` chains are loops that
//! charge depth per iteration, so a 100 000-deep input is a *cap error*, not a stack
//! overflow — which is what gate G13 measures under a 256 KiB thread stack.
//!
//! # declared deviations
//!
//! * **`guard NAME { cond }`**: the AST stores temporal-carrier operands and pattern
//!   leaves as `GuardId`s into a named, dense guard table (`admit` compiles one body
//!   per event kind per `GuardId`). Inlining a `cond` at every use site would either
//!   duplicate guard-table entries (changing `GUARD_ATOMS_TOTAL` accounting) or need
//!   anonymous guards; this slice declines the sugar so `render ∘ parse` stays exact.
//! * **no `head` pattern**: the crate's `Rule` has a candidate-kind filter, spelled
//!   `on KIND`. Head slots (value pins, literal alternation that expands rules) are
//!   binder extensions and rule-count expansion; not in this slice.
//! * **no annotations** (`@id`, `@tick`, `@bidirectional`, `@uncertified`): a rule's
//!   `NAME` *is* its `RuleId`; there is no clock in this kernel (`pattern::WINDOW_SEAM`),
//!   and the annotated tiers are not implemented.
//! * **windows always write both bounds** (`past[1..]`, never `past[3]`): `Past` has
//!   two parameters and `past[3]` would be a guess between `lo=0,hi=3` and `lo=hi=3`.
//!   `g since g` (no window) is kept as sugar for `since[0..]` because it is
//!   unambiguous; `render` normalizes it.
//! * **no `#(g)[a..b] op k` sliding count**, **no bounded star `P[a..b]`**, **no
//!   `exists`**, **no `$x`**: no AST node exists for any of them, so the parser refuses
//!   them with a note naming the tier that would supply the node.
//! * **`decimal`/`int`/`text`/`entity`/`bool` sorts** rather than
//!   `u8|i64|text|entity|bounded D`: these are `value::Sort`'s five sorts. Closed
//!   `bounded` domains (`|D| ≤ 12`) are not in `value::Sort`, so `exists` over them is
//!   out of the surface for the same reason.
//! * **identifiers are ASCII** (`[A-Za-z_][A-Za-z0-9_]*`): a non-ASCII codepoint in
//!   name position is a *lexical* error naming the byte offset, because a confusable
//!   (`gо` with a Cyrillic `о`) otherwise reads as the same guard to a human and
//!   different one to the parser. Text values may hold any bytes inside `"…"`.
//! * **string literals have no escape sequences** (a `\` is a literal `\`, and `"`
//!   cannot appear inside a literal). Nothing in this slice needs one, and half-implemented
//!   escapes are the classic place a front end loses round-trip fidelity.
//! * **names must be identifiers**, including rule ids and guard names. `admit`'s
//!   builder API accepts names like `"!b"`; the surface does not, so such a policy is
//!   outside the round-trip subset, which the round-trip gate states rather than hides.
//! * **sequential scoping**: `def`s must be declared before they are called (so direct
//!   recursion is a name error, and `MAX_DEF_DEPTH` bounds *nesting* rather than
//!   recursion). Guards and event kinds must precede the rules that reference them.

use crate::admit::{Mode, PartitionDecl, Policy, Rule};
use crate::guard::{Atom, CmpOp, GuardNode, Operand};
use crate::pattern::{self, CountCmp, Pattern};
use crate::value::{Sort, TextIntern, Value};
use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::string::ToString;
use alloc::vec::Vec;
use core::fmt;

// ---- caps (see the module table) ---------------------------------------------------

pub const MAX_SOURCE_BYTES: usize = 262_144;
pub const MAX_TOKENS: usize = 131_072;
pub const MAX_NODES: usize = 4_096;
/// AST nesting depth (not call depth): `pattern::depth` of any built subtree stays `<=`
/// this. `admit`'s own `max_depth` is 32, so a source that parses may still be refused
/// by `admit` — deliberately, the parser must not pre-empt a load refusal.
pub const MAX_DEPTH: usize = 64;
pub const MAX_DEF_DEPTH: usize = 8;
pub const MAX_EXPANSION_UNITS: usize = 1_024;

// ---- the one precedence table ------------------------------------------------------

pub const LV_UNION: usize = 1;
pub const LV_INTER: usize = 2;
pub const LV_SEQ: usize = 3;
pub const LV_NOT: usize = 4;
pub const LV_STAR: usize = 5;
pub const LV_PRIM: usize = 6;

pub const GV_OR: usize = 1;
pub const GV_AND: usize = 2;
pub const GV_NOT: usize = 3;
pub const GV_CMP: usize = 4;
pub const GV_ATOM: usize = 5;

/// G15 mutation control (gate machinery, not semantics). With
/// `--features fault-precedence`, the **parser** binds `|` tighter than `;`
/// classic precedence bug. `render` deliberately keeps the canonical table above, so
/// the parser and the printer disagree and the differential (G14) sees different
/// verdicts from the same policy. Off by default; shows the red run.
fn p_union() -> usize {
    if cfg!(feature = "fault-precedence") {
        LV_SEQ + 1
    } else {
        LV_UNION
    }
}
fn p_seq() -> usize {
    if cfg!(feature = "fault-precedence") {
        LV_UNION
    } else {
        LV_SEQ
    }
}
/// Binding powers as the **renderer** sees them — always canonical.
pub fn render_union() -> usize {
    LV_UNION
}
pub fn render_seq() -> usize {
    LV_SEQ
}

// ---- errors ------------------------------------------------------------------------

/// A structured parse error:
/// payload is computed, not a prose string). Every field is derived from the source
/// `span` is a byte range, `line`/`col` are 1-based character counts, `found` is
/// offending slice, `expected` names the construct that was missing.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ParseError {
    pub span: (usize, usize),
    pub line: usize,
    pub col: usize,
    pub expected: String,
    pub found: String,
    pub note: String,
}

/// G15 mutation control #2. With `--features fault-span`, the byte offsets of an error
/// are computed one place too far right (an off-by-one in `span`, the kind of bug that
/// makes a refusal point at the wrong glyph). `line`/`col` derive from the same span,
/// so they go wrong together. Gate G12 asserts that the span *addresses* the offending
/// token, so it goes red.
fn fault_span(lo: usize, hi: usize) -> (usize, usize) {
    if cfg!(feature = "fault-span") {
        (lo + 1, hi + 1)
    } else {
        (lo, hi)
    }
}

impl ParseError {
    /// `expected`/`found`/`note` are written by the caller; the span, line and column
    /// are computed here, which is the single place a span bug can live.
    fn at(src: &str, span: (usize, usize), expected: String, found: String, note: String) -> ParseError {
        let span = fault_span(span.0, span.1);
        let (line, col) = line_col(src, span.0.min(src.len()));
        ParseError { span, line, col, expected, found, note }
    }

    /// Human rendering through `core::fmt::Write`, so a `no_std` caller with a byte
    /// buffer still gets the whole payload (offsets, line / col, expected, found, why).
    pub fn write_human(&self, w: &mut dyn fmt::Write) -> fmt::Result {
        write!(
            w,
            "parse error at byte {}..{} (line {}, col {}): expected {}; found {}",
            self.span.0, self.span.1, self.line, self.col, self.expected, self.found
        )?;
        if !self.note.is_empty() {
            write!(w, "\n  note: {}", self.note)?;
        }
        Ok(())
    }

    /// The byte offsets clamped to the source, so a caller can slice the span of
    /// hostile input without a bounds check of its own.
    pub fn slice<'s>(&self, src: &'s str) -> Option<&'s str> {
        let lo = self.span.0.min(src.len());
        let hi = self.span.1.min(src.len());
        if hi < lo {
            return None;
        }
        src.get(lo..hi)
    }
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write_human(f)
    }
}

/// 1-based (line, col) of a byte offset, counting characters, not bytes.
fn line_col(src: &str, off: usize) -> (usize, usize) {
    let mut line = 1usize;
    let mut col = 1usize;
    for (i, c) in src.char_indices() {
        if i >= off {
            break;
        }
        if c == '\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    (line, col)
}

/// A printable, clamped, character-boundary-safe snippet for the `found` field.
fn snippet(src: &str, lo: usize, hi: usize) -> String {
    let lo = lo.min(src.len());
    let hi = hi.min(src.len()).max(lo);
    match src.get(lo..hi) {
        Some(s) => {
            let mut out: String = s.chars().take(40).collect();
            if s.chars().count() > 40 {
                out.push('…');
            }
            if out.is_empty() {
                "<end of input>".to_string()
            } else {
                out
            }
        }
        None => String::new(),
    }
}

// ---- lexer -------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Tk {
    Eof,
    Ident,
    /// A string literal; `lo..hi` is the **body**, quotes excluded.
    Str,
    /// An integer or decimal literal; the `.` distinguishes them at use site.
    Num,
    /// `@name`; `lo..hi` excludes the `@`.
    Ent,
    LP,
    RP,
    LB,
    RB,
    LC,
    RC,
    Comma,
    Semi,
    Bar,
    Amp,
    Star,
    Tilde,
    Bang,
    Colon,
    Quest,
    Hash,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    AndAnd,
    OrOr,
    DotDot,
    /// A single `.`: only legal as the separator in `key.<field>` (Tier 1.5). A `.` in any
    /// other position still fails, at the parse site that expected `..` or a glyph.
    Dot,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Tok {
    pub tk: Tk,
    pub lo: usize,
    pub hi: usize,
}

/// Reserved words. A name in a name position may not be one of these; the words in
/// last line are reserved *without being used*, so that a policy which reaches for them
/// gets a note naming the tier that owns them instead of a confusing "unknown guard".
const KEYWORDS: [&str; 27] = [
    "event", "guard", "def", "require", "forbid", "on", "horizon", "all", "eps", "none", "past", "prev", "since",
    "true", "false", "and", "or", "not", "exists", "bounded", "if", "then", "else", "where",
    "partition", "by", "fed",
];

const RESERVED_UNIMPLEMENTED: [(&str, &str); 8] = [
    ("exists", "`exists` binders need closed domains and eager union over the domain; not in this slice"),
    ("bounded", "`bounded` domain declarations are not in `value::Sort`; closed domains are not in this slice"),
    ("if", "`if/then/else` is a rule-with-consequence form, outside this certified core"),
    ("then", "`if/then/else` is a rule-with-consequence form, outside this certified core"),
    ("else", "`if/then/else` is a rule-with-consequence form, outside this certified core"),
    ("where", "`guard{name where btest}` value filters belong to the `$x` head surface, not to this slice"),
    ("sum", "aggregates are Tier 2 side-channels, not the certified core"),
    ("in", "Cedar-style `in` is out of scope"),
];

/// Keywords that *are* pattern primaries (`all`, `eps`, `none`, and the two temporal
/// carriers that take a window). `since` is deliberately absent: it is infix between two
/// guard names, so it never starts a pattern.
fn pattern_keyword(s: &str) -> bool {
    matches!(s, "all" | "eps" | "none" | "past" | "prev")
}

fn is_keyword(s: &str) -> bool {
    KEYWORDS.contains(&s)
}

/// If `s` is a reserved-but-unimplemented word, the note explaining which tier owns it.
fn unimplemented_note(s: &str) -> Option<&'static str> {
    for (w, note) in RESERVED_UNIMPLEMENTED {
        if w == s {
            return Some(note);
        }
    }
    None
}

/// `//` line comments; ASCII identifiers / punctuation; no escapes in string literals.
fn lex(src: &str, toks: &mut Vec<Tok>) -> Result<(), ParseError> {
    let b = src.as_bytes();
    let mut i = 0usize;
    let push = |t: Tk, lo: usize, hi: usize, toks: &mut Vec<Tok>| -> Result<(), ParseError> {
        if toks.len() + 1 > MAX_TOKENS {
            return Err(ParseError::at(
                src,
                (lo, hi),
                format!("MAX_TOKENS <= {MAX_TOKENS}"),
                format!("{} tokens", toks.len() + 1),
                format!(
                    "the token vector is the parse's first large allocation, so this cap \
                     bounds its memory before any AST node is built (measured in G12)"
                ),
            ));
        }
        toks.push(Tok { tk: t, lo, hi });
        Ok(())
    };
    while i < b.len() {
        let c = b[i];
        match c {
            b' ' | b'\t' | b'\r' | b'\n' => i += 1,
            b'/' if b.get(i + 1) == Some(&b'/') => {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            b'a'..=b'z' | b'A'..=b'Z' | b'_' => {
                let s = i;
                while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                    i += 1;
                }
                push(Tk::Ident, s, i, toks)?;
            }
            b'0'..=b'9' | b'-' => {
                // `-` has no other role in this grammar, so a sign is part of
                // literal: negative int / decimal literals need no prefix operator.
                if c == b'-' && !b.get(i + 1).is_some_and(|d| d.is_ascii_digit()) {
                    return Err(ParseError::at(
                        src,
                        (i, i + 1),
                        "a digit after `-`".to_string(),
                        snippet(src, i, i + 1),
                        "`-` is only a sign on an int or decimal literal; there is no \
                         arithmetic in this surface".to_string(),
                    ));
                }
                let s = i;
                i += 1;
                while i < b.len() && b[i].is_ascii_digit() {
                    i += 1;
                }
                // `1..2` is a number and a range; `1.500` is a decimal.
                if b.get(i) == Some(&b'.') && b.get(i + 1).is_some_and(|d| d.is_ascii_digit()) {
                    i += 1;
                    while i < b.len() && b[i].is_ascii_digit() {
                        i += 1;
                    }
                }
                push(Tk::Num, s, i, toks)?;
            }
            b'"' => {
                let s = i;
                let mut j = i + 1;
                while j < b.len() && b[j] != b'"' && b[j] != b'\n' {
                    j += 1;
                }
                if j >= b.len() || b[j] != b'"' {
                    return Err(ParseError::at(
                        src,
                        (s, j.min(b.len())),
                        "a closing `\"` on the same line".to_string(),
                        snippet(src, s, j.min(b.len())),
                        "string literals are single-line and have no escape sequences, so \
                         an unterminated literal is refused rather than swallowing the \
                         rest of the policy".to_string(),
                    ));
                }
                push(Tk::Str, s + 1, j, toks)?;
                i = j + 1;
            }
            b'@' => {
                if i + 1 >= b.len() || !(b[i + 1].is_ascii_alphabetic() || b[i + 1] == b'_') {
                    return Err(ParseError::at(
                        src,
                        (i, (i + 2).min(b.len())),
                        "an identifier after `@`".to_string(),
                        snippet(src, i, (i + 2).min(b.len())),
                        "an entity literal is `@` followed by an identifier (`@acct1`); \
                         `$x` value pins are a binder extension and are not in this slice".to_string(),
                    ));
                }
                let s = i + 1;
                let mut j = i + 1;
                while j < b.len() && (b[j].is_ascii_alphanumeric() || b[j] == b'_') {
                    j += 1;
                }
                push(Tk::Ent, s, j, toks)?;
                i = j;
            }
            b'(' => { push(Tk::LP, i, i + 1, toks)?; i += 1 }
            b')' => { push(Tk::RP, i, i + 1, toks)?; i += 1 }
            b'[' => { push(Tk::LB, i, i + 1, toks)?; i += 1 }
            b']' => { push(Tk::RB, i, i + 1, toks)?; i += 1 }
            b'{' => { push(Tk::LC, i, i + 1, toks)?; i += 1 }
            b'}' => { push(Tk::RC, i, i + 1, toks)?; i += 1 }
            b',' => { push(Tk::Comma, i, i + 1, toks)?; i += 1 }
            b';' => { push(Tk::Semi, i, i + 1, toks)?; i += 1 }
            b'|' if b.get(i + 1) == Some(&b'|') => { push(Tk::OrOr, i, i + 2, toks)?; i += 2 }
            b'|' => { push(Tk::Bar, i, i + 1, toks)?; i += 1 }
            b'&' if b.get(i + 1) == Some(&b'&') => { push(Tk::AndAnd, i, i + 2, toks)?; i += 2 }
            b'&' => { push(Tk::Amp, i, i + 1, toks)?; i += 1 }
            b'*' => { push(Tk::Star, i, i + 1, toks)?; i += 1 }
            b'~' => { push(Tk::Tilde, i, i + 1, toks)?; i += 1 }
            b'!' if b.get(i + 1) == Some(&b'=') => { push(Tk::Ne, i, i + 2, toks)?; i += 2 }
            b'!' => { push(Tk::Bang, i, i + 1, toks)?; i += 1 }
            b':' => { push(Tk::Colon, i, i + 1, toks)?; i += 1 }
            b'?' => { push(Tk::Quest, i, i + 1, toks)?; i += 1 }
            b'#' => { push(Tk::Hash, i, i + 1, toks)?; i += 1 }
            b'=' if b.get(i + 1) == Some(&b'=') => { push(Tk::Eq, i, i + 2, toks)?; i += 2 }
            b'=' => {
                return Err(ParseError::at(
                    src,
                    (i, i + 1),
                    "`==`".to_string(),
                    snippet(src, i, i + 1),
                    "equality is `==`; a single `=` is not a glyph of this language".to_string(),
                ))
            }
            b'<' if b.get(i + 1) == Some(&b'=') => { push(Tk::Le, i, i + 2, toks)?; i += 2 }
            b'<' => { push(Tk::Lt, i, i + 1, toks)?; i += 1 }
            b'>' if b.get(i + 1) == Some(&b'=') => { push(Tk::Ge, i, i + 2, toks)?; i += 2 }
            b'>' => { push(Tk::Gt, i, i + 1, toks)?; i += 1 }
            b'.' if b.get(i + 1) == Some(&b'.') => { push(Tk::DotDot, i, i + 2, toks)?; i += 2 }
            // A lone `.` is a token now, because `key.<field>` needs one. Every place that
            // did not expect it still refuses it, with the site's own message.
            b'.' => { push(Tk::Dot, i, i + 1, toks)?; i += 1 }
            b'$' => {
                return Err(ParseError::at(
                    src,
                    (i, i + 1),
                    "a pattern or guard primary".to_string(),
                    snippet(src, i, i + 1),
                    "`$x` cross-event value pins are a binder extension and \
                     are not in this surface; this slice has no cross-event correlation"
                        .to_string(),
                ))
            }
            c if c >= 0x80 => {
                let w = utf8_len(c);
                return Err(ParseError::at(
                    src,
                    (i, (i + w).min(b.len())),
                    "an ASCII identifier character".to_string(),
                    snippet(src, i, (i + w).min(b.len())),
                    "identifiers are ASCII (`[A-Za-z_][A-Za-z0-9_]*`): a non-ASCII \
                     codepoint in a name position is a confusable hazard, so it is a \
                     lexical error rather than a silently different identifier. Text \
                     values may hold any bytes inside `\"…\"`".to_string(),
                ));
            }
            c => {
                return Err(ParseError::at(
                    src,
                    (i, i + 1),
                    "a glyph of this language".to_string(),
                    snippet(src, i, i + 1),
                    format!(
                        "`{}` is not a glyph of this language; the glyph set is \
                         `( ) [ ] {{ }} , ; | & * ~ ! : ? # == != < <= > >= && || ..` plus \
                         identifiers, numbers, `\"…\"` and `@…`",
                        c as char
                    ),
                ));
            }
        }
    }
    if toks.len() + 1 > MAX_TOKENS {
        return Err(ParseError::at(
            src,
            (src.len(), src.len()),
            format!("MAX_TOKENS <= {MAX_TOKENS}"),
            format!("{} tokens", toks.len() + 1),
            "the token vector is the parse's first large allocation".to_string(),
        ));
    }
    toks.push(Tok { tk: Tk::Eof, lo: src.len(), hi: src.len() });
    Ok(())
}

fn utf8_len(lead: u8) -> usize {
    if lead >= 0xf0 {
        4
    } else if lead >= 0xe0 {
        3
    } else if lead >= 0xc0 {
        2
    } else {
        1
    }
}

// ---- the parser --------------------------------------------------------------------

/// What a successful parse produced, plus the bookkeeping a caller needs to *locate*
/// later `admit` refusal in the source text.
#[derive(Clone, Debug)]
pub struct Parsed {
    pub policy: Policy,
    pub spans: SpanTable,
    pub stats: ParseStats,
}

/// Byte spans of the things `admit` names in a refusal payload.
#[derive(Clone, Default, Debug)]
pub struct SpanTable {
    pub rules: Vec<(String, (usize, usize))>,
    pub guards: Vec<(String, (usize, usize))>,
    pub events: Vec<(String, (usize, usize))>,
}

impl SpanTable {
    pub fn rule(&self, id: &str) -> Option<(usize, usize)> {
        self.rules.iter().find(|(n, _)| n == id).map(|(_, s)| *s)
    }
    pub fn guard(&self, name: &str) -> Option<(usize, usize)> {
        self.guards.iter().find(|(n, _)| n == name).map(|(_, s)| *s)
    }
}

/// Measured parse counters: the numbers the caps are checked against, published so
/// gate can assert a cap without re-implementing the counter.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct ParseStats {
    pub tokens: usize,
    pub nodes: usize,
    pub expansions: usize,
    pub max_depth: usize,
    pub max_def_depth: usize,
}

/// A `def` body, kept as a **token range** so a call site re-parses (and therefore
/// re-charges) the body rather than sharing a tree
/// `W(body) × uses`, "never after" expansion.
#[derive(Clone, Debug)]
struct Def {
    params: Vec<String>,
    /// Token index of the first body token. A call site re-parses from here; the body's
    /// end is where the re-parse stops, which `def_decl` already checked is the `}`.
    body_lo: usize,
    /// Expanded body weight in nodes, splices counted as 1 (the pre-charge unit).
    body_nodes: usize,
}

struct P<'a> {
    src: &'a str,
    t: Vec<Tok>,
    i: usize,
    /// Recursive-descent depth, charged **before** the call (see `enter_descent`).
    descent: usize,
    intern: &'a mut TextIntern,
    policy: Policy,
    gnames: BTreeMap<String, u32>,
    defs: BTreeMap<String, Def>,
    /// Splice bindings, innermost last: name → (pattern, ast depth).
    binds: Vec<(String, Pattern, usize)>,
    nodes: usize,
    max_depth: usize,
    expansions: usize,
    def_depth: usize,
    max_def_depth: usize,
    spans: SpanTable,
    /// The def whose body is being validated, so a self-call gets a named error.
    declaring: Option<String>,
}

impl<'a> P<'a> {
    fn cur(&self) -> Tok {
        // `i` is clamped by `bump`, and the token vector always ends with `Eof`.
        self.t[self.i.min(self.t.len() - 1)]
    }
    fn peek(&self) -> Tk {
        self.cur().tk
    }
    fn peek2(&self) -> Tk {
        self.t.get(self.i + 1).map(|t| t.tk).unwrap_or(Tk::Eof)
    }
    fn bump(&mut self) -> Tok {
        let t = self.cur();
        if t.tk != Tk::Eof {
            self.i += 1;
        }
        t
    }
    fn text(&self, t: Tok) -> &'a str {
        &self.src[t.lo..t.hi]
    }
    fn is_kw(&self, tk: Tk, kw: &str) -> bool {
        tk == Tk::Ident && self.text(self.cur()) == kw
    }

    fn err_at(&self, sp: (usize, usize), expected: String, note: String) -> ParseError {
        ParseError::at(
            self.src,
            sp,
            expected,
            snippet(self.src, sp.0, sp.1),
            note,
        )
    }
    fn err_here(&self, expected: String, note: String) -> ParseError {
        let t = self.cur();
        self.err_at((t.lo, t.hi), expected, note)
    }
    fn cap(&self, sp: (usize, usize), cap: &str, measured: usize, limit: usize, note: String) -> ParseError {
        ParseError::at(
            self.src,
            sp,
            format!("{cap} <= {limit}"),
            format!("{measured}"),
            note,
        )
    }

    /// Consume one token or return a structured error. Named `expect_tok`, not `expect`,
    /// so the panic-discipline check (gate G16) cannot read it as an `Option::expect`
    /// call: this returns `Result` and never panics.
    fn expect_tok(&mut self, tk: Tk, what: &str) -> Result<Tok, ParseError> {
        if self.peek() == tk {
            Ok(self.bump())
        } else {
            Err(self.err_here(
                format!("`{what}`"),
                format!(
                    "the parser was at `{}` here",
                    self.here_name()
                ),
            ))
        }
    }
    fn here_name(&self) -> String {
        let t = self.cur();
        match t.tk {
            Tk::Eof => "end of input".to_string(),
            Tk::Ident => format!("`{}`", self.text(t)),
            _ => format!("`{}`", snippet(self.src, t.lo, t.hi)),
        }
    }

    /// A name in a name position: must be an `Ident`, not a keyword, not a confusable.
    fn name(&mut self, what: &str) -> Result<(String, (usize, usize)), ParseError> {
        let t = self.cur();
        if t.tk != Tk::Ident {
            return Err(self.err_here(
                format!("a name for {what}"),
                "names are identifiers in this language; every rule, guard, event kind \
                 and field is addressed by name"
                    .to_string(),
            ));
        }
        let s = self.text(t).to_string();
        if is_keyword(&s) {
            let extra = match unimplemented_note(&s) {
                Some(n) => format!("`{s}` is a reserved word. {n}"),
                None => format!("`{s}` is a reserved word of this language"),
            };
            return Err(self.err_at((t.lo, t.hi), format!("a name for {what}, not the keyword `{s}`"), extra));
        }
        self.bump();
        Ok((s, (t.lo, t.hi)))
    }

    // ---- cap charges ----

    fn charge_node(&mut self, sp: (usize, usize)) -> Result<(), ParseError> {
        self.nodes += 1;
        if self.nodes > MAX_NODES {
            return Err(self.cap(
                sp,
                "MAX_NODES",
                self.nodes,
                MAX_NODES,
                "AST nodes are charged **as they are built**, including every def-body \
                 validation and every splice clone, so an expansion blow-up dies here \
                 rather than after the tree exists"
                    .to_string(),
            ));
        }
        Ok(())
    }

    /// Charge one level of recursive descent **before** descending. This is the cap that
    /// protects the C stack: parenthesis nesting (`((((a))))`) and prefix operators
    /// (`~~~~x`, `!!!!x`) recurse before any node exists, so `nest`'s AST-depth check
    /// would come too late for them. Gate G13 runs the 100 000-deep inputs under
    /// 256 KiB stack to prove this bound is the one doing the work.
    fn enter_descent(&mut self) -> Result<(), ParseError> {
        if self.descent + 1 > MAX_DEPTH {
            let t = self.cur();
            return Err(self.cap(
                (t.lo, t.hi),
                "MAX_DEPTH",
                self.descent + 1,
                MAX_DEPTH,
                "recursive descent is capped **before** the call, so a deeply nested                  source cannot drive the parser's stack; the same limit also bounds the                  tree that `pattern::span`, `render` and `Drop` later walk"
                    .to_string(),
            ));
        }
        self.descent += 1;
        Ok(())
    }

    /// Depth is the **AST** depth of the node being constructed, computed from
    /// children's depths, so a chain built by a loop is capped exactly like a chain
    /// built by recursion. Returns the new depth or a cap error.
    fn nest(&mut self, child: usize, sp: (usize, usize)) -> Result<usize, ParseError> {
        let d = child + 1;
        if d > MAX_DEPTH {
            return Err(self.cap(
                sp,
                "MAX_DEPTH",
                d,
                MAX_DEPTH,
                "nesting is capped during the parse, before the node exists: the parser \
                 never recurses deeper than this and the tree it hands to `Drop`, \
                 `pattern::span` and `render` is never deeper either. `admit`'s own \
                 `max_depth` (32) is lower, so a shape legal here can still be refused \
                 at load with a payload"
                    .to_string(),
            ));
        }
        if d > self.max_depth {
            self.max_depth = d;
        }
        Ok(d)
    }

    /// A leaf node's depth, with the cap and the node count charged.
    fn leaf(&mut self, sp: (usize, usize)) -> Result<usize, ParseError> {
        self.charge_node(sp)?;
        if self.max_depth < 1 {
            self.max_depth = 1;
        }
        Ok(1)
    }

    // ---- items ----

    fn items(&mut self) -> Result<(), ParseError> {
        loop {
            match self.peek() {
                Tk::Eof => return Ok(()),
                Tk::Ident => {}
                _ => {
                    return Err(self.err_here(
                        "the start of a declaration (`event`, `guard`, `def`, `require`, \
                         `forbid`) or end of input"
                            .to_string(),
                        "a complete policy has been read up to here, so anything next is \
                         trailing garbage: refused, never ignored, because an ignored \
                         fragment is a policy the author did not write"
                            .to_string(),
                    ))
                }
            }
            let t = self.cur();
            let kw = self.text(t);
            if kw == "event" {
                self.event_decl()?;
            } else if kw == "guard" {
                self.guard_decl()?;
            } else if kw == "def" {
                self.def_decl()?;
            } else if kw == "require" || kw == "forbid" {
                self.rule()?;
            } else if let Some(note) = unimplemented_note(kw) {
                return Err(self.err_at((t.lo, t.hi), "a declaration".to_string(), format!("`{kw}` is not available in this slice. {note}")));
            } else {
                return Err(self.err_at(
                    (t.lo, t.hi),
                    "a declaration (`event`, `guard`, `def`, `require`, `forbid`)".to_string(),
                    format!("`{kw}` does not start a declaration"),
                ));
            }
        }
    }

    fn event_decl(&mut self) -> Result<(), ParseError> {
        let start = self.bump(); // `event`
        let (name, nspan) = self.name("an event kind")?;
        if self.policy.schema.kind_by_name(&name).is_some() {
            return Err(self.err_at(
                nspan,
                format!("a fresh event kind name, not `{name}`"),
                format!("event kind `{name}` is already declared; two kinds with one name would make `on {name}` mean two things"),
            ));
        }
        self.expect_tok(Tk::LP, "(")?;
        let mut fields: Vec<(String, Sort)> = Vec::new();
        loop {
            let (fname, fspan) = self.name("a field")?;
            self.expect_tok(Tk::Colon, ":")?;
            let sort = match self.peek() {
                Tk::Ident if self.text(self.cur()) == "entity" => Sort::Entity,
                Tk::Ident if self.text(self.cur()) == "text" => Sort::Text,
                Tk::Ident if self.text(self.cur()) == "decimal" => Sort::Decimal,
                Tk::Ident if self.text(self.cur()) == "int" => Sort::Int,
                Tk::Ident if self.text(self.cur()) == "bool" => Sort::Bool,
                _ => {
                    let t = self.cur();
                    let got = snippet(self.src, t.lo, t.hi);
                    return Err(self.err_at(
                        (t.lo, t.hi),
                        "a sort: `entity`, `text`, `decimal`, `int` or `bool`".to_string(),
                        format!("`{got}` is not a sort of `value::Sort`; closed `bounded` domains are not in this slice"),
                    ));
                }
            };
            self.bump();
            if fields.iter().any(|(n, _)| *n == fname) {
                return Err(self.err_at(
                    fspan,
                    format!("a fresh field name, not `{fname}`"),
                    format!(
                        "event kind `{name}` declares `{fname}` twice; the AST holds one \
                         value per declared field, so a duplicate has no representation \
                         (and `Schema::add_kind` would refuse it without a span)"
                    ),
                ));
            }
            if fields.len() >= crate::value::MAX_FIELDS_PER_KIND {
                return Err(self.cap(
                    fspan,
                    "MAX_FIELDS_PER_KIND",
                    fields.len() + 1,
                    crate::value::MAX_FIELDS_PER_KIND,
                    "arity <= 8 is the contract's event arity limit, and \
                     the compiled per-kind field index is a `u8`"
                        .to_string(),
                ));
            }
            fields.push((fname, sort));
            match self.peek() {
                Tk::Comma => {
                    self.bump();
                }
                Tk::RP => break,
                _ => {
                    return Err(self.err_here(
                        "`,` between fields or `)` to close the event declaration".to_string(),
                        "every field is `name: sort`; there is no default sort and no \
                         optional field"
                            .to_string(),
                    ))
                }
            }
        }
        let close = self.expect_tok(Tk::RP, ")")?;
        if fields.is_empty() {
            return Err(self.err_at(
                (start.lo, close.hi),
                "at least one field".to_string(),
                "an event kind with no fields has no guard that can distinguish it; \
                 `Schema::add_kind` refuses it too".to_string(),
            ));
        }
        let refs: Vec<(&str, Sort)> = fields.iter().map(|(n, s)| (n.as_str(), *s)).collect();
        match self.policy.schema.add_kind(&name, &refs) {
            Ok(_) => {
                self.spans.events.push((name, (start.lo, close.hi)));
                Ok(())
            }
            Err(e) => Err(self.err_at((start.lo, close.hi), "a well-formed event kind".to_string(), e)),
        }
    }

    fn guard_decl(&mut self) -> Result<(), ParseError> {
        let start = self.bump(); // `guard`
        let (name, nspan) = self.name("a guard")?;
        if self.gnames.contains_key(&name) {
            return Err(self.err_at(
                nspan,
                format!("a fresh guard name, not `{name}`"),
                format!(
                    "guard `{name}` is already declared; guard names resolve to a dense \
                     `GuardId` (the table index `admit` compiles per event kind), so a \
                     second `{name}` would silently retarget every earlier reference"
                ),
            ));
        }
        if let Some(d) = self.defs.get(&name) {
            let _ = d;
            return Err(self.err_at(
                nspan,
                format!("a fresh guard name, not `{name}`"),
                format!("`{name}` is already a `def`; a name in pattern position would be \
                         ambiguous between a guard reference and a macro call"),
            ));
        }
        self.expect_tok(Tk::LC, "{")?;
        let (root, _) = self.cond(0)?;
        let close = self.expect_tok(Tk::RC, "}")?;
        let id = self.policy.add_guard(&name, root);
        self.gnames.insert(name.clone(), id);
        self.spans.guards.push((name, (start.lo, close.hi)));
        Ok(())
    }

    fn rule(&mut self) -> Result<(), ParseError> {
        let mt = self.bump();
        let mode = if self.text(mt) == "require" { Mode::Require } else { Mode::Forbid };
        let (id, idspan) = self.name("a rule id")?;
        // Rule identity, layer 1 of 2: the authored shape is refused here because the parser knows
        // the byte span of the offending id. The AST can represent the collision, so `admit` refuses
        // it as well (`RefusalKind::DuplicateRuleId`) — that is the layer that also catches a policy
        // assembled through the Rust builders. `fault-duplicate-rule-id` removes **both**, which is
        // the original duplicate-id fault: the collision loads, the second rule is unreachable by
        // id, and a shadowed `forbid` is a false allow no counter reports.
        #[cfg(not(feature = "fault-duplicate-rule-id"))]
        if self.policy.rules.iter().any(|r| r.id == id) {
            return Err(self.err_at(
                idspan,
                format!("a fresh rule id, not `{id}`"),
                "`LoadedPolicy::rule(id)` and every denial are keyed by rule id \
                 (`RuleId`-preserving rewrites), so two rules with one \
                 id would make a denial ambiguous"
                    .to_string(),
            ));
        }
        let mut applies_to: Option<u32> = None;
        let mut horizon_declared: Option<usize> = None;
        let mut partition: Option<PartitionDecl> = None;
        loop {
            if self.is_kw(self.peek(), "on") {
                self.bump();
                let t = self.cur();
                if t.tk != Tk::Ident {
                    return Err(self.err_here("`an event kind name after `on`".to_string(), "the candidate matcher names a declared event kind".to_string()));
                }
                let kn = self.text(t).to_string();
                match self.policy.schema.kind_by_name(&kn) {
                    Some(k) => {
                        applies_to = Some(k.id);
                        self.bump();
                    }
                    None => {
                        return Err(self.err_at(
                            (t.lo, t.hi),
                            format!("a declared event kind, not `{kn}`"),
                            "the AST stores a kind *id*, so an undeclared kind has no \
                             representation; kinds are declared with `event NAME (…)` \
                             before the rules that use them"
                                .to_string(),
                        ))
                    }
                }
                continue;
            }
            if self.is_kw(self.peek(), "partition") {
                if partition.is_some() {
                    return Err(self.err_here(
                        "one `partition by` clause per rule".to_string(),
                        "a rule has one key space; two clauses would leave it undefined \
                         which coordinates the state is partitioned by".to_string(),
                    ));
                }
                self.bump();
                if !self.is_kw(self.peek(), "by") {
                    return Err(self.err_here(
                        "`by` after `partition`".to_string(),
                        "the clause is `partition by <field>, <field>`; the key must be \
                         named, never inferred from the rule id".to_string(),
                    ));
                }
                self.bump();
                let keys = self.name_list("a key coordinate after `partition by`")?;
                // `fed by` is the routing subset: which *key* coordinates an event is
                // matched on when it feeds a carrier. Omitted = all of them (exact
                // routing). Narrowing it is how a per-(agent, path) claim reads a stream
                // that is indexed by path alone.
                let mut feeds: Vec<String> = Vec::new();
                if self.is_kw(self.peek(), "fed") {
                    self.bump();
                    if !self.is_kw(self.peek(), "by") {
                        return Err(self.err_here(
                            "`by` after `fed`".to_string(),
                            "the clause is `fed by <field>, <field>`; each name must be one \
                             of the key coordinates".to_string(),
                        ));
                    }
                    self.bump();
                    feeds = self.name_list("a routing coordinate after `fed by`")?;
                }
                partition = Some(PartitionDecl { keys, feeds });
                continue;
            }
            if self.is_kw(self.peek(), "horizon") {
                self.bump();
                let h = self.number("a horizon in events")?;
                horizon_declared = Some(h);
                continue;
            }
            break;
        }
        let (tail, _) = self.pattern(0)?;
        let end = match self.peek() {
            Tk::Semi => self.bump().hi,
            _ => {
                return Err(self.err_here(
                    "`;` to terminate the rule".to_string(),
                    "every rule ends with `;`; a rule that runs on is a policy the author \
                     did not write".to_string(),
                ))
            }
        };
        let mut rule = Rule::new(&id, mode, tail);
        rule.applies_to = applies_to;
        rule.horizon_declared = horizon_declared;
        rule.partition = partition;
        self.policy.add_rule(rule);
        self.spans.rules.push((id, (mt.lo, end)));
        Ok(())
    }

    /// A comma-separated list of field names, for `partition by` / `fed by`. Duplicates
    /// are refused: two coordinates naming one field would make the key tuple's equality
    /// depend on position, and `PartitionTable` routes by tuple order.
    fn name_list(&mut self, what: &str) -> Result<Vec<String>, ParseError> {
        let mut out: Vec<String> = Vec::new();
        loop {
            let t = self.cur();
            if t.tk != Tk::Ident {
                return Err(self.err_here(
                    what.to_string(),
                    "coordinates are event-field names declared on the candidate kind; \
                     `admit` resolves each one against that kind and refuses an undeclared \
                     name rather than keying on an absent field".to_string(),
                ));
            }
            let n = self.text(t).to_string();
            if out.iter().any(|p: &String| *p == n) {
                return Err(self.err_at(
                    (t.lo, t.hi),
                    format!("a fresh coordinate, not `{n}`"),
                    "the key is an ordered tuple, so repeating a coordinate adds no \
                     distinctness and would silently halve the key's reach".to_string(),
                ));
            }
            out.push(n);
            self.bump();
            if matches!(self.peek(), Tk::Comma) {
                self.bump();
                continue;
            }
            break;
        }
        if out.is_empty() {
            return Err(self.err_here(
                what.to_string(),
                "an empty key space is not a partition: use no `partition by` clause for a \
                 single-carrier rule".to_string(),
            ));
        }
        Ok(out)
    }

    // ---- defs ----

    fn def_decl(&mut self) -> Result<(), ParseError> {
        let start = self.bump(); // `def`
        let (name, nspan) = self.name("a def")?;
        if self.defs.contains_key(&name) {
            return Err(self.err_at(nspan, format!("a fresh def name, not `{name}`"), "a def name selects one body to expand; a redefinition would make each call site ambiguous".to_string()));
        }
        if self.gnames.contains_key(&name) {
            return Err(self.err_at(nspan, format!("a fresh def name, not `{name}`"), format!("`{name}` is already a guard; a bare `{name}` in pattern position would be ambiguous")));
        }
        self.expect_tok(Tk::LP, "(")?;
        let mut params: Vec<String> = Vec::new();
        if self.peek() != Tk::RP {
            loop {
                self.expect_tok(Tk::Quest, "?")?;
                let (p, pspan) = self.name("a splice parameter")?;
                if params.contains(&p) {
                    return Err(self.err_at(
                        pspan,
                        format!("a fresh parameter, not `{p}`"),
                        format!("`?{p}` is already a parameter of `{name}`: a duplicate binder would make the splice mean whichever argument the author wrote first"),
                    ));
                }
                params.push(p);
                match self.peek() {
                    Tk::Comma => {
                        self.bump();
                    }
                    Tk::RP => break,
                    _ => return Err(self.err_here("`,` between parameters or `)`".to_string(), "`def` parameters are `?name` (a pattern fragment)".to_string())),
                }
            }
        }
        self.expect_tok(Tk::RP, ")")?;
        self.expect_tok(Tk::LC, "{")?;
        // Validate the body once, with each parameter bound to a placeholder, to learn
        // its expanded weight. A call site then re-parses the same token range with
        // real arguments, charging every node it builds.
        let body_lo = self.i;
        let nodes_before = self.nodes;
        self.declaring = Some(name.clone());
        let saved = self.binds.len();
        for p in &params {
            self.binds.push((p.clone(), Pattern::Epsilon, 1));
        }
        let body = self.pattern(0);
        for _ in saved..self.binds.len() {
            self.binds.pop();
        }
        self.declaring = None;
        body?;
        let close = self.expect_tok(Tk::RC, "}")?;
        self.defs.insert(
            name.clone(),
            Def {
                params,
                body_lo,
                body_nodes: self.nodes - nodes_before,
            },
        );
        let _ = (start.lo, close.hi);
        Ok(())
    }

    fn call_def(&mut self, def_name: String, name_span: (usize, usize)) -> Result<(Pattern, usize), ParseError> {
        let d = match self.defs.get(&def_name) {
            Some(d) => d.clone(),
            None => {
                let hint = match &self.declaring {
                    Some(owner) if *owner == def_name => format!(
                        "`{def_name}` is being defined right now: direct recursion is refused \
                         (a def body may only call earlier defs), and unbounded expansion \
                         would be caught by MAX_DEF_DEPTH = {MAX_DEF_DEPTH} in any case"
                    ),
                    _ => format!(
                        "def `{def_name}` is not declared before this call site; defs expand \
                         during the parse, so they must precede their uses"
                    ),
                };
                return Err(self.err_at(name_span, format!("a declared def, not `{def_name}`"), hint));
            }
        };
        if self.def_depth + 1 > MAX_DEF_DEPTH {
            return Err(self.cap(
                name_span,
                "MAX_DEF_DEPTH",
                self.def_depth + 1,
                MAX_DEF_DEPTH,
                "def expansion nesting is capped *before* the body is re-parsed, so a \
                 self-referential or deeply chained macro cannot drive the parser's stack"
                    .to_string(),
            ));
        }
        // Pre-charge the expansion budget **before** building anything: this is what
        // kills a fan-out bomb at the call site that overpays.
        if self.expansions + d.body_nodes > MAX_EXPANSION_UNITS {
            return Err(self.cap(
                name_span,
                "MAX_EXPANSION_UNITS",
                self.expansions + d.body_nodes,
                MAX_EXPANSION_UNITS,
                format!(
                    "each call site pre-pays `W(body)` (here {} nodes for `{def_name}`), \
                     a def is charged `W(body) x uses` during \
                     expansion, never after",
                    d.body_nodes
                ),
            ));
        }
        self.expansions += d.body_nodes;
        // Arguments: `name(` has already been seen, so consume the `(` here.
        self.expect_tok(Tk::LP, "(")?;
        let mut args: Vec<(Pattern, usize)> = Vec::new();
        if self.peek() != Tk::RP {
            loop {
                let (p, d) = self.pattern(0)?;
                args.push((p, d));
                match self.peek() {
                    Tk::Comma => {
                        self.bump();
                    }
                    Tk::RP => break,
                    _ => return Err(self.err_here("`,` between def arguments or `)`".to_string(), "a def argument is a whole pattern fragment".to_string())),
                }
            }
        }
        self.expect_tok(Tk::RP, ")")?;
        if args.len() != d.params.len() {
            return Err(self.err_at(
                name_span,
                format!("{} def argument(s) for `{def_name}`", d.params.len()),
                format!(
                    "{} argument(s) given; the body splices {} fragment(s), so an arity \
                     mismatch leaves a `?` unbound (or an argument unused) and has no AST \
                     representation",
                    args.len(),
                    d.params.len()
                ),
            ));
        }
        // Expand: re-parse the body's token range with the arguments bound.
        let saved_i = self.i;
        self.i = d.body_lo;
        self.def_depth += 1;
        if self.def_depth > self.max_def_depth {
            self.max_def_depth = self.def_depth;
        }
        for (p, (a, ad)) in d.params.iter().zip(args.into_iter()) {
            self.binds.push((p.clone(), a, ad));
        }
        let out = self.pattern(0);
        for _ in (self.binds.len() - d.params.len())..self.binds.len() {
            self.binds.pop();
        }
        self.def_depth -= 1;
        self.i = saved_i;
        let (p, depth) = out?;
        Ok((p, depth))
    }

    // ---- patterns ----

    /// Returns the pattern and its AST depth (the depth is what makes `MAX_DEPTH`
    /// exact for chains built by loops).
    fn pattern(&mut self, min_lv: usize) -> Result<(Pattern, usize), ParseError> {
        self.enter_descent()?;
        let r = self.pattern_body(min_lv);
        self.descent -= 1;
        r
    }

    fn pattern_body(&mut self, min_lv: usize) -> Result<(Pattern, usize), ParseError> {
        let (mut lhs, mut ld) = self.pattern_prefix()?;
        loop {
            if self.peek() == Tk::LB {
                let t = self.cur();
                return Err(self.err_at(
                    (t.lo, t.hi),
                    "a pattern operator (`|`, `&`, `;`) or the end of the pattern".to_string(),
                    "`P[lo..hi]` (bounded star) has no AST node in this slice: \
                     `pattern::Pattern` has no native-counter construct, and \
                     A span window charges it `(hi-lo+1)*W(P)`. The event-count windows \
                     that **do** exist are the named carriers `past[..]`, `prev[..]`, \
                     `since[..]`".to_string(),
                ));
            }
            if self.is_kw(self.peek(), "since") {
                let t = self.cur();
                return Err(self.err_at(
                    (t.lo, t.hi),
                    "a pattern operator (`|`, `&`, `;`) or the end of the pattern".to_string(),
                    "`since` takes guard names on **both** sides (`gBody since[lo..hi] gAnchor`): \
                     the AST stores its operands as `GuardId`s, not as sub-patterns"
                        .to_string(),
                ));
            }
            let (lv, build): (usize, u8) = match self.peek() {
                Tk::Bar => (p_union(), b'|'),
                Tk::Amp => (LV_INTER, b'&'),
                Tk::Semi => (p_seq(), b';'),
                _ => break,
            };
            if lv < min_lv {
                break;
            }
            if build == b';' && !self.starts_pattern_at(1) {
                // The rule-terminating `;` (or a trailing separator in a def body):
                // separator with no pattern after it never builds a `Seq`.
                break;
            }
            let op = self.bump();
            let (rhs, rd) = self.pattern(lv + 1)?;
            let d = self.nest(ld.max(rd), (op.lo, op.hi))?;
            self.charge_node((op.lo, op.hi))?;
            lhs = match build {
                b'|' => Pattern::Union(Box::new(lhs), Box::new(rhs)),
                b'&' => Pattern::Intersect(Box::new(lhs), Box::new(rhs)),
                _ => Pattern::Seq(Box::new(lhs), Box::new(rhs)),
            };
            ld = d;
        }
        Ok((lhs, ld))
    }

    /// Does a pattern primary start `k` tokens ahead? A **keyword** does not: a reserved
    /// word can never be a guard or def name, which is what distinguishes
    /// rule-terminating `;` from a sequence operator in `require r1 g0; forbid r2 g1;`.
    fn starts_pattern_at(&self, k: usize) -> bool {
        match self.t.get(self.i + k) {
            Some(t) => match t.tk {
                Tk::LP | Tk::Tilde | Tk::Hash | Tk::Quest => true,
                Tk::Ident => !is_keyword(self.text(*t)) || pattern_keyword(self.text(*t)),
                _ => false,
            },
            None => false,
        }
    }

    fn pattern_prefix(&mut self) -> Result<(Pattern, usize), ParseError> {
        if self.peek() == Tk::Tilde {
            let t = self.bump();
            let (inner, d0) = self.pattern(LV_NOT)?;
            let d = self.nest(d0, (t.lo, t.hi))?;
            self.charge_node((t.lo, t.hi))?;
            return Ok((Pattern::Not(Box::new(inner)), d));
        }
        if self.peek() == Tk::Bang {
            let t = self.cur();
            return Err(self.err_at(
                (t.lo, t.hi),
                "a pattern primary".to_string(),
                "`!` is per-event negation and belongs inside a guard (`guard g { !ok }`); \
                 the whole-language complement of a pattern is `~`. The two glyphs are \
                 different AST nodes and neither converts to the other"
                    .to_string(),
            ));
        }
        self.pattern_primary()
    }

    /// A primary, then the postfix `*` loop. `*` binds tighter than `~` and than every
    /// infix operator, so `g0**` is `Star(Star(Test))` and `~g0*` is `~(g0*)`. The loop
    /// (not recursion) builds the chain, and `nest` caps its depth, so 100 000 stars are
    /// a cap error rather than a 100 000-deep tree.
    fn pattern_primary(&mut self) -> Result<(Pattern, usize), ParseError> {
        let (mut p, mut d) = self.pattern_primary_inner()?;
        while self.peek() == Tk::Star {
            let s = self.bump();
            d = self.nest(d, (s.lo, s.hi))?;
            self.charge_node((s.lo, s.hi))?;
            p = Pattern::Star(Box::new(p));
        }
        Ok((p, d))
    }

    fn pattern_primary_inner(&mut self) -> Result<(Pattern, usize), ParseError> {
        let t = self.cur();
        match t.tk {
            Tk::LP => {
                let o = self.bump();
                let (p, d) = self.pattern(0)?;
                let c = self.expect_tok(Tk::RP, ")")?;
                let _ = (o.lo, c.hi);
                Ok((p, d))
            }
            Tk::Quest => {
                self.bump();
                let nt = self.cur();
                if nt.tk != Tk::Ident {
                    return Err(self.err_here("`a parameter name after `?`".to_string(), "`?name` splices a pattern fragment bound by the enclosing `def`".to_string()));
                }
                let name = self.text(nt).to_string();
                self.bump();
                match self.binds.iter().rev().find(|(n, _, _)| *n == name) {
                    Some((_, p, d)) => {
                        let (p, d) = (p.clone(), *d);
                        // A splice **clones** the argument: charge its nodes.
                        let n = pattern::node_count(&p);
                        for _ in 0..n.max(1) {
                            self.charge_node((nt.lo, nt.hi))?;
                        }
                        if d > self.max_depth {
                            self.max_depth = d;
                        }
                        Ok((p, d))
                    }
                    None => Err(self.err_at(
                        (t.lo, nt.hi),
                        format!("a parameter of the enclosing def, not `?{name}`"),
                        "a splice is bound only inside a def body that declares the \
                         parameter; the AST has no placeholder node for an unbound splice"
                            .to_string(),
                    )),
                }
            }
            Tk::Hash => self.count_node(),
            Tk::Ident => {
                let name = self.text(t).to_string();
                match name.as_str() {
                    "all" => {
                        self.bump();
                        let d = self.leaf((t.lo, t.hi))?;
                        Ok((Pattern::All, d))
                    }
                    "eps" => {
                        self.bump();
                        let d = self.leaf((t.lo, t.hi))?;
                        Ok((Pattern::Epsilon, d))
                    }
                    "none" => {
                        self.bump();
                        let d = self.leaf((t.lo, t.hi))?;
                        Ok((Pattern::Empty, d))
                    }
                    "past" => self.past_node(),
                    "prev" => self.prev_node(),
                    "since" => Err(self.err_at(
                        (t.lo, t.hi),
                        "a pattern primary (`since` is infix between two guard names)".to_string(),
                        "write `gBody since[lo..hi] gAnchor`".to_string(),
                    )),
                    "true" | "false" => Err(self.err_at(
                        (t.lo, t.hi),
                        "a pattern primary".to_string(),
                        format!(
                            "`{name}` is a guard value, not a pattern; `eps` matches one \
                             empty word and `none` matches nothing, and every per-event \
                             condition is a named guard"
                        ),
                    )),
                    _ => self.guard_ref_or_call(),
                }
            }
            Tk::Str => Err(self.err_at(
                (t.lo, t.hi),
                "a pattern primary".to_string(),
                "a string literal is a guard operand, not a pattern; there is no string \
                 matcher in the certified core".to_string(),
            )),
            Tk::Num => Err(self.err_at(
                (t.lo, t.hi),
                "a pattern primary".to_string(),
                "a number is a guard operand; windows carry numbers inside `[..]`".to_string(),
            )),
            Tk::Ent => Err(self.err_at(
                (t.lo, t.hi),
                "a pattern primary".to_string(),
                "an entity literal is a guard operand, not a pattern".to_string(),
            )),
            Tk::Semi if !self.starts_pattern_at(1) => Err(self.err_here(
                "a pattern after `;`".to_string(),
                "an empty pattern position is refused rather than read as `eps`/`none`: \
                 the AST spells those out, and a silent unit here is how a typo becomes a \
                 policy that matches everything (the n-ary unit conventions \
                 are not in this surface)".to_string(),
            )),
            _ => Err(self.err_here(
                "a pattern primary: a guard name, a def call, `?name`, `all`, `eps`, \
                 `none`, `past[..]`, `prev[..]`, `#(…)`, `~`, or `(`"
                    .to_string(),
                format!("the parser was at `{}` here", self.here_name()),
            )),
        }
    }

    /// Resolve an `Ident` in pattern position: a def call, or a guard reference.
    fn guard_ref_or_call(&mut self) -> Result<(Pattern, usize), ParseError> {
        let t = self.cur();
        let name = self.text(t).to_string();
        if is_keyword(&name) {
            let note = match unimplemented_note(&name) {
                Some(n) => format!("`{name}` is a reserved word. {n}"),
                None => format!("`{name}` is a reserved word and cannot be a guard name"),
            };
            return Err(self.err_at((t.lo, t.hi), "a declared guard or def name".to_string(), note));
        }
        if self.peek2() == Tk::LP {
            if !self.defs.contains_key(&name) {
                return Err(self.err_at(
                    (t.lo, t.hi),
                    if self.gnames.contains_key(&name) {
                        format!("`{name}` is a guard, not a def: a guard reference takes no arguments")
                    } else {
                        format!("a declared def, not `{name}`")
                    },
                    "a pattern leaf is either a guard reference or a `def` call".to_string(),
                ));
            }
            self.bump();
            return self.call_def(name, (t.lo, t.hi));
        }
        let gid = self.gref()?;
        // `g since[..] g'` / `g since g'`: the left guard is the **body**.
        if self.is_kw(self.peek(), "since") {
            let st = self.bump();
            // `g0 since[lo..hi] g1`, or the accepted sugar `g0 since g1` = `since[0..]`
            // (unambiguous, because a `since` window is always bracketed).
            let (lo, hi) = if self.peek() == Tk::LB {
                self.window("since")?
            } else {
                (0, None)
            };
            let anchor = self.gref()?;
            let sp = (st.lo, st.hi + 1);
            let d = self.leaf(sp)?;
            return Ok((Pattern::Since { lo, hi, anchor, body: gid }, d));
        }
        let d = self.leaf((t.lo, t.hi))?;
        Ok((Pattern::Test(gid), d))
    }

    fn gref(&mut self) -> Result<u32, ParseError> {
        let t = self.cur();
        if t.tk != Tk::Ident {
            return Err(self.err_here(
                "a guard name".to_string(),
                "a pattern leaf and every temporal-carrier operand is a **named** guard: \
                 `admit` compiles one body per guard per event kind, keyed by `GuardId`"
                    .to_string(),
            ));
        }
        let name = self.text(t).to_string();
        if is_keyword(&name) {
            let note = match unimplemented_note(&name) {
                Some(n) => format!("`{name}` is a reserved word. {n}"),
                None => format!("`{name}` is a reserved word and cannot be a guard name"),
            };
            return Err(self.err_at((t.lo, t.hi), "a declared guard name".to_string(), note));
        }
        match self.gnames.get(&name) {
            Some(id) => {
                let id = *id;
                self.bump();
                Ok(id)
            }
            None => Err(self.err_at(
                (t.lo, t.hi),
                format!("a declared guard, not `{name}`"),
                format!(
                    "declared guards: {}. an unknown name is a parse error because the \
                     AST references guards by id; an unknown **field** inside a guard \
                     body is different, and stays a load-time `UnresolvedField` refusal \
                     with the full payload"
                    , self.guard_list()
                ),
            )),
        }
    }

    fn guard_list(&self) -> String {
        if self.gnames.is_empty() {
            return "(none yet)".to_string();
        }
        let mut v: Vec<&String> = self.gnames.keys().collect();
        v.sort();
        v.iter().map(|s| s.as_str()).collect::<Vec<&str>>().join(", ")
    }

    fn window(&mut self, what: &str) -> Result<(usize, Option<usize>), ParseError> {
        self.expect_tok(Tk::LB, "[")?;
        let lo = self.number(&format!("a `{what}` window lower bound"))?;
        self.expect_tok(Tk::DotDot, "..")?;
        let hi = if self.peek() == Tk::RB {
            None
        } else {
            let h = self.number(&format!("a `{what}` window upper bound, or `]` for an open window"))?;
            Some(h)
        };
        self.expect_tok(Tk::RB, "]")?;
        Ok((lo, hi))
    }

    fn past_node(&mut self) -> Result<(Pattern, usize), ParseError> {
        let t = self.bump();
        let (lo, hi) = self.window("past")?;
        let guard = self.gref()?;
        let sp = (t.lo, t.hi + 1);
        let d = self.leaf(sp)?;
        Ok((Pattern::Past { lo, hi, guard }, d))
    }

    fn prev_node(&mut self) -> Result<(Pattern, usize), ParseError> {
        let t = self.bump();
        self.expect_tok(Tk::LB, "[")?;
        let k = self.number("a `prev` position offset")?;
        self.expect_tok(Tk::RB, "]")?;
        let guard = self.gref()?;
        let sp = (t.lo, t.hi + 1);
        let d = self.leaf(sp)?;
        Ok((Pattern::Prev { k, guard }, d))
    }

    /// `#(g) cmp k` (whole history) or `#(g) since g' cmp k` (anchored).
    fn count_node(&mut self) -> Result<(Pattern, usize), ParseError> {
        let t = self.bump(); // `#`
        self.expect_tok(Tk::LP, "(")?;
        let guard = self.gref()?;
        let close = self.expect_tok(Tk::RP, ")")?;
        if self.peek() == Tk::LB {
            let b = self.cur();
            return Err(self.err_at(
                (b.lo, b.hi),
                "`==`, `<=` or `>=` (the count comparison)".to_string(),
                "a **sliding** count `#(g)[lo..hi] op k` has no AST node in this slice: \
                 its carrier is `Theta(W * N^(k+1))` and it sits in Tier 2 \
                 (`@uncertified` side channel). Whole-history and anchored counts are core."
                    .to_string(),
            ));
        }
        let mut anchor: Option<u32> = None;
        if self.is_kw(self.peek(), "since") {
            self.bump();
            if self.peek() == Tk::LB {
                let b = self.cur();
                return Err(self.err_at(
                    (b.lo, b.hi),
                    "a guard name (the anchor)".to_string(),
                    "an **anchored** count `#(g) since g' op k` has no window in this \
                     slice: `Pattern::Count` carries `anchor: Option<GuardId>` only. A \
                     windowed anchor is the Tier 2 sliding counter".to_string(),
                ));
            }
            anchor = Some(self.gref()?);
        }
        let cmp = match self.peek() {
            Tk::Eq => CountCmp::Eq,
            Tk::Le => CountCmp::Le,
            Tk::Ge => CountCmp::Ge,
            Tk::Lt | Tk::Gt => {
                let b = self.cur();
                return Err(self.err_at(
                    (b.lo, b.hi),
                    "`==`, `<=` or `>=`".to_string(),
                    "`pattern::CountCmp` has exactly Eq/Le/Ge; `<` and `>` would need a \
                     counter that saturates differently".to_string(),
                ));
            }
            _ => {
                return Err(self.err_here(
                    "`==`, `<=` or `>=` (the count comparison)".to_string(),
                    "a count always states its comparison and its bound".to_string(),
                ))
            }
        };
        self.bump();
        let k = self.number("the count bound")?;
        let sp = (t.lo, close.hi.max(t.hi));
        let d = self.leaf(sp)?;
        Ok((Pattern::Count { guard, cmp, k, anchor }, d))
    }

    // ---- guards ----

    fn cond(&mut self, min_lv: usize) -> Result<(GuardNode, usize), ParseError> {
        self.enter_descent()?;
        let r = self.cond_body(min_lv);
        self.descent -= 1;
        r
    }

    fn cond_body(&mut self, min_lv: usize) -> Result<(GuardNode, usize), ParseError> {
        let (mut lhs, mut ld) = self.cond_prefix()?;
        loop {
            let (lv, is_or) = match self.peek() {
                Tk::OrOr => (GV_OR, true),
                Tk::AndAnd => (GV_AND, false),
                Tk::Ident if self.text(self.cur()) == "or" => (GV_OR, true),
                Tk::Ident if self.text(self.cur()) == "and" => (GV_AND, false),
                _ => break,
            };
            if lv < min_lv {
                break;
            }
            let op = self.bump();
            let (rhs, rd) = self.cond(lv + 1)?;
            let d = self.nest(ld.max(rd), (op.lo, op.hi))?;
            self.charge_node((op.lo, op.hi))?;
            lhs = if is_or {
                GuardNode::Or(Box::new(lhs), Box::new(rhs))
            } else {
                GuardNode::And(Box::new(lhs), Box::new(rhs))
            };
            ld = d;
        }
        Ok((lhs, ld))
    }

    fn cond_prefix(&mut self) -> Result<(GuardNode, usize), ParseError> {
        let t = self.cur();
        let is_not = t.tk == Tk::Bang || (t.tk == Tk::Ident && self.text(t) == "not");
        if is_not {
            self.bump();
            let (inner, d0) = self.cond(GV_NOT)?;
            let d = self.nest(d0, (t.lo, t.hi))?;
            self.charge_node((t.lo, t.hi))?;
            return Ok((GuardNode::Not(Box::new(inner)), d));
        }
        if t.tk == Tk::Tilde {
            return Err(self.err_at(
                (t.lo, t.hi),
                "a guard primary".to_string(),
                "`~` is whole-language complement and is a **pattern** node; per-event \
                 negation inside a guard is `!`. The AST keeps them apart on purpose \
                 (`guard::GuardNode::Not` vs `pattern::Pattern::Not`)"
                    .to_string(),
            ));
        }
        if t.tk == Tk::LP {
            self.bump();
            let (c, d) = self.cond(0)?;
            self.expect_tok(Tk::RP, ")")?;
            return Ok((c, d));
        }
        if t.tk == Tk::Ident && self.text(t) == "true" {
            self.bump();
            let d = self.leaf((t.lo, t.hi))?;
            return Ok((GuardNode::True, d));
        }
        if t.tk == Tk::Ident && self.text(t) == "false" {
            self.bump();
            let d = self.leaf((t.lo, t.hi))?;
            return Ok((GuardNode::False, d));
        }
        // One comparison atom. Field refs stay unresolved: that is `admit`'s job (
        // resolvability side condition needs the *event kind*, which a guard body does
        // not have).
        let lhs = self.operand()?;
        let op = match self.peek() {
            Tk::Eq => CmpOp::Eq,
            Tk::Ne => CmpOp::Ne,
            Tk::Lt => CmpOp::Lt,
            Tk::Le => CmpOp::Le,
            Tk::Gt => CmpOp::Gt,
            Tk::Ge => CmpOp::Ge,
            _ => {
                return Err(self.err_here(
                    "a comparison (`==`, `!=`, `<`, `<=`, `>`, `>=`)".to_string(),
                    "a guard atom is exactly `operand cmp operand`; a bare operand is not \
                     a condition, and `&`/`|`/`;` are pattern operators"
                        .to_string(),
                ))
            }
        };
        let ot = self.bump();
        let rhs = self.operand()?;
        // Non-associative: `a == b == c` is an error, not a fold.
        if matches!(self.peek(), Tk::Eq | Tk::Ne | Tk::Lt | Tk::Le | Tk::Gt | Tk::Ge) {
            let b = self.cur();
            return Err(self.err_at(
                (b.lo, b.hi),
                "the end of the atom".to_string(),
                "comparison is not associative in this language: write the two atoms and \
                 join them with `&&`".to_string(),
            ));
        }
        let sp = (ot.lo, ot.hi + 1);
        let d = self.leaf(sp)?;
        Ok((GuardNode::Atom(Atom { lhs, op, rhs }), d))
    }

    fn operand(&mut self) -> Result<Operand, ParseError> {
        let t = self.cur();
        match t.tk {
            Tk::Ident => {
                let name = self.text(t).to_string();
                if name == "true" {
                    self.bump();
                    return Ok(Operand::Lit(Value::Bool(true)));
                }
                if name == "false" {
                    self.bump();
                    return Ok(Operand::Lit(Value::Bool(false)));
                }
                // `key.<field>` (Tier 1.5): the candidate's own key coordinate, read from
                // guard. `key` is a *soft* keyword — reserved only when a `.` follows it
                // an operand — so an existing policy with a field named `key` still parses.
                // `admit` resolves the name against the rule's declared key tuple
                // refuses anything else, so an unresolved `key.` never evaluates to false.
                if name == "key" {
                    self.bump(); // `key`
                    if !matches!(self.peek(), Tk::Dot) {
                        // Not a key reference: an ordinary field that happens to be named
                        // `key`. Soft keyword, so the existing spelling is unaffected.
                        return Ok(Operand::Field(name));
                    }
                    self.bump(); // `.`
                    let f = self.cur();
                    if f.tk != Tk::Ident {
                        return Err(self.err_here(
                            "an event field name after `key.`".to_string(),
                            "`key.<field>` names one coordinate of the rule's own \
                             `partition by` tuple; `admit` refuses a name the rule does not \
                             declare rather than reading it as an absent coordinate".to_string(),
                        ));
                    }
                    let fname = self.text(f).to_string();
                    self.bump();
                    return Ok(Operand::KeyField(fname));
                }
                if is_keyword(&name) {
                    let note = match unimplemented_note(&name) {
                        Some(n) => format!("`{name}` is a reserved word. {n}"),
                        None => format!("`{name}` is a reserved word and cannot be a field name"),
                    };
                    return Err(self.err_at((t.lo, t.hi), "a field name".to_string(), note));
                }
                self.bump();
                Ok(Operand::Field(name))
            }
            Tk::Num => self.raw_number().map(Operand::Lit),
            Tk::Str => {
                self.bump();
                let body = self.src[t.lo..t.hi].to_string();
                let at = (t.lo, t.hi);
                match self.intern.intern(&body) {
                    Some(sym) => Ok(Operand::Lit(Value::Text(sym))),
                    //  the pool is capped, so a source with more distinct text
                    // literals than `max_intern_entries` / `max_intern_bytes` is a **load
                    // refusal naming the caps**, never an uncapped insertion and never
                    // silently un-interned literal (a literal without canonical identity
                    // would compare false against its own spelling — the under-deny class).
                    None => Err(self.err_at(
                        at,
                        "a text literal inside the intern pool's cap".to_string(),
                        format!(
                            "the intern pool is full: {} entries held (cap {}), {} B (cap {} B). Candidate values may bypass the pool; a policy literal may not, because a literal with no canonical identity would not compare equal to its own spelling. Raise Caps::max_intern_entries / Caps::max_intern_bytes.",
                            self.intern.len(),
                            self.intern.max_entries(),
                            self.intern.bytes(),
                            self.intern.max_bytes()
                        ),
                    )),
                }
            }
            Tk::Ent => {
                self.bump();
                Ok(Operand::Lit(Value::Entity(self.src[t.lo..t.hi].to_string())))
            }
            Tk::Quest => Err(self.err_at(
                (t.lo, t.hi),
                "a field name or a literal".to_string(),
                "`?x` splices a *pattern* fragment inside a def body; there is no value \
                 variable in this surface (`$x` cross-event pins are not implemented)"
                    .to_string(),
            )),
            _ => Err(self.err_here(
                "a field name or a literal".to_string(),
                "an operand is a field reference or a typed literal; `$x` pins and \
                 cross-event equality are a binder extension and are not in this slice"
                    .to_string(),
            )),
        }
    }

    /// A number in a literal position: `int` unless the source held a `.`.
    fn raw_number(&mut self) -> Result<Value, ParseError> {
        let t = self.cur();
        let txt = self.text(t).to_string();
        let sp = (t.lo, t.hi);
        self.bump();
        if txt.contains('.') {
            let v = parse_decimal(&txt).ok_or_else(|| {
                ParseError::at(
                    self.src,
                    sp,
                    "a decimal with at most 3 fractional digits".to_string(),
                    txt.clone(),
                    format!(
                        "decimals are exact thousandths (`value::DECIMAL_SCALE = {}`); a \
                         literal with more fractional digits would be rounded, which is a \
                         silent change of meaning",
                        crate::value::DECIMAL_SCALE
                    ),
                )
            })?;
            Ok(v)
        } else {
            let n: i64 = txt.parse().map_err(|_| {
                ParseError::at(
                    self.src,
                    sp,
                    "an i64 integer literal".to_string(),
                    txt.clone(),
                    "`value::Value::Int` is an i64; an out-of-range literal is refused, \
                     never wrapped"
                        .to_string(),
                )
            })?;
            Ok(Value::Int(n))
        }
    }

    /// A number where a bound (window, horizon, count) is required: usize, non-negative.
    fn number(&mut self, what: &str) -> Result<usize, ParseError> {
        let t = self.cur();
        if t.tk != Tk::Num {
            return Err(self.err_here(format!("a number: {what}").to_string(), "this position takes a non-negative event count, never a field or a negative bound".to_string()));
        }
        let txt = self.text(t).to_string();
        let sp = (t.lo, t.hi);
        self.bump();
        let n: usize = txt.parse().map_err(|_| {
            ParseError::at(
                self.src,
                sp,
                format!("a non-negative event count: {what}"),
                txt.clone(),
                "window, horizon, prev-offset and count bounds count **events**, not \
                 ticks (`pattern::WINDOW_SEAM`), so a negative or oversized bound has no \
                 meaning here"
                    .to_string(),
            )
        })?;
        Ok(n)
    }
}

/// `1.500` -> `Value::Decimal(1500)`; exact, no float. `None` if malformed.
fn parse_decimal(txt: &str) -> Option<Value> {
    let (neg, body) = match txt.strip_prefix('-') {
        Some(b) => (true, b),
        None => (false, txt),
    };
    let (whole, frac) = body.split_once('.')?;
    if whole.is_empty() || frac.is_empty() || frac.len() > 3 {
        return None;
    }
    if !whole.bytes().all(|b| b.is_ascii_digit()) || !frac.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let w: i64 = whole.parse().ok()?;
    let mut f: i64 = 0;
    for (k, b) in frac.bytes().enumerate() {
        let d = (b - b'0') as i64;
        f = f * 10 + d;
        let _ = k;
    }
    for _ in frac.len()..3 {
        f *= 10;
    }
    let w = w.checked_mul(crate::value::DECIMAL_SCALE)?.checked_add(f)?;
    Some(Value::Decimal(if neg { -w } else { w }))
}

/// Parse a whole policy. `intern` is the caller's text table: this slice interns at load only,
/// and the caller (not the parser) decides which `Symbol` a text literal means — G14
/// pre-interns the corpus alphabet so a parsed policy and a builder-built one agree.
pub fn parse_policy(src: &str, intern: &mut TextIntern) -> Result<Parsed, ParseError> {
    if src.len() > MAX_SOURCE_BYTES {
        return Err(ParseError::at(
            src,
            (MAX_SOURCE_BYTES, src.len()),
            format!("MAX_SOURCE_BYTES <= {MAX_SOURCE_BYTES}"),
            format!("{} bytes", src.len()),
            "the source size cap is checked **before** any token or node exists, so the \
             input cannot drive the front end's first allocation. It also bounds any \
             single literal: a 1 MiB string is over the cap on its own"
                .to_string(),
        ));
    }
    let mut toks: Vec<Tok> = Vec::with_capacity(64);
    lex(src, &mut toks)?;
    let mut p = P {
        src,
        t: toks,
        i: 0,
        descent: 0,
        intern,
        policy: Policy::new(crate::value::Schema::new()),
        gnames: BTreeMap::new(),
        defs: BTreeMap::new(),
        binds: Vec::new(),
        nodes: 0,
        max_depth: 0,
        expansions: 0,
        def_depth: 0,
        max_def_depth: 0,
        spans: SpanTable::default(),
        declaring: None,
    };
    p.items()?;
    if p.peek() != Tk::Eof {
        return Err(p.err_here("end of input".to_string(), "the policy is complete; this token is extra".to_string()));
    }
    let stats = ParseStats {
        tokens: p.t.len(),
        nodes: p.nodes,
        expansions: p.expansions,
        max_depth: p.max_depth,
        max_def_depth: p.max_def_depth,
    };
    Ok(Parsed { policy: p.policy, spans: p.spans, stats })
}

/// Parse a single pattern (gate tests, and a host that wants one tail without a policy).
/// The guard names it references must already be in `gnames`.
pub fn parse_pattern(src: &str, intern: &mut TextIntern, gnames: &BTreeMap<String, u32>) -> Result<Pattern, ParseError> {
    if src.len() > MAX_SOURCE_BYTES {
        return Err(ParseError::at(
            src,
            (MAX_SOURCE_BYTES, src.len()),
            format!("MAX_SOURCE_BYTES <= {MAX_SOURCE_BYTES}"),
            format!("{} bytes", src.len()),
            "see [`parse_policy`]".to_string(),
        ));
    }
    let mut toks: Vec<Tok> = Vec::with_capacity(64);
    lex(src, &mut toks)?;
    let mut p = P {
        src,
        t: toks,
        i: 0,
        descent: 0,
        intern,
        policy: Policy::new(crate::value::Schema::new()),
        gnames: gnames.clone(),
        defs: BTreeMap::new(),
        binds: Vec::new(),
        nodes: 0,
        max_depth: 0,
        expansions: 0,
        def_depth: 0,
        max_def_depth: 0,
        spans: SpanTable::default(),
        declaring: None,
    };
    let (pat, _) = p.pattern(0)?;
    if p.peek() != Tk::Eof {
        return Err(p.err_here("end of input".to_string(), "the pattern is complete; this token is extra".to_string()));
    }
    Ok(pat)
}
