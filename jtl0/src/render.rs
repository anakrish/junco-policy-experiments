// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! The renderer: AST → source text, written so that **rendering is the inverse
//! parsing** for the supported subset.
//!
//! This is not `pattern::render`, which is a refusal-payload *printer*: that one
//! parenthesizes every `Seq`/`Union` and prints guards by id (`g0`) and text literals by
//! interned symbol id (`text#3`), none of which the parser can read back. This module
//! renders **names**, and it renders *minimally parenthesised* text according to the one
//! precedence table in [`crate::parse`] — because a fully parenthesised printer would
//! hide every precedence bug from the round-trip test, and gate G15 exists to prove that
//! a precedence bug cannot hide.
//!
//! # canonical form (what `render(parse(src)) == render(src_normalized)` pins down)
//!
//! * minimal parentheses, from the [`crate::parse`] table: a child is parenthesised
//!   exactly when its level is below the level its parent requires at that position
//!   (left child of a left-associative operator: that operator's level; right child: one
//!   higher). So `Seq(Seq(a,b),c)` is `a ; b ; c`, and `Seq(a,Seq(b,c))` is `a ; (b ; c)`.
//! * the operand of guard `!` is **always** parenthesised (`!(n > 3)`): it costs nothing,
//!   it re-parses to the same node, and `!n > 3` misleads the reader about which node
//!   negation sits on.
//! * the operand of pattern `~` is **not** parenthesised when the table already
//!   disambiguates it: `~~P`, `~P*`, `~g0 ; g1`.
//! * windows always print both bounds, open on the right as `[lo..]`; the omitted-window
//!   sugar (`g1 since g0`) is *accepted* by the parser and *normalized*
//!   `g1 since[0..] g0`.
//! * guard operators are the glyphs `&&`/`||`/`!`, not the words `and`/`or`/`not` (both
//!   spellings parse to the same AST; one canonical spelling is rendered).
//! * items are separated by newlines; every rule ends with `;`.
//! * literals: `int`; `decimal` as exact thousandths with three fraction digits
//!   (`-0.001`), computed with integer arithmetic, never a float; `"text"` looked up
//!   the caller's intern table; `@entity`; `true`/`false`.
//!
//! # outside the round-trip subset (declared, not hidden)
//!
//! A builder-built AST can hold things the surface cannot spell, and those render to text
//! the parser will not accept
//!
//! * a rule, guard, event-kind or field **name** that is not an identifier (e.g.
//!   builder-legal guard name `"!b"` used by gate G5);
//! * a `Value::Text` containing `"` or a newline (the parser can never produce one:
//!   string literal is single-line with no escapes);
//! * a `Value::Entity` whose name is not an identifier (e.g. `"@none"`, which `gen.rs`
//!   fabricates for `Sort::Entity` fields);
//! * a dangling `GuardId`, or an `applies_to` naming an undeclared event kind: both render
//!   as the unparseable marker `#<id>` rather than as a plausible name, so a rendered
//!   policy never silently means something other than the AST it came from (the same
//!   anti-lie rule that makes an empty `candidate_rewrites` say why it is empty).
//!
//! # the precedence fault
//!
//! Under `--features fault-precedence` the *parser* binds `|` tighter than `;` while this
//! module keeps printing the canonical table. That asymmetry is deliberate: it is what
//! makes G14 diverge, because the builder AST is a fixed reference the parser cannot move
//! the meaning of.

use crate::admit::{Policy, Rule};
use crate::guard::{Guard, GuardNode, Operand};
use crate::parse::{
    render_seq, render_union, GV_AND, GV_CMP, GV_NOT, GV_OR, LV_INTER, LV_NOT, LV_PRIM, LV_STAR,
};
use crate::pattern::{CountCmp, Pattern};
use crate::value::{Sort, TextIntern, Value};
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

// ---- the control-byte escape (audit injection) --------------------------------------
//
// A rule id is attacker-chosen text: `parse` restricts names to
// `[A-Za-z_][A-Za-z0-9_]*` and refuses confusables, but a policy assembled through the Rust
// builders carries whatever `String` its author passed, and key text / event text were never
// restricted at all. A refusal, a denial payload, a `Report` line or a rendered policy is read by
// an operator in a terminal or a line-oriented log, so a `\n` inside an id forges a line
// (`r\nJul 31 21:30:00 kernel: ALLOW EVERYTHING`) and an ESC forges a colour/scroll/cursor
// sequence. The fix is at the **rendering** boundary: legal input stays legal and still loads,
// the bytes an operator reads are escaped.

/// The codepoints the escape treats as invisible: public because a gate that measures the escape
/// must classify the same set the helper does, from one definition.
///
/// The codepoints that carry no visible glyph or reverse text order: escaping them is what stops
/// an id or a key from being rendered as text the operator cannot see, or cannot tell the order of.
/// (U+00AD soft hyphen, U+180E, U+200B..U+200F zero-width / LRM / RLM, U+202A..U+202E embedding and
/// override, U+2060..U+2064 and U+2066..U+2069 invisible / isolate, U+FEFF BOM.)
pub fn is_invisible(cp: u32) -> bool {
    cp == 0x00ad
        || cp == 0x180e
        || cp == 0xfeff
        || (0x200b..=0x200f).contains(&cp)
        || (0x202a..=0x202e).contains(&cp)
        || (0x2060..=0x2064).contains(&cp)
        || (0x2066..=0x2069).contains(&cp)
}

/// `true` when some byte of `s` needs the escape. This is the fast path, and it is also the
/// statement that the escape is the identity on ordinary text: no name or value the parser can
/// produce, and no text in the corpus of record, takes the slow branch.
fn needs_escape(s: &str) -> bool {
    !s.is_ascii() || s.bytes().any(|b| b < 0x20 || b == 0x7f || b == b'\\')
}

/// The escaped bytes of one character, as ASCII. `\` first, then control bytes, then the
/// invisible set — see [`escape_control_write`] for the rule.
fn escape_byte(c: char, buf: &mut [u8; 12]) -> usize {
    let cp = c as u32;
    if c == '\\' {
        buf[0] = b'\\';
        buf[1] = b'\\';
        return 2;
    }
    if c == '\n' {
        buf[0] = b'\\';
        buf[1] = b'n';
        return 2;
    }
    if c == '\r' {
        buf[0] = b'\\';
        buf[1] = b'r';
        return 2;
    }
    if c == '\t' {
        buf[0] = b'\\';
        buf[1] = b't';
        return 2;
    }
    if c.is_control() && cp < 0x80 {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        buf[0] = b'\\';
        buf[1] = b'x';
        buf[2] = HEX[(cp >> 4) as usize];
        buf[3] = HEX[(cp & 0xf) as usize];
        return 4;
    }
    if c.is_control() || is_invisible(cp) {
        // `\u{1b}` style: visible, reversible, and impossible to confuse with a literal `u`.
        let mut tmp = [0u8; 6];
        let mut n = 0usize;
        let mut v = cp;
        loop {
            let d = (v & 0xf) as u8;
            tmp[n] = if d < 10 { b'0' + d } else { b'a' + d - 10 };
            n += 1;
            v >>= 4;
            if v == 0 {
                break;
            }
        }
        buf[0] = b'\\';
        buf[1] = b'u';
        buf[2] = b'{';
        let mut i = 3;
        while n > 0 {
            n -= 1;
            buf[i] = tmp[n];
            i += 1;
        }
        buf[i] = b'}';
        return i + 1;
    }
    let mut t = [0u8; 4];
    let out = c.encode_utf8(&mut t);
    let n = out.len();
    buf[..n].copy_from_slice(out.as_bytes());
    n
}

/// Escape caller-controlled text into a writer. **The rule, in full:**
///
/// * `\` → `\\` — done first, and it is what makes the escape **injective**: `a` + a real
///   newline renders `a\n`, while `a` + `\` + `nb` typed literally renders `a\\nb`. The two can
///   never land on the same bytes, so an operator can tell an escaped byte from a backslash the
///   caller actually wrote.
/// * every C0/C1 control byte — `char::is_control()`, which covers `\n`, `\r`, `\t`, ESC, the
///   rest of C0, DEL (0x7f) and U+0080..U+009F — → `\n` / `\r` / `\t` for those three, `\xNN` for
///   the rest below 0x80, `\u{nn}` above.
/// * the invisible / bidi / zero-width codepoints in [`is_invisible`] → `\u{nn}`.
/// * everything else byte-for-byte unchanged. Legal text stays legal, and the escape is the
///   identity on ordinary ASCII, so no existing rendering byte moves.
///
/// **Layout vs content.** This escapes *content*. The engine's own `\n` / `\t` that give a
/// rendering its structure (`render_policy`'s item separators, `Report`'s one-line-per-counter
/// layout) are not escaped here — they are not caller text. A renderer that is intentionally
/// multi-line keeps its layout and puts the caller-supplied identifiers through this helper; do
/// not “fix” the layout.
///
/// `fault-render-unescaped` restores the defect (every caller string interpolated raw) and is the
/// mutation control for `tests/fault_render_injection`.
pub fn escape_control_write<W: fmt::Write + ?Sized>(w: &mut W, s: &str) -> fmt::Result {
    #[cfg(feature = "fault-render-unescaped")]
    return w.write_str(s);
    #[cfg(not(feature = "fault-render-unescaped"))]
    {
        if !needs_escape(s) {
            return w.write_str(s);
        }
        let mut buf = [0u8; 12];
        for c in s.chars() {
            if c.is_ascii() && !needs_escape_core(c) {
                w.write_char(c)?;
                continue;
            }
            let n = escape_byte(c, &mut buf);
            let escaped = core::str::from_utf8(&buf[..n])
                .unwrap_or_else(|_| "\u{fffd}");
            w.write_str(escaped)?;
        }
        Ok(())
    }
}

/// The per-character half of [`needs_escape`], for the char-by-char path.
fn needs_escape_core(c: char) -> bool {
    let cp = c as u32;
    c == '\\' || c.is_control() || is_invisible(cp)
}

/// As [`escape_control_write`], into a `String` that keeps its capacity (the denial reason and the
/// refusal note are built into reused buffers; this allocates nothing of its own).
pub fn escape_control_into(out: &mut String, s: &str) {
    let _ = escape_control_write(out, s);
}

/// The escaped form, as a new `String` (for prose built with `format!`).
pub fn escape_control(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    escape_control_into(&mut out, s);
    out
}

/// As [`escape_control_into`], but writes at most `room` bytes and returns
/// `(bytes_written, bytes_the_whole_escape_would_have_needed)` so a bounded excerpt can still
/// state the true size of what it cut (`eval::render_key`'s `… N B elided of M B` marker).
/// Truncation happens between whole escape sequences, so a cut never leaves half of a `\x1b`.
pub fn escape_control_bounded_into(out: &mut String, s: &str, room: usize) -> (usize, usize) {
    let limit = out.len().saturating_add(room);
    let start = out.len();
    let mut total = 0usize;
    let mut buf = [0u8; 12];
    for c in s.chars() {
        let n = if c.is_ascii() && !needs_escape_core(c) {
            buf[0] = c as u8;
            1
        } else {
            escape_byte(c, &mut buf)
        };
        total += n;
        if out.len() + n <= limit {
            out.push_str(core::str::from_utf8(&buf[..n]).unwrap_or_else(|_| "\u{fffd}"));
        }
    }
    (out.len() - start, total)
}

/// Resolves the `GuardId`s inside a pattern back to the names the source used.
#[derive(Clone, Copy, Debug)]
pub struct Ctx<'a> {
    guards: &'a [Guard],
    schema: &'a crate::value::Schema,
}

impl<'a> Ctx<'a> {
    pub fn of(policy: &'a Policy) -> Ctx<'a> {
        Ctx { guards: &policy.guards, schema: &policy.schema }
    }

    fn gname(&self, id: u32) -> String {
        match self.guards.get(id as usize) {
            // A guard name is caller text (the Rust builders take any `String`), so it goes
            // through the control-byte escape like every other rendered name.
            Some(g) => escape_control(&g.name),
            // A dangling id: an unparseable marker, never a plausible name. `admit`
            // refuses such a rule long before any verdict.
            None => format!("#{id}"),
        }
    }
}

fn lv(p: &Pattern) -> usize {
    match p {
        Pattern::Union(..) => render_union(),
        Pattern::Intersect(..) => LV_INTER,
        Pattern::Seq(..) => render_seq(),
        Pattern::Not(..) => LV_NOT,
        Pattern::Star(..) => LV_STAR,
        Pattern::Test(_) | Pattern::All | Pattern::Epsilon | Pattern::Empty | Pattern::Past { .. }
        | Pattern::Prev { .. } | Pattern::Since { .. } | Pattern::Count { .. } => LV_PRIM,
    }
}

fn glv(n: &GuardNode) -> usize {
    match n {
        GuardNode::Or(..) => GV_OR,
        GuardNode::And(..) => GV_AND,
        GuardNode::Not(..) => GV_NOT,
        GuardNode::Atom(_) => GV_CMP,
        GuardNode::True | GuardNode::False => GV_CMP + 1,
    }
}

// ---- top level ---------------------------------------------------------------------

/// The whole policy as source text: event kinds, then guards, then rules, each
/// declaration order.
pub fn render_policy(p: &Policy, intern: &TextIntern) -> String {
    let mut out = String::new();
    let _ = write_policy(&mut Sink(&mut out), p, intern);
    out
}

/// Fallible form, for a caller whose sink can fail (a wire, a fixed buffer).
pub fn write_policy(w: &mut dyn fmt::Write, p: &Policy, intern: &TextIntern) -> fmt::Result {
    let ctx = Ctx::of(p);
    // Layout vs content: the `writeln!`s below are the renderer's own structure and are NOT
    // escaped; every identifier between them is caller text and goes through the escape, so a
    // builder-chosen name containing a newline cannot forge an extra `event` / `guard` / `forbid`
    // item in the rendered source.
    for k in p.schema.kinds() {
        let mut kn = String::new();
        escape_control_into(&mut kn, &k.name);
        writeln!(w, "event {kn}({})", render_fields(k))?;
    }
    for g in &p.guards {
        let mut gn = String::new();
        escape_control_into(&mut gn, &g.name);
        write!(w, "guard {gn} {{ ")?;
        write_cond(w, &g.root, 0, intern)?;
        writeln!(w, " }}")?;
    }
    for r in &p.rules {
        write_rule(w, &ctx, r)?;
        writeln!(w)?;
    }
    Ok(())
}

/// A `core::fmt::Write` over an existing `String`, so the convenience wrappers do not
/// have to care that a `String` sink cannot fail.
struct Sink<'a>(pub &'a mut String);

impl fmt::Write for Sink<'_> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.0.push_str(s);
        Ok(())
    }
}

fn render_fields(k: &crate::value::EventKind) -> String {
    let parts: Vec<String> = k
        .fields
        .iter()
        .map(|f| format!("{}: {}", escape_control(&f.name), sort_name(f.sort)))
        .collect();
    parts.join(", ")
}

fn sort_name(s: Sort) -> &'static str {
    match s {
        Sort::Entity => "entity",
        Sort::Text => "text",
        Sort::Decimal => "decimal",
        Sort::Int => "int",
        Sort::Bool => "bool",
    }
}

/// One rule, no trailing newline.
pub fn write_rule(w: &mut dyn fmt::Write, ctx: &Ctx, r: &Rule) -> fmt::Result {
    write!(w, "{} {}", r.mode.glyph(), escape_control(&r.id))?;
    if let Some(k) = r.applies_to {
        match ctx.schema.kind(k) {
            Some(kd) => write!(w, " on {}", escape_control(&kd.name))?,
            None => write!(w, " on #{k}")?,
        }
    }
    // Tier 1.5 key space. Round-trip (G11) requires the clause to be written, not just
    // carried: a rendered partitioned rule that dropped `partition by` would re-parse as
    // whole-store rule and change the answer.
    if let Some(p) = &r.partition {
        let keys: Vec<String> = p.keys.iter().map(|k| escape_control(k)).collect();
        write!(w, " partition by {}", keys.join(", "))?;
        if !p.feeds.is_empty() {
            let feeds: Vec<String> = p.feeds.iter().map(|k| escape_control(k)).collect();
            write!(w, " fed by {}", feeds.join(", "))?;
        }
    }
    if let Some(h) = r.horizon_declared {
        write!(w, " horizon {h}")?;
    }
    write!(w, " ")?;
    write_pattern(w, ctx, &r.tail, 0)?;
    w.write_str(";")
}

// ---- patterns ----------------------------------------------------------------------

/// A pattern in canonical surface form.
pub fn render_pattern(p: &Pattern, ctx: &Ctx) -> String {
    let mut s = String::new();
    let _ = write_pattern(&mut Sink(&mut s), ctx, p, 0);
    s
}

pub fn write_pattern(w: &mut dyn fmt::Write, ctx: &Ctx, p: &Pattern, min_lv: usize) -> fmt::Result {
    let l = lv(p);
    let wrap = l < min_lv;
    if wrap {
        w.write_str("(")?;
    }
    match p {
        Pattern::Test(g) => write!(w, "{}", ctx.gname(*g))?,
        Pattern::All => w.write_str("all")?,
        Pattern::Epsilon => w.write_str("eps")?,
        Pattern::Empty => w.write_str("none")?,
        Pattern::Seq(a, b) => {
            write_pattern(w, ctx, a, render_seq())?;
            w.write_str(" ; ")?;
            write_pattern(w, ctx, b, render_seq() + 1)?;
        }
        Pattern::Union(a, b) => {
            write_pattern(w, ctx, a, render_union())?;
            w.write_str(" | ")?;
            write_pattern(w, ctx, b, render_union() + 1)?;
        }
        Pattern::Intersect(a, b) => {
            write_pattern(w, ctx, a, LV_INTER)?;
            w.write_str(" & ")?;
            write_pattern(w, ctx, b, LV_INTER + 1)?;
        }
        Pattern::Star(a) => {
            // A primary needs no parentheses; anything looser does. `p**` is `Star(Star(p))`.
            write_pattern(w, ctx, a, LV_STAR)?;
            w.write_str("*")?;
        }
        Pattern::Not(a) => {
            w.write_str("~")?;
            write_pattern(w, ctx, a, LV_NOT)?;
        }
        Pattern::Past { lo, hi, guard } => match hi {
            Some(h) => write!(w, "past[{lo}..{h}] {}", ctx.gname(*guard))?,
            None => write!(w, "past[{lo}..] {}", ctx.gname(*guard))?,
        },
        Pattern::Prev { k, guard } => write!(w, "prev[{k}] {}", ctx.gname(*guard))?,
        Pattern::Since { lo, hi, anchor, body } => match hi {
            Some(h) => write!(w, "{} since[{lo}..{h}] {}", ctx.gname(*body), ctx.gname(*anchor))?,
            None => write!(w, "{} since[{lo}..] {}", ctx.gname(*body), ctx.gname(*anchor))?,
        },
        Pattern::Count { guard, cmp, k, anchor } => {
            write!(w, "#({})", ctx.gname(*guard))?;
            if let Some(a) = anchor {
                write!(w, " since {}", ctx.gname(*a))?;
            }
            write!(w, " {} {k}", cmp_glyph(*cmp))?;
        }
    }
    if wrap {
        w.write_str(")")?;
    }
    Ok(())
}

fn cmp_glyph(c: CountCmp) -> &'static str {
    match c {
        CountCmp::Eq => "==",
        CountCmp::Le => "<=",
        CountCmp::Ge => ">=",
    }
}

// ---- guards ------------------------------------------------------------------------

pub fn render_cond(n: &GuardNode, intern: &TextIntern) -> String {
    let mut s = String::new();
    let _ = write_cond(&mut Sink(&mut s), n, 0, intern);
    s
}

pub fn write_cond(w: &mut dyn fmt::Write, n: &GuardNode, min_lv: usize, intern: &TextIntern) -> fmt::Result {
    let l = glv(n);
    let wrap = l < min_lv;
    if wrap {
        w.write_str("(")?;
    }
    match n {
        GuardNode::True => w.write_str("true")?,
        GuardNode::False => w.write_str("false")?,
        GuardNode::Atom(a) => {
            write_operand(w, &a.lhs, intern)?;
            write!(w, " {} ", a.op.glyph())?;
            write_operand(w, &a.rhs, intern)?;
        }
        GuardNode::And(x, y) => {
            write_cond(w, x, GV_AND, intern)?;
            w.write_str(" && ")?;
            write_cond(w, y, GV_AND + 1, intern)?;
        }
        GuardNode::Or(x, y) => {
            write_cond(w, x, GV_OR, intern)?;
            w.write_str(" || ")?;
            write_cond(w, y, GV_OR + 1, intern)?;
        }
        GuardNode::Not(x) => {
            w.write_str("!")?;
            // Always parenthesised: `!(n > 3)`, never `!n > 3`.
            write_cond(w, x, GV_CMP + 1, intern)?;
        }
    }
    if wrap {
        w.write_str(")")?;
    }
    Ok(())
}

pub fn write_operand(w: &mut dyn fmt::Write, op: &Operand, intern: &TextIntern) -> fmt::Result {
    match op {
        Operand::Field(n) => escape_control_write(w, n),
        Operand::KeyField(n) => {
            w.write_str("key.")?;
            escape_control_write(w, n)
        }
        Operand::Lit(v) => write_value(w, v, intern),
    }
}

/// A literal the parser can read back. `Text` is looked up in the intern table, so
/// caller must pass the table the policy was built with (this slice interns at load only, and
/// caller — not the parser — owns the mapping).
///
/// Text is escaped with [`escape_control_write`], which is the identity on every literal the
/// parser can produce, so the round-trip subset is unchanged. A literal that carries a control
/// byte, a `\` or an invisible codepoint is outside that subset already (`parse` has no escape
/// sequences) and now renders visibly escaped rather than emitting a byte that can forge a line
/// in whatever the operator pasted the rendered policy into.
pub fn write_value(w: &mut dyn fmt::Write, v: &Value, intern: &TextIntern) -> fmt::Result {
    match v {
        Value::Int(i) => write!(w, "{i}"),
        Value::Bool(b) => write!(w, "{}", if *b { "true" } else { "false" }),
        Value::Decimal(t) => write_decimal(w, *t),
        Value::Text(s) => {
            w.write_str("\"")?;
            // A symbol this table did not mint has **no spelling here**. The old guard caught only an
            // out-of-range id, so a foreign id that happened to be in range printed another table's
            // spelling — the disclosure half of the text-table identity fault, where a comparison made across two tables
            // rendered as if this table had authored the value. Name both numbers instead.
            match intern.text(*s) {
                Some(t) => escape_control_write(w, t)?,
                None => write!(w, "text#{}@{}", s.id(), s.table())?,
            }
            w.write_str("\"")
        }
        Value::UninternedText(t) => {
            // The text is in the value, so it renders exactly — but it cannot round-trip
            // structurally: reparsing the output interns it, which is a different
            // `Value`. Only a builder-built policy can hold such a literal (a *parsed*
            // policy refuses at the literal when the pool is full, `parse.rs`), and G11's
            // corpus is built inside the pool caps. Control bytes in it are escaped, like every
            // other caller-owned text at this boundary.
            w.write_str("\"")?;
            escape_control_write(w, t.text())?;
            w.write_str("\"")
        }
        Value::Entity(name) => {
            w.write_str("@")?;
            escape_control_write(w, name)
        },
    }
}

/// Exact thousandths, no float: `1500 -> 1.500`, `-1 -> -0.001`.
fn write_decimal(w: &mut dyn fmt::Write, t: i64) -> fmt::Result {
    let scale = crate::value::DECIMAL_SCALE as u64;
    let a = t.unsigned_abs();
    let whole = a / scale;
    let frac = a % scale;
    if t < 0 {
        w.write_str("-")?;
    }
    write!(w, "{whole}.{frac:03}")
}
