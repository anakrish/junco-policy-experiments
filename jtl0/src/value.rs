// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Typed scalars, event kinds, and the policy schema.
//!
//! Design anchors: / <= 8, ordering legal only on
//! declared numeric / bounded sorts)
//! resolvability side condition: an atom whose field is not declared on the event
//! kind it is evaluated against is a **load error**, never a silently-false atom).
//!
//! # The interning ruling (/ )
//!
//! **Authority is the value; interning is a cache.** An event's value is whatever
//! event carries — a committed event in a `Store` is the authority and must stay exact.
//! A `Symbol` is only a speed device: it lets a guard compare two texts by `u32` instead
//! of by content. Because the pool is a cache, *emptying or refusing it may not change
//! verdict*, and that is not asserted here as a hope — gate **G27**
//! (`tests/g27_verdict_invariance.rs`) runs the same corpus under three cap settings
//! (1 / default / huge) and requires byte-identical verdicts, with the cost of the slow
//! path measured rather than hidden (`intern_bypasses`, and the `ns`/`allocs` per decision
//! published by `examples/intern_growth_churn.rs`).
//!
//! The ruling, and the three rules that follow from it
//!
//! 1. **The pool is bounded and the bound is published at load**: `Caps::max_intern_entries`
//!    and `Caps::max_intern_bytes`, carried into the table by [`TextIntern::with_caps`],
//!    reported by `Report:{intern_entries, intern_bytes, intern_evictions,
//!    intern_bypasses}`. Without the caps the pool was uncapped, uncounted, and `intern`
//!    could not fail — the defect gate G26 pins the fix against.
//! 2. **A value the pool cannot admit keeps its text** ([`UninternedText`]). It is still
//!    exact: it renders, it compares by content against other un-interned values, and it is
//!    never treated as absent. Comparison against a `Symbol` is `false`, and that is *sound*
//!    only because of how the value was built: `TextIntern` mints an un-interned value only
//!    after proving the text is not in the pool, and **the pool never evicts, so once it has
//!    bypassed it never mints again** ([`TextIntern::is_closed`]). No `Symbol` with that
//!    text exists now or can exist later. Silent identity reuse, a truncated comparison,
//!    or an un-interned value read as "absent" are the three wrong answers this rules out
//!    the last one is the `KeyRefScope` under-deny class gate G24 already refuses.
//! 3. **An un-interned value may be compared and retained, but never used as a key
//!    identity.** Key identity in `partition` *is* interned identity (`partition::key_cmp`
//!    compares `Symbol` ids, and feed-tuple routing compares them), so a bypassed value may
//!    not become a key coordinate (a partitioned `decide` refuses with
//!    `UncertifiedWhy::ValueNotInterned`, warm and cold) and may not feed a carrier (
//!    table goes sticky at commit and counts it: `intern_refused_feeds`). A `Store` may hold
//!    one: comparisons there are content-exact, because the bypass proves no symbol for that
//!    spelling exists and the closed pool guarantees none can appear later. Those refusals
//!    are refusals, never degraded answers — the `KeyRefScope` under-deny class gate G24
//!    already refuses is exactly what a silent substitute would have been.
//! 4. **A pool's token is its identity, and a pool that cannot mint one may never mint at all**
//!    (findings #18 and #26, class D1). Every `Symbol` carries the token of the pool that minted
//!    it, tokens come from exactly one place ([`mint_table_token`]), and **a clone of a pool is a
//!    new table** with its own token and its own numbering ([`TextIntern::clone`]) — two pools
//!    holding one token would be the cross-table alias reproduced by `#[derive(Clone)]`. When the
//!    process runs out of tokens the constructor refuses to invent one: the pool is born closed
//!    and takes the bypass path of rule 2 instead of sharing a live pool's identity.
//!
//! Why there is no eviction policy: an `intern`ed `Symbol` escapes into `Value`s the caller
//! keeps, and nothing here can prove one is unreachable. Freeing the text of a symbol that
//! is still referenced orphans it, and an orphaned symbol compared against a bypassed value
//! is a wrong answer. So the pool is bounded and append-only: retention is `min(entries,
//! bytes)`-bounded and `Report:intern_evictions` stays 0 by construction, published so
//! that any future eviction policy has to make that number move (see the ruling
//! ).

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use core::fmt;

/// Fixed-point scale for `Decimal`. Values are stored as thousandths so that
/// comparison and equality are exact integer operations (no float in the kernel).
pub const DECIMAL_SCALE: i64 = 1_000;

/// Maximum number of fields an event kind may declare.
pub const MAX_FIELDS_PER_KIND: usize = 8;

/// An interned text constant. Only produced by [`TextIntern`]; comparison is by **(id, table)**.
///
/// **Two numbers, not one (class D1 — identity).** An id is unique only *inside* the
/// pool that minted it: every `TextIntern` numbers from 0, so two pools mint the same ids for
/// different spellings. And text identity is not a detail — it is what every comparison in the
/// engine consumes: `Value`'s `Eq` (which is what `guard::apply_cmp` runs for a `==` / `!=` atom),
/// `partition::key_cmp` (key identity, feed routing, carrier lookup), and every denial payload. A
/// bare id therefore silently re-keys a policy: the `symbolalias` probe — rule `who == "bob"`,
/// a trace of `alice` only, policy literals minted in pool P2 and event values in pool P1 — returned
/// **`Deny`** with a witness, and the `partitioned by: who` variant read its "4 matches" out of
/// another subject's carrier state. Nothing noticed, because id 0 did equal id 0.
///
/// The fields are **private** on purpose: a public id would leave the finding open, since a caller
/// can write `Symbol { id: 0, table: 0 }` and reproduce the bug verbatim (the finding lists
/// hand-built `Symbol(n)` as a live path, which is why no `Symbol::foreign` exists here either).
/// [`TextIntern`] is the only constructor — D1: "a newtype with private fields, constructed only by
/// its owner, carrying the owner's token".
///
/// The token is a **process-local** identity, and that is sufficient: symbols are never serialized
/// (a rendered policy carries the *spelling*, and [`TextIntern::text`] is the only way to recover
/// one), so the token only has to distinguish the tables that are alive at the same time.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Symbol {
    id: u32,
    table: u32,
}

impl Symbol {
    /// The pool's own constructor. Deliberately **not** `pub`, not `pub(crate)`, and not offered
    /// under a "make a foreign symbol" name: the whole point of the token is that nothing outside
    /// `TextIntern` can pair an id with a table it does not own.
    fn new(id: u32, table: u32) -> Symbol {
        Symbol { id, table }
    }

    /// The number this pool minted for the spelling. Only meaningful together with [`Self::table`].
    pub const fn id(&self) -> u32 {
        self.id
    }

    /// Which pool minted it. `0` is never a pool (`NO_TABLE`).
    pub const fn table(&self) -> u32 {
        self.table
    }
}

/// "No text table has been seen here yet." Pool tokens start above it.
pub const NO_TABLE: u32 = 0;

/// The highest pool token this crate will hand out. The counter parks one above it
/// ([`TOKENS_SPENT`]) and is never advanced past that, so "this process has no token left" is a
/// state the allocator can see instead of a wrap that silently reuses a live pool's token.
pub const MAX_TEXT_TABLE_TOKEN: u32 = u32::MAX - 1;

/// The parked state of [`NEXT_TEXT_TABLE`]: every token up to [`MAX_TEXT_TABLE_TOKEN`] has been
/// handed out. Never a pool's token, and above every token that ever was one.
const TOKENS_SPENT: u32 = u32::MAX;

/// Process-global source of pool tokens. `core::sync::atomic` is `no_std`, so the kernel can mint a
/// token without a heap or an allocator; the value is an identity, not a measurement, so it is never
/// published as a number an operator compares against a cap.
static NEXT_TEXT_TABLE: core::sync::atomic::AtomicU32 = core::sync::atomic::AtomicU32::new(1);

/// Hand out the next pool token, or `None` when this process has run out of them.
///
/// Previously this was `fetch_add(1)` plus "if the value came back 0, use 1 instead", which
/// is the same token-sharing lie one counter over: after 2^32 pools it hands a **live** pool's token to a
/// new one, and the two tables alias on ids again — with the difference that the collision is now
/// 4 billion pools apart, i.e. unreachable by any test and therefore exactly the kind of claim that
/// must not rest on a wrap. So exhaustion is a refusal at the source: `None` means "this pool may
/// never mint", and [`TextIntern`] honours it by being born closed (every text it is asked about
/// takes the bypass path, which the pool caps already exercise and gates G26 / G27 already pin).
fn mint_table_token() -> Option<u32> {
    use core::sync::atomic::Ordering::Relaxed;
    // The mutation control restores the allocator as it was: `fetch_add` forever, with a special
    // case for the value that wrapped to 0. After 2^32 pools that hands a live pool's token to a new
    // one, which is the token-sharing fault one counter over. Gate: the boundary arm in `mod tests` below.
    #[cfg(feature = "fault-text-table-token-wrapping")]
    return Some({
        let raw = NEXT_TEXT_TABLE.fetch_add(1, Relaxed);
        if raw == NO_TABLE {
            1
        } else {
            raw
        }
    });
    #[cfg(not(feature = "fault-text-table-token-wrapping"))]
    {
        let mut cur = NEXT_TEXT_TABLE.load(Relaxed);
        loop {
            let next = match cur {
                TOKENS_SPENT => return None,
                MAX_TEXT_TABLE_TOKEN => TOKENS_SPENT,
                _ => cur + 1,
            };
            // `compare_exchange` rather than `fetch_update`, which this toolchain deprecates in favour
            // of `try_update`: the loop is the same CAS, and it does not pin the crate to the rename.
            match NEXT_TEXT_TABLE.compare_exchange_weak(cur, next, Relaxed, Relaxed) {
                Ok(_prev) => return Some(cur),
                Err(actual) => cur = actual,
            }
        }
    }
}

/// The table-blind equality the mutation control `fault-symbol-table-ignored` restores: text
/// compared by id alone, which is the cross-table alias exactly as measured — two pools aliasing on id 0.
/// Named for what it is wrong about, so it cannot be reached by accident.
#[cfg(feature = "fault-symbol-table-ignored")]
pub(crate) fn text_eq_blind(lhs: &Value, rhs: &Value) -> bool {
    match (lhs, rhs) {
        (Value::Text(a), Value::Text(b)) => a.id == b.id,
        _ => lhs == rhs,
    }
}

/// Declared scalar sorts. `Text` is the interned sort; `Entity` is opaque identity.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Sort {
    Entity,
    Text,
    Decimal,
    Int,
    Bool,
}

impl Sort {
    /// Ordering (`< <= > >=`) is legal only on the declared numeric sorts.
    /// Everything else is a load error, not a runtime fallback (
    /// "ordering legal only on `bounded` sorts").
    pub fn orderable(&self) -> bool {
        matches!(self, Sort::Decimal | Sort::Int)
    }
}

/// Text the bounded intern pool would not admit: the exact string travels with
/// the value. Field-private on purpose — [`TextIntern::candidate`] is the only way to make
/// one, because the *soundness* of comparing it against a `Symbol` depends on the check
/// that pool does (the text is not in the pool, and the pool will never mint again).
/// Fabricating one from an arbitrary `String` would reintroduce the under-deny class.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct UninternedText {
    text: String,
}

impl UninternedText {
    pub fn text(&self) -> &str {
        &self.text
    }
    /// Bytes this value holds by itself (the `String` header plus its payload).
    pub fn bytes(&self) -> usize {
        self.text.len() + 24
    }
}

/// A typed scalar value. Well-typedness (literal sort == field sort) is enforced at
/// load by `admit`; `Store::append` additionally checks every event against its
/// declared kind so an unresolved field reference is unrepresentable at runtime.
///
/// `Eq` is derived, and the derived cross-variant answer for text — `Text(sym)` is never
/// equal to `UninternedText(t)` — is the *exact* answer, not an approximation, for
/// reason stated on [`UninternedText`] and in this module's ruling. Two text values of
/// same spelling always take the same variant within one run: the pool canonicalizes while
/// it has room, and closes at its first bypass.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Value {
    Entity(String),
    Text(Symbol),
    UninternedText(UninternedText),
    Decimal(i64),
    Int(i64),
    Bool(bool),
}

impl Value {
    pub fn sort(&self) -> Sort {
        match self {
            Value::Entity(_) => Sort::Entity,
            Value::Text(_) | Value::UninternedText(_) => Sort::Text,
            Value::Decimal(_) => Sort::Decimal,
            Value::Int(_) => Sort::Int,
            Value::Bool(_) => Sort::Bool,
        }
    }

    pub fn decimal(thousandths: i64) -> Value {
        Value::Decimal(thousandths)
    }

    /// Convenience: build a decimal from a whole number (`Value::dec(3)` == 3.000).
    pub fn dec(whole: i64) -> Value {
        Value::Decimal(whole * DECIMAL_SCALE)
    }

    /// Total order over values *of the same sort*. Callers must have checked
    /// `Sort::orderable` at load; cross-sort comparison returns `None`.
    pub fn partial_cmp_same(&self, other: &Value) -> Option<core::cmp::Ordering> {
        match (self, other) {
            (Value::Decimal(a), Value::Decimal(b)) | (Value::Int(a), Value::Int(b)) => {
                Some(a.cmp(b))
            }
            _ => None,
        }
    }

    /// The value as text, for a caller that has the table. Every part of this rendering that came
    /// from a caller (an entity name, an interned or bypassed text) goes through
    /// [`crate::render::escape_control`], because this is a rendering boundary and the text ends up
    /// in front of an operator (audit injection).
    pub fn render(&self, intern: &TextIntern) -> String {
        match self {
            Value::Entity(s) => format!("@{}", crate::render::escape_control(s)),
            // A symbol from another pool has no spelling in *this* table, and printing the spelling
            // this table happens to hold at that id would be a statement about an identity this pool
            // never minted (that is precisely how the false `Deny` read as a real one).
            // So the honest rendering names both numbers.
            Value::Text(s) => match intern.text(*s) {
                Some(t) => crate::render::escape_control(t),
                None => format!("text#{}@{}", s.id(), s.table()),
            },
            Value::UninternedText(t) => crate::render::escape_control(t.text()),
            Value::Decimal(v) => format!("{:.3}", *v as f64 / DECIMAL_SCALE as f64),
            Value::Int(v) => v.to_string(),
            Value::Bool(b) => b.to_string(),
        }
    }
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use crate::render::escape_control_write;
        match self {
            Value::Entity(s) => {
                f.write_str("@")?;
                escape_control_write(f, s)
            }
            Value::Text(s) => write!(f, "text#{}", s.id()),
            // No id to name, so the value is shown as what it is — escaped, because it is caller
            // text reaching an operator (`render_event_into`, refusal notes). `Symbol` ids are
            // pool's business; a bypassed value has none, and printing a fake one would
            // make a refusal payload claim an identity the engine never minted.
            Value::UninternedText(t) => escape_control_write(f, t.text()),
            Value::Decimal(v) => write!(f, "{}/1000", v),
            Value::Int(v) => write!(f, "{v}"),
            Value::Bool(b) => write!(f, "{b}"),
        }
    }
}

/// Default `Caps::max_intern_entries`: one interned candidate per retained store position
/// at the default horizon (`Caps::max_horizon = 4096`), and comfortably above the most text
/// literals a policy can carry under the published load caps (`MAX_RULES` 128 ×
/// `max_guard_atoms_per_rule` 8 × 2 operands = 2 048). Published in the load report like
/// every other cap, and justified again.
pub const DEFAULT_MAX_INTERN_ENTRIES: usize = 4096;

/// Default `Caps::max_intern_bytes`: **1 MiB**, the number gate G26's red arm already
/// published as "what a bounded table would have to stay under", and ~2×
/// `Caps::max_state_bytes_total` (128 KiB) — a candidate cache may not outgrow the state
/// the policy itself is allowed to hold by more than a factor of two. Charges **both**
/// copies of every interned string plus the container overhead ([`interned_entry_bytes`]),
/// because the table really does hold both.
pub const DEFAULT_MAX_INTERN_BYTES: usize = 1_048_576;

/// Bytes one interned entry holds: two `String` copies (`table` + `index`, 24 B header +
/// payload each), one 24 B `Vec` slot, and ~16 B of amortized `BTreeMap` node.
pub const fn interned_entry_bytes(text_len: usize) -> usize {
    2 * (text_len + 24) + 24 + 16
}

/// The candidate-value intern pool: a **bounded cache** from text to a comparison id, not
/// the store of values (see this module's ruling). Bounded by `max_entries` / `max_bytes`
/// which come from `Caps`, so the bound is declared at load — and append-only, so an id
/// minted once stays the id for that text for the life of the table.
///
/// **A clone is a new table.** The token *is* the table's identity, so a pool that
/// goes on minting ids on its own after a clone is by definition a different table and has to carry
/// a different token — see [`TextIntern::clone`], which is a hand-written `Clone` for exactly that
/// reason. Consequences, stated because they are the API:
///
/// * a clone inherits the **cap configuration** and nothing else: it numbers from 0 with a fresh
///   token, so a spelling both pools hold has two identities, one per table;
/// * a `Symbol` never compares equal to one from another pool, the original or a clone, and
///   [`TextIntern::text`] answers `None` for both directions — the original's symbols do not resolve
///   in its clone and the clone's do not resolve in the original;
/// * everything minted **before** a clone stays valid in the pool that minted it: cloning mints one
///   token and disturbs nothing else, which is what makes this a fix rather than a break;
/// * sharing one table across two call sites is therefore not a `Clone` question at all: it is
///   passing `&mut TextIntern` to both (the parser and the Rust builders already do —
///   `parse_policy(src, &mut intern)`), and minting requires that exclusive borrow. Nothing in
///   `src/`, `examples/` or `tests/` moves a `TextIntern` between threads (checked by grep for
///   `thread::` / `spawn` / `Arc<` / `Mutex<` over the pool type: the only threads in this repo are
///   the test harness's own measurement windows), so there is no shared-pool path here to defend, as
///   opposed to a *copy* of a pool, which is what #26 was and is now closed by construction.
#[derive(Debug)]
pub struct TextIntern {
    table: Vec<String>,
    /// **Which pool this is.** Minted by [`mint_table_token`] at construction and carried into every
    /// [`Symbol`] this pool mints, so a symbol can be traced back to the table that gave it that id.
    /// A clone mints its own: two pools holding two tokens is two tables, which is the whole of
    /// the fix. `NO_TABLE` here means the token counter was exhausted at construction, and a
    /// pool holding it never mints ([`TextIntern::is_token_exhausted`]).
    table_id: u32,
    /// `BTreeMap`, not `HashMap`: the kernel is `no_std` (gate G8), and a `BTreeMap`
    /// makes interning order deterministic, which is what keeps the corpus reproducible.
    index: BTreeMap<String, u32>,
    /// Held bytes, maintained incrementally; the quantity `max_bytes` bounds
    /// `Report::intern_bytes` publishes.
    held_bytes: usize,
    max_entries: usize,
    max_bytes: usize,
    /// Set at the first bypass. After it, the pool mints nothing — that is what makes
    /// `Value::UninternedText`'s cross-variant inequality exact.
    closed: bool,
    bypasses: u64,
    /// Always 0 under this ruling (no eviction is possible without orphaning a symbol).
    /// Published so that any future eviction policy cannot land uncounted.
    evictions: u64,
    /// Set when [`mint_table_token`] had no token left, which closes the pool at birth: it may not
    /// mint, because it has no identity to mint with. Readable through
    /// [`TextIntern::is_token_exhausted`] and visible in the published numbers as
    /// `intern_entries == 0` with every text bypassed.
    token_exhausted: bool,
}

impl Clone for TextIntern {
    /// **A clone is a new table, not a copy of this one.** It takes the caps from `self` and mints
    /// its own token, so the two pools can never claim the same `(id, table)`.
    ///
    /// That is deliberately not the structural copy `Clone` usually means, and the reason is
    /// history: this type used to `#[derive(Clone)]`, which kept `table_id` while each copy went
    /// on numbering ids on its own. Two pools then held one token, so `a.intern("alice")` and
    /// `b.intern("bob")` both returned `Symbol { id: 1, table: T }`, they compared equal, a policy
    /// parsed into the clone ran against values interned in the original, and the engine answered
    /// `Deny` for a literal that never matched — #18 reproduced by a `Clone`, through the reload path
    /// the finding names (clone the store's pool, parse the new policy into the clone while ingest
    /// keeps interning into the original). Keeping the token while copying the entries would keep
    /// that reachable; dropping `Clone` (option (a)) is a breaking API change that buys nothing a
    /// `&mut` sharing path does not already give. So: same caps, new identity.
    ///
    /// The mutation control `fault-text-table-clone-aliased` puts the derived copy back; the clone
    /// arms of `tests/fault_symbol_table_identity` go red under it.
    fn clone(&self) -> Self {
        #[cfg(feature = "fault-text-table-clone-aliased")]
        return Self {
            table: self.table.clone(),
            table_id: self.table_id,
            index: self.index.clone(),
            held_bytes: self.held_bytes,
            max_entries: self.max_entries,
            max_bytes: self.max_bytes,
            closed: self.closed,
            bypasses: self.bypasses,
            evictions: self.evictions,
            token_exhausted: self.token_exhausted,
        };
        #[cfg(not(feature = "fault-text-table-clone-aliased"))]
        Self::new_table(self.max_entries, self.max_bytes, mint_table_token())
    }
}

impl Default for TextIntern {
    /// The default is the **published cap**, not an uncapped table: no constructor here
    /// can produce the unbounded retention is about.
    fn default() -> Self {
        Self::with_limits(DEFAULT_MAX_INTERN_ENTRIES, DEFAULT_MAX_INTERN_BYTES)
    }
}

impl TextIntern {
    pub fn new() -> Self {
        Self::default()
    }

    /// A pool bounded by the two caps a run already publishes. Call this with the same
    /// `Caps` the policy is loaded with, so the number in the load report is the number
    /// the table enforces.
    pub fn with_caps(caps: &crate::admit::Caps) -> Self {
        Self::with_limits(caps.max_intern_entries, caps.max_intern_bytes)
    }

    pub fn with_limits(max_entries: usize, max_bytes: usize) -> Self {
        Self::new_table(max_entries, max_bytes, mint_table_token())
    }

    /// The one constructor: take a token (or refuse to mint, per [`mint_table_token`]) and build an
    /// empty pool around it. Every path — `with_limits`, `with_caps`, `Clone` — comes through here,
    /// so "where does a pool's identity come from" has one answer, and "what does a pool start with"
    /// has one answer too: nothing but its caps.
    fn new_table(max_entries: usize, max_bytes: usize, token: Option<u32>) -> Self {
        let (table_id, closed) = match token {
            Some(t) => (t, false),
            // No token, so no identity to mint with. Born closed: the pool refuses every text, which
            // is the same honest path the caps already force (`Value::UninternedText`, and
            // `UncertifiedWhy::ValueNotInterned` where a key coordinate would need an id), and it is
            // the refusal — not a wrapped identity that two pools would share.
            None => (NO_TABLE, true),
        };
        Self {
            table: Vec::new(),
            table_id,
            index: BTreeMap::new(),
            held_bytes: 0,
            max_entries,
            max_bytes,
            closed,
            bypasses: 0,
            evictions: 0,
            token_exhausted: token.is_none(),
        }
    }

    /// Would this text fit the pool? `fault-intern-uncapped` (mutation control for gate
    /// G26) says yes unconditionally, which is restored: the only way to watch
    /// bounded-retention claim go red.
    fn admits(&self, text_len: usize) -> bool {
        #[cfg(feature = "fault-intern-uncapped")]
        if !self.closed {
            return true;
        }
        !self.closed
            && self.table.len() < self.max_entries
            && self.held_bytes + interned_entry_bytes(text_len) <= self.max_bytes
    }

    /// Intern a **value-bearing** text (policy literals, schema names, anything the caller
    /// will keep): returns the canonical symbol, or `None` when the pool is at its cap.
    /// `None` is a load / refusal question, never a silent substitute — earlier this returned
    /// `Symbol` unconditionally, which is how an uncapped table became unavoidable.
    pub fn intern(&mut self, text: &str) -> Option<Symbol> {
        if let Some(id) = self.index.get(text) {
            return Some(Symbol::new(*id, self.table_id));
        }
        if !self.admits(text.len()) {
            self.closed = true;
            return None;
        }
        let id = self.table.len() as u32;
        self.table.push(text.to_string());
        self.index.insert(text.to_string(), id);
        self.held_bytes += interned_entry_bytes(text.len());
        Some(Symbol::new(id, self.table_id))
    }

    /// The candidate path: build a `Value::Text` for a value being *compared*, not a value
    /// being authored. On a pool miss it mints if the pool has room; otherwise it
    /// **bypasses** — the value keeps its own text, the pool closes, and the run sees it
    /// (`intern_bypasses`). Verdicts do not change; only the cost does (gate G27 prices it).
    pub fn candidate(&mut self, text: &str) -> Value {
        match self.intern(text) {
            Some(s) => Value::Text(s),
            None => {
                self.bypasses += 1;
                Value::UninternedText(UninternedText { text: text.to_string() })
            }
        }
    }

    /// The canonical symbol for `text` if the pool already holds it. Never mints, so this
    /// is the lookup-only question a caller may ask without growing the table.
    pub fn lookup(&self, text: &str) -> Option<Symbol> {
        self.index.get(text).map(|id| Symbol::new(*id, self.table_id))
    }

    /// The spelling behind a symbol, **only if this pool minted it**. `Option` instead of `&str`
    /// because the alternative was indexing `table` with a foreign id and returning whatever spelling
    /// happened to sit at that index — a value from another table printed as though this table had
    /// authored it, which is the disclosure half of the cross-table alias (the false `Deny` rendered as
    /// `candidate e{who:text#0}`, a claim about an identity the rendering table never minted).
    /// A caller that gets `None` has to say so: [`Value::render`] prints `text#<id>@<table>`.
    pub fn text(&self, sym: Symbol) -> Option<&str> {
        if sym.table != self.table_id {
            return None;
        }
        self.table.get(sym.id as usize).map(String::as_str)
    }

    /// Which pool this is. Two of these holding different numbers is two tables, and the engine will
    /// not answer a question that spans them.
    pub fn table_id(&self) -> u32 {
        self.table_id
    }

    pub fn len(&self) -> usize {
        self.table.len()
    }

    pub fn is_empty(&self) -> bool {
        self.table.is_empty()
    }

    /// Bytes **held** by the pool, both string copies and container overhead included
    /// ([`interned_entry_bytes`]). This is the quantity `Caps::max_intern_bytes` bounds
    /// `Report::intern_bytes` publishes. (Before this summed one copy at `len + 8`,
    /// which understated the table it was describing — one reason was invisible.)
    pub fn bytes(&self) -> usize {
        self.held_bytes
    }

    pub fn max_entries(&self) -> usize {
        self.max_entries
    }

    pub fn max_bytes(&self) -> usize {
        self.max_bytes
    }

    pub fn bypasses(&self) -> u64 {
        self.bypasses
    }

    pub fn evictions(&self) -> u64 {
        self.evictions
    }

    /// True once the pool has refused to mint. A closed pool never reopens (it never
    /// evicts), which is the invariant `Value::UninternedText` equality rests on.
    pub fn is_closed(&self) -> bool {
        self.closed
    }

    /// True when this pool was built without a token, because the process had handed out every
    /// token it has ([`MAX_TEXT_TABLE_TOKEN`]). Such a pool is closed at birth and holds `NO_TABLE`,
    /// so it mints nothing and no symbol can name it: the refusal is "this pool cannot author an
    /// identity", and it is not a token that another live pool also holds.
    pub fn is_token_exhausted(&self) -> bool {
        self.token_exhausted
    }

    /// Write the pool's live numbers into a `Report` as **levels** (the way
    /// `state_bytes_held` and `keys_live` are assigned, not summed). The pool is
    /// caller-owned — `decide` has no path to an interner (`eval.rs` header) — so
    /// publishing is an explicit call, and gate G26 asserts the published numbers equal
    /// the live table.
    pub fn publish(&self, rep: &mut crate::report::Report) {
        rep.intern_entries = self.table.len() as u64;
        rep.intern_bytes = self.held_bytes as u64;
        rep.intern_evictions = self.evictions;
        rep.intern_bypasses = self.bypasses;
    }
}

/// Default `Caps::max_event_kinds`: how many event kinds a schema may declare.
/// The schema's name index is a **table**, so under the G26 / G32 rule it gets a declared
/// bound, a published counter (`Report::{event_kinds, kind_index_bytes}`) and a refusal
/// (`RefusalKind::TooManyKinds`). 1 024 is 8x `Caps::max_rules` (128): a policy at the rule cap
/// can name a distinct kind per rule eight times over, and the ledger's whole kind sweep
/// (kinds 1.512) fits without touching the cap.
pub const DEFAULT_MAX_EVENT_KINDS: usize = 1_024;

/// Bytes one slot of [`Schema`]'s kind-name index holds (`u32` kind id, 0 = empty). The index
/// is sized `2 x kinds` rounded up to a power of two, so its cost is
/// `kind_index_bytes(n) = 4 x next_pow2(2n) <= 16 x n` bytes — published, and bounded by
/// `Caps::max_event_kinds`.
pub const KIND_INDEX_SLOT_BYTES: usize = core::mem::size_of::<u32>();

/// FNV-1a's 64-bit offset basis. Named once so the seeded hash below and the unseeded
/// compatibility wrapper cannot drift to different bases.
pub(crate) const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
/// FNV-1a's 64-bit prime.
pub(crate) const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

/// The seed every hash in the kernel uses when the caller supplies none
/// (`Caps::hash_seed`, `Schema::with_hash_seed`).** A **public constant, and that is the
/// whole point of publishing it: at this seed, keyed hashing is NOT protection against a
/// caller who read the source — the seed is in the source. It is the number that makes the
/// default posture reproducible (a schema built today probes the same way tomorrow, and every
/// existing fixture keeps its probe history). The mitigation that carries the load at the
/// default seed is the chain bound (`Caps::max_probe_chain`, refused at the bind funnel) and the
/// published chain level (`Report::probe_chain_max`); keyed hashing becomes protection only when
/// an operator supplies entropy, and the load report says which case they are in
/// (`Report::{hash_seed, hash_seed_is_default}`).
pub const DEFAULT_HASH_SEED: u64 = 0xcbf2_9ce4_8422_2325 ^ 0x0000_0100_0000_01b3;

/// The kind-name probe key at the default seed. See [`kind_name_hash_with`] for the seeded form
/// the schema actually uses; this wrapper exists so a caller outside the kernel (a gate building
/// a clustered corpus, an example reproducing a bucket) computes exactly what a default-seed
/// schema computes.
pub fn kind_name_hash(name: &str) -> u64 {
    kind_name_hash_with(name, DEFAULT_HASH_SEED)
}

/// The kind-name probe key, keyed by `seed`. FNV-1a, 64-bit: no external crates (gate G8) and
/// no dependency on `std::hash`. It is a **probe key, never a semantic value** — a collision is
/// resolved by comparing the stored name, so no verdict, no key identity and no ordering can
/// ever depend on it.
///
/// The seed enters as the initial state, one extra multiply per hash (not per byte). That is the
/// entire cost, and it is what makes an unsolicited collision *search* expensive: the earlier
/// unkeyed form let anyone with the source compute a name's bucket before sending it, which is
/// how a probe chain gets built to order. It is **not** a MAC — a keyed FNV-1a has none of a
/// MAC's guarantees, and at the default (public) seed it gives no secrecy at all. The bound on
/// chain length is the part that refuses; this only raises the price of aiming.
pub fn kind_name_hash_with(name: &str, seed: u64) -> u64 {
    let mut h: u64 = FNV_OFFSET ^ seed;
    for b in name.as_bytes() {
        h = (h ^ *b as u64).wrapping_mul(FNV_PRIME);
        //  **the fold has to be non-linear in the accumulator.** Every other step here is
        // affine over GF(2) — a multiply by a constant is linear, an xor is affine — so with only
        // those steps the map from initial state to output is affine, and for two names of the
        // **same length** the initial state (the seed) cancels out of any comparison between them:
        // a collision corpus built against the public constant would land under every seed, and the
        // "keyed" in keyed hashing would be a comment. The shift is what makes the seed change which
        // names collide, not merely where they sit. It costs one shift and one xor per byte.
        h ^= h >> 31;
    }
    mix64(h)
}

/// MurmurHash3's 64-bit finalizer: three xor-shifts and two multiplies, `core`-only. Used as the
/// tail of every probe key in the kernel, and it is load-bearing rather than decorative for the
/// same reason the per-byte fold above is: the rest of FNV-1a is affine, so a tail mixer that is
/// itself affine would let the seed cancel. Not a MAC and not claimed as one — it is an avalanche
/// step that makes a collision *search* cost a preimage search instead of a linear solve.
pub(crate) fn mix64(mut x: u64) -> u64 {
    x ^= x >> 33;
    x = x.wrapping_mul(0xff51_afd7_ed55_8ccd);
    x ^= x >> 29;
    x = x.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    x ^= x >> 32;
    x
}

/// Bytes the kind-name index holds for `n` declared kinds. Exact, not estimated: `slots`
/// is always a power of two, so `kind_index_bytes` is the quantity the load report publishes
/// and gate G41 asserts (`predicted == measured == held`).
pub fn kind_index_bytes(n_kinds: usize) -> usize {
    // slots = max(16, next_pow2(2 x n)); the same formula `insert_kind_name` grows to, so
    // report can predict the number before any kind is declared.
    let mut cap = 16usize;
    while cap < 2 * n_kinds {
        cap *= 2;
    }
    cap * KIND_INDEX_SLOT_BYTES
}

/// A named, sorted field of an event kind.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Field {
    pub name: String,
    pub sort: Sort,
}

/// One declared event kind. Fields are addressed by position (`field_index`), which
/// is what makes the resolvability check at load total: a compiled guard can only
/// ever hold an index that this schema says exists.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct EventKind {
    pub id: u32,
    pub name: String,
    pub fields: Vec<Field>,
}

impl EventKind {
    pub fn field_index(&self, name: &str) -> Option<usize> {
        self.fields.iter().position(|f| f.name == name)
    }
}

/// A committed event: kind + one value per declared field, in declaration order.
///
/// This is the **caller-side** shape (a candidate being decided, a generated corpus, a test
/// fixture). A `Store` does not keep events in this shape since the change: it keeps one flat field
/// pool plus a `(offset, len)` slot per entry, and hands readers an [`EventRef`] instead. Building
/// one costs a `Vec<Value>`, which is exactly the allocation the ingest hot path stopped paying
/// (gate G41, `Store::append_named`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Event {
    pub kind: u32,
    pub fields: Vec<Value>,
    /// when this event happened.** `UNDECLARED_TIME` (0) means the caller declares no time,
    /// which is the legacy whole-history posture: such a stream pays nothing for the time axis and is
    /// not order-checked. A stream that declares any time is a TIMED stream, and a timed stream is
    /// strictly increasing or the append is refused (the earlier law). Every later window rule takes "now"
    /// from the CANDIDATE's time, never the wall clock, so replay and warm / cold stay deterministic.
    pub time: i64,
}

/// The absence of a declared timestamp. **`i64::MIN`, not 0**: 0 is a real time (relative clocks,
/// tests, and replays all start there), and using it as the sentinel made `Event::at(k, f, 0)`
/// silently undeclared - a trace starting at the epoch then either got no time axis at all or
/// `MixedTimeBase` refusal at position 1. `Event::at` refuses the sentinel so no caller can produce
/// it as a timestamp, which is what makes "declared" mean something in the store.
pub const UNDECLARED_TIME: i64 = i64::MIN;

/// A declared timestamp must be within this range: `i64::MIN` is reserved as the sentinel, and
/// extremes leave room for `now - T` arithmetic to not wrap.
pub const MIN_DECLARED_TIME: i64 = i64::MIN + 1;
pub const MAX_DECLARED_TIME: i64 = i64::MAX / 2;

impl Event {
    pub fn new(kind: u32, fields: Vec<Value>) -> Self {
        Self { kind, fields, time: UNDECLARED_TIME }
    }

    /// A timed event: the caller declares when it happened. Mixing declared and undeclared events
    /// one store is refused (`StoreError::MixedTimeBase`), because a half-timed history makes
    /// floor ambiguous, and an ambiguous floor is a wrong verdict waiting to happen.
    /// Panics only on the reserved sentinel: a caller who asks for `time == UNDECLARED_TIME` is
    /// asking for a timestamp that means "no timestamp", which is the confusion this field used
    /// have. Use [`Event::new`] for the undeclared posture.
    pub fn at(kind: u32, fields: Vec<Value>, time: i64) -> Self {
        assert!(
            time != UNDECLARED_TIME,
            "Event::at cannot declare UNDECLARED_TIME (i64::MIN): use Event::new for an untimed event"
        ); // panic-ok: programmer-error guard, asserted by G59's sentinel arm
        Self { kind, fields, time }
    }

    /// Like [`Event::at`] but refuses out-of-range stamps instead of panicking.
    pub fn try_at(kind: u32, fields: Vec<Value>, time: i64) -> Option<Self> {
        if !(MIN_DECLARED_TIME..=MAX_DECLARED_TIME).contains(&time) {
            None
        } else {
            Some(Self { kind, fields, time })
        }
    }

    /// The borrowed view of this event ([`EventRef`]) — the form every kernel reader takes.
    pub fn borrowed(&self) -> EventRef<'_> {
        EventRef { kind: self.kind, fields: &self.fields }
    }
}

/// A **borrowed** event: a kind id and its field values, wherever those values live. is
/// reason this type exists — the store's field pool means a committed event has no `Vec<Value>`
/// to point at, so `eval`, `partition`, `state`, `guard`, `oracle` and `render` read this.
/// Field access reads the same (`ev.kind`, `ev.fields`), which is what kept the reader migration
/// a signature change instead of a rewrite of the routing, guard and fold logic.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct EventRef<'a> {
    pub kind: u32,
    pub fields: &'a [Value],
}

impl<'a> EventRef<'a> {
    /// The view of an owned event.
    pub fn of(ev: &'a Event) -> Self {
        Self { kind: ev.kind, fields: &ev.fields }
    }

    pub fn len(&self) -> usize {
        self.fields.len()
    }

    pub fn is_empty(&self) -> bool {
        self.fields.is_empty()
    }
}

/// The policy schema: the declared event kinds. Guards are checked against *every*
/// declared kind, because the scanner interprets every guard at every event.
///
/// # The kind-name index
///
/// Ingest pays a name lookup per event, and the ledger priced that lookup as a **slope**
/// `Schema::kind_by_name` 4 -> 29 ns as kinds go 1 -> 512. A
/// `BTreeMap<String, u32>` is `O(log n)` **string** comparisons, so the constant grows with
/// the schema; that is the wrong shape for a hot path. The index is now open addressing over
/// power-of-two `u32` array: one FNV-1a probe plus a small number of name comparisons, flat
/// `n_kinds` (measured: 3 -> 21 ns under the old map, flat after — see G41).
///
/// Two things the change must not become, and the mechanism that stops them
/// * *an unbounded table* — the array is `2 x kinds` slots of `u32` (`kind_index_bytes`),
///   kind count is capped by [`Caps::max_event_kinds`] ([`DEFAULT_MAX_EVENT_KINDS`]),
///   [`Schema::add_kind`] **refuses** past the schema's own ceiling rather than rehashing
///   forever; `Report::{event_kinds, kind_index_bytes, max_event_kinds}` publish it.
/// * *a hash-keyed identity* — the hash selects a probe slot only. A collision is settled by
///   comparing the stored name, and key / kind identity everywhere else in the kernel is
///   declared `u32` kind id, so a hash collision cannot merge two kinds, split one, or move
///   verdict. That is exactly why the old `BTreeMap` is not needed for determinism either
///   kind ids are minted in declaration order, index or no index.
#[derive(Clone, Debug)]
pub struct Schema {
    /// what the timestamps on this schema's events MEAN.** `now - T` is only arithmetic if
    /// the unit is declared, and the floor arithmetic and `max_window` pricing both depend on it.
    /// `None` means no unit declared: an untimed schema may still hold untimed events (the legacy
    /// posture), but a declared timestamp against a unit-less schema is a typed refusal.
    time_unit: Option<TimeUnit>,
    /// 4: the declared event rate of this stream, in events per declared time unit.**
    /// A `within(T)` extent is a *retention promise*: to honour it the store must be able to hold
    /// `max_rate x T` of evidence. Until this field existed the promise was only asserted in a refusal
    /// string ("the store would have to retain max_rate x T") while nothing computed it, so the cap on
    /// `T` was a number the operator picked, not one the schema implied.
    max_rate_per_unit: Option<i64>,
    kinds: Vec<EventKind>,
    /// kind-name -> kind id + 1 (`0` = empty slot), probed linearly at `hash & mask`.
    slots: Vec<u32>,
    mask: usize,
    /// The seed every probe key in this schema's kind index was computed with. Set at
    /// construction (`Schema::with_hash_seed`, default [`DEFAULT_HASH_SEED`]) and **never
    /// changed afterwards**, because `slots` caches placements made under it: re-seeding a schema
    /// that already holds kinds would leave the array holding buckets from the old seed. It is
    /// excluded from this type's equality (see the manual `PartialEq`), because a policy's
    /// identity is what it declares — the same rules over a differently-seeded index are the
    /// same policy, and G11 / G12 / G14 compare a policy with its render->parse result.
    hash_seed: u64,
    /// Longest kind-name probe chain this index has built at insert. A **level**, maintained
    /// where the insert already walks (`place_at`), not measured by a walk afterwards: the number
    /// an operator needs is the chain that exists, whether or not a lookup happened to walk it.
    /// Published (`Report::kind_probe_chain_max`); the refusal side lives where a `Caps` number
    /// exists, which is the bind funnel, not the schema builder.
    kind_probe_chain_max: usize,
    // Nothing measured lives here. A `Schema` is policy identity — G11 / G12 / G14 compare a policy
    // with its render->parse result by structural equality — and its declared footprint is already
    // published (`kind_index_bytes`, `max_event_kinds`). What a walk *costs* is measured by
    // [`Schema::measure_name_probes`] into the caller's counter block instead.
    /// Ceiling on `kinds.len()`: [`DEFAULT_MAX_EVENT_KINDS`] unless a caller raised it
    /// (`Schema::with_max_kinds`, and `Caps::max_event_kinds` at load).
    max_kinds: usize,
}

impl PartialEq for Schema {
    /// Schema equality is **declared content**, not derived state: the time unit, the declared
    /// rate, the kinds in declaration order, and the kind ceiling. `slots` / `mask` (the kind-name
    /// index), `hash_seed` and the insert-maintained chain level are all consequences of those, and
    /// none of them is policy identity. Two consequences the gates rely on:
    ///
    /// * a schema built with a different `Caps::hash_seed` is the **same policy** — the seed only
    ///   chooses probe cells, so letting it into equality would make a deployment's entropy choice
    ///   look like a policy change (G11 / G12 / G14 compare a policy with its render->parse result);
    /// * the index arrays are not compared either, which is what makes the sentence above
    ///   implementable — a different seed necessarily lands every name in a different cell.
    fn eq(&self, other: &Self) -> bool {
        self.time_unit == other.time_unit
            && self.max_rate_per_unit == other.max_rate_per_unit
            && self.kinds == other.kinds
            && self.max_kinds == other.max_kinds
    }
}

impl Eq for Schema {}

impl Default for Schema {
    fn default() -> Self {
        Self::with_max_kinds(DEFAULT_MAX_EVENT_KINDS)
    }
}

/// the declared unit of a schema's timestamps.** Named so the unit is data, not a comment
/// the plausibility band below is what lets a nanosecond stamp arriving at a millisecond schema be
/// refused rather than silently read as "the year 2255".
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TimeUnit {
    Seconds,
    Millis,
    Micros,
    Nanos,
}

impl TimeUnit {
    /// Stamps above this are refused for this unit: still generous (year 5138 for seconds, and
    /// nano band is capped by `MAX_DECLARED_TIME` so `now - T` cannot wrap), but not so generous that
    /// a caller's unit mistake survives into a floor.
    pub const fn max_plausible(self) -> i64 {
        match self {
            TimeUnit::Seconds => 100_000_000_000,
            TimeUnit::Millis => 100_000_000_000_000,
            TimeUnit::Micros => 100_000_000_000_000_000,
            TimeUnit::Nanos => MAX_DECLARED_TIME,
        }
    }

    pub const fn label(self) -> &'static str {
        match self {
            TimeUnit::Seconds => "seconds",
            TimeUnit::Millis => "millis",
            TimeUnit::Micros => "micros",
            TimeUnit::Nanos => "nanos",
        }
    }
}

impl Schema {
    pub fn new() -> Self {
        Self::default()
    }

    /// Declare the unit of this schema's timestamps. Idempotent; re-declaring a different
    /// unit is a caller error and returns false rather than silently reinterpreting history.
    pub fn declare_time_unit(&mut self, unit: TimeUnit) -> bool {
        match self.time_unit {
            None => {
                self.time_unit = Some(unit);
                true
            }
            Some(u) => u == unit,
        }
    }

    /// The declared event rate, if any (events per declared time unit).
    pub fn max_rate_per_unit(&self) -> Option<i64> {
        self.max_rate_per_unit
    }

    /// declare the stream's maximum event rate** (events per declared time unit). Requires
    /// declared time unit, because "rate" without a unit is not arithmetic. Returns false if no unit is
    /// declared or the rate is not positive: a zero / negative rate would price every window at zero.
    pub fn declare_max_rate(&mut self, events_per_unit: i64) -> bool {
        if self.time_unit.is_none() || events_per_unit <= 0 {
            return false;
        }
        self.max_rate_per_unit = Some(events_per_unit);
        true
    }

    /// the widest window this schema can honour** at the declared rate against a store horizon
    /// `horizon / max_rate`, `None` when no rate is declared (nothing implies a bound). This is
    /// number the operator is told, rather than a bare refusal.
    pub fn honoured_window(&self, horizon: i64) -> Option<i64> {
        let r = self.max_rate_per_unit?;
        Some(horizon / r)
    }

    pub fn time_unit(&self) -> Option<TimeUnit> {
        self.time_unit
    }

    /// A schema whose kind table is bounded by `max_kinds` (0 is legal: no kind can be
    /// declared, and every `event` clause is a parse-level refusal).
    pub fn with_max_kinds(max_kinds: usize) -> Self {
        Self::with_hash_seed_and_max_kinds(DEFAULT_HASH_SEED, max_kinds)
    }

    /// Build a schema whose kind-name index is probed under `seed`. **Optional at construction
    /// and the default changes nothing**: `Schema::new` / `Default` / `with_max_kinds` all pass
    /// [`DEFAULT_HASH_SEED`], so every existing caller keeps its probe history. Supplying a
    /// different seed is the entropy path — it does not change a single verdict (the hash only
    /// selects a probe cell, and a collision is settled by comparing the stored name), it changes
    /// which cell every name lands in, which is what makes a crafted cluster expensive to find.
    pub fn with_hash_seed(seed: u64) -> Self {
        Self::with_hash_seed_and_max_kinds(seed, DEFAULT_MAX_EVENT_KINDS)
    }

    fn with_hash_seed_and_max_kinds(seed: u64, max_kinds: usize) -> Self {
        Self {
            time_unit: None,
            max_rate_per_unit: None,
            kinds: Vec::new(),
            slots: vec![0u32; 16],
            mask: 15,
            max_kinds,
            hash_seed: seed,
            kind_probe_chain_max: 0,
        }
    }

    /// The seed this schema's kind index probes with, and whether it is the public default
    /// (`true` = the caller supplied no entropy, so keyed hashing is not protection here).
    pub fn hash_seed(&self) -> u64 {
        self.hash_seed
    }

    pub fn hash_seed_is_default(&self) -> bool {
        self.hash_seed == DEFAULT_HASH_SEED
    }

    /// The longest kind-name probe chain the index has built. Insert-maintained; no walk.
    pub fn kind_probe_chain_max(&self) -> usize {
        self.kind_probe_chain_max
    }

    pub fn max_kinds(&self) -> usize {
        self.max_kinds
    }

    /// Bytes the kind-name index holds right now. Exact: `slots.len()` is the allocation.
    pub fn kind_index_bytes(&self) -> usize {
        self.slots.len() * KIND_INDEX_SLOT_BYTES
    }

    /// Measure this index's probe LENGTH: walk each declared kind name's lookup chain once and hand
    /// the totals to the caller's counter block. The kind table gets a cap (`max_event_kinds`), a
    /// published size (`kind_index_bytes`) and a refusal on overflow — none of which bounds the
    /// **chain**. Clustering the names is an input the policy author supplies, and the load never
    /// re-hashes them, so the declared table is measured where it is declared: one read-only pass,
    /// with nothing stored on the schema. `steps == lookups` is the flat case; `_len_max` is the
    /// worst chain any one lookup pays.
    pub fn measure_name_probes(&self, t: &mut crate::report::ProbeTally) {
        for k in &self.kinds {
            let (_, steps, len_max) = self.kind_id_walk(&k.name);
            t.note_kind_name(steps, len_max);
        }
    }

    fn slot_for(&self, hash: u64, at: usize) -> usize {
        (hash as usize + at) & self.mask
    }

    /// The declared id of a kind named `name`, in one probe (this is the hot-path
    /// lookup `build_event` used to pay `O(log n)` string comparisons for).
    pub fn kind_id(&self, name: &str) -> Option<u32> {
        self.kind_id_walk(name).0
    }

    /// The lookup above, reporting `(found, steps walked, longest single probe)`. Counting stays out
    /// of the schema: the caller owns the tally.
    fn kind_id_walk(&self, name: &str) -> (Option<u32>, u64, u64) {
        if self.slots.is_empty() {
            return (None, 0, 0);
        }
        let h = kind_name_hash_with(name, self.hash_seed);
        let mut at = 0usize;
        loop {
            let i = self.slot_for(h, at);
            let cell = self.slots[i];
            let steps = (at + 1) as u64;
            if cell == 0 {
                return (None, steps, steps);
            }
            if self.kinds[cell as usize - 1].name == name {
                return (Some(cell - 1), steps, steps);
            }
            at += 1;
            if at > self.mask {
                return (None, steps, steps);
            }
        }
    }

    /// Record the kind that was just pushed (the caller has already appended it to `kinds`),
    /// growing the array first if the load factor would pass 1 / 2. The size is a pure function
    /// of `kinds.len()`, which is what lets `kind_index_bytes` predict it from a declaration.
    fn insert_kind_name(&mut self, name: &str, id: u32) {
        if self.kinds.len() * 2 > self.slots.len() {
            let want = kind_index_bytes(self.kinds.len()) / KIND_INDEX_SLOT_BYTES;
            self.slots = vec![0u32; want];
            self.mask = want - 1;
            // A rehash rebuilds every chain from scratch, so the level restarts from the chains
            // this insertion order actually built (the same growth rule `kind_index_bytes`
            // predicts, so the level is a function of the declaration, not of history).
            self.kind_probe_chain_max = 0;
            for k in 0..self.kinds.len() {
                let h = kind_name_hash_with(&self.kinds[k].name, self.hash_seed);
                self.place_at(h, k as u32);
            }
            debug_assert!(self.kind_id(name) == Some(id));
            return;
        }
        let h = kind_name_hash_with(name, self.hash_seed);
        self.place_at(h, id);
    }

    /// First empty slot on the probe chain of `h`. Insert-only: the lookup path compares
    /// names, this one does not need to because it is placing a known-fresh entry.
    ///
    /// The chain length this insert reached is folded into [`Schema::kind_probe_chain_max`] on the
    /// way out — the walk is already being paid, so the level costs one comparison, and it is
    /// maintained at the mutation site rather than reconstructed by a later walk.
    fn place_at(&mut self, h: u64, id: u32) {
        let mut at = 0usize;
        while at <= self.mask {
            let i = self.slot_for(h, at);
            if self.slots[i] == 0 {
                self.slots[i] = id + 1;
                if at + 1 > self.kind_probe_chain_max {
                    self.kind_probe_chain_max = at + 1;
                }
                return;
            }
            at += 1;
        }
    }

    pub fn add_kind(&mut self, name: &str, fields: &[(&str, Sort)]) -> Result<u32, String> {
        // Every message below is refusal prose an operator reads, and `name` / `fname` are
        // caller-chosen (the builder takes any `String`), so they enter escaped (audit injection).
        // The escape is built **inside** each refusal branch: `add_kind` runs on the load path, and
        // an eager escape here would allocate on the success path too (gate G10's allocation
        // figures are a published ceiling, not a floor).
        if self.kinds.len() + 1 > self.max_kinds {
            // A refusal, not a growth: the table is bounded by a published number
            // (`Caps::max_event_kinds`), the same rule `TextIntern` and the replay arena follow.
            return Err(format!(
                "event kinds: declaring `{}` would make {} kinds, cap is {}",
                crate::render::escape_control(name),
                self.kinds.len() + 1,
                self.max_kinds
            ));
        }
        if self.kind_id(name).is_some() {
            return Err(format!(
                "duplicate event kind `{}`",
                crate::render::escape_control(name)
            ));
        }
        if fields.is_empty() {
            return Err(format!(
                "event kind `{}` declares no fields",
                crate::render::escape_control(name)
            ));
        }
        if fields.len() > MAX_FIELDS_PER_KIND {
            return Err(format!(
                "event kind `{}` declares {} fields, cap is {MAX_FIELDS_PER_KIND}",
                crate::render::escape_control(name),
                fields.len()
            ));
        }
        let mut seen: Vec<&str> = Vec::new();
        for (fname, _) in fields {
            if seen.contains(fname) {
                return Err(format!(
                    "event kind `{}` declares duplicate field `{}`",
                    crate::render::escape_control(name),
                    crate::render::escape_control(fname)
                ));
            }
            seen.push(fname);
        }
        let id = self.kinds.len() as u32;
        self.kinds.push(EventKind {
            id,
            name: name.to_string(),
            fields: fields
                .iter()
                .map(|(n, s)| Field {
                    name: n.to_string(),
                    sort: *s,
                })
                .collect(),
        });
        self.insert_kind_name(name, id);
        Ok(id)
    }

    pub fn kind(&self, id: u32) -> Option<&EventKind> {
        self.kinds.get(id as usize)
    }

    pub fn kind_by_name(&self, name: &str) -> Option<&EventKind> {
        self.kind_id(name).and_then(|id| self.kind(id))
    }

    pub fn kinds(&self) -> &[EventKind] {
        &self.kinds
    }

    pub fn n_kinds(&self) -> usize {
        self.kinds.len()
    }

    /// The widest declared kind, in fields: `max(fields.len())` over the declared kinds, `0` if
    /// no kind is declared. A **declared** quantity — it reads the declaration, never a run — so
    /// it is what a caller sizes a store's field pool from (lever 1: `Store::with_reserve_arity`
    /// reserves `events x max_declared_arity x size_of::<Value>()` instead of the schema *rule* cap
    /// [`MAX_FIELDS_PER_KIND`]). Bounded by [`MAX_FIELDS_PER_KIND`] because [`Schema::add_kind`]
    /// refuses a wider kind than that; a schema with no kinds has arity 0, i.e. it can hold nothing.
    pub fn max_declared_arity(&self) -> usize {
        self.kinds.iter().map(|k| k.fields.len()).max().unwrap_or(0)
    }

    /// Type-check a candidate / committed event against its declared kind.
    /// This is the second half of the anti-silent-false defence: an event that does
    /// not match its kind never reaches the scanner.
    pub fn check_event(&self, ev: &Event) -> Result<(), String> {
        self.check_fields(ev.kind, &ev.fields)
    }

    /// The same check, against a kind id and a field slice (: the store's pool hands out
    /// slices, and `Store::append_fields` refuses on this before it writes anything). Shared by
    /// both append APIs so the pool path and the owned-`Event` path cannot drift in what they
    /// accept.
    pub fn check_fields(&self, kind: u32, fields: &[Value]) -> Result<(), String> {
        let kind = self
            .kind(kind)
            .ok_or_else(|| format!("event kind {kind} is not declared"))?;
        if fields.len() != kind.fields.len() {
            return Err(format!(
                "event of kind `{}` has {} values, kind declares {} fields",
                crate::render::escape_control(&kind.name),
                fields.len(),
                kind.fields.len()
            ));
        }
        for (i, (v, f)) in fields.iter().zip(kind.fields.iter()).enumerate() {
            if v.sort() != f.sort {
                return Err(format!(
                    "event `{}`.field{i} `{}`: value {v:?} has sort {:?}, field declares {:?}",
                    crate::render::escape_control(&kind.name),
                    crate::render::escape_control(&f.name),
                    v.sort(),
                    f.sort
                ));
            }
        }
        Ok(())
    }

    /// Build an event of a named kind from `(field_name, value)` pairs, in
    /// kind's declared order. Missing fields are an error, and so is a value for a field
    /// kind does not declare (tightening**): the old path ignored it silently, which is
    /// the same silent-unresolved-atom class `guard::compile` refuses at load — a caller that
    /// thinks it set a field must not be answered as if it had.
    ///
    /// The name is resolved by [`Schema::kind_id`] (one probe) and the field pairs are written
    /// in **one pass** into a stack array indexed by declared field position — the old shape
    /// scanned `given` once per declared field, `fields x given` string comparisons on every
    /// committed event.
    pub fn build_event(&self, kind_name: &str, given: &[(&str, Value)]) -> Result<Event, String> {
        let id = self
            .kind_id(kind_name)
            .ok_or_else(|| {
                format!(
                    "event kind `{}` is not declared",
                    crate::render::escape_control(kind_name)
                )
            })?;
        self.build_event_id(id, given)
    }

    /// the ingest entry point for a caller that already resolved the kind.** Kind ids
    /// are minted at declaration (`EventKind::id`) and are what `Event::kind`, `KindPlan`
    /// routing and the guard compiler already use, so a hot ingest loop never needs a name at
    /// all. `build_event` is `kind_id` + this call, which is what makes the two arms of gate
    /// G41 one measurement rather than two engines.
    pub fn build_event_id(&self, kind: u32, given: &[(&str, Value)]) -> Result<Event, String> {
        let kind = self
            .kind(kind)
            .ok_or_else(|| format!("event kind {kind} is not declared"))?;
        // One pass over `given`, indexed writes. `MAX_FIELDS_PER_KIND` is a declared cap
        // (`add_kind` refuses a wider kind), so this array is bounded and stack-allocated
        // the only per-event allocation left is the event's own field vector.
        let mut picked: [Option<&Value>; MAX_FIELDS_PER_KIND] = [None; MAX_FIELDS_PER_KIND];
        // No eager escape anywhere in this loop: `build_event_id` runs for every event built, and
        // an escape on the success path would allocate per event (gate G10's per-event ingest
        // accounting, gate G42's commit ceiling). Each refusal branch escapes what it names.
        for (n, v) in given {
            match kind.field_index(n) {
                Some(i) => {
                    if picked[i].is_some() {
                        return Err(format!(
                            "event `{}`: value given twice for declared field `{}`",
                            crate::render::escape_control(&kind.name),
                            crate::render::escape_control(n)
                        ));
                    }
                    picked[i] = Some(v);
                }
                None => {
                    return Err(format!(
                        "event `{}`: `{}` is not a declared field of this kind (declared: {})",
                        crate::render::escape_control(&kind.name),
                        crate::render::escape_control(n),
                        kind.fields
                            .iter()
                            .map(|f| crate::render::escape_control(&f.name))
                            .collect::<Vec<String>>()
                            .join(", ")
                    ));
                }
            }
        }
        let mut fields = Vec::with_capacity(kind.fields.len());
        for (i, f) in kind.fields.iter().enumerate() {
            let v = *picked[i].as_ref().ok_or_else(|| {
                format!(
                    "event `{}`: no value given for declared field `{}`",
                    crate::render::escape_control(&kind.name),
                    crate::render::escape_control(&f.name)
                )
            })?;
            fields.push(v.clone());
        }
        Ok(Event {
            kind: kind.id,
            fields,
            time: UNDECLARED_TIME,
        })
    }
}

/// Render an event (for reports and refusal notes). Intern-free: interned text is
/// shown by symbol id so this never needs the (frozen) text table.
/// As [`render_event`], writing into a caller-owned buffer that keeps its capacity between
/// calls (: the denial reason is built into a reused buffer, and an intermediate
/// `Vec<String>` of field renderings is one of the allocations the cost ledger priced in
/// denial payload — `render_event` by
/// construction: `render_event` is defined in terms of this function.
pub fn render_event_into(out: &mut String, ev: &Event, schema: &Schema) {
    use core::fmt::Write as _;
    use crate::render::escape_control_into;
    let kind = schema.kind(ev.kind);
    // The kind name and the field names are caller-chosen text; the values reach the buffer
    // through `Value`'s `Display`, which escapes its own caller text (entity names, bypassed
    // text). Everything here is read by an operator, so no caller byte arrives unescaped.
    match kind {
        Some(k) => escape_control_into(out, &k.name),
        None => out.push('?'),
    }
    out.push('{');
    let mut first = true;
    let mut one = |out: &mut String, name: Option<&str>, v: &Value| {
        if !first {
            out.push_str(", ");
        }
        first = false;
        if let Some(n) = name {
            escape_control_into(out, n);
            out.push(':');
        }
        let _ = write!(out, "{v}"); // into a String: formatting cannot fail
    };
    match kind {
        Some(k) => {
            for (f, v) in k.fields.iter().zip(ev.fields.iter()) {
                one(out, Some(f.name.as_str()), v);
            }
        }
        None => {
            for v in ev.fields.iter() {
                one(out, None, v);
            }
        }
    }
    out.push('}');
}

pub fn render_event(ev: &Event, schema: &Schema) -> String {
    let mut out = String::new();
    render_event_into(&mut out, ev, schema);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::sync::atomic::Ordering::Relaxed;

    /// Restores the process-global token counter whatever the arm below does, so parking it at the
    /// boundary cannot leak into another unit test even when an assertion fails.
    struct RestoreCounter(u32);
    impl Drop for RestoreCounter {
        fn drop(&mut self) {
            NEXT_TEXT_TABLE.store(self.0, Relaxed);
        }
    }

    /// The boundary arm of rule 4 (second half of the token-uniqueness rule): one token is never handed to two
    /// pools, and the pool that cannot get one refuses to mint rather than taking a live pool's.
    ///
    /// The counter is process-global, so this parks it one step below the top with a written start
    /// value instead of building 2^32 pools — the arm is the boundary, not the count. The mutation
    /// control `fault-text-table-token-wrapping` puts the old `fetch_add` + "skip 0" allocator back;
    /// this arm goes red under it, which is the proof that "unreachable in practice" was doing the
    /// work of an argument before.
    #[test]
    fn the_token_allocator_hands_one_token_to_one_pool_and_then_stops() {
        let _restore = RestoreCounter(NEXT_TEXT_TABLE.load(Relaxed));

        // Park at the top: the highest legal token is still handed out, exactly once.
        NEXT_TEXT_TABLE.store(MAX_TEXT_TABLE_TOKEN, Relaxed);
        let top = mint_table_token();
        assert_eq!(top, Some(MAX_TEXT_TABLE_TOKEN), "the top token is legal");
        assert_eq!(mint_table_token(), None, "and is not the start of a second lap");
        assert_eq!(mint_table_token(), None, "the allocator parks; it does not wrap back to 1");
        for _ in 0..8 {
            assert_eq!(mint_table_token(), None, "spent stays spent");
        }
        assert_eq!(
            NEXT_TEXT_TABLE.load(Relaxed),
            TOKENS_SPENT,
            "the parked state is above every token that ever was one"
        );

        // A pool with no token is refused an identity, and says so, instead of minting anyway.
        let mut exhausted = TextIntern::new_table(8, 4096, None);
        assert!(exhausted.is_token_exhausted(), "the constructor's refusal is readable");
        assert!(exhausted.is_closed(), "no identity to mint with, so the pool is born closed");
        assert_eq!(exhausted.table_id(), NO_TABLE, "and it holds the token that means none");
        assert_eq!(
            exhausted.intern("alice"),
            None,
            "minting is refused, not aliased onto a live pool's token"
        );
        assert!(
            matches!(exhausted.candidate("alice"), Value::UninternedText(_)),
            "so the text keeps its own spelling, which is rule 2's honest path"
        );
        assert_eq!(exhausted.lookup("alice"), None, "and it cannot be looked up as an id");

        // A live pool's symbol resolves there and nowhere else, including in the exhausted pool.
        let mut live = TextIntern::new_table(8, 4096, Some(MAX_TEXT_TABLE_TOKEN - 5));
        let mine = live
            .intern("alice")
            .expect("panic-ok: a fresh pool with room mints its first entry; not user input");
        assert_eq!(mine.table(), MAX_TEXT_TABLE_TOKEN - 5, "the token it was given");
        assert_ne!(mine.table(), NO_TABLE, "and never the token that means none");
        assert_eq!(live.text(mine), Some("alice"), "its own pool resolves it");
        assert_eq!(exhausted.text(mine), None, "the tokenless pool does not");
        assert_ne!(
            exhausted.candidate("alice"),
            Value::Text(mine),
            "and an exhausted pool's text never compares equal to a live pool's id for that spelling"
        );
    }
}
