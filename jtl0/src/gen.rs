// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Deterministic corpus generation for the gates. Built only under `cfg(test)` or
//! `--features reference`; not in the default public API (see the module gate in `lib.rs`).
//! std-only, xorshift-seeded: a corpus
//! that cannot be named by a seed is not evidence.
//!
//! Generator invariants (the filter *is* part of the gate)
//! * every guard references fields declared by **every** kind, so the resolvability
//!   side condition cannot fire on the generated corpus;
//! * kinds declare the same field **names in different orders**, so the compiled
//!   per-kind field indices genuinely differ (this is what makes the differential
//!   exercise guard compilation, not just pattern matching);
//! * no `~` below the tail root and no `&` anywhere, so nothing is refused;
//! * temporal constructs only at the root / under root `Union`;
//! * `horizon_declared` is only set when span is finite, and never below `span_hi`;
//! * per-rule guard atoms stay within `Caps::max_guard_atoms_per_rule`.

use crate::admit::{Mode, Policy, Rule};
use crate::guard::{g_and, g_cmp, g_field, g_lit, g_not, g_or, CmpOp, GuardNode};
use crate::pattern::{self, CountCmp, Pattern};
use crate::rng::Rng;
use crate::store::Store;
use crate::value::{Schema, Sort, TextIntern, Value};
use alloc::boxed::Box;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

/// One differential case: a policy, the rule under test, a history, a candidate.
#[derive(Clone, Debug)]
pub struct Case {
    pub policy: Policy,
    pub rule_idx: usize,
    pub history: Store,
    pub candidate: crate::value::Event,
    /// Human-readable label for failure output.
    pub label: String,
}

pub const HORIZON: usize = 24;

/// Field pool shared by every kind (names identical, **order permuted per kind**).
const FIELDS: [(&str, Sort); 4] = [
    ("act", Sort::Text),
    ("n", Sort::Int),
    ("amt", Sort::Decimal),
    ("ok", Sort::Bool),
];

pub const KIND_NAMES: [&str; 3] = ["call", "write", "read"];

pub fn schema() -> Schema {
    let mut s = Schema::new();
    // Same names, different orders: guard compilation is per kind, so a single shared
    // index would be a bug that only this corpus shape can expose.
    let perms: [[usize; 4]; 3] = [
        [0, 1, 2, 3],
        [1, 0, 3, 2],
        [2, 3, 0, 1],
    ];
    for (ki, perm) in perms.iter().enumerate() {
        let fields: Vec<(&str, Sort)> = perm.iter().map(|&i| FIELDS[i]).collect();
        s.add_kind(KIND_NAMES[ki], &fields).expect("schema"); // panic-ok: test-corpus builder, not a user-input path; the field table is a compile-time constant
    }
    s
}

/// Interned text constants used by both guards and events.
pub fn texts() -> Vec<&'static str> {
    vec!["open", "close", "send", "recv"]
}

/// How the corpus spells its **text values**, which is a *representation* choice, not
/// semantic one (gate G27)
///
/// * [`Texts::indexed`] — the alphabet is interned **once, up front**, and each value is that symbol
///   by index: one mint per alphabet member and zero per value, which is the cost shape this posture
///   exists to measure. It used to fabricate `Value::Text(Symbol(i))` with no pool at all; `Symbol`'s
///   fields are private now precisely because a hand-built id is the alias the identity gate
///   measures, so the minting goes through this type's own pool and `Symbol(i)` still means
///   `texts()[i]`.
/// * [`Texts::pooled`] — every text value goes through a bounded `TextIntern` (the real
///   candidate path: `TextIntern::candidate`), so a small pool turns most values into
///   `Value::UninternedText` while a huge pool turns them all into `Symbol`s.
///
/// The rng stream is untouched by the choice, so the *logical* corpus — same seed, same
/// alphabet index per value — is identical in both settings. G27 asserts the verdicts are
/// too; if a verdict moved, interning would be changing the answer, which is the ruling's
/// whole claim.
pub struct Texts {
    alphabet: Vec<&'static str>,
    pool: TextIntern,
    pooled: bool,
}

impl Texts {
    pub fn indexed() -> Self {
        let alphabet = texts();
        let mut pool = TextIntern::new();
        // The alphabet is 4 short strings, far inside the published intern caps, and this pool is
        // private to the value: minting it here is what keeps `Symbol(i) == texts()[i]` true without
        // letting this module invent an id.
        for t in &alphabet {
            pool.intern(t);
        }
        Self { alphabet, pool, pooled: false }
    }

    /// The pool-backed spelling, bounded by the same `Caps` the policy is loaded with.
    pub fn pooled(caps: &crate::admit::Caps) -> Self {
        Self { alphabet: texts(), pool: TextIntern::with_caps(caps), pooled: true }
    }

    pub fn len(&self) -> usize {
        self.alphabet.len()
    }

    pub fn is_empty(&self) -> bool {
        self.alphabet.is_empty()
    }

    /// The `which`-th alphabet member, spelled as this setting spells text.
    pub fn value(&mut self, which: usize) -> Value {
        let name = self.alphabet[which % self.alphabet.len()];
        if self.pooled {
            self.pool.candidate(name)
        } else {
            match self.pool.lookup(name) {
                Some(s) => Value::Text(s),
                // Only reachable if the pool was capped below the alphabet size, where the honest
                // answer is the bypass path (a value carrying its own text), never a fabricated id.
                None => self.pool.candidate(name),
            }
        }
    }

    /// The pool behind this spelling: empty unless something asked it to mint, holding the alphabet
    /// for [`Texts::indexed`]. For a gate that wants its counters.
    pub fn pool(&self) -> &TextIntern {
        &self.pool
    }

    /// The same pool, **moved out**. `pool` borrows, and moving is the only way to hand the table to a
    /// caller that has to own it: a clone is a new table with its own token, so a
    /// clone of the minting pool is not the minting pool. A `Symbol` id means nothing without the
    /// table that minted it, which is why [`corpus_with_table`] uses this.
    pub fn into_pool(self) -> TextIntern {
        self.pool
    }
}

pub fn build_case(rng: &mut Rng, index: usize, tx: &mut Texts) -> Case {
    build_case_sized(rng, index, tx, HORIZON, None)
}

/// The corpus body. `history_len = None` keeps the published shape exactly — including
/// rng draw that picks the history length — so the G1 / G10 / G20 / G27 corpora are bit-identical.
/// `Some(len)` with a wider `horizon` is [`corpus_wide`]: the same policies and the same
/// guard / pattern draws, over a store big enough for a small per-call budget to truncate.
fn build_case_sized(rng: &mut Rng, index: usize, tx: &mut Texts, horizon: usize, history_len: Option<usize>) -> Case {
    let mut policy = Policy::new(schema());
    let atom_cap = crate::admit::Caps::default().max_guard_atoms_per_rule;

    // --- a few small guards over the shared field pool ---
    let n_guards = rng.range(2, 4);
    let mut gids: Vec<u32> = Vec::new();
    for gi in 0..n_guards {
        let node = gen_guard(rng, tx);
        gids.push(policy.add_guard(&format!("g{gi}"), node));
    }

    // --- the tail ---
    // Stay inside the atom cap without re-implementing the cap's check: regenerate.
    let mut tail = gen_pattern(rng, &gids);
    for _ in 0..8 {
        if atoms_of(&policy, &tail) <= atom_cap {
            break;
        }
        tail = gen_pattern(rng, &gids);
    }
    let atoms = atoms_of(&policy, &tail);
    assert!(atoms <= atom_cap, "generator invariant: atoms {atoms} > cap {atom_cap}");
    let sp = pattern::span(&tail);
    let horizon_declared = if sp.is_bounded() && rng.chance(60) {
        Some(sp.hi.unwrap() + rng.range(0, 2)) // panic-ok: `sp.hi` is guarded by `sp.is_bounded()` two lines above; corpus generator, not user input
    } else {
        None
    };
    let mode = if rng.bool() { Mode::Require } else { Mode::Forbid };
    let applies_to = if rng.chance(40) {
        Some(rng.below(KIND_NAMES.len()) as u32)
    } else {
        None
    };
    let mut rule = Rule::new(&format!("r{index}"), mode, tail);
    rule.applies_to = applies_to;
    rule.horizon_declared = horizon_declared;
    let label = format!(
        "r{index}: {} {} atoms={atoms} span=({},{})",
        mode.glyph(),
        pattern::render(&rule.tail),
        sp.lo,
        sp.hi.map(|h| h.to_string()).unwrap_or("∞".into())
    );
    policy.add_rule(rule);

    // --- history + candidate ---
    //  lever 1: the pool reservation comes from the schema's declared arity, not
    // `MAX_FIELDS_PER_KIND`. The bound stays the widest-legal one, so no append that `Store::new`
    // would have accepted is refused here — only the bytes held up front move (4096 x 8 x 32 B
    // became 4096 x 4 x 32 B for this corpus's 4-field kinds; gate G41 prints both raw numbers).
    let mut history = Store::with_reserve_arity(
        horizon,
        crate::store::DEFAULT_STORE_RESERVE_EVENTS,
        policy.schema.max_declared_arity(),
    );
    let len = match history_len {
        // The published corpus draws its own length; skipping that draw would renumber every
        // later case, and the pinned corpora are the point of a fixed seed.
        None => rng.range(0, 12),
        Some(l) => l,
    };
    for _ in 0..len {
        let ev = gen_event(rng, tx, &policy.schema, None);
        history
            .append(&policy.schema, &ev)
            .expect("generated history must fit the horizon"); // panic-ok: corpus generator; the event count it appends is drawn below HORIZON by construction
    }
    let candidate = gen_event(rng, tx, &policy.schema, applies_to);

    Case { policy, rule_idx: 0, history, candidate, label }
}

/// Generate `n` cases. Deterministic in `seed`, with the alphabet-index spelling of text
/// values — the spelling every published G1 / G10 / G20 number was taken with.
pub fn corpus(seed: u64, n: usize) -> Vec<Case> {
    corpus_with_table(seed, n).0
}

/// The corpus **and the text table its literals were minted by.** A gate that renders or re-parses a
/// corpus policy has to use *that* table: a `Symbol` id means nothing without the table that minted it
/// (text identity is `(id, table)`). The round-trip gates used to hand the renderer a second pool — one that happened to
/// number the same alphabet the same way — and get away with it because a bare id let two tables stand
/// in for each other; the rendering then printed spellings that table never minted. That is also why
/// this returns the pool by **ownership** and not by clone: cloning a pool mints a fresh token
/// (a clone is a new table), so the only table that can travel out of here as "the
/// corpus's table" is the one that minted the corpus.
pub fn corpus_with_table(seed: u64, n: usize) -> (Vec<Case>, TextIntern) {
    let mut rng = Rng::new(seed);
    let mut tx = Texts::indexed();
    let cases = (0..n).map(|i| build_case(&mut rng, i, &mut tx)).collect();
    (cases, tx.into_pool())
}

/// The **wide-history** corpus: same generator, same policy / guard / pattern draws,
/// store of `history_len` events under a `horizon` the caller picks. The budget-vs-verdict
/// differential needs histories big enough that a 200-step call genuinely truncates — with
/// `corpus`'s 0.12-event stores it never would, and a differential that never truncates
/// proves nothing (gate G28's non-vacuity rule, applied here).
pub fn corpus_wide(seed: u64, n: usize, horizon: usize, history_len: usize) -> Vec<Case> {
    assert!(history_len <= horizon, "the store must be able to hold what the test appends");
    let mut rng = Rng::new(seed);
    let mut tx = Texts::indexed();
    (0..n)
        .map(|i| build_case_sized(&mut rng, i, &mut tx, horizon, Some(history_len)))
        .collect()
}

/// The same corpus, seeded identically, with text values spelled through a **bounded**
/// intern pool built from `caps`, plus the pool it used. The rng stream does not depend on
/// the cap, so two calls with different caps produce the same *logical* cases and only
/// representation differs — which is exactly what gate G27 needs to prove that eviction
/// bypass cannot move a verdict.
pub fn corpus_pooled(seed: u64, n: usize, caps: &crate::admit::Caps) -> (Vec<Case>, Texts) {
    let mut rng = Rng::new(seed);
    let mut tx = Texts::pooled(caps);
    let cases = (0..n).map(|i| build_case(&mut rng, i, &mut tx)).collect();
    (cases, tx)
}

fn gen_event(
    rng: &mut Rng,
    tx: &mut Texts,
    schema: &Schema,
    force_kind: Option<u32>,
) -> crate::value::Event {
    let kind = match force_kind {
        Some(k) => k as usize,
        None => rng.below(KIND_NAMES.len()),
    };
    // Field values are produced in the canonical pool order; `build_event` reorders
    // them into the kind's own declared order, so events genuinely differ per kind.
    let mut vals: Vec<(&str, Value)> = Vec::with_capacity(4);
    for (name, sort) in FIELDS.iter() {
        let v = match sort {
            Sort::Text => {
                let which = rng.below(tx.len());
                tx.value(which)
            }
            Sort::Int => Value::Int(rng.range(0, 4) as i64),
            Sort::Decimal => Value::dec(rng.range(1, 3) as i64),
            Sort::Bool => Value::Bool(rng.bool()),
            Sort::Entity => Value::Entity("@none".to_string()),
        };
        vals.push((name, v));
    }
    schema.build_event(KIND_NAMES[kind], &vals).expect("generated event") // panic-ok: corpus generator; `vals` is built from the same FIELDS table the schema was built
}

fn gen_guard(rng: &mut Rng, tx: &mut Texts) -> GuardNode {
    match rng.below(6) {
        0 => eq_atom(rng, tx),
        1 => cmp_atom(rng),
        2 => g_not(eq_atom(rng, tx)),
        3 => g_and(eq_atom(rng, tx), cmp_atom(rng)),
        4 => g_or(cmp_atom(rng), eq_atom(rng, tx)),
        _ => g_and(cmp_atom(rng), g_not(cmp_atom(rng))),
    }
}

fn eq_atom(rng: &mut Rng, tx: &mut Texts) -> GuardNode {
    let field = match rng.below(3) {
        0 => "act",
        1 => "ok",
        _ => "act",
    };
    let lit = if field == "act" {
        let which = rng.below(tx.len());
        tx.value(which)
    } else {
        Value::Bool(rng.bool())
    };
    let op = if rng.bool() { CmpOp::Eq } else { CmpOp::Ne };
    g_cmp(g_field(field), op, g_lit(lit))
}

fn cmp_atom(rng: &mut Rng) -> GuardNode {
    let field = if rng.bool() { "n" } else { "amt" };
    let lit = if field == "n" {
        Value::Int(rng.range(0, 4) as i64)
    } else {
        Value::dec(rng.range(1, 3) as i64)
    };
    let op = *rng.pick(&[CmpOp::Lt, CmpOp::Le, CmpOp::Gt, CmpOp::Ge, CmpOp::Eq, CmpOp::Ne]);
    g_cmp(g_field(field), op, g_lit(lit))
}

fn gen_pattern(rng: &mut Rng, gids: &[u32]) -> Pattern {
    // root-level complement (law L1 territory): 15%
    let body = match rng.below(10) {
        0..=3 => gen_temporal(rng, gids),
        4..=5 => {
            let a = gen_temporal(rng, gids);
            let b = if rng.chance(50) { gen_temporal(rng, gids) } else { gen_regex(rng, gids, 1) };
            Pattern::Union(Box::new(a), Box::new(b))
        }
        6..=7 => Pattern::Union(Box::new(gen_regex(rng, gids, 2)), Box::new(gen_temporal(rng, gids))),
        _ => {
            let d = rng.range(1, 3);
            gen_regex(rng, gids, d)
        }
    };
    if rng.chance(15) {
        Pattern::Not(Box::new(body))
    } else {
        body
    }
}

fn gen_temporal(rng: &mut Rng, gids: &[u32]) -> Pattern {
    let g = *rng.pick(gids);
    let h = *rng.pick(gids);
    match rng.below(5) {
        0 => {
            let lo = rng.range(1, 2);
            let spread = rng.range(0, 5);
            let hi = rng.range(lo, lo + spread);
            pattern::past(lo, hi, g)
        }
        1 => pattern::past_open(rng.range(1, 3), g),
        2 => pattern::prev(rng.range(0, 6), g),
        3 => {
            let lo = rng.range(0, 2);
            let spread = rng.range(0, 5);
            let hi = rng.range(lo, lo + spread);
            pattern::since(lo, hi, g, h)
        }
        _ => {
            let cmp = *rng.pick(&[CountCmp::Eq, CountCmp::Le, CountCmp::Ge]);
            let k = rng.range(0, 4);
            if rng.chance(40) {
                pattern::count_since(g, cmp, k, h)
            } else {
                pattern::count(g, cmp, k)
            }
        }
    }
}

fn gen_regex(rng: &mut Rng, gids: &[u32], depth: usize) -> Pattern {
    if depth == 0 {
        return match rng.below(6) {
            0 => Pattern::All,
            1 => Pattern::Epsilon,
            2 => Pattern::Empty,
            _ => Pattern::Test(*rng.pick(gids)),
        };
    }
    match rng.below(6) {
        0 => Pattern::Seq(
            Box::new(gen_regex(rng, gids, depth - 1)),
            Box::new(gen_regex(rng, gids, depth - 1)),
        ),
        1 => Pattern::Union(
            Box::new(gen_regex(rng, gids, depth - 1)),
            Box::new(gen_regex(rng, gids, depth - 1)),
        ),
        2 => Pattern::Star(Box::new(gen_regex(rng, gids, depth - 1))),
        3 => Pattern::Star(Box::new(gen_regex(rng, gids, depth - 1))),
        _ => gen_regex(rng, gids, depth - 1),
    }
}

/// Number of guard atoms a rule references (mirrors `admit`'s accounting so
/// generator can stay inside the cap without a second implementation of the cap).
pub fn atoms_of(policy: &Policy, tail: &Pattern) -> usize {
    let mut ids = Vec::new();
    pattern::guard_ids(tail, &mut ids);
    ids.iter()
        .map(|g| crate::guard::count_atoms(&policy.guards[*g as usize].root))
        .sum()
}
