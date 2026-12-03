// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! The deliberately naive reference evaluator — the differential oracle. Built only under
//! `cfg(test)` or `--features reference`; it is not in the default public API (see the module
//! gate in `lib.rs` and the consumer-build check in `tools/check-default-surface.sh`).
//!
//! Readability over speed, on purpose. This is a transliteration of the *spec* into
//! the dumbest code that could possibly be right: word slices, explicit split
//! enumeration, no state reuse, no bitsets, guards re-resolved **by field name** against the schema on
//! every atom (the engine re-resolves nothing: it holds validated indices). The two implementations
//! share only the input AST, which is what makes their agreement informative
//! interpreter … catches spec / engine divergence, which a checker cannot").
//!
//! Cost is deliberately bad: `Seq` enumerates every split point and `Star` enumerates
//! every factorization, so a length-12 word over a nested `Star` is exponential. The corpus keeps words
//! short enough for that to finish in milliseconds. The cost is now also **counted** (D2, metered
//! iteration): every word element examined and every pattern / guard node visited charges one
//! [`report::Steps`] unit — the same meter the kernel charges — so a reference leg can be compared with
//! the engine's step count instead of being free.
//!
//! **Two legs, one interpreter, two different questions.** [`decide`] answers the **unkeyed** question:
//! the word is the whole retained store, and a `key.` atom is a panic because this leg has no key in
//! scope to resolve it against. [`decide_keyed`] answers the question a `partition by` rule actually
//! asks: the word is **that key's own retained events** — the entries the rule's `feeds` route to the
//! asked key — and a `key.<field>` atom resolves against the **candidate's** coordinate for `<field>`.
//! The unkeyed leg is not a reference for a keyed rule, and an engine answer that differs from it is
//! not by itself a wrong verdict; that is the semantic ruling recorded in
//! `tests/fault_retention_polarity.rs`, where three keyed `Allow`s in a 512-event
//! corpus turned out to be the two legs answering different questions, proven by probe.
//! A `Store` only ever holds what retention left in it, so this leg ranges over the key's own events
//! **as retained** (D6's (b), the retained store). Whether an *absence* over that word is assertable
//! after retention took some of the key's own feeders is a different law — D6's (c), the per-key
//! attestation — and it is asserted by the kernel's own availability arms, not here: the reference is
//! the answer to the question, never the proof that the answer may be given.
//!
//! The keyed leg is **metered**: it takes a budget, and when the meter runs out it answers `None` with
//! [`ReferenceRefusal::MeterExhausted`] rather than answering from a walk it did not finish. The unkeyed
//! leg keeps an effectively unlimited budget, so no existing arm's answer moves.
//!
//! The oracle answers only `Allow`/`Deny`: when it has the whole word in hand, `Uncertified` is not in
//! its vocabulary. That asymmetry is the point — the engine's honest refusal has no counterpart here,
//! which is why gate G4 is checked against engine alone. A reference that cannot finish its walk refuses
//! (`KeyedAnswer::refused`), which is a property of the *meter*, not a verdict about the policy.

use crate::admit::{Mode, PartitionDecl, Policy, Rule};
use crate::guard::{CmpOp, GuardNode, Operand};
use crate::pattern::{CountCmp, Pattern};
use crate::report::Steps;
use crate::store::Store;
use crate::value::{Event, EventRef, Value};
use alloc::string::String;
use alloc::vec::Vec;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OracleVerdict {
    Allow,
    Deny,
}

impl OracleVerdict {
    pub fn is_deny(&self) -> bool {
        matches!(self, OracleVerdict::Deny)
    }
}

/// Why the keyed reference declined to answer. Not a verdict: a statement about the walk it was
/// asked to do, or about a rule it was handed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReferenceRefusal {
    /// The rule declares no `partition by`, so there is no key to range a word over. This leg is the
    /// wrong instrument for it — [`decide`] is the right one.
    NotPartitioned,
    /// A key or feed coordinate the rule names is not declared by the candidate's kind. `admit`
    /// refuses such a rule at load (`RefusalKind::PartitionScope`); a caller who hands the reference
    /// an un-admitted rule gets a refusal rather than a guessed coordinate.
    CoordinateUndeclared,
    /// The meter ran out. The reference refuses rather than answering from a partial walk — the same
    /// rule the kernel states as `Uncertified(BudgetExhausted)`.
    MeterExhausted,
}

/// What the keyed reference answered, and what it cost.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct KeyedAnswer {
    /// `Some` only when the walk finished. `None` means [`KeyedAnswer::refused`] says why.
    pub verdict: Option<OracleVerdict>,
    pub refused: Option<ReferenceRefusal>,
    /// Charged `Steps`: one per store entry examined and one per pattern / guard node visited
    /// (the same meter the kernel charges). Published even when the reference refused, so a refusal
    /// has a price tag.
    pub steps: usize,
    /// The population this key's word was built from: how many of the key's own events the store
    /// retains. This is the quantity the keyed claim's lookback is counted in (D6, one unit per bound).
    pub own_events: usize,
}

impl KeyedAnswer {
    fn refused(why: ReferenceRefusal, steps: &Steps, own_events: usize) -> Self {
        Self { verdict: None, refused: Some(why), steps: steps.used, own_events }
    }
}

/// Reference decision, **unkeyed**: the word is the whole retained store.
///
/// Polarity is applied the same one-line way as the engine, so disagreement localizes to the *language*,
/// not to the mode. For a `partition by` rule this is a *different claim* about a different word; use
/// [`decide_keyed`] as its reference.
pub fn decide(policy: &Policy, rule: &Rule, store: &Store, candidate: &Event) -> OracleVerdict {
    if let Some(k) = rule.applies_to {
        if candidate.kind != k {
            return OracleVerdict::Allow;
        }
    }
    // the store's field values live in its pool, so the reference interpreter reads
    // borrowed views (`value::EventRef`) rather than `&Event` per entry.
    let word: Vec<crate::value::EventRef<'_>> = store.entries().iter().map(|e| store.entry_ref(e)).collect();
    let inside = lang(policy, &rule.tail, &word);
    if rule.mode.violated_by(inside) {
        OracleVerdict::Deny
    } else {
        OracleVerdict::Allow
    }
}

/// Reference decision, **keyed**: the word is the asked key's own retained events and a `key.` atom
/// resolves against the candidate's coordinates.
///
/// The routing filter is the one `admit` resolved for the rule — `PartitionDecl::feeds`, defaulting to
/// the whole key tuple — restated here in the naive form on purpose: the engine routes with compiled
/// per-kind index tables and a hashed route tuple, this walks the store and compares values. Agreement
/// between the two is what makes the 82-arm keyed differential in `tests/fault_retention_polarity.rs`
/// a test of the engine's answer rather than of the engine's own definition of the word.
pub fn decide_keyed(policy: &Policy, rule: &Rule, store: &Store, candidate: &Event, budget: usize) -> KeyedAnswer {
    let decl = match &rule.partition {
        Some(d) => d,
        None => return KeyedAnswer::refused(ReferenceRefusal::NotPartitioned, &Steps::new(0), 0),
    };
    if let Some(k) = rule.applies_to {
        if candidate.kind != k {
            // The rule is not a claim about this candidate at all — same answer as the unkeyed leg.
            return KeyedAnswer { verdict: Some(OracleVerdict::Allow), refused: None, steps: 0, own_events: 0 };
        }
    }
    let key = match key_coordinates(policy, &decl.keys, candidate) {
        Some(k) => k,
        None => return KeyedAnswer::refused(ReferenceRefusal::CoordinateUndeclared, &Steps::new(0), 0),
    };
    let mut steps = Steps::new(budget);
    let word = match routed_word(policy, decl, candidate, store, &mut steps) {
        Some(w) => w,
        None => return KeyedAnswer::refused(ReferenceRefusal::MeterExhausted, &steps, 0),
    };
    let own_events = word.len();
    let inside = {
        let mut run = Run { key: Some(&key), steps: &mut steps };
        lang_at(policy, &mut run, &rule.tail, &word)
    };
    match inside {
        Some(inner) => KeyedAnswer {
            verdict: Some(if rule.mode.violated_by(inner) { OracleVerdict::Deny } else { OracleVerdict::Allow }),
            refused: None,
            steps: steps.used,
            own_events,
        },
        None => KeyedAnswer::refused(ReferenceRefusal::MeterExhausted, &steps, own_events),
    }
}

/// The candidate's value for each declared key coordinate, by name: what a `key.<field>` atom means.
fn key_coordinates(policy: &Policy, keys: &[String], candidate: &Event) -> Option<KeyScope> {
    let mut coords: Vec<(String, Value)> = Vec::with_capacity(keys.len());
    for name in keys {
        let i = policy.schema.kind(candidate.kind)?.field_index(name)?;
        coords.push((name.clone(), candidate.fields[i].clone()));
    }
    Some(KeyScope { coords })
}

/// The word a keyed rule ranges over: every retained entry this rule routes to the asked key. An entry
/// counts when its kind declares every feed coordinate and its value for each one equals the
/// candidate's — `admit`'s `KindPlan` check, spelled out as a walk.
fn routed_word<'a>(
    policy: &Policy,
    decl: &PartitionDecl,
    candidate: &Event,
    store: &'a Store,
    steps: &mut Steps,
) -> Option<Vec<EventRef<'a>>> {
    let feeds: &[String] = if decl.feeds.is_empty() { &decl.keys } else { &decl.feeds };
    let cand_kind = policy.schema.kind(candidate.kind)?;
    let mut feed_index: Vec<usize> = Vec::with_capacity(feeds.len());
    for f in feeds {
        feed_index.push(cand_kind.field_index(f)?);
    }
    let want: Vec<&Value> = feed_index.iter().map(|i| &candidate.fields[*i]).collect();
    let mut word: Vec<EventRef<'_>> = Vec::new();
    for e in store.entries() {
        if !steps.charge(1) {
            return None;
        }
        let kind = match policy.schema.kind(e.kind()) {
            Some(k) => k,
            None => continue,
        };
        let mut holds = true;
        let mut slots: Vec<usize> = Vec::with_capacity(feeds.len());
        for f in feeds {
            match kind.field_index(f) {
                Some(i) => slots.push(i),
                None => {
                    holds = false;
                    break;
                }
            }
        }
        if !holds {
            continue;
        }
        let ev = store.entry_ref(e);
        if slots.iter().zip(want.iter()).all(|(i, w)| &ev.fields[*i] == *w) {
            word.push(ev);
        }
    }
    Some(word)
}

/// The candidate's key coordinates, and the meter for one walk. The unkeyed leg passes `key: None`,
/// which is what keeps `key.` atoms a refusal there instead of an absent coordinate.
struct Run<'a> {
    key: Option<&'a KeyScope>,
    steps: &'a mut Steps,
}

struct KeyScope {
    coords: Vec<(String, Value)>,
}

impl KeyScope {
    fn value(&self, name: &str) -> Option<&Value> {
        self.coords.iter().find(|(n, _)| n.as_str() == name).map(|(_, v)| v)
    }
}

/// `w ∈ ⟦P⟧`, metered. `None` means the meter ran out mid-walk: the caller must not read that as
/// `false`, which is the `fault-budget-settles-partial` bug class this file refuses to have.
fn lang_at(policy: &Policy, r: &mut Run<'_>, p: &Pattern, w: &[EventRef<'_>]) -> Option<bool> {
    if !r.steps.charge(1) {
        return None;
    }
    match p {
        Pattern::Empty => Some(false),
        Pattern::Epsilon => Some(w.is_empty()),
        Pattern::All => Some(true),
        Pattern::Test(g) => {
            if w.len() != 1 {
                return Some(false);
            }
            guard_at(policy, r, *g, w[0])
        }
        Pattern::Seq(a, b) => {
            let mut unfinished = false;
            for split in 0..=w.len() {
                if !r.steps.charge(1) {
                    unfinished = true;
                    break;
                }
                match lang_at(policy, r, a, &w[..split]) {
                    None => {
                        unfinished = true;
                        break;
                    }
                    Some(false) => continue,
                    Some(true) => {}
                }
                match lang_at(policy, r, b, &w[split..]) {
                    None => {
                        unfinished = true;
                        break;
                    }
                    Some(true) => return Some(true),
                    Some(false) => {}
                }
            }
            if unfinished {
                None
            } else {
                Some(false)
            }
        }
        Pattern::Union(a, b) => {
            let left = lang_at(policy, r, a, w);
            if left == Some(true) {
                return Some(true);
            }
            let right = lang_at(policy, r, b, w);
            if right == Some(true) {
                return Some(true);
            }
            if left.is_none() || right.is_none() {
                None
            } else {
                Some(false)
            }
        }
        Pattern::Star(inner) => {
            if w.is_empty() {
                return Some(true);
            }
            // Try every first factor, then recurse on the rest. Empty factors are
            // dropped for free (they contribute nothing to the word), so starting
            // range at 1 loses no factorization.
            let mut unfinished = false;
            for first in 1..=w.len() {
                if !r.steps.charge(1) {
                    unfinished = true;
                    break;
                }
                match lang_at(policy, r, inner, &w[..first]) {
                    None => {
                        unfinished = true;
                        break;
                    }
                    Some(false) => continue,
                    Some(true) => {}
                }
                match lang_at(policy, r, p, &w[first..]) {
                    None => {
                        unfinished = true;
                        break;
                    }
                    Some(true) => return Some(true),
                    Some(false) => {}
                }
            }
            if unfinished {
                None
            } else {
                Some(false)
            }
        }
        // Span-level complement: legal only at the tail root, where the engine
        // eliminates it into the mode by law L1. Their agreement is gate G7.
        Pattern::Not(inner) => {
            if has_nested_boolean(policy, inner) {
                panic!("oracle: `~`/`&` below the tail root is refused at load; the corpus must not generate it"); // panic-ok: reference oracle over the generated corpus; a generator invariant, not user input
            }
            lang_at(policy, r, inner, w).map(|b| !b)
        }
        Pattern::Intersect(..) => panic!("oracle: `&` is refused at load in this slice"), // panic-ok: see the line above; the shape is refused by admit before any evaluator sees it

        Pattern::Past { lo, hi, guard } => {
            let start = match hi {
                Some(h) => w.len().saturating_sub(*h),
                None => 0,
            };
            let mut n = 0usize;
            for i in start..w.len() {
                if !r.steps.charge(1) {
                    return None;
                }
                match guard_at(policy, r, *guard, w[i]) {
                    Some(true) => n += 1,
                    Some(false) => {}
                    None => return None,
                }
            }
            Some(n >= *lo)
        }
        Pattern::Prev { k, guard } => {
            if w.len() <= *k {
                return Some(false);
            }
            guard_at(policy, r, *guard, w[w.len() - 1 - k])
        }
        Pattern::Since { lo, hi, anchor, body } => {
            for j in 0..w.len() {
                if !r.steps.charge(1) {
                    return None;
                }
                let dist = w.len() - 1 - j;
                if dist < *lo {
                    continue;
                }
                if let Some(h) = hi {
                    if dist > *h {
                        continue;
                    }
                }
                match guard_at(policy, r, *anchor, w[j]) {
                    Some(true) => {}
                    Some(false) => continue,
                    None => return None,
                }
                let mut ok = true;
                for i in j + 1..w.len() {
                    if !r.steps.charge(1) {
                        return None;
                    }
                    match guard_at(policy, r, *body, w[i]) {
                        Some(true) => {}
                        Some(false) => {
                            ok = false;
                            break;
                        }
                        None => return None,
                    }
                }
                if ok {
                    return Some(true);
                }
            }
            Some(false)
        }
        Pattern::Count { guard, cmp, k, anchor } => {
            // Region: after the most recent anchor match, or the whole word if
            // trace contains no anchor at all (our `since` reading).
            let mut start = 0usize;
            if let Some(a) = anchor {
                for j in 0..w.len() {
                    if !r.steps.charge(1) {
                        return None;
                    }
                    match guard_at(policy, r, *a, w[j]) {
                        Some(true) => start = j + 1,
                        Some(false) => {}
                        None => return None,
                    }
                }
            }
            let mut n = 0usize;
            for i in start..w.len() {
                if !r.steps.charge(1) {
                    return None;
                }
                match guard_at(policy, r, *guard, w[i]) {
                    Some(true) => n += 1,
                    Some(false) => {}
                    None => return None,
                }
            }
            Some(cmp.apply(n, *k))
        }
    }
}

/// `w ∈ ⟦P⟧`, unmetred (the shape every G1 / G14 / G7 arm was written against): same interpreter,
/// `usize::MAX` budget, no key in scope.
pub fn lang(policy: &Policy, p: &Pattern, w: &[EventRef<'_>]) -> bool {
    let mut steps = Steps::new(usize::MAX);
    let mut r = Run { key: None, steps: &mut steps };
    match lang_at(policy, &mut r, p, w) {
        Some(b) => b,
        // panic-ok: an unlimited meter is not exhaustible by a finite corpus (each charge is at least one
        // unit of real work); if this ever fires, the corpus shape outran `usize::MAX` charges.
        None => panic!("oracle: the unmetred reference leg reported an exhausted meter"), // panic-ok: the arm must stop rather than be handed a guessed verdict from an unfinished walk
    }
}

/// True if `inner` contains a `~`/`&` anywhere (the oracle only supports the root one).
fn has_nested_boolean(policy: &Policy, p: &Pattern) -> bool {
    let _ = policy;
    match p {
        Pattern::Not(_) | Pattern::Intersect(..) => true,
        Pattern::Seq(a, b) | Pattern::Union(a, b) => has_nested_boolean(policy, a) || has_nested_boolean(policy, b),
        Pattern::Star(a) => has_nested_boolean(policy, a),
        _ => false,
    }
}

/// Guard interpretation, resolved **by name** every time. A missing field is a panic
/// ("the oracle refuses to answer"), never a silent false: that conversion is the bug
/// class `guard.rs` exists to prevent.
fn guard_at(policy: &Policy, r: &mut Run<'_>, gid: u32, ev: EventRef<'_>) -> Option<bool> {
    let g = policy
        .guards
        .get(gid as usize)
        .unwrap_or_else(|| panic!("oracle: guard id {gid} is not in the policy")); // panic-ok: the oracle walks ids that `pattern::guard_ids` produced from the same policy
    node_at(policy, r, &g.root, ev)
}

fn node_at(policy: &Policy, r: &mut Run<'_>, node: &GuardNode, ev: EventRef<'_>) -> Option<bool> {
    if !r.steps.charge(1) {
        return None;
    }
    match node {
        GuardNode::True => Some(true),
        GuardNode::False => Some(false),
        GuardNode::And(a, b) => {
            match node_at(policy, r, a, ev) {
                Some(true) => {}
                Some(false) => return Some(false),
                None => return None,
            }
            node_at(policy, r, b, ev)
        }
        GuardNode::Or(a, b) => {
            match node_at(policy, r, a, ev) {
                Some(false) => {}
                Some(true) => return Some(true),
                None => return None,
            }
            node_at(policy, r, b, ev)
        }
        GuardNode::Not(a) => node_at(policy, r, a, ev).map(|b| !b),
        GuardNode::Atom(atom) => {
            let l = match operand_at(policy, r, &atom.lhs, ev) {
                Some(v) => v,
                None => return None,
            };
            let rr = match operand_at(policy, r, &atom.rhs, ev) {
                Some(v) => v,
                None => return None,
            };
            Some(compare(&l, atom.op, &rr))
        }
    }
}

fn operand_at(policy: &Policy, r: &Run<'_>, op: &Operand, ev: EventRef<'_>) -> Option<Value> {
    match op {
        Operand::Lit(v) => Some(v.clone()),
        Operand::KeyField(name) => match r.key {
            Some(k) => match k.value(name) {
                Some(v) => Some(v.clone()),
                // `admit::partition_plan` refuses a `key.<field>` atom naming a coordinate the rule's
                // `partition by` does not declare, so on an admitted rule this is unreachable.
                None => panic!("oracle: keyed reference has no coordinate `{name}` in the key tuple it was handed"), // panic-ok: a hand-built rule gets a stop, never a guessed coordinate
            },
            // The unkeyed leg is the reference for unkeyed programs (G1 / G14 corpora); a `key.` atom
            // can only come from a partitioned rule, and this leg has no key to resolve it against.
            None => panic!("oracle: guard references `key.{name}`; `oracle::decide` is the unkeyed reference and has no key in scope, so it refuses to answer rather than guessing a coordinate; the keyed reference is `oracle::decide_keyed`, and the keyed kernel paths are `eval::decide_keyed_cold` and `tests/g22_key_isolation.rs`"), // panic-ok: it stops rather than guessing — `decide_keyed` is the leg that has a key
        },
        Operand::Field(name) => {
            let kind = policy
                .schema
                .kind(ev.kind)
                .unwrap_or_else(|| panic!("oracle: event kind {} is not declared", ev.kind)); // panic-ok: events come from `Schema::build_event`, which can only name a declared kind
            match kind.field_index(name) {
                Some(i) => Some(ev.fields[i].clone()),
                None => panic!( // panic-ok: sort mismatch inside the oracle over generated events; schema typing makes it unreachable
                    "oracle: guard references field `{name}` which kind `{}` does not declare \
                     — admit should have refused this rule; the oracle refuses to answer",
                    kind.name
                ),
            }
        }
    }
}

/// Written out longhand, on purpose (the engine's `apply_cmp` is the compact version).
fn compare(lhs: &Value, op: CmpOp, rhs: &Value) -> bool {
    let ord = lhs.partial_cmp_same(rhs);
    match op {
        CmpOp::Eq => lhs == rhs,
        CmpOp::Ne => lhs != rhs,
        CmpOp::Lt => matches!(ord, Some(core::cmp::Ordering::Less)),
        CmpOp::Le => matches!(ord, Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal)),
        CmpOp::Gt => matches!(ord, Some(core::cmp::Ordering::Greater)),
        CmpOp::Ge => matches!(ord, Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal)),
    }
}

/// Counting helper mirroring `CountCmp::apply`, kept so a mutation of the kernel's
/// comparator has a second place to be caught.
pub fn count_holds(cmp: CountCmp, counted: usize, k: usize) -> bool {
    match cmp {
        CountCmp::Eq => counted == k,
        CountCmp::Le => counted <= k,
        CountCmp::Ge => counted >= k,
    }
}

/// Mode duality, spelled out independently of `admit::Mode` (G7's spec statement).
pub fn violated_by(mode: Mode, inside: bool) -> bool {
    match mode {
        Mode::Require => !inside,
        Mode::Forbid => inside,
    }
}
