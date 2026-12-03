// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Active-position simulation + per-construct resumable state.
//!
//! Two paths, and which one is hot matters
//!
//! * **commit (write) path** — every accepted rule's state is updated once per
//!   committed event (`commit`). This is where the work is; it is metered and counted
//!   (`commit_steps`, `event_visits`, `guard_evals`).
//! * **decide (read) path** — O(1) for the maintained subset: read a stored accept bit
//!   or a stored counter. `decide` allocates nothing and calls nothing that can grow
//!   structure, so budget exhaustion can never become a rebuild storm
//!   (invariant A1).
//!
//! Regex nodes become one **active-position NFA** per contiguous regex subtree: states
//! are pattern positions, the live set is a bitset, the accept bit is stored. Temporal
//! surface nodes become their designed carrier
//!
//! | construct | carried state | per commit |
//! |---|---|---|
//! | `Past{lo,hi}` | bit ring of `hi` slots + popcount | O(1) |
//! | `Prev{k}` | bit ring of `k+1` slots, read the oldest | O(1) |
//! | `Since{lo,hi}` | anchor bit ring + last body-violator position + in-range anchor count | O(1) |
//! | `Count{k}` | whole-history counter + anchored counter, saturating at `k+1` | O(1) |
//!
//! Every ring length is fixed at load from the pattern's declared parameters, so
//! reserve is a load-time number (G3) and eviction / resize at runtime is impossible.

use crate::guard::CompiledGuard;
use crate::partition::KeyCtx;
use crate::pattern::{self, CountCmp, Pattern, StateRepr, WindowRepr};
use crate::report::{Report, Steps};
use crate::value::EventRef;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

// ---------------------------------------------------------------- bitset

/// Bitset over NFA positions — the "active positions" set.
#[derive(Clone, Debug)]
pub struct Bitset {
    words: Vec<u64>,
}

impl Bitset {
    pub fn new(n_bits: usize) -> Self {
        Self { words: vec![0; (n_bits / 64) + 1] }
    }
    pub fn set(&mut self, i: usize) {
        self.words[i / 64] |= 1u64 << (i % 64);
    }
    pub fn get(&self, i: usize) -> bool {
        (self.words[i / 64] >> (i % 64)) & 1 == 1
    }
    pub fn clear(&mut self) {
        for w in self.words.iter_mut() {
            *w = 0;
        }
    }
    pub fn or_with(&mut self, other: &Bitset) {
        for (a, b) in self.words.iter_mut().zip(other.words.iter()) {
            *a |= b;
        }
    }
    pub fn bytes(&self) -> usize {
        self.words.capacity() * 8
    }
}

// ---------------------------------------------------------------- NFA

/// Label used for `All`'s self-loop ("always true").
pub const ANY_GUARD: u32 = u32::MAX;

#[derive(Clone, Debug)]
pub struct Labeled {
    pub from: u32,
    pub guard: u32,
    pub to: u32,
}

/// Frozen position NFA. Built once at load; the runtime only indexes it.
#[derive(Clone, Debug)]
pub struct Nfa {
    pub n_states: usize,
    pub start: u32,
    pub accept: u32,
    labeled: Vec<Labeled>,
    /// epsilon-closure of each state (including itself), precomputed at load.
    closure: Vec<Bitset>,
}

struct NfaBuilder {
    n: usize,
    eps: Vec<(u32, u32)>,
    labeled: Vec<Labeled>,
}

impl NfaBuilder {
    fn fresh(&mut self) -> u32 {
        let s = self.n as u32;
        self.n += 1;
        s
    }
    fn eps(&mut self, from: u32, to: u32) {
        self.eps.push((from, to));
    }
    fn edge(&mut self, from: u32, guard: u32, to: u32) {
        self.labeled.push(Labeled { from, guard, to });
    }
}

/// Compile a **regex-only** subtree. The shape check (`pattern::shape_error`)
/// guarantees no temporal node sits inside `Seq`/`Star`, and `admit` has already
/// refused `Not`/`Intersect`, so those arms are unreachable.
pub fn build_nfa(p: &Pattern) -> Nfa {
    let mut b = NfaBuilder { n: 0, eps: Vec::new(), labeled: Vec::new() };
    let (start, accept) = build(p, &mut b);
    let n = b.n;
    let mut closure = Vec::with_capacity(n);
    for s in 0..n {
        let mut bs = Bitset::new(n);
        bs.set(s);
        loop {
            let snap = bs.clone();
            let mut grew = false;
            for (from, to) in b.eps.iter() {
                if snap.get(*from as usize) && !snap.get(*to as usize) {
                    bs.set(*to as usize);
                    grew = true;
                }
            }
            if !grew {
                break;
            }
        }
        closure.push(bs);
    }
    Nfa { n_states: n, start, accept, labeled: b.labeled, closure }
}

fn build(p: &Pattern, b: &mut NfaBuilder) -> (u32, u32) {
    match p {
        Pattern::Test(g) => {
            let (i, o) = (b.fresh(), b.fresh());
            b.edge(i, *g, o);
            (i, o)
        }
        Pattern::All => {
            // Σ*: a self-loop that consumes any event, plus an ε path (it matches ε).
            let i = b.fresh();
            let s = b.fresh();
            let o = b.fresh();
            b.eps(i, s);
            b.edge(s, ANY_GUARD, s);
            b.eps(s, o);
            b.eps(i, o);
            (i, o)
        }
        Pattern::Epsilon => {
            let (i, o) = (b.fresh(), b.fresh());
            b.eps(i, o);
            (i, o)
        }
        Pattern::Empty => {
            let (i, o) = (b.fresh(), b.fresh()); // deliberately unconnected
            (i, o)
        }
        Pattern::Seq(a, c) => {
            let (ai, ao) = build(a, b);
            let (ci, co) = build(c, b);
            b.eps(ao, ci);
            (ai, co)
        }
        Pattern::Union(a, c) => {
            let i = b.fresh();
            let o = b.fresh();
            let (ai, ao) = build(a, b);
            let (ci, co) = build(c, b);
            b.eps(i, ai);
            b.eps(i, ci);
            b.eps(ao, o);
            b.eps(co, o);
            (i, o)
        }
        Pattern::Star(inner) => {
            let i = b.fresh();
            let o = b.fresh();
            let (ii, io) = build(inner, b);
            b.eps(i, ii);
            b.eps(i, o); // nullable star
            b.eps(io, ii); // loop
            b.eps(io, o);
            (i, o)
        }
        Pattern::Not(_) | Pattern::Intersect(..) => {
            unreachable!("Not/Intersect are refused at load and never reach a carrier") // panic-ok: `admit`+`pattern::shape_error` reject both before a carrier is built (gate G5 pins the refusal)
        }
        Pattern::Past { .. } | Pattern::Prev { .. } | Pattern::Since { .. } | Pattern::Count { .. } => {
            unreachable!("temporal nodes never sit inside a regex subtree (pattern::shape_error)") // panic-ok: see `pattern::shape_error`; a nested temporal node is a load refusal, not a runtime shape
        }
    }
}

// ---------------------------------------------------------------- carriers

/// Bytes of the **upper coverage edge** every carrier carries (`Carrier::covered_through`).
/// It is state, so it is charged to the reserve like the rings are: `reserve_state_bytes`
/// adds it once per carrier and `Carrier::bytes_measured` reports it, which is what keeps
/// `predicted == measured == held` exact after (gates G3 / G19 / G25).
pub const WATERMARK_BYTES: usize = 8;

/// Bytes of the **lower coverage edge** (`Carrier::covered_from`), the second half of
///  interval. A span-bounded build starts at the newest end, so the region it has *not*
/// reached moves to the older side; the upper edge alone can no longer say "the required
/// span was covered" (gate G34). Charged to the reserve like the upper edge.
pub const COVERED_FROM_BYTES: usize = 8;

/// Both coverage edges, as the reserve charges them.
pub const COVERAGE_BYTES: usize = WATERMARK_BYTES + COVERED_FROM_BYTES;

/// Default [`Caps::max_witness_queue_bytes`] — the ceiling on the witness queues
/// (`WindowState::match_positions`, `SinceState::anchor_positions`), **per construct**.
///
/// The number is not arbitrary: it equals [`crate::admit::DEFAULT_MAX_DENIAL_PAYLOAD_BYTES`],
/// the ceiling on what a denial may *carry*. A queue may not reserve more witness positions
/// than a payload is allowed to hand over, because the surplus could never be read out — it
/// would be dead bytes. At default caps ([`crate::admit::Caps::max_window`] = 1 024)
/// declared window always fits under the cap, so the queue is exactly the ring and nothing
/// changes; the bound bites when a caller raises `max_window`, which is where
/// `4 bytes per ring slot` of would otherwise be an uncounted 5x (measured at
/// pin: 327 733 B per unpartitioned carrier at window 65 536 against 65 569 B earlier
///  row, gate G35). Past the cap the witness is **re-derived by
/// walking the ring** (`Report::witness_walks`): the cap buys bytes, never a shorter witness.
pub const DEFAULT_MAX_WITNESS_QUEUE_BYTES: usize = 8_192;

/// One carrier: the construct tree plus the **coverage interval** of the history it has
/// actually considered.
///
/// `[covered_from, covered_through]` is a closed interval of store positions the carrier has
/// *considered*: every position inside it was either folded into the carrier or provably
/// does not feed it. A fresh carrier has an empty interval (`covered_from > covered_through`,
/// written `covered_from = 0`, `covered_through = -1`). It is the only sound completeness
/// signal a carrier has: `dirty == false` means "retention has not invalidated the carrier",
/// **not** "the carrier covers the rule's span" (this slice — a budget-truncated carrier answered
/// `Allow` because the kernel inferred completeness from `dirty`).
///
/// Before the interval's lower edge was implied: every build scanned oldest→newest
/// the oldest retained position, so `covered_through` alone was enough. A **span-bounded
/// build** starts at the newest end and stops at the rule's declared span, so
/// uncovered region sits at the older edge and both edges must be recorded. A definite
/// verdict therefore requires the rule's required span to sit **inside** the interval
/// ([`Carrier::covers`]); short of that the only legal answer is `Uncertified`, and the next
/// metered scan **resumes at the edge it stopped at** instead of restarting, so repeated
/// small budgets converge to the answer a single large budget gives (gate G28(c), re-proved
/// under the direction flip by G34).
#[derive(Clone, Debug)]
pub struct Carrier {
    pub tree: NodeState,
    pub covered_through: i64,
    /// Oldest store position considered. Meaningless while the interval is empty,
    /// which is exactly `covered_from > covered_through`.
    pub covered_from: i64,
}

impl Carrier {
    fn fresh(tree: NodeState) -> Self {
        Self { tree, covered_through: -1, covered_from: 0 }
    }

    /// Mark position `pos` considered, extending the interval on whichever side the scan is
    /// running. Callers only ever mark positions **adjacent** to the interval they are
    /// walking (the commit cursor resumes above `covered_through`, a span-bounded scan steps
    /// downward one position at a time), so the interval stays contiguous and no hole can be
    /// papered over: a carrier that skipped a position simply does not reach it in either
    /// direction, and `covers` refuses to call it complete.
    pub fn mark_covered(&mut self, pos: i64) {
        if self.covered_from > self.covered_through {
            // empty interval: this is the first position considered
            self.covered_from = pos;
            self.covered_through = pos;
            return;
        }
        if pos > self.covered_through {
            self.covered_through = pos;
        }
        if pos < self.covered_from {
            self.covered_from = pos;
        }
    }

    /// The coverage interval, normalised (`from > through` = nothing considered).
    pub fn covered_span(&self) -> (i64, i64) {
        if self.covered_from > self.covered_through {
            (self.covered_through + 1, self.covered_through)
        } else {
            (self.covered_from, self.covered_through)
        }
    }

    /// Is this carrier allowed to answer a rule whose required span is `[req_from,
    /// req_through]`?
    ///
    /// **Units, stated once and used consistently:** the four position arguments are **store
    /// positions**; `needed_folds` is a count of **events of the stream this carrier reads**
    /// (the store, for a whole-store carrier; this key's own feed events, for a keyed one).
    /// For a sparse key they differ by the feed sparsity — see the span-unit note on
    /// [`crate::pattern::Span`], which also says which of the two is the soundness quantity
    /// and which is the cost quantity.
    ///
    /// **The interval rule, in one line:** the required span must sit inside the covered
    /// interval, *and* the carrier must have folded as many of its own positions as
    /// rule's declared span can reach — `needed_folds` — because a keyed carrier's rings are
    /// indexed by that key's own stream, so "positions considered" is a store fact
    /// "positions folded" is the carrier fact, and a sparse key can consider thousands
    /// store positions while folding a handful of its own events.
    ///
    /// The fold requirement is waived exactly when the carrier considered everything
    /// store retains (`covered_from <= oldest_retained`): then there is no older history
    /// miss, however few of it fed this key. `needed_folds` is `None` for a rule whose
    /// carriers are not suffix-local (a regex subtree, a whole-history counter), where
    /// only sound completion is the second branch.
    ///  interval rule, keyed form, in one line: the required span must sit inside
    /// covered interval, **and** the carrier must have folded as many positions of its own
    /// stream as the declared span can reach — with one waiver, tested **first** because it is
    /// the case a warm decide actually takes: a carrier that considered everything the store
    /// retains cannot have missed older history, and the fold depth (a tree walk) need not be
    /// read at all. Same semantics as the disjunction it replaces, cheaper on the steady path
    /// (: the interval test was costing ~2 ns per key per
    /// decision).
    pub fn covers(
        &self,
        req_from: i64,
        req_through: i64,
        needed_folds: Option<usize>,
        oldest_retained: i64,
        windowed: bool,
    ) -> bool {
        if self.covered_through < req_through || self.covered_from > req_from {
            return false;
        }
        //  window posture: the interval is the whole proof (see PartitionTable:covers).
        if windowed {
            return true;
        }
        if self.covered_from <= oldest_retained {
            return true;
        }
        match (needed_folds, self.tree.folded_depth()) {
            (Some(d), Some(f)) => (f as usize) >= d,
            _ => false,
        }
    }

    /// Actual bytes held, both coverage edges included (the reserve predicts the same number).
    pub fn bytes_measured(&self) -> usize {
        self.tree.bytes_measured() + COVERAGE_BYTES
    }
}

impl core::ops::Deref for Carrier {
    type Target = NodeState;
    fn deref(&self) -> &NodeState {
        &self.tree
    }
}

impl core::ops::DerefMut for Carrier {
    fn deref_mut(&mut self) -> &mut NodeState {
        &mut self.tree
    }
}

/// `past[lo..hi](g)`: at least `lo` matches among the last `hi` positions
/// (`hi: None` = whole retained history).
#[derive(Clone, Debug)]
pub struct WindowState {
    ring: Vec<u8>,
    len: usize,
    lo: usize,
    guard: u32,
    count: i64,
    last_pos: i64,
    last_match: i64,
    committed: u64,
    /// Tier 1.5: this carrier belongs to one key, so the positions it sees are
    /// **subsequence** of the store. Rings are then indexed by the carrier's own commit
    /// count (`committed`), not by store position, or a sparse position would evict
    /// slot that is still inside the window. See the module comment.
    keyed: bool,
    /// the positions this window matched, **oldest first**, held in a bounded ring
    /// queue so a denial names its witnesses instead of re-walking the bit ring position by
    /// position.
    /// **4 940–5 000 ns per unpartitioned denial** at window 4 096 (`deny_rules7_*_plain`),
    /// against 40 ns for a plain allow.
    ///
    /// The queue is capacity `min(len, declared cap)` — the construct's own declared window
    /// or `Caps::max_witness_queue_bytes`, whichever is smaller, and never a growing `Vec`
    /// and it is charged to the reserve (`reserve_tree_bytes`), so the memory claim stays
    /// exact (`predicted == measured == held`). A position leaves the queue exactly when its
    /// bit leaves the ring, which is the bit `commit` already evicts, so the queue is O(1) per
    /// commit and never truncates a witness: when the cap is smaller than the ring and
    /// queue can no longer name every match, [`WindowState::witnesses`] **walks the ring**
    /// instead (`Report::witness_walks`). Speed, not correctness, is what the cap buys back.
    ///
    /// Keyed carriers leave it empty: a keyed ring is key-local and names no store position
    /// (the declared deviation in [`WindowState::witnesses`]), so the queue would be dead
    /// bytes in the per-key reserve.
    /// -b position tags for the keyed bit ring** (`load-priced, keyed only, posture only`).
    /// `match_positions[i]` is the **store position** of the own feed that last wrote ring slot `i`, so
    /// a read can ask "is this match still inside the declared window?" without re-walking the store.
    ///
    /// Why the bit ring needs tags at all (this corrects an earlier note that said the keyed `Past`
    /// carrier is always the aggregate): `pattern::state_repr` picks `StateRepr::Threshold` only when
    /// `hi > 4*lo + 24`, so the shapes that dominate this crate's keyed fixtures — `past(1,4)`
    /// included — take `StateRepr::Slots(hi)` and are served by **this** carrier. Under the window
    /// posture (`Caps::key_state_window > 0`) its `count` ages on the key's own stream, not on store
    /// positions, so a match whose feed left the window would still be counted: an over-deny no
    /// existing arm sees.
    ///
    /// **This is the same `Vec` as the witness queue, playing a second role.** A keyed carrier
    /// names no witness positions (the declared deviation in [`Self::witnesses`]), so for it the queue
    /// was dead bytes — `slots == 0` — and the position ring reuses that slot instead of adding
    /// field. That is deliberate, not convenience: the per-rule table ledger
    /// (`partition::KEY_TABLE_BOOKKEEPING_BYTES`) prices `size_of::<Option<Carrier>>()`, so a 24-byte
    /// field added to `WindowState` moves G54's pinned `key_state_reserve_bytes` (153 996 → 154 004)
    /// **with the posture off**, which G54 — an immutable gate — forbids. Reusing the `Vec` keeps
    /// only byte movement in the explicitly priced tag term. The two roles are separated by `keyed`
    /// the queue push / pop in `commit` and the queue readers run only for `!keyed`; the tag write
    /// read run only for [`Self::slot_tagged`].
    ///
    /// Cost, stated: the ring carrier is **already** window-proportional by the shipped design (its
    /// G38 control pin is literally `window + 32` B / key), and the representation crossover exists
    /// precisely because it is the cheaper exact carrier at small `hi`; the tags add `4 B` per ring
    /// slot to an `O(hi)` structure — a constant, not a new asymptotic class, and bounded by
    /// crossover to `20*lo + 152` B per key. The law (the **threshold** carrier is `4 x lo`
    /// independent of `hi`) is untouched.
    ///
    /// **Posture-conditional and keyed-only**, armed by the one decision
    /// `pattern::position_tags_armed`, exactly like `WindowAggState::match_pos`: with the posture off
    /// this is an empty `Vec` charging 0 B, and the carrier is byte-identical to the shipped build (G54 / G55 / G56's
    /// per-key pins do not move). Charged in `bytes()` and in the `Pattern::Past` ring arm
    /// `reserve_tree_bytes`; G38 pins both halves.
    match_positions: Vec<u32>,
    /// Ring-queue head and live length (`match_positions.len()` is the capacity). Unused by a keyed
    /// carrier, whose `match_positions` is a per-slot tag ring rather than a queue.
    match_head: usize,
    match_len: usize,
}

impl WindowState {
    fn new(
        lo: usize,
        hi: Option<usize>,
        guard: u32,
        keyed: bool,
        queue_cap: usize,
        tags: bool,
    ) -> Self {
        let len = match hi {
            Some(h) => h.max(1),
            None => 0,
        };
        // only a whole-store carrier can name store positions, so only it pays for
        // the witness queue (and only it is charged for it in the reserve), and the queue is
        // capped by the declared byte budget, not by the ring.
        // -b:** a **keyed** carrier under the window posture uses this same `Vec` the other way
        // round — one `u32` **store position per ring slot**, so a read can expire a match whose feed
        // left the window (see the field doc on `match_positions`). `len == 0` (an open `past[lo..]`,
        // a counter with no slot to expire) gets nothing, so `slot_tagged()` stays false and
        // carrier keeps the rebuild path rather than claiming an expiry it cannot compute.
        let slots = if keyed {
            if tags && len > 0 {
                len
            } else {
                0
            }
        } else {
            len.min(queue_cap)
        };
        Self {
            ring: vec![0u8; len],
            len,
            lo,
            guard,
            count: 0,
            last_pos: -1,
            last_match: -1,
            committed: 0,
            keyed,
            match_positions: vec![NO_POS; slots],
            match_head: 0,
            match_len: 0,
        }
    }

    /// Push a matched position onto the witness queue (capacity `match_positions.len()`,
    /// never grows). If the queue is already full it keeps the **newest** `cap` matches
    /// drops the oldest: the queue can lag the ring, it can never mis-name a position,
    /// [`WindowState::witnesses`] checks whether it is still complete before reading it.
    fn push_match(&mut self, pos: i64) {
        let cap = self.match_positions.len();
        if cap == 0 {
            return;
        }
        if self.match_len >= cap {
            self.pop_match(); // slide: the oldest queued match is the first to leave the ring
        }
        let at = (self.match_head + self.match_len) % cap;
        self.match_positions[at] = pos as u32;
        self.match_len += 1;
    }

    /// Drop the oldest matched position: the commit that leaves the window matched.
    fn pop_match(&mut self) {
        let cap = self.match_positions.len();
        if cap == 0 || self.match_len == 0 {
            return;
        }
        self.match_head = (self.match_head + 1) % cap;
        self.match_len -= 1;
    }

    fn commit(&mut self, pos: u64, ev: EventRef<'_>, guards: &[CompiledGuard], key: Option<&KeyCtx<'_>>, rep: &mut Report, steps: &mut Steps) {
        rep.event_visits += 1;
        rep.guard_evals += 1;
        steps.charge(1);
        let bit = guards[self.guard as usize].eval_resolved_commit(ev, key, rep);
        let p = pos as i64;
        if self.len > 0 {
            // Slot `i` currently holds the commit exactly `len` commits ago, which
            // new window excludes. For a keyed carrier "commits ago" is the right clock
            // (the key's stream is sparse in store positions); for a whole-store carrier
            // the two coincide.
            let i = self.slot(p);
            let old = self.ring[i];
            self.count -= old as i64;
            self.ring[i] = bit as u8;
            // -b: the tag travels with the slot, written at the same index on **every** commit
            // (a 0 bit also moves its slot's position, so a set bit's tag always names the feed that
            // set it). One write site, one index — the bit ring and its tags cannot disagree.
            if self.slot_tagged() {
                self.match_positions[i] = pos as u32;
            }
            if !self.keyed && !self.match_positions.is_empty() {
                // The evicted commit is the queue's front **when the queue is tracking every
                // match in the ring**; a capped queue may already have dropped it, so the pop
                // is conditional on the queue being complete rather than on the evicted bit
                // alone (`self.count` here is the match count after the eviction, before
                // new bit, so the evicted match was queued exactly when `match_len` covered it).
                if old == 1 && self.match_len as i64 == self.count + 1 {
                    self.pop_match();
                }
                if bit {
                    self.push_match(p);
                }
            }
        }
        self.count += bit as i64;
        self.last_pos = p;
        self.committed += 1;
        if bit {
            self.last_match = p;
        }
    }
    fn holds(&self) -> bool {
        self.count >= self.lo as i64
    }

    /// True when this carrier carries per-slot **store position** tags, i.e. when it can answer
    /// window question exactly. Set only for a keyed carrier of a bounded `past` under
    /// `pattern::position_tags_armed`; every other carrier keeps the rebuild path.
    fn slot_tagged(&self) -> bool {
        self.keyed && !self.match_positions.is_empty()
    }

    /// -b read-time expiry.** Does at least `lo` of the matches this ring holds sit at or
    /// above the window `floor`? `floor = newest_retained_position - W + 1`, passed by the caller
    /// (it is **never** stored on the carrier: `holds()` has other callers — commit-time evaluation,
    /// `Monitor::rebuild`, the cold arm, directory postings — that would read a stale floor left by
    /// previous decide). `floor = i64::MIN` means "no window" and reproduces [`Self::holds()`] bit for
    /// bit, which is the invariant gate G57 pins.
    ///
    /// Two bounds, both required, exactly as the design pins them: the match must still be inside
    /// construct's own quota (a bit in this ring *is* that bound — the ring holds the newest `len =
    /// hi` own feeds and nothing older), **and** its tag must satisfy `slot_pos[i] >= floor`.
    /// `>` would drop a feed sitting exactly on the floor; `floor = newest - W` would admit one that
    /// left it. G57's floor-boundary arm goes red for either mutation.
    fn holds_at(&self, floor: i64) -> bool {
        if self.lo == 0 {
            return true;
        }
        if !self.slot_tagged() {
            // No tags, no window knowledge: the caller may not ask this carrier a window question
            // (`PartitionTable::window_resident_exact` refuses to read it that way),
            // `floor == i64::MIN` is the "no window" reading of the same call.
            debug_assert!(floor == i64::MIN, "an untagged window carrier was asked for a floor");
            return self.holds();
        }
        if self.last_pos < floor {
            // **Exact expiry, free.** The newest own feed this carrier ever folded is below the floor,
            // so every slot's tag is too: the key **is** its initial state and there is nothing
            // count. This is the same fact turns into "an absent key costs a tag compare".
            return false;
        }
        if self.count < self.lo as i64 {
            // Cheap pre-filter: even counting every held match the threshold is not met.
            return false;
        }
        let mut n = 0usize;
        for i in 0..self.len {
            if self.ring[i] == 1 && (self.match_positions[i] as i64) >= floor {
                n += 1;
                if n >= self.lo {
                    return true;
                }
            }
        }
        false
    }

    /// The carrier holds matches it cannot name a store position for: a keyed ring's
    /// slots are this key's commit indices, and no position ring is charged to map them back. An
    /// unkeyed ring names every match it holds, so it never qualifies; a keyed ring holding **no**
    /// match does not either — that denial has no match position to want, and its read point stays
    /// its honest witness (the law gate G19 pins).
    fn holds_unnamed_match(&self) -> bool {
        self.keyed && self.count > 0
    }

    /// The same count [`Self::counted`] publishes, **restricted to the window**: the number a denial
    /// may quote when the verdict was taken at a floor. `floor = i64::MIN` returns `count` exactly.
    fn counted_at(&self, floor: i64) -> i64 {
        if floor == i64::MIN || !self.slot_tagged() {
            return self.count;
        }
        if self.last_pos < floor {
            return 0;
        }
        let mut n = 0i64;
        for i in 0..self.len {
            if self.ring[i] == 1 && (self.match_positions[i] as i64) >= floor {
                n += 1;
            }
        }
        n
    }
    /// Which ring slot this commit writes.
    fn slot(&self, pos: i64) -> usize {
        if self.keyed {
            (self.committed as usize) % self.len
        } else {
            (pos as usize) % self.len
        }
    }
    /// True when the queue names **every** match the ring holds, so reading it is the same
    /// answer as the walk. Both halves are read, not assumed: the queue length equals
    /// ring's live match count, and every queued position is still inside the window and still
    /// flagged in the ring. A queue capped by `Caps::max_witness_queue_bytes` can fall behind
    /// a wide window, and then the walk runs — a witness is re-derived, never truncated.
    fn queue_complete(&self) -> bool {
        if self.match_len as i64 != self.count {
            return false;
        }
        let oldest = self.last_pos - self.len as i64 + 1;
        let cap = self.match_positions.len();
        for k in 0..self.match_len {
            let q = self.match_positions[(self.match_head + k) % cap] as i64;
            if q < oldest || q > self.last_pos || self.ring[(q as usize) % self.len] != 1 {
                return false;
            }
        }
        true
    }

    /// The event indices this window matched (gate G19).
    ///
    /// A bounded window (`past[lo..hi]`) keeps a bit per position in `[p-hi+1, p]`, so
    /// it can name **every** match in its own lookback. An open window (`past[lo..]`)
    /// is a counter, not a bit ring — it has no per-position state to read back — so it
    /// names its newest match and the reason publishes the count; a checker re-derives
    /// the full set by scanning the retained history for `g`. Nothing is named when
    /// window matched nothing: that is the `Require` shape, and `NodeState::witnesses`
    /// falls back to the read point.
    fn witnesses(&self, out: &mut Vec<u32>) -> bool {
        if self.committed == 0 {
            return false;
        }
        if self.keyed {
            // Declared deviation (same shape as the open-`since` one below): a keyed
            // ring's slots are key-local, and mapping them back to store positions would
            // need a position ring (8 bytes per slot) on top of the bit ring, which is
            // reserve change. A keyed denial names its read point (an absolute position)
            // and publishes its count; the reason says the count is per key.
            // **Note:** that read point is *not* credited as the denial's evidence
            // when the denial is a match — `eval::fill_payload` refuses the citation and
            // discloses it (`Report::witness_citations_refused`), because the newest event
            // read need not satisfy any guard the rule mentions.
            return false;
        }
        if self.len == 0 {
            if self.last_match >= 0 {
                out.push(self.last_match as u32);
            }
            return false;
        }
        if !self.match_positions.is_empty() && self.queue_complete() {
            // the positions are already named, oldest first, and already inside
            // window (a position leaves the queue exactly when its bit leaves the ring).
            // Same set, same order, as the walk below — G31 asserts byte-identity.
            for k in 0..self.match_len {
                out.push(self.match_positions[(self.match_head + k) % self.match_positions.len()]);
            }
            return false;
        }
        // Only positions actually written can hold a 1 bit; the ring was zeroed at load.
        let oldest = (self.last_pos - self.len as i64 + 1).max(self.last_pos - self.committed as i64 + 1);
        let mut q = oldest;
        while q <= self.last_pos {
            if self.ring[(q as usize) % self.len] == 1 {
                out.push(q as u32);
            }
            q += 1;
        }
        // Either there is no queue (a keyed or open window, or a cap of 0) or the capped
        // queue could not name everything: the positions were re-derived. `Report::witness_walks`.
        true
    }
    /// Matches currently inside the window (for the denial reason).
    pub fn counted(&self) -> i64 {
        self.count
    }
    /// Positions this window has folded — the earlier fold depth, the number a span-bounded build
    /// has to reach before the carrier's rings hold everything the declared span can read.
    pub fn committed(&self) -> u64 {
        self.committed
    }
    fn bytes(&self) -> usize {
        self.ring.capacity()
            + 16
            // -b: for a keyed carrier under the posture this `Vec` is the position-tag ring rather
            // than the witness queue; either way it is charged exactly once here, and the reserve
            // charges it in the `Pattern::Past` ring arm (`witness_queue_bytes` is 0 for keyed,
            // tag term is not).
            + self.match_positions.capacity() * 4
    }
}

/// `prev[k](g)`: the event exactly `k` positions before the read point matches `g`.
#[derive(Clone, Debug)]
pub struct PrevState {
    ring: Vec<u8>,
    len: usize,
    k: usize,
    guard: u32,
    n: u64,
    last_pos: i64,
    /// Tier 1.5: keyed carrier, so `prev[k]` means "the k-th previous event **of this
    /// key**" and the ring is indexed by the carrier's own commit count.
    keyed: bool,
}

impl PrevState {
    fn new(k: usize, guard: u32, keyed: bool) -> Self {
        let len = k + 1;
        Self { ring: vec![0u8; len], len, k, guard, n: 0, last_pos: -1, keyed }
    }
    fn commit(&mut self, pos: u64, ev: EventRef<'_>, guards: &[CompiledGuard], key: Option<&KeyCtx<'_>>, rep: &mut Report, steps: &mut Steps) {
        rep.event_visits += 1;
        rep.guard_evals += 1;
        steps.charge(1);
        let bit = guards[self.guard as usize].eval_resolved_commit(ev, key, rep);
        let p = pos as i64;
        // Slot `n % (k+1)` held the commit k+1 back; no future read can need it.
        let i = if self.keyed {
            (self.n as usize) % self.len
        } else {
            (p as usize) % self.len
        };
        self.ring[i] = bit as u8;
        self.n += 1;
        self.last_pos = p;
    }
    fn holds(&self) -> bool {
        if self.n <= self.k as u64 {
            return false;
        }
        self.ring[self.read_slot()] == 1
    }
    /// Ring slot holding "the event k back in this carrier's own stream".
    fn read_slot(&self) -> usize {
        if self.keyed {
            ((self.n - 1 - self.k as u64) as usize) % self.len
        } else {
            ((self.last_pos - self.k as i64) as usize) % self.len
        }
    }
    /// `prev[k]` inspects exactly one position, `read_point - k`. It is named only when
    /// it matched (gate G19); when it did not match there is no matched index to name,
    /// and the read point is reported instead.
    fn witnesses(&self, out: &mut Vec<u32>) -> bool {
        if self.n <= self.k as u64 || self.keyed {
            // keyed: the slot is key-local, so no store position can be named (
            // `WindowState::witnesses`).
            return false;
        }
        let q = self.last_pos - self.k as i64;
        if self.ring[(q as usize) % self.len] == 1 {
            out.push(q as u32);
        }
        false
    }
    /// The keyed carrier holds the match in a key-local slot and names no store position for it
    /// (as [`WindowState::holds_unnamed_match`]); unkeyed, `prev[k]` names the one
    /// position it inspects.
    fn holds_unnamed_match(&self) -> bool {
        self.keyed && self.n > self.k as u64 && self.ring[self.read_slot()] == 1
    }

    /// The single position this carrier inspects, or -1 while the history is too short.
    pub fn inspected(&self) -> i64 {
        if self.n <= self.k as u64 {
            -1
        } else if self.keyed {
            // The k-th previous event of this key exists, but the carrier holds it in
            // key-local slot and names no store position for it (declared deviation).
            -2
        } else {
            self.last_pos - self.k as i64
        }
    }
    fn bytes(&self) -> usize {
        self.ring.capacity() + 16
    }
    /// Commits this carrier has folded (the earlier fold depth: `prev[k]` needs `k + 1`).
    pub fn committed(&self) -> u64 {
        self.n
    }
}

/// G21 mutation control. Off by default; shows the red run. Nothing else
/// the crate branches on this feature.
fn fault_weak_since() -> bool {
    cfg!(feature = "fault-weak-since")
}

///  mutation control for gate G39: the **threshold** carrier stops applying the window bound
/// and answers "`lo` matches seen is `lo` matches inside the window" — an approximation of
/// sliding count. It never panics and it never changes a witness; it just answers wrong, which is
/// exactly what G39's differential must catch (`divergences > 0`, a verdict mismatch, not
/// crash). Off by default; nothing else in the crate branches on it.
fn fault_approx_window() -> bool {
    cfg!(feature = "fault-approx-window")
}

/// `past[lo..hi](g)` on a carrier that names **no witness positions** (a keyed carrier
/// declared deviation is [`WindowState::witnesses`]): a **threshold ring** holding the positions
/// of the newest `lo` matches of this carrier's own stream.
///
/// Why this is exact rather than an approximation, in one line: the verdict is "at least `lo`
/// matches inside the last `hi` positions", and that is decided by the **`lo`-th newest match**
/// alone — it is inside the window iff every match older than it is too, and if it is outside,
/// so is everything older. So the carrier needs the newest `lo` match positions and nothing
/// else: bytes are `4 x lo`, **independent of `hi`**.
///
/// What it gives up, declared: the exact match count once the threshold is reached. `counted()`
/// saturates at `lo` and [`Self::count_saturated_at`] says so at the floor, so the denial reason publishes
/// `at least lo` instead of a number larger than `lo` — the same disclosure shape
/// [`CountState`] already uses (it saturates at `k+1`), and the verdict never depends on
/// saturated part. The window bound itself is never traded away: that trade is
/// `--features fault-approx-window`, and gate G39 shows the differential reddening on
/// **wrong verdict**.
#[derive(Clone, Debug)]
pub struct WindowAggState {
    /// Commit indices (this carrier's own stream, 0-based) of the newest `keep` matches, in ring
    /// order starting at `head` = oldest kept.
    matches: Vec<u32>,
    ///  position tags (load-priced; read by the window verdict since the change-b).** Store positions of
    /// feeds that produced each slot of `matches`, aligned **1:1** with it (capacity `keep`).
    /// `matches` is indexed by the carrier's own clock (commit indices), which says nothing about
    /// where in the retained store those events sat; this ring is what lets the read compare
    /// match's own feed against a store floor. It is sized by the carrier's **threshold**, never by
    /// the declared window: the verdict is "at least `lo` of this key's feeds sit inside the window",
    /// so the only feeds that need a position are the ones that produced the `lo` matches the verdict
    /// reads, plus the newest own feed (already carried by `last_pos`). A feed that produced no match
    /// cannot move a `>= lo` match count. Read by [`Self::holds_at`] / [`Self::counted_at`]
    /// floor-parameterised read `eval` uses for a resident keyed carrier under the posture;
    /// [`Self::holds`] / [`Self::counted`] stay tag-blind for the callers that have no window
    /// (commit-time evaluation, `Monitor::rebuild`, the cold arm, directory postings), so a verdict
    /// with the posture **off** is bit-identical to the one without tags.
    /// **Posture-conditional**: allocated (and charged) only when `pattern::position_tags_armed`
    /// says the keyed window posture is on; with the posture off this is an empty `Vec` costing 0 B
    /// and the carrier is byte-identical to the shipped build.
    match_pos: Vec<u32>,
    keep: usize,
    head: usize,
    filled: usize,
    lo: usize,
    hi: usize,
    guard: u32,
    /// Store position of the newest event folded (the read point every witness is measured
    /// against) and of the newest match.
    last_pos: i64,
    last_match: i64,
    /// Folds of this carrier's own stream — the earlier fold depth.
    committed: u64,
    ///  mutation control (gate G45): a real per-carrier buffer that the sizing formula
    /// does not charge.** Present only under `--features fault-unaccounted-carrier`. The
    /// deliberate part is that [`WindowAggState::bytes`], `state::reserve_tree_bytes`
    /// `admit`'s reserve all keep returning the same numbers with this field present, so every
    /// `predicted == measured == held` triple in the tree stays exactly 1.000 — that is
    /// defect class admitted the formula triple cannot see, and gate G45's live-byte probe
    /// is what reddens on it (G45).
    #[cfg(feature = "fault-unaccounted-carrier")]
    unaccounted: Vec<u8>,
}

/// Bytes the `fault-unaccounted-carrier` control gives every aggregate count carrier **without
/// charging them anywhere**. Named so G45 can print the drift and match it against the buffer.
#[cfg(feature = "fault-unaccounted-carrier")]
pub const FAULT_UNACCOUNTED_CARRIER_BYTES: usize = 256;

/// Fixed bookkeeping a [`WindowAggState`] charges beyond its ring. Named so `bytes()`
/// `reserve_tree_bytes` charge the same number (G3).
pub const WINDOW_AGG_FIXED_BYTES: usize = pattern::THRESHOLD_FIXED_BYTES;

impl WindowAggState {
    fn new(lo: usize, hi: usize, guard: u32, tags: bool) -> Self {
        Self {
            matches: vec![0u32; lo],
            // the tag ring exists only under the keyed window posture, and the **same**
            // load-time decision that prices it (`pattern::position_tags_armed`) decides whether it
            // is allocated. Off: `Vec::new()`, capacity 0, charged 0, bytes identical to the shipped build.
            match_pos: if tags { vec![0u32; lo] } else { Vec::new() },
            #[cfg(feature = "fault-unaccounted-carrier")]
            unaccounted: vec![0u8; FAULT_UNACCOUNTED_CARRIER_BYTES],
            keep: lo,
            head: 0,
            filled: 0,
            lo,
            hi,
            guard,
            last_pos: -1,
            last_match: -1,
            committed: 0,
        }
    }

    fn commit(&mut self, pos: u64, ev: EventRef<'_>, guards: &[CompiledGuard], key: Option<&KeyCtx<'_>>, rep: &mut Report, steps: &mut Steps) {
        rep.event_visits += 1;
        rep.guard_evals += 1;
        steps.charge(1);
        let bit = guards[self.guard as usize].eval_resolved_commit(ev, key, rep);
        let p = pos as i64;
        if bit && self.keep > 0 {
            // Index this event has in the carrier's own stream: that is the clock the window
            // ages on for a keyed carrier (the same clock `WindowState::slot` uses).
            let at = self.committed as u32;
            if self.filled == self.keep {
                self.head = ring_next(self.head, self.keep);
                self.filled -= 1;
            }
            // `(head + filled) % keep` without a divide — `keep` is a runtime field,
            // this is on the per-event path of every threshold carrier (the shape).
            let mut w = self.head + self.filled;
            if w >= self.keep {
                w -= self.keep;
            }
            self.matches[w] = at;
            // the position tag travels with the slot it belongs to, so the two rings can
            // never disagree — one write site, one index, `pos` is the **store** position of
            // feed that set the guard bit. With the posture off the ring is empty and there is
            // nothing to write (the same decision armed it, `pattern::position_tags_armed`).
            if !self.match_pos.is_empty() {
                self.match_pos[w] = pos as u32;
            }
            self.filled += 1;
            self.last_match = p;
        }
        // the newest-own-feed tag needs no ring and no new field. Every fold of a keyed
        // threshold carrier is one of the key's own feeds, so `last_pos` — already written here
        // already charged in `WINDOW_AGG_FIXED_BYTES` — *is* that tag; `newest_feed_pos` publishes
        // it. Match feeds get their own aligned slot above.
        self.last_pos = p;
        self.committed += 1;
    }

    /// The store position of the **newest own feed** folded into this carrier, i.e. `last_pos` read
    /// as a position tag rather than as a read point. Under the window posture every fold of
    /// keyed threshold carrier is one of the key's own feeds (`pattern::state_repr` selects
    /// `StateRepr::Threshold` only for a keyed carrier), so this single number is the tag exact
    /// expiry needs: newest tag below the floor means the key is at its initial state. It is
    /// charged inside `WINDOW_AGG_FIXED_BYTES` and published by `bytes()` through that constant.
    pub fn newest_feed_pos(&self) -> i64 {
        self.last_pos
    }

    /// The position tags, ring order — the same `head`/`filled` order as [`Self::matches`], so
    /// `match_positions()[i]` is the store position of the feed behind `matches()[i]`. Published for
    /// gates: the verdict path reads the rings through [`Self::holds_at`] / [`Self::counted_at`].
    pub fn match_positions(&self) -> &[u32] {
        &self.match_pos
    }

    /// Index in `matches` of the **`lo`-th newest** match — the one that decides the verdict.
    /// With a full ring that is the oldest slot held (`head`): every kept match is newer,
    /// every match *not* kept is older, so this single position separates "at least `lo` inside
    /// the window" from "fewer than `lo` inside it".
    fn threshold_slot(&self) -> usize {
        self.head
    }

    /// Does the match recorded at `matches[i]` still sit inside the declared window?
    fn in_window(&self, at: u32) -> bool {
        // Newest folded index is `committed - 1`; the window is the last `hi` indices.
        (self.committed as i64 - 1 - at as i64) < self.hi as i64
    }

    fn holds(&self) -> bool {
        if self.lo == 0 {
            // "at least 0 matches" is satisfied by every history, including an empty one
            // ring form reaches the same answer through `count >= 0`.
            return true;
        }
        if self.filled < self.lo {
            // Fewer than `lo` matches have ever been folded, and the ring holds all of them.
            return false;
        }
        if fault_approx_window() {
            // The control: "seen `lo`" for "`lo` inside the window". Wrong verdict, no panic.
            return true;
        }
        self.in_window(self.matches[self.threshold_slot()])
    }

    /// True when this carrier carries position tags, i.e. it can answer a window question exactly.
    fn tagged(&self) -> bool {
        !self.match_pos.is_empty()
    }

    /// -b read-time expiry**, the same law as [`WindowState::holds_at`] on the ring form:
    /// recorded match counts iff it is inside the construct's own quota (`c > committed - hi`,
    /// existing `in_window` bound) **and** its tag satisfies `match_pos[slot] >= floor`. `floor` is
    /// an ARGUMENT, never a carrier field, and `i64::MIN` reproduces [`Self::holds()`] exactly.
    ///
    /// Why reading only the newest `keep` slots is complete: matches age monotonically — a fold can
    /// only append a match newer than every match the ring holds — so a match that is inside
    /// window is never older than one that is outside it. If the ring's `lo`-th newest match is
    /// outside, so is everything the ring dropped.
    fn holds_at(&self, floor: i64) -> bool {
        if self.lo == 0 {
            return true;
        }
        if !self.tagged() {
            debug_assert!(floor == i64::MIN, "an untagged threshold carrier was asked for a floor");
            return self.holds();
        }
        if self.last_pos < floor {
            // Exact expiry, free: the newest own feed is below the floor, so no match of this key can
            // be inside the window. The key is its initial state.
            return false;
        }
        if self.filled < self.lo {
            return false;
        }
        let mut n = 0usize;
        for k in 0..self.filled {
            let i = self.head + k;
            let i = if i >= self.keep { i - self.keep } else { i };
            if self.in_window(self.matches[i]) && (self.match_pos[i] as i64) >= floor {
                n += 1;
                if n >= self.lo {
                    return true;
                }
            }
        }
        false
    }

    /// The window-restricted form of [`Self::counted`]: the number a denial may quote when
    /// verdict was taken at a floor. Saturates at `lo` exactly as `counted()` does.
    fn counted_at(&self, floor: i64) -> u64 {
        if floor == i64::MIN || !self.tagged() {
            return self.counted();
        }
        if self.keep == 0 || self.last_pos < floor {
            return 0;
        }
        let mut n = 0u64;
        for k in 0..self.filled {
            let i = self.head + k;
            let i = if i >= self.keep { i - self.keep } else { i };
            if self.in_window(self.matches[i]) && (self.match_pos[i] as i64) >= floor {
                n += 1;
            }
        }
        n
    }

    /// Matches inside the window, **saturating at `lo`** (see [`Self::count_saturated_at`]). Exact
    /// below the threshold: while the ring is not full it holds every match this carrier ever
    /// saw, so counting the ones inside the window is the window count.
    fn counted(&self) -> u64 {
        if self.keep == 0 {
            return 0;
        }
        let mut n = 0u64;
        for k in 0..self.filled {
            if self.in_window(self.matches[(self.head + k) % self.keep]) {
                n += 1;
            }
        }
        n
    }

    /// True when the ring is full and the window holds every match it keeps, i.e. the real
    /// match count may be larger than `counted()` reports. The denial reason says so in words;
    /// the verdict does not read this. The floor argument is the window's floor — there is no
    /// floor-free reading, which is why this predicate takes one.
    fn count_saturated_at(&self, floor: i64) -> bool {
        self.keep > 0 && self.filled == self.keep && self.holds_at(floor)
    }

    fn witnesses(&self, _out: &mut Vec<u32>) -> bool {
        // Keyed slots are key-local, so no store position can be named — the same declared
        // deviation [`WindowState::witnesses`] documents for the ring form, which is why
        // two representations produce **identical** witness sets (gate G39). The empty set is
        // not filled in with the read point for a match denial; see
        // `eval::fill_payload`.
        false
    }
    /// Every match this carrier holds sits in a key-local slot: a threshold carrier is built only for
    /// a keyed carrier (`pattern::state_repr`), so the unnamed-match rule applies whenever it holds a match. The
    /// position tags (`match_pos`) exist only under the keyed **window** posture and are read by the
    /// verdict, never by the disclosure: making the witness set posture-dependent would break gate
    /// G39's law that the two representations agree on witnesses.
    fn holds_unnamed_match(&self) -> bool {
        self.filled > 0 || self.counted() > 0
    }

    pub fn committed(&self) -> u64 {
        self.committed
    }

    pub fn last_match(&self) -> i64 {
        self.last_match
    }

    fn bytes(&self) -> usize {
        self.matches.capacity() * 4 + self.match_pos.capacity() * 4 + WINDOW_AGG_FIXED_BYTES
    }
}

/// `body since[lo..hi] anchor` on a carrier that names no witness positions: an **anchor delay
/// line** plus one position slot.
///
/// `since` is an existential over anchors, so the only anchor that can witness it is
/// **newest one at distance `>= lo`**: a body violation at `v` disqualifies everything older
/// than `v`, and an anchor farther than `hi` disqualifies everything older than it. Keeping that
/// single anchor costs a delay line — the anchor bits of the last `lo + 1` positions, which is
/// how the carrier notices an anchor reaching distance `lo` — and no window-sized table. Bytes
/// depend on `lo`, not on `hi`.
///
/// What it gives up, declared: the exact number of anchors inside the window. `counted()`
/// saturates at 1 (which is all the verdict `in_range >= 1` reads) and the reason publishes
/// anchor it counted. That is the disclosure cost of window-independent state for `since`,
/// G39 prices it by comparing verdicts and witnesses, which do not move.
#[derive(Clone, Debug)]
pub struct SinceAggState {
    /// Anchor bits of the last `dlen = lo + 1` positions, written at `fold_index % dlen`. Read
    /// exactly once per position, when that position reaches distance `lo`.
    delay: Vec<u8>,
    dlen: usize,
    /// the delay slot the **next** fold writes, i.e. `committed % dlen`, maintained by
    /// increment-and-wrap. A carrier's `dlen` is a runtime field, so `(cur % dlen)` in the fold
    /// is a hardware divide per committed event; this makes it an add and a compare. The 8 B it
    /// costs is charged in `SINCE_AGG_FIXED_BYTES` (gate G44).
    slot: usize,
    lo: usize,
    hi: Option<usize>,
    anchor: u32,
    body: u32,
    /// Newest position (carrier clock) failing the body guard, -1 = none seen.
    viol: i64,
    /// Carrier-clock index of the newest anchor at distance `>= lo`, -1 = none.
    newest_far: i64,
    last_pos: i64,
    committed: u64,
}

/// The slot after `x` in a ring of `len` slots, by compare-and-wrap. This is the division-free
/// form of `(x + 1) % len`, and the fold paths use it instead of `%` because a carrier's ring
/// length is a **runtime** field: the compiler cannot strength-reduce the division, so a `%`
/// a per-event fold costs a hardware divide (gate G44's fold term).
#[inline]
fn ring_next(x: usize, len: usize) -> usize {
    let n = x + 1;
    if n >= len {
        0
    } else {
        n
    }
}

/// Fixed bookkeeping a [`SinceAggState`] charges beyond its delay line.
pub const SINCE_AGG_FIXED_BYTES: usize = pattern::ANCHOR_DELAY_FIXED_BYTES;

impl SinceAggState {
    fn new(lo: usize, hi: Option<usize>, anchor: u32, body: u32) -> Self {
        let dlen = lo + 1;
        Self {
            delay: vec![0u8; dlen],
            dlen,
            slot: 0,
            lo,
            hi,
            anchor,
            body,
            viol: -1,
            newest_far: -1,
            last_pos: -1,
            committed: 0,
        }
    }

    fn commit(&mut self, pos: u64, ev: EventRef<'_>, guards: &[CompiledGuard], key: Option<&KeyCtx<'_>>, rep: &mut Report, steps: &mut Steps) {
        rep.event_visits += 1;
        rep.guard_evals += 2; // anchor and body, at every event (as `SinceState` does)
        steps.charge(2);
        let a = guards[self.anchor as usize].eval_resolved_commit(ev, key, rep);
        let b = guards[self.body as usize].eval_resolved_commit(ev, key, rep);
        let p = pos as i64;
        let cur = self.committed as i64; // this event's index in the carrier's own stream
        let slot = self.slot;
        if !b {
            // Everything older than `cur` is now followed by a body violation, so only an anchor
            // at `cur` itself can qualify, and only at lo == 0.
            self.viol = cur;
            self.newest_far = if self.lo == 0 && a { cur } else { -1 };
        } else {
            // The position that has just reached distance `lo` is `cur - lo`; its bit is still
            // the delay line because the line is `lo + 1` slots wide and each slot is overwritten
            // only `lo + 1` folds later.
            let entry = cur - self.lo as i64;
            if entry >= 0 {
                let bit = if entry == cur {
                    a
                } else {
                    // `entry == cur - lo` and `dlen == lo + 1`, so `entry == cur + 1 (mod dlen)`
                    // the slot **after** the write slot, wrapped without a divide.
                    self.delay[ring_next(slot, self.dlen)] != 0
                };
                if bit {
                    self.newest_far = entry;
                }
            }
        }
        self.delay[slot] = a as u8;
        self.slot = ring_next(slot, self.dlen);
        self.last_pos = p;
        self.committed += 1;
    }

    /// Is the counted anchor inside the declared distance range at this read point?
    fn anchor_live(&self) -> bool {
        if self.newest_far < 0 || self.newest_far < self.viol {
            return false;
        }
        match self.hi {
            Some(h) => (self.committed as i64 - 1 - self.newest_far) <= h as i64,
            None => true,
        }
    }

    fn holds(&self) -> bool {
        if fault_weak_since() {
            // G21's control, same shape as `SinceState::holds`: answer "match" when no anchor
            // was ever seen but the body held throughout.
            return self.anchor_live() || (self.committed > 0 && self.viol < 0);
        }
        self.anchor_live()
    }

    /// Anchors counted at the read point, **saturating at 1**: `since` asks whether one exists,
    /// and this carrier holds only the newest candidate. Truthful (it is 1 exactly when
    /// verdict's witness exists), just not a total.
    fn counted(&self) -> u64 {
        if self.anchor_live() {
            1
        } else {
            0
        }
    }

    /// The anchor positions this carrier counted: none can be named, because a keyed carrier's
    /// slots are key-local — the same declared deviation [`SinceState::witnesses`] documents for
    /// the ring form, which is why the two representations give **identical** witness sets (G39).
    /// The reason text publishes the key-local slot instead.
    fn witnesses(&self, _out: &mut Vec<u32>) -> bool {
        false
    }
    /// The anchor this delay line holds sits in a key-local slot: like
    /// [`WindowAggState::holds_unnamed_match`], an anchor-delay line is built only for a keyed
    /// carrier and names no store position.
    fn holds_unnamed_match(&self) -> bool {
        self.newest_far >= 0
    }

    /// Carrier-clock slot of the counted anchor, for the reason text (a keyed carrier names no
    /// store position — the declared deviation [`SinceState::witnesses`] documents).
    fn counted_anchor_slot(&self) -> i64 {
        self.newest_far
    }

    pub fn last_body_violator(&self) -> i64 {
        self.viol
    }

    pub fn committed(&self) -> u64 {
        self.committed
    }

    fn bytes(&self) -> usize {
        self.delay.capacity() + SINCE_AGG_FIXED_BYTES
    }
}

/// `body since[lo..hi] anchor`.
///
/// Holds at read point `n` iff some position `j` whose distance from the read point is
/// in `[lo, hi]` matches `anchor` and **every** position strictly after `j` matches
/// `body`. Maintained as `viol` (most recent position failing `body`) plus a count
/// anchor matches in the legal range `[max(viol, p-hi), p-lo]` (p = newest position).
/// Per commit exactly one position enters the range and one leaves, so the update is
/// O(1); a body violation collapses the range to `{p}` and the count is reset in O(1),
/// never a rescan.
#[derive(Clone, Debug)]
pub struct SinceState {
    ring: Vec<u8>,
    len: usize,
    lo: usize,
    hi: Option<usize>,
    anchor: u32,
    body: u32,
    viol: i64,
    in_range: i64,
    last_pos: i64,
    committed: u64,
    /// Tier 1.5: keyed carrier. `viol` and the ring are then indexed by the carrier's own
    /// commit count, which makes `since[lo..hi]` bound the **key's own stream**
    /// window counts this key's events, not the store's. That is the designed per-key
    /// reading.
    keyed: bool,
    /// the anchor positions inside the declared window, oldest first, in a bounded
    /// ring queue (capacity `hi + 1`, charged in the reserve). Same purpose as
    /// [`WindowState::match_positions`]: a denial names its witnesses instead of walking
    /// every ring slot, and the queue leaves no witness behind — an anchor drops out exactly
    /// when its distance from the read point passes `hi`, the same rule that ages the bit
    /// ring. Unkeyed carriers with a declared `hi` only (see `WindowState::witnesses` for
    /// the keyed and open-`since` deviations).
    anchor_positions: Vec<u32>,
    anchor_head: usize,
    anchor_len: usize,
}

impl SinceState {
    fn new(lo: usize, hi: Option<usize>, anchor: u32, body: u32, keyed: bool, queue_cap: usize) -> Self {
        let len = match hi {
            Some(h) => h + 1,
            None => lo + 1,
        };
        let slots = if keyed || hi.is_none() {
            0
        } else {
            len.min(queue_cap)
        };
        Self {
            ring: vec![0u8; len],
            len,
            lo,
            hi,
            anchor,
            body,
            viol: -1,
            in_range: 0,
            last_pos: -1,
            committed: 0,
            keyed,
            anchor_positions: vec![NO_POS; slots],
            anchor_head: 0,
            anchor_len: 0,
        }
    }

    /// The live anchor queue, oldest first.
    fn anchor_at(&self, k: usize) -> u32 {
        self.anchor_positions[(self.anchor_head + k) % self.anchor_positions.len()]
    }

    fn push_anchor(&mut self, pos: i64) {
        let cap = self.anchor_positions.len();
        if cap == 0 {
            return;
        }
        if self.anchor_len >= cap {
            // Capped queue: keep the newest anchors and let the oldest go. The witness reader
            // checks completeness before trusting the queue, so this trades speed for bytes
            // and never drops a position from a denial (`SinceState::witnesses`).
            self.pop_anchor();
        }
        let at = (self.anchor_head + self.anchor_len) % cap;
        self.anchor_positions[at] = pos as u32;
        self.anchor_len += 1;
    }

    fn pop_anchor(&mut self) {
        if self.anchor_len == 0 {
            return;
        }
        self.anchor_head = (self.anchor_head + 1) % self.anchor_positions.len();
        self.anchor_len -= 1;
    }
    fn commit(&mut self, pos: u64, ev: EventRef<'_>, guards: &[CompiledGuard], key: Option<&KeyCtx<'_>>, rep: &mut Report, steps: &mut Steps) {
        rep.event_visits += 1;
        rep.guard_evals += 2; // the anchor guard and the body guard, at every event
        steps.charge(2);
        let a = guards[self.anchor as usize].eval_resolved_commit(ev, key, rep);
        let b = guards[self.body as usize].eval_resolved_commit(ev, key, rep);
        let p = pos as i64;
        // The clock the window arithmetic runs on: store position for a whole-store
        // carrier, this carrier's own commit count for a keyed one.
        let cur = if self.keyed { self.committed as i64 } else { p };
        if !b {
            // Everything strictly before p is now followed by a body violation, so p is
            // the only position that can qualify — and only when lo == 0.
            self.viol = cur;
            self.in_range = if self.lo == 0 { a as i64 } else { 0 };
        } else {
            if let Some(h) = self.hi {
                let out = cur - 1 - h as i64; // previous lower bound
                if out >= 0 && out >= self.viol {
                    self.in_range -= self.ring[(out as usize) % self.len] as i64;
                }
            }
            // The position that just became "far enough back" is `cur - lo`. With lo == 0
            // that is the event being committed, whose bit is not in the ring yet.
            let entry = cur - self.lo as i64;
            if entry >= 0 && entry >= self.viol {
                let bit = if entry == cur { a as i64 } else { self.ring[(entry as usize) % self.len] as i64 };
                self.in_range += bit;
            }
        }
        self.ring[(cur as usize) % self.len] = a as u8;
        if !self.anchor_positions.is_empty() {
            // Unkeyed with a declared `hi`, so `cur` is the store position and the queue can
            // name it. Age out the anchors the window no longer reaches, then add this one.
            if let Some(h) = self.hi {
                while self.anchor_len > 0 && (self.anchor_at(0) as i64) < cur - (h as i64) {
                    self.pop_anchor();
                }
            }
            if a {
                self.push_anchor(cur);
            }
        }
        self.last_pos = p;
        self.committed += 1;
    }
    fn holds(&self) -> bool {
        // G21 mutation control (`--features fault-weak-since`): answer "match" when
        // anchor is absent, i.e. read `since` as the weak variant ("the body held over
        // the whole retained history"). `viol < 0` says no position failed the body
        // `committed > 0` says there is a history, so the fault adds exactly
        // no-anchor matches the ruling in `pattern::Pattern::Since` refuses.
        if fault_weak_since() {
            return self.in_range >= 1 || (self.committed > 0 && self.viol < 0);
        }
        self.in_range >= 1
    }
    /// A keyed `since` counts its anchors in key-local slots and names no store position for them
    /// (as [`WindowState::holds_unnamed_match`]).
    fn holds_unnamed_match(&self) -> bool {
        self.keyed && self.in_range >= 1
    }

    /// The anchor positions the carrier counted (gate G19): a named index `q` is an
    /// anchor match with `q >= viol` whose distance from the read point is inside
    /// declared window, i.e. a position a checker can replay and confirm.
    ///
    /// Declared deviation, stated rather than invented: an **open** `since[lo..]` keeps
    /// only `lo + 1` anchor bits, so an anchor older than that ring is counted exactly
    /// (`in_range`) but cannot be named from carrier state. The reason text publishes
    /// `in_range`; a checker re-derives the full anchor set by scanning the retained
    /// history. Naming them would need a horizon-sized ring, which is a reserve change
    /// (gate G3), not a witness change.
    fn witnesses(&self, out: &mut Vec<u32>) -> bool {
        if self.committed == 0 {
            return false;
        }
        if self.keyed {
            // Key-local slots: no store position is named (declared deviation, as
            // `WindowState::witnesses`). `counted()` still publishes the anchor count.
            return false;
        }
        let p = self.last_pos;
        if !self.anchor_positions.is_empty() {
            // the in-window anchors are already queued, oldest first. The filters are
            // the ones the walk below applies, so the named set is identical (G31) **when
            // queue is complete**. Completeness is decided against `in_range`, which is
            // carrier's own count of anchors in exactly the range the walk enumerates
            // (`[max(viol, p-hi), p-lo]`): if the queue named that many, it named all of them.
            let base = out.len();
            let newest = p - self.lo as i64;
            let mut named = 0usize;
            for k in 0..self.anchor_len {
                let q = self.anchor_at(k) as i64;
                if q >= self.viol && q <= newest {
                    out.push(q as u32);
                    named += 1;
                }
            }
            if named as i64 == self.in_range {
                return false;
            }
            out.truncate(base); // capped queue: re-derive by walking, never truncate
        }
        let oldest = (p - self.len as i64 + 1).max(p - self.committed as i64 + 1);
        let newest = p - self.lo as i64;
        let mut q = oldest;
        while q <= newest {
            let in_window = match self.hi {
                Some(h) => q >= p - h as i64,
                None => true,
            };
            if in_window && q >= self.viol && self.ring[(q as usize) % self.len] == 1 {
                out.push(q as u32);
            }
            q += 1;
        }
        true
    }
    /// Anchors counted at the read point (for the denial reason).
    pub fn counted(&self) -> i64 {
        self.in_range
    }
    /// Most recent position failing the body guard (-1 = none seen).
    pub fn last_body_violator(&self) -> i64 {
        self.viol
    }
    /// Positions this carrier has folded (the earlier fold depth).
    pub fn committed(&self) -> u64 {
        self.committed
    }
    fn bytes(&self) -> usize {
        self.ring.capacity() + 32 + self.anchor_positions.capacity() * 4
    }
}

/// `#(g) cmp k` — whole-history (`anchor: None`) or anchored at the most recent anchor
/// match. Both counters saturate at `k+1`: past `k` the answer cannot change for any
/// of `== <= >=`, so exactness buys nothing and the carrier stays O(1).
#[derive(Clone, Debug)]
pub struct CountState {
    total: u64,
    since_anchor: u64,
    anchor_seen: bool,
    cap: u64,
    guard: u32,
    anchor: Option<u32>,
    cmp: CountCmp,
    k: usize,
    /// Newest position matching `g` in the whole history, and in the anchored region.
    /// One index is all a whole-history counter can honestly witness: the justification
    /// for `#(g) >= k` is the count, and the count is published in the reason.
    last_match_total: i64,
    last_match_since: i64,
    last_pos: i64,
    committed: u64,
}

impl CountState {
    fn new(guard: u32, anchor: Option<u32>, cmp: CountCmp, k: usize) -> Self {
        Self {
            total: 0,
            since_anchor: 0,
            anchor_seen: false,
            cap: (k as u64) + 1,
            guard,
            anchor,
            cmp,
            k,
            last_match_total: -1,
            last_match_since: -1,
            last_pos: -1,
            committed: 0,
        }
    }
    fn commit(&mut self, pos: u64, ev: EventRef<'_>, guards: &[CompiledGuard], key: Option<&KeyCtx<'_>>, rep: &mut Report, steps: &mut Steps) {
        rep.event_visits += 1;
        rep.guard_evals += 1;
        steps.charge(1);
        let m = guards[self.guard as usize].eval_resolved_commit(ev, key, rep);
        let p = pos as i64;
        self.last_pos = p;
        self.committed += 1;
        let a = match self.anchor {
            Some(g) => {
                rep.guard_evals += 1;
                guards[g as usize].eval_resolved_commit(ev, key, rep)
            }
            None => false,
        };
        if a {
            self.anchor_seen = true;
        }
        if m {
            if !self.anchor_seen {
                self.total = (self.total + 1).min(self.cap);
                self.last_match_total = p;
            }
            self.since_anchor = (self.since_anchor + 1).min(self.cap);
            self.last_match_since = p;
        }
        if a {
            self.since_anchor = 0;
        }
    }
    /// Whole-history count while no anchor has ever matched (our `since` reading:
    /// region extends back to the beginning of the trace), else the anchored count.
    fn counted(&self) -> u64 {
        if self.anchor_seen {
            self.since_anchor
        } else {
            self.total
        }
    }
    fn holds(&self) -> bool {
        self.cmp.apply(self.counted() as usize, self.k)
    }
    /// The newest match inside the counted region — the one index a whole-history
    /// counter can name (gate G19). Nothing is named when the guard never matched.
    fn witnesses(&self, out: &mut Vec<u32>) -> bool {
        if self.committed == 0 {
            return false;
        }
        let p = if self.anchor_seen { self.last_match_since } else { self.last_match_total };
        if p >= 0 {
            out.push(p as u32);
        }
        false
    }
    /// The count the verdict rests on (for the denial reason).
    pub fn count(&self) -> u64 {
        self.counted()
    }
    /// Newest position whose guard matched, inside the counted region (-1 = none).
    pub fn last_match(&self) -> i64 {
        if self.anchor_seen {
            self.last_match_since
        } else {
            self.last_match_total
        }
    }
    pub fn committed(&self) -> u64 {
        self.committed
    }
    fn bytes(&self) -> usize {
        40
    }
}


    /// The maintained state tree, mirroring the admitted pattern tree. `Any` is
/// `Union`; leaves are one NFA per contiguous regex subtree, or one carrier per
/// temporal construct.
#[derive(Clone, Debug)]
pub enum NodeState {
    Regex(RegexState),
    Window(WindowState),
    /// `past[lo..hi]` on a witness-silent (keyed) carrier, as a threshold ring
    /// (`pattern::StateRepr::Threshold`). Same verdicts, same witnesses, `4 x lo` bytes instead
    /// of `hi + 1` (`pattern::state_repr` states the rule that decides which of the two
    /// construct gets, and `Caps::window_repr = Ring` forces this one off for a control arm).
    WindowAgg(WindowAggState),
    Prev(PrevState),
    Since(SinceState),
    /// `body since[lo..hi] anchor` on a witness-silent (keyed) carrier, as an anchor delay
    /// line (`pattern::StateRepr::AnchorDelay`).
    SinceAgg(SinceAggState),
    Counter(CountState),
    Any(Vec<NodeState>),
}

#[derive(Clone, Debug)]
pub struct RegexState {
    cur: Bitset,
    nfa: Nfa,
    accepted: bool,
    /// Positions where at least one labeled edge fired, held as a ring written at
    /// `pos % cap`. Capacity is fixed at load ([`witness_cap`]), so witnesses cannot grow
    /// the rule, and because each position is written to exactly one slot the ring can
    /// only ever name positions inside the subtree's own lookback window: an accepting
    /// run of a bounded-span subtree uses only edges that fired within its last `cap`
    /// positions, so a fired edge older than that belongs to a run that did not accept
    /// and is not a witness (gate G19). `cap == 0` means the subtree can match without
    /// consuming anything (`eps`, `none`) — then `touched_overflow` says positions were
    /// dropped rather than pretending there are none.
    touched: Vec<u32>,
    cap: usize,
    last_pos: i64,
    pub touched_overflow: bool,
}

/// Ring sentinel: "this slot has never been written".
const NO_POS: u32 = u32::MAX;

/// Build a carrier for an admitted pattern (`horizon` bounds the witness buffer). The
/// carrier starts with no coverage at all (`covered_through == -1`): a fresh carrier has
/// considered nothing, and only a completed scan makes it answerable.
pub fn build_state(p: &Pattern, horizon: usize) -> Carrier {
    build_state_bounded(
        p,
        horizon,
        false,
        witness_queue_slots(DEFAULT_MAX_WITNESS_QUEUE_BYTES),
        WindowRepr::Aggregate,
        false,
    )
}

/// Build a carrier with an explicitly declared witness-queue bound
/// (`Caps::max_witness_queue_bytes` in slots). This is the path `Monitor::new`, the key table
/// and `admit`'s reserve all use, so the cap is one number read by three places.
pub fn build_state_bounded(
    p: &Pattern,
    horizon: usize,
    keyed: bool,
    queue_slots: usize,
    repr: WindowRepr,
    tags: bool,
) -> Carrier {
    Carrier::fresh(build_tree(p, horizon, keyed, queue_slots, repr, tags))
}

/// Build the state tree of **one key** of a partitioned rule. Same machine, same bytes,
/// but the ring arithmetic runs on the carrier's own commit count, because a key's stream
/// is a subsequence of the store (a store-position index would evict slots that are still
/// inside the key's window, and would make `prev[k]` mean "k store positions back" rather
/// than "k events of this key back").
pub fn build_state_keyed(p: &Pattern, horizon: usize, keyed: bool) -> Carrier {
    build_state_bounded(
        p,
        horizon,
        keyed,
        witness_queue_slots(DEFAULT_MAX_WITNESS_QUEUE_BYTES),
        WindowRepr::Aggregate,
        // no posture is in scope at this entry point, and no priced path uses it. The tags
        // are armed by the **one** decision `pattern::position_tags_armed`, which only
        // plan-carrying sites can call; keeping this `false` is what stops a ring being allocated
        // somewhere the price does not name it (the G45 unpriced-carrier defect).
        false,
    )
}

/// The carrier tree proper (no watermark): this is the recursive half of `build_state_bounded`
/// and the mirror of the recursive half of [`reserve_state_bytes`].
fn build_tree(
    p: &Pattern,
    horizon: usize,
    keyed: bool,
    queue_slots: usize,
    repr: WindowRepr,
    tags: bool,
) -> NodeState {
    match p {
        Pattern::Union(a, b) => NodeState::Any(vec![
            build_tree(a, horizon, keyed, queue_slots, repr, tags),
            build_tree(b, horizon, keyed, queue_slots, repr, tags),
        ]),
        Pattern::Past { lo, hi, guard } => match pattern::state_repr(p, keyed, repr) {
            // The classification decides, the builder only obeys: `pattern::state_repr` is
            // same function `admit` charged the reserve with, so the plan and the bytes cannot
            // drift apart.
            StateRepr::Threshold(_) => {
                NodeState::WindowAgg(WindowAggState::new(*lo, hi.unwrap_or(0), *guard, tags))
            }
            _ => NodeState::Window(WindowState::new(*lo, *hi, *guard, keyed, queue_slots, tags)),
        },
        Pattern::Prev { k, guard } => NodeState::Prev(PrevState::new(*k, *guard, keyed)),
        Pattern::Since { lo, hi, anchor, body } => match pattern::state_repr(p, keyed, repr) {
            StateRepr::AnchorDelay(_) => NodeState::SinceAgg(SinceAggState::new(*lo, *hi, *anchor, *body)),
            _ => NodeState::Since(SinceState::new(*lo, *hi, *anchor, *body, keyed, queue_slots)),
        },
        Pattern::Count { guard, cmp, k, anchor } => {
            // A counter holds no ring, so keyed state needs nothing special: its count is
            // already "over this key's stream", and its one witness position is absolute.
            NodeState::Counter(CountState::new(*guard, *anchor, *cmp, *k))
        }
        other => {
            let nfa = build_nfa(other);
            let mut cur = Bitset::new(nfa.n_states);
            cur.or_with(&nfa.closure[nfa.start as usize]);
            let accepted = cur.get(nfa.accept as usize);
            let cap = witness_cap(other, horizon);
            NodeState::Regex(RegexState {
                nfa,
                cur,
                accepted,
                touched: vec![NO_POS; cap],
                cap,
                last_pos: -1,
                touched_overflow: false,
            })
        }
    }
}

/// How many witness positions a regex subtree can ever touch: its span upper bound,
/// capped by the store horizon. This is what the reserve predicts.
pub fn witness_cap(p: &Pattern, horizon: usize) -> usize {
    match pattern::span(p).hi {
        Some(h) => h.min(horizon),
        None => horizon,
    }
}

impl NodeState {
    /// Commit one event at absolute position `pos`, with no partition key in scope.
    pub fn commit(
        &mut self,
        pos: u64,
        ev: EventRef<'_>,
        guards: &[CompiledGuard],
        rep: &mut Report,
        steps: &mut Steps,
    ) {
        self.commit_keyed(pos, ev, guards, None, rep, steps);
    }

    /// Commit one event **into the carrier of one key**, with that key's coordinates
    /// scope so a compiled `key.<field>` atom resolves (`partition::KeyCtx`). This is
    /// Tier 1.5 commit path: the carrier is the same machine, the key adds a binding.
    pub fn commit_keyed(
        &mut self,
        pos: u64,
        ev: EventRef<'_>,
        guards: &[CompiledGuard],
        key: Option<&KeyCtx<'_>>,
        rep: &mut Report,
        steps: &mut Steps,
    ) {
        // ---- hot-ask attribution (H1) ----
        // Every fold in the engine lands here: commit-time fan-out, `replay_into`, the directory
        // scratch carrier, the fallback scan, `Monitor::rebuild`. A leaf construct bills 1-2 steps
        // inside its own `commit`, so the delta of the meter across this call **is** the fold's
        // charge — no per-construct counter to keep in sync. An `Any` parent is skipped: its
        // children each record their own share, and counting the parent too would double the total.
        let meter_before = steps.used;
        match self {
            NodeState::Any(children) => {
                for c in children.iter_mut() {
                    c.commit_keyed(pos, ev, guards, key, rep, steps);
                }
            }
            NodeState::Regex(r) => r.commit(pos, ev, guards, key, rep, steps),
            NodeState::Window(w) => w.commit(pos, ev, guards, key, rep, steps),
            NodeState::WindowAgg(w) => w.commit(pos, ev, guards, key, rep, steps),
            NodeState::Prev(p) => p.commit(pos, ev, guards, key, rep, steps),
            NodeState::Since(s) => s.commit(pos, ev, guards, key, rep, steps),
            NodeState::SinceAgg(s) => s.commit(pos, ev, guards, key, rep, steps),
            NodeState::Counter(c) => c.commit(pos, ev, guards, key, rep, steps),
        }
        if !matches!(self, NodeState::Any(_)) {
            rep.fold_charges += steps.used.saturating_sub(meter_before) as u64;
        }
    }

    /// The carrier's own numbers, for the denial reason: a reader must be able to check
    /// the verdict against what the engine actually holds, not against a prose claim
    /// (gates G19 / G20).
    /// The carrier's numbers, **written into the caller's reused reason buffer**.
    /// This is the one implementation, and `eval`'s reason builder calls it instead
    /// allocating a `String` per child and joining them — the denial-payload allocations
    /// every piece is
    /// the same `format!`-equivalent `write!` over the same fields, and gate G31 asserts
    /// whole reason string is byte-identical to the pre-diet text.
    pub fn justification_into(&self, out: &mut String) {
        self.justification_into_at(out, i64::MIN)
    }

    /// The carrier's numbers **as of a window floor**: the counts a denial may quote when the verdict
    /// was read at `floor`. Without this, a resident carrier that stopped being rebuilt per decide can
    /// publish a count that includes evidence below the floor the verdict refused to count — a prose
    /// lie a verdict-only check cannot. `floor = i64::MIN` is the shipped text, byte for byte.
    pub fn justification_into_at(&self, out: &mut String, floor: i64) {
        use core::fmt::Write as _;
        match self {
            NodeState::Any(children) => {
                for (i, c) in children.iter().enumerate() {
                    if i > 0 {
                        out.push_str(" or ");
                    }
                    c.justification_into_at(out, floor);
                }
            }
            NodeState::Regex(r) => {
                let _ = write!(
                    out,
                    "regex subtree accepted={} ({} states, {} labeled edges)",
                    r.accepted,
                    r.nfa.n_states,
                    r.nfa.labeled.len()
                );
            }
            // every construct writes its own numbers **straight into the caller's reused
            // reason buffer**. The earlier form built temporary `String`s to plug into `{}`
            // (`w.len.to_string()`, `s.hi.map(to_string).unwrap_or("∞".to_string())`,
            // `"none".to_string()`), and those temporaries were the whole of the per-denial
            // allocation residue: **1 allocation** for a `past[lo..hi]` denial (which is what
            // G30's in-tree fixture measures, and why it published "exactly one") and **3
            // allocations / 11 bytes** for a `since[lo..hi]` denial (the `unwrap_or` argument is
            // evaluated even when `hi` is `Some`, so the 3-byte `∞` is allocated on every
            // denial). the bytes
            // are unchanged here, only the temporaries are gone. Same text, byte for byte.
            NodeState::Window(w) => {
                if w.len == 0 {
                    out.push_str("whole-history");
                } else {
                    let _ = write!(out, "{}", w.len);
                }
                let _ = write!(
                    out,
                    "-position window held {} matches, needs {} (guard {})",
                    w.counted_at(floor),
                    w.lo,
                    w.guard
                );
            }
            NodeState::WindowAgg(w) => {
                let _ = write!(out, "{} position-window held ", w.hi);
                if w.count_saturated_at(floor) {
                    // Threshold-saturated, and saying so: the verdict is `count >= lo`, so
                    // part above `lo` cannot change it and the carrier does not hold it.
                    let _ = write!(
                        out,
                        "at least {} (threshold-saturated)",
                        w.counted_at(floor)
                    );
                } else {
                    let _ = write!(out, "{}", w.counted_at(floor));
                }
                let _ = write!(out, " matches, needs {} (guard {})", w.lo, w.guard);
            }
            NodeState::SinceAgg(s) => {
                let _ = write!(out, "since[{}..", s.lo);
                match s.hi {
                    Some(h) => {
                        let _ = write!(out, "{h}");
                    }
                    None => out.push_str("\u{221e}"),
                }
                let _ = write!(
                    out,
                    "] counted {} anchor(s) at key-local slot {}",
                    s.counted(),
                    s.counted_anchor_slot()
                );
                let _ = write!(out, ", newest body violation ");
                if s.viol < 0 {
                    out.push_str("none");
                } else {
                    let _ = write!(out, "key-local slot {}", s.viol);
                }
                let _ = write!(out, " (anchor guard {}, body guard {})", s.anchor, s.body);
            }
            NodeState::Prev(p) => {
                let _ = write!(out, "prev[{}] inspected ", p.k);
                match p.inspected() {
                    -1 => out.push_str("no event k back in this stream"),
                    -2 => out.push_str(
                        "the event k back in this key's stream (key-local slot, store \
                         position not named)",
                    ),
                    n => {
                        let _ = write!(out, "position {n}");
                    }
                }
                let _ = write!(out, " (guard {})", p.guard);
            }
            NodeState::Since(s) => {
                let _ = write!(out, "since[{}..", s.lo);
                match s.hi {
                    Some(h) => {
                        let _ = write!(out, "{h}");
                    }
                    None => out.push_str("\u{221e}"),
                }
                let _ = write!(out, "] counted {} anchors, newest body violation ", s.in_range);
                if s.viol < 0 {
                    out.push_str("none");
                } else if s.keyed {
                    let _ = write!(out, "key-local slot {}", s.viol);
                } else {
                    let _ = write!(out, "{}", s.viol);
                }
                let _ = write!(out, " (anchor guard {}, body guard {})", s.anchor, s.body);
            }
            NodeState::Counter(c) => {
                let _ = write!(
                    out,
                    "#(guard {}) counted {} {} k={}",
                    c.guard,
                    c.counted(),
                    c.cmp.glyph(),
                    c.k
                );
            }
        }
    }

    /// Decision-time read: O(1), allocation-free.
    pub fn accepted(&self) -> bool {
        match self {
            NodeState::Any(children) => children.iter().any(|c| c.accepted()),
            NodeState::Regex(r) => r.accepted,
            NodeState::Window(w) => w.holds(),
            NodeState::WindowAgg(w) => w.holds(),
            NodeState::Prev(p) => p.holds(),
            NodeState::Since(s) => s.holds(),
            NodeState::SinceAgg(s) => s.holds(),
            NodeState::Counter(c) => c.holds(),
        }
    }

    /// -b — the window-aware decision-time read.** Same tree, same cost class, but a recorded
    /// match counts only if its own feed's position tag is at or above `floor`
    /// (`floor = newest_retained - W + 1`, **an argument**, never a carrier field: `holds()`
    /// `accepted()` keep their other callers — commit-time evaluation, `Monitor::rebuild`, the cold
    /// arm, directory postings — which would otherwise read a stale floor left by a previous decide).
    ///
    /// `accepted_at(i64::MIN) == accepted()` for every tree, which is the invariant gate G57 pins,
    /// `Prev` / `Since` / `SinceAgg` / `Counter` / regex carriers ignore the floor because they carry
    /// **no tags** — those tails still owe a rebuild per decide under the posture,
    /// [`Self::window_expiry_ready`] is how the caller knows not to read them this way.
    pub fn accepted_at(&self, floor: i64) -> bool {
        match self {
            NodeState::Any(children) => children.iter().any(|c| c.accepted_at(floor)),
            NodeState::Regex(r) => r.accepted,
            NodeState::Window(w) => w.holds_at(floor),
            NodeState::WindowAgg(w) => w.holds_at(floor),
            NodeState::Prev(p) => p.holds(),
            NodeState::Since(s) => s.holds(),
            NodeState::SinceAgg(s) => s.holds(),
            NodeState::Counter(c) => c.holds(),
        }
    }

    /// True when **every** carrier in this tree can expire its own evidence at a read-time floor, i.e.
    /// it carries position tags. `Past` in either representation (the keyed threshold ring or the keyed
    /// bit ring) does, under `pattern::position_tags_armed`; `prev`, `since`, `count` and regex
    /// subtrees do not, and an open `past[lo..]` has no slot to tag. A table whose carriers report
    /// `false` keeps the per-decide rebuild: that is named remaining work, not a missed fast path.
    pub fn window_expiry_ready(&self) -> bool {
        match self {
            NodeState::Any(children) => children.iter().all(|c| c.window_expiry_ready()),
            NodeState::Window(w) => w.slot_tagged(),
            NodeState::WindowAgg(w) => w.tagged(),
            _ => false,
        }
    }

    /// Actual bytes held by this state (measured, for G3).
    pub fn bytes_measured(&self) -> usize {
        match self {
            NodeState::Any(children) => children.iter().map(|c| c.bytes_measured()).sum::<usize>() + 8,
            NodeState::Regex(r) => r.cur.bytes() + 8 + r.touched.capacity() * 4,
            NodeState::Window(w) => w.bytes(),
            NodeState::WindowAgg(w) => w.bytes(),
            NodeState::Prev(p) => p.bytes(),
            NodeState::Since(s) => s.bytes(),
            NodeState::SinceAgg(s) => s.bytes(),
            NodeState::Counter(c) => c.bytes(),
        }
    }

    /// Absolute position of the newest event this state has consumed (-1 = none). Every
    /// witness position is measured against this read point.
    pub fn read_point(&self) -> i64 {
        match self {
            NodeState::Any(children) => children.iter().map(|c| c.read_point()).max().unwrap_or(-1),
            NodeState::Regex(r) => r.last_pos,
            NodeState::Window(w) => w.last_pos,
            NodeState::WindowAgg(w) => w.last_pos,
            NodeState::Prev(p) => p.last_pos,
            NodeState::Since(s) => s.last_pos,
            NodeState::SinceAgg(s) => s.last_pos,
            NodeState::Counter(c) => c.last_pos,
        }
    }

    pub fn witness_overflow(&self) -> bool {
        match self {
            NodeState::Regex(r) => r.touched_overflow,
            NodeState::Any(children) => children.iter().any(|c| c.witness_overflow()),
            _ => false,
        }
    }

    /// How many positions this tree's temporal carriers have folded — the earlier **fold depth**.
    ///
    /// A ring carrier cannot read further back than the slots it holds, so once every
    /// carrier in the tree has folded at least `span.hi` positions, folding more history
    /// cannot change one bit of what the tree reports. That is the soundness half of
    /// span-bounded reverse build (gate G33), and for a **keyed** carrier it is the only
    /// sound half: its rings are indexed by its own key's stream, so a sparse key may
    /// consider tens of thousands of store positions and still be short of the depth its
    /// window can read.
    ///
    /// `None` = the tree has no ring carrier whose depth is measurable this way (a regex
    /// subtree, a whole-history counter), so folds cannot serve as a completeness signal
    /// the caller must require "considered the whole retained store".
    pub fn folded_depth(&self) -> Option<u64> {
        match self {
            NodeState::Window(w) => Some(w.committed()),
            NodeState::WindowAgg(w) => Some(w.committed()),
            NodeState::Prev(p) => Some(p.committed()),
            NodeState::Since(s) => Some(s.committed()),
            NodeState::SinceAgg(s) => Some(s.committed()),
            NodeState::Any(children) => {
                let mut depth: Option<u64> = None;
                for c in children.iter() {
                    if let Some(d) = c.folded_depth() {
                        depth = Some(match depth {
                            Some(cur) => cur.min(d),
                            None => d,
                        });
                    }
                }
                depth
            }
            NodeState::Counter(_) | NodeState::Regex(_) => None,
        }
    }

    /// The event indices a denial is justified by (gate G19).
    ///
    /// Convention, written down because a checker has to be able to re-derive it
    /// * a **matched** bounded carrier names the indices it matched — every bit set
    ///   its own ring / window, i.e. inside the lookback the rule's `span` says it
    ///   inspects;
    /// * a whole-history `#` counter names the newest match it counted, because its
    ///   justification is the published count, not a position set;
    /// * when **nothing matched** (the `Require` shape: the violation is a non-match)
    ///   there is no matched index to name, so the witness names the read point
    ///   empty set was computed at, and the reason publishes the count that fell short.
    ///
    /// Sorted and de-duplicated: the same position can be named by two children of
    /// root `|`.
    /// The witness positions, **written into the caller's reused buffer**. This is
    /// the one implementation: [`NodeState::witnesses`] is a thin wrapper over it, so
    /// warm and cold denial paths cannot drift, and gate G31 asserts the position list is
    /// *identical* (not merely the same length) before and after the allocation diet.
    /// Nothing here truncates: `out` is cleared, filled, sorted and de-duplicated exactly as
    /// the allocating form did, and the load-time bound on how many positions a rule can
    /// ever name is `state::witness_position_bound` (checked by G31).
    ///
    /// Returns how many constructs had to **walk a ring** to name their positions instead
    /// reading their bounded witness queue (`Report::witness_walks`, / G35): the answer
    /// is the same set either way, only the cost differs.
    pub fn witnesses_into(&self, out: &mut Vec<u32>) -> usize {
        self.witnesses_into_named(out).0
    }

    /// [`Self::witnesses_into`], and additionally whether **any construct named a position**
    /// before the read-point fallback fired. That second flag is what lets the denial build
    /// keep its citation honest: the fallback is the documented convention for a
    /// **non-match** denial (there is no matched index to name, gate G19), and a witness-silent
    /// carrier — every keyed carrier of a bounded construct, whose ring indexes this key's own
    /// stream — therefore has no store position to offer for a match it did find. Presenting the
    /// read point as if it were that match is a claim the engine cannot support; `eval::fill_payload`
    /// reads this flag together with [`Self::holds_unnamed_match`] to refuse the citation instead:
    /// the third return value says whether a carrier **holds a match it cannot name a position for**,
    /// which is the only case in which crediting the read point would be an unsupported claim.
    pub fn witnesses_into_named(&self, out: &mut Vec<u32>) -> (usize, bool, bool) {
        out.clear();
        let walks = self.collect_witnesses(out);
        out.sort_unstable();
        out.dedup();
        let named = !out.is_empty();
        let unnamed_match = !named && self.holds_unnamed_match();
        if !named {
            let rp = self.read_point();
            if rp >= 0 {
                out.push(rp as u32);
            }
        }
        (walks, named, unnamed_match)
    }

    /// True when some carrier of this tree **found a match it cannot name a store position for**:
    /// the keyed deviation, declared on `WindowState`, `WindowAggState`, `PrevState`, `SinceState`
    /// and `SinceAggState::witnesses`. That is the condition under which a match denial would cite
    /// its read point as if it were the match.
    ///
    /// A carrier that holds **no** match deliberately does not qualify: a `#(g) <= k` that counted
    /// nothing, or a regex subtree that fired no labelled edge, has no match position to want, and
    /// its read point is its honest witness (gate G19's law). So this predicate, not the mode or
    /// `inside`, is what separates "the engine owes a position it does not hold" from "there is no
    /// position to name".
    fn holds_unnamed_match(&self) -> bool {
        match self {
            NodeState::Any(children) => children.iter().any(|c| c.holds_unnamed_match()),
            NodeState::Window(w) => w.holds_unnamed_match(),
            NodeState::WindowAgg(w) => w.holds_unnamed_match(),
            NodeState::Prev(p) => p.holds_unnamed_match(),
            NodeState::Since(s) => s.holds_unnamed_match(),
            NodeState::SinceAgg(s) => s.holds_unnamed_match(),
            // A counter names the newest match it counted and a regex subtree names every position
            // where a labelled edge fired: neither can hold a match it is unable to name.
            NodeState::Counter(_) | NodeState::Regex(_) => false,
        }
    }

    pub fn witnesses(&self) -> Vec<u32> {
        let mut out = Vec::new();
        self.witnesses_into(&mut out);
        out
    }

    fn collect_witnesses(&self, out: &mut Vec<u32>) -> usize {
        match self {
            NodeState::Any(children) => children
                .iter()
                .map(|c| c.collect_witnesses(out))
                .sum::<usize>(),
            NodeState::Regex(r) => r.witnesses(out) as usize,
            NodeState::Window(w) => w.witnesses(out) as usize,
            NodeState::WindowAgg(w) => w.witnesses(out) as usize,
            NodeState::Prev(p) => p.witnesses(out) as usize,
            NodeState::Since(s) => s.witnesses(out) as usize,
            NodeState::SinceAgg(s) => s.witnesses(out) as usize,
            NodeState::Counter(c) => c.witnesses(out) as usize,
        }
    }
}

impl RegexState {
    /// Positions where at least one labeled edge fired and that are still inside this
    /// subtree's lookback window (an over-approximation of the accepting run's positions
    /// a sound "touched" set, not a proof of membership).
    pub fn witness_positions(&self) -> Vec<u32> {
        let mut out = Vec::new();
        self.witnesses(&mut out);
        out.sort_unstable();
        out
    }

    fn witnesses(&self, out: &mut Vec<u32>) -> bool {
        if self.cap == 0 || self.last_pos < 0 {
            return false;
        }
        let oldest = self.last_pos - self.cap as i64 + 1;
        for v in self.touched.iter() {
            if *v == NO_POS {
                continue;
            }
            if *v as i64 >= oldest {
                out.push(*v);
            }
        }
        false
    }

    fn commit(&mut self, pos: u64, ev: EventRef<'_>, guards: &[CompiledGuard], key: Option<&KeyCtx<'_>>, rep: &mut Report, steps: &mut Steps) {
        rep.event_visits += 1;
        let mut fired = false;
        let mut next = Bitset::new(self.nfa.n_states);
        for l in self.nfa.labeled.iter() {
            if !self.cur.get(l.from as usize) {
                continue;
            }
            steps.charge(1);
            let hit = if l.guard == ANY_GUARD {
                true
            } else {
                rep.guard_evals += 1;
                guards[l.guard as usize].eval_resolved_commit(ev, key, rep)
            };
            if hit {
                next.set(l.to as usize);
                fired = true;
            }
        }
        if fired {
            if self.cap == 0 {
                // `eps` / `none` can accept without consuming, so there is no position
                // to name: say so instead of reporting an empty set as if it were proof.
                self.touched_overflow = true;
            } else {
                self.touched[(pos as usize) % self.cap] = pos as u32;
            }
        }
        self.last_pos = pos as i64;
        // cur:= epsilon-closure(move(cur))
        let mut acc = Bitset::new(self.nfa.n_states);
        for s in 0..self.nfa.n_states {
            if next.get(s) {
                acc.or_with(&self.nfa.closure[s]);
                steps.charge(1);
            }
        }
        self.cur = acc;
        self.accepted = self.cur.get(self.nfa.accept as usize);
    }
}

/// Load-time **predicted** reserve for one rule's maintained state: the construct tree
/// plus the coverage watermark every carrier carries (`WATERMARK_BYTES`). It
/// deliberately sits next to the carriers above so prediction / measurement drift is
/// visible: gate G3 goes red if measured exceeds 1.25x predicted for any rule,
/// `Carrier::bytes_measured` returns exactly this number (G19 / G25 assert the triplet
/// `predicted == measured == held`).
pub fn reserve_state_bytes(p: &Pattern, horizon: usize) -> usize {
    reserve_state_bytes_bounded(
        p,
        horizon,
        false,
        witness_queue_slots(DEFAULT_MAX_WITNESS_QUEUE_BYTES),
        WindowRepr::Aggregate,
        false,
    )
}

/// The reserve for **one key's** carrier of a partitioned rule. Same machine, and the same
/// arithmetic except for the witness queues, which only a whole-store carrier can name
/// positions from: a keyed ring is key-local, names no store position (the declared
/// deviation in the `witnesses` methods), and therefore does not pay for the queue.
pub fn reserve_state_bytes_keyed(p: &Pattern, horizon: usize) -> usize {
    reserve_state_bytes_bounded(p, horizon, true, 0, WindowRepr::Aggregate, false)
}

/// The reserve with an explicitly declared witness-queue bound. `admit` uses this for both
/// halves of `predicted == measured`, so the cap is never a number the reserve forgot.
pub fn reserve_state_bytes_bounded(
    p: &Pattern,
    horizon: usize,
    keyed: bool,
    queue_slots: usize,
    repr: WindowRepr,
    tags: bool,
) -> usize {
    reserve_tree_bytes(p, horizon, keyed, queue_slots, repr, tags) + COVERAGE_BYTES
}

/// Bytes the **key table** of one eagerly materialized rule may hold (`Caps:key_materialization
/// = OnCommit`). It sits next to [`reserve_state_bytes_bounded`] on purpose, and it is
/// separate term on purpose: eager binding adds no carrier bytes (every key carrier is already
/// allocated at `Monitor::new`, which is what keeps the carrier triplet exactly 1.000 in both
/// modes), it adds **identities** — one coordinate tuple and one route tuple per materialized
/// key, plus the route index's slot vector.
///
/// The per-coordinate charge is [`EAGER_KEY_VALUE_BYTES`], the inline size of a `Value`;
/// published ceiling therefore bounds the table's *structure*, not the payload of an `Entity`
/// coordinate whose text is longer than that (store data the loader has not seen). That is why
/// the holding is also published **measured** (`Report::key_table_bytes`) and G37 asserts
/// measured number against this ceiling on the corpora it runs rather than trusting the ceiling
/// alone.
pub fn reserve_eager_key_table_bytes(key_cap: usize, key_arity: usize) -> usize {
    let per_value = EAGER_KEY_VALUE_BYTES;
    let per_key_coords = key_arity * per_value + 16; // `Key { coords }` plus its Vec header
    let per_key_route = key_arity * per_value + 24; // the route index's tuple
    let per_key_slots = 4 + 24; // one slot id in that route entry, plus the Vec header
    let fixed = key_cap * 8 // `bind_scan`
        + key_cap * 4 // `free`
        + key_cap * (core::mem::size_of::<Option<crate::partition::Key>>() + 8) // `bound`
        + key_cap
            * core::mem::size_of::<(
                Vec<crate::value::Value>,
                Vec<u32>,
            )>() // `routes` itself
        // the flat route pool the load sizes from this same `key_cap` (slot array plus
        // one cached probe key per possible entry). Charged here because it is key-table state
        // with a declared bound — and `PartitionTable::key_table_bytes` measures it, which is
        // what lets gate G36's "measured ≤ declared" assertion keep meaning something.
        + crate::partition::route_index_bytes(key_cap)
        //  (gate G51): the level state that keeps `partial_carrier_keys` /
        // `watermark_lag_max` maintained instead of re-walked per decide — live slot list, per-slot
        // verdict and holed flags, and the failing / dirty sets with their inverses. Charged here
        // because it is key-table state with the same declared bound, and measured back by
        // `PartitionTable::level_state_held_bytes`.
        + crate::partition::level_state_bytes(key_cap)
        //  (O2, gate G51): the key-slot index that replaces the linear `slot_of` scan
        // `u32` probe array sized from the declared cap (`slot_index_slots`) plus one cached probe
        // key per possible entry. Charged here because it is key-table state with the same declared
        // bound, and measured back by `PartitionTable::slot_index_held_bytes`.
        + crate::partition::slot_index_bytes(key_cap)
        + crate::partition::KEY_TABLE_BOOKKEEPING_BYTES;
    key_cap * (per_key_coords + per_key_route + per_key_slots) + fixed
}

/// Per-coordinate charge in [`reserve_eager_key_table_bytes`]: `size_of::<Value>()`, the inline
/// half of what a key coordinate costs the table. Not a magic number — it is the width of
/// enum the table stores, and the caveat about an `Entity` coordinate's out-of-line text is part
/// of the function's contract.

pub const EAGER_KEY_VALUE_BYTES: usize = core::mem::size_of::<crate::value::Value>();

/// The tree half of the reserve, mirroring [`build_tree`] node for node.
fn reserve_tree_bytes(
    p: &Pattern,
    horizon: usize,
    keyed: bool,
    queue_slots: usize,
    repr: WindowRepr,
    tags: bool,
) -> usize {
    match p {
        Pattern::Union(a, b) => {
            reserve_tree_bytes(a, horizon, keyed, queue_slots, repr, tags)
                + reserve_tree_bytes(b, horizon, keyed, queue_slots, repr, tags)
                + 8
        }
        Pattern::Past { lo, hi, .. } => match pattern::state_repr(p, keyed, repr) {
            // the threshold ring holds `lo` positions (`vec![0u32; lo]`, so capacity ==
            // length == what is charged) and no witness queue: a keyed carrier names no store
            // position. adds the position tags — a second ring of `lo` `u32` **store**
            // positions aligned 1:1 with `matches` (`WindowAggState::match_pos`), allocated at
            // same exact capacity by `build_tree`. Two things are pinned here: the term is `lo`-
            // scaled, never `hi`-scaled, so the window-independence law stands; and it is
            // **posture-conditional**, armed only where `Caps::key_state_window > 0` (the single
            // decision `pattern::position_tags_armed`, threaded to `build_tree` as `tags`), so
            // count posture keeps the shipped bytes and the shipped admissibility headroom at
            // `Caps::max_state_bytes_per_rule`. G38 owns both halves as arms.
            StateRepr::Threshold(_) => {
                lo * 4 + if tags { lo * 4 } else { 0 } + WINDOW_AGG_FIXED_BYTES
            }
            _ => {
                let ring = match hi {
                    Some(h) => (*h).max(1),
                    None => 0,
                };
                // the witness queue has one u32 per ring slot **up to the declared
                // cap**, and only a whole-store carrier carries it (`WindowState::match_positions`).
                //
                // -b:** the keyed bit ring also carries `ring` **store position** tags
                // (`WindowState::match_positions`, the per-slot role of the witness-queue `Vec`),
                // charged `4 B` per ring slot, armed by the same single decision that allocated them.
                // Two facts are pinned here and by G38's ring arm: the term is **posture-
                // keyed-conditional** (with `Caps::key_state_window == 0` the ring carrier is
                // byte-for-byte the shipped build, so G54 / G55 / G56's per-key pins do not move), and it is bounded by
                // the representation crossover — keyed `Past` reaches this arm only when
                // `hi <= 4*lo + 24`, so the tags never exceed `20*lo + 152` B per key. The ring carrier
                // was **already** window-proportional by the shipped design (its G38 control pin is
                // `hi + 32` B / key), so this changes a constant, not the asymptotics; the law about
                // the *threshold* carrier (`4 x lo`, independent of `hi`) is untouched.
                ring + pattern::RING_FIXED_BYTES
                    + witness_queue_bytes(ring, keyed, queue_slots)
                    + if tags && keyed { ring * 4 } else { 0 }
            }
        },
        Pattern::Prev { k, .. } => (k + 1) + 16,
        Pattern::Since { lo, hi, .. } => match pattern::state_repr(p, keyed, repr) {
            // the delay line is `lo + 1` slots wide — the anchor bits the carrier needs
            // learn when one reaches distance `lo` — and `hi` buys it nothing.
            StateRepr::AnchorDelay(_) => (lo + 1) + SINCE_AGG_FIXED_BYTES,
            _ => {
                let ring = match hi {
                    Some(h) => h + 1,
                    None => lo + 1,
                };
                let queue = if hi.is_none() { 0 } else { ring };
                ring + pattern::SINCE_RING_FIXED_BYTES
                    + witness_queue_bytes(queue, keyed, queue_slots)
            }
        },
        Pattern::Count { .. } => 40,
        other => {
            let states = nfa_state_count(other);
            let words = (states / 64) + 1;
            words * 8 + 8 + witness_cap(other, horizon) * 4
        }
    }
}

/// Bytes the **regex witness rings** of a pattern's subtrees hold at this horizon: one `u32`
/// per position a subtree's span can read, capped by the store horizon. This is the witness term:
/// an unbounded-span subtree (`x*`, `all`, a nullable star) reads the whole
/// retained store, so its ring is `4 B x horizon` — 16 384 B of the 16 400 B an `x*` rule
/// reserves at horizon 4 096. It is published inside the refusal payload that the resulting
/// `StateBytesRule` carries (gate G40) rather than silently shrunk: shrinking the ring would drop
/// witness positions, and that is a verdict change.
pub fn regex_witness_bytes_total(p: &Pattern, horizon: usize) -> usize {
    match p {
        // Exactly the split `build_tree` makes: a `Union` is a branch of carriers, a temporal node
        // carries no regex ring at all, and **everything else is one subtree with one ring** — so
        // `x* ; x*` charges the horizon term once, not twice (the shared-subtree note).
        Pattern::Union(a, b) => {
            regex_witness_bytes_total(a, horizon) + regex_witness_bytes_total(b, horizon)
        }
        Pattern::Past { .. } | Pattern::Prev { .. } | Pattern::Since { .. } | Pattern::Count { .. } => 0,
        other => witness_cap(other, horizon) * 4,
    }
}

/// Bytes of the witness queue for one construct: `slots` u32 positions capped by
/// `queue_slots`, carried only by an unpartitioned carrier (and only when the construct has
/// declared window at all).
pub fn witness_queue_bytes(slots: usize, keyed: bool, queue_slots: usize) -> usize {
    if keyed {
        0
    } else {
        slots.min(queue_slots) * core::mem::size_of::<u32>()
    }
}

/// Slots a declared byte budget buys.
pub fn witness_queue_slots(cap_bytes: usize) -> usize {
    cap_bytes / core::mem::size_of::<u32>()
}

/// Witness-queue bytes a whole pattern's carriers hold, at the declared cap: the sum over
/// constructs of [`witness_queue_bytes`]. Published at load (`Report::witness_queue_bytes`) so
/// the queue's cost is a counter, not an inference, and asserted under the cap by G35.
pub fn witness_queue_bytes_total(p: &Pattern, keyed: bool, queue_slots: usize) -> usize {
    match p {
        Pattern::Union(a, b) => {
            witness_queue_bytes_total(a, keyed, queue_slots)
                + witness_queue_bytes_total(b, keyed, queue_slots)
        }
        Pattern::Past { hi, .. } => {
            let ring = match hi {
                Some(h) => (*h).max(1),
                None => 0,
            };
            witness_queue_bytes(ring, keyed, queue_slots)
        }
        Pattern::Since { lo, hi, .. } => {
            let ring = match hi {
                Some(h) => h + 1,
                None => lo + 1,
            };
            let queue = if hi.is_none() { 0 } else { ring };
            witness_queue_bytes(queue, keyed, queue_slots)
        }
        _ => 0,
    }
}

/// How many **witness positions** one denial of this pattern can ever name, summed over
/// the carriers the tree holds. This is the load-time number behind the earlier reused witness
/// buffer: the buffer's steady-state capacity is this many `u32`s, and a denial that named
/// more would mean the buffer grew without a declared bound (gate G31 asserts the bound,
/// asserts the witness content itself is unchanged — a cheaper denial may not drop or
/// truncate positions).
///
/// The mirror of each construct's `witnesses` method
/// * `past[lo..hi]` names at most one position per ring slot (`hi.max(1)`); an open window
///   names its newest match only (1);
/// * `prev[k]` names the single inspected position (1);
/// * `since[lo..hi]` names at most one per anchor-ring slot (`hi + 1`, else `lo + 1`);
/// * `#(g)` names one newest match (1);
/// * a regex subtree names at most `witness_cap` fired-edge slots;
/// * a root `|` sums its children, and the `+ 1` is the read-point fallback a non-match
///   (the `Require` shape) reports instead of an empty set.
pub fn witness_position_bound(p: &Pattern, horizon: usize) -> usize {
    let core = match p {
        Pattern::Union(a, b) => witness_position_bound(a, horizon) + witness_position_bound(b, horizon),
        Pattern::Past { hi, .. } => match hi {
            Some(h) => (*h).max(1),
            None => 1,
        },
        Pattern::Prev { .. } => 1,
        Pattern::Since { lo, hi, .. } => match hi {
            Some(h) => h + 1,
            None => lo + 1,
        },
        Pattern::Count { .. } => 1,
        other => witness_cap(other, horizon),
    };
    core + 1
}

/// NFA state count a regex subtree will get (mirrors [`build_nfa`]; asserted against
/// the real build in `tests/g3_reserve.rs`).
pub fn nfa_state_count(p: &Pattern) -> usize {
    match p {
        Pattern::Test(_) => 2,
        Pattern::All => 3,
        Pattern::Epsilon => 2,
        Pattern::Empty => 2,
        Pattern::Seq(a, b) => nfa_state_count(a) + nfa_state_count(b),
        Pattern::Union(a, b) => 2 + nfa_state_count(a) + nfa_state_count(b),
        Pattern::Star(a) => 2 + nfa_state_count(a),
        Pattern::Not(_) | Pattern::Intersect(..) => 0,
        Pattern::Past { .. } | Pattern::Prev { .. } | Pattern::Since { .. } | Pattern::Count { .. } => 0,
    }
}
