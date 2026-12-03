// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! The certified core pattern algebra for this slice, plus static span analysis.
//!
//! Semantics are **word semantics over the committed history**: `Seq` is bare-word
//! factorization — no `Skip n`, no interval carrier. `All` is the universal pattern
//! `Σ*` (it matches any word, including `ε`), which is why `span(All) = (0, ∞)`.
//!
//! Two node families, deliberately separated
//!
//! * **regex nodes** — `Test / Seq / Union / Star / All / Epsilon / Empty`, plus
//!   author-form `Not` / `Intersect` that this slice *refuses* below the tail root
//!
//! * **temporal surface nodes** — `Past` / `Prev` / `Since` / `Count`. These are
//!   read-point-anchored lookback predicates over a position window (no wall clock).
//!   They are admitted only at the tail root or beneath root-level `Union`, because
//!   their resumable state is anchored at the read point: a temporal node inside `Seq`
//!   or `Star` would need a state instance per split point, which is
//!   determinization cost this slice refuses to buy. See [`shape_error`].
//!
//! ## span analysis
//!
//! `span(P) = (lo, hi: Option<usize>)` over-approximates the lengths of the words `P`
//! can consume — never under-approximate (
//! anchored temporal nodes `span` measures **lookback reach**: the number of history
//! positions the construct inspects at the read point. That is the number that bounds
//! its resumable state (and, in, the determinized automaton). Trap cases handled
//! here: **T1** nullable `Star` (`Star(Epsilon)` is still `∞`), **T2** open upper
//! bounds (`hi: None`, `P[a..]`), **T3** unbounded operand hidden inside `Not`, **T4**
//! `span` never consults guard satisfiability, **T5** `Intersect` narrows the *result*
//! only, **T6** `Star` of a bounded body is unbounded.

use crate::guard::GuardId;
use alloc::boxed::Box;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;
use core::fmt;

/// Anything above this `hi` collapses to `∞` (saturating analysis,
/// "one saturating u64 counter capped at
/// `MAX_SPAN_TICKS`").
pub const SPAN_SATURATE_HI: usize = 1_000_000;

/// How `Count{k}` compares its count to `k`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CountCmp {
    Eq,
    Le,
    Ge,
}

impl CountCmp {
    pub fn glyph(&self) -> &'static str {
        match self {
            CountCmp::Eq => "==",
            CountCmp::Le => "<=",
            CountCmp::Ge => ">=",
        }
    }
    pub fn apply(&self, counted: usize, k: usize) -> bool {
        match self {
            CountCmp::Eq => counted == k,
            CountCmp::Le => counted <= k,
            CountCmp::Ge => counted >= k,
        }
    }
}

/// The `WINDOW_SEAM` declaration: interval / tick semantics attach here and nowhere else.
///
/// This slice is **position-based only**: `past[W]`, `prev[k]`, `since[a..b]`,
/// `#[g] op k` all count *events / positions*. There is no clock in `Event`, no tick
/// field in `Store`, and no timestamp anywhere in the kernel. When the D1 decision
/// (interval semantics
/// `@tick(G)` is declared on the history") is implemented
///
/// 1. every `usize` position below becomes a `Tick` measured in declared ticks
///    `G`, and `Store` stamps retained events with tick buckets;
/// 2. `Law Window-Collapse` (`within T`:= `past[⌊T/G⌋]`) becomes a load-time
///    translation instead of an author-side arithmetic step;
/// 3. ring sizes in `state.rs` are charged in ticks, and the horizon becomes
///    `min(events, ticks)` — the shape of the state does not change.
///
/// Nothing in this crate depends on wall-clock time, so a clock is additive: this seam is
/// the only place it needs to attach. It is intentionally uninhabited.
#[allow(non_camel_case_types)]
pub struct WINDOW_SEAM {
    _uninhabited: (),
}

impl WINDOW_SEAM {
    /// The seam is not attached in this slice.
    pub const ATTACHED: bool = false;
    /// Semantics actually implemented here.
    pub const MODE: &'static str = "position-based windows (events, not ticks)";
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Pattern {
    /// Match exactly one event satisfying `guard`.
    Test(GuardId),
    /// `Σ*`: any word, including `ε`.
    All,
    /// `{ε}`.
    Epsilon,
    /// `∅`.
    Empty,
    /// Bare-word factorization: `w ∈ L(P)` split into `L(P1) · L(P2)`.
    Seq(Box<Pattern>, Box<Pattern>),
    Union(Box<Pattern>, Box<Pattern>),
    Star(Box<Pattern>),
    /// Author-form whole-language complement (`~`). Admitted **only** at the tail
    /// root, and there eliminated into the rule mode by law L1 (polarity lifting,
    /// load refusal.
    Not(Box<Pattern>),
    /// Author-form intersection (`&`). this slice refuses it everywhere: even at the root it
    /// needs the position product, which is not in this slice.
    Intersect(Box<Pattern>, Box<Pattern>),

    // ---- temporal surface: read-point-anchored, position-based (see WINDOW_SEAM) ----
    /// `past[lo..hi](g)`: at least `lo` events satisfying `g` within the last `hi`
    /// positions (`hi: None` = whole retained history). `lo == 1` is the plain
    /// "formerly within W" reading.
    Past { lo: usize, hi: Option<usize>, guard: GuardId },
    /// `prev[k](g)`: the event exactly `k` positions before the read point satisfies
    /// `g`.
    Prev { k: usize, guard: GuardId },
    /// `g_body since[lo..hi] g_anchor`: some position `j` at distance in `[lo, hi]`
    /// from the read point satisfies `g_anchor`, and every position strictly after
    /// `j` satisfies `g_body`.
    ///
    /// **The `since` ruling, pinned by gate G21: no anchor means NO match** (the strong
    /// reading). `since` is an existential over anchors, so an empty history — or
    /// history with no anchor at a legal distance — is not a match no matter how well
    /// the body holds. The *weak* variant ("if no anchor exists, the body must hold
    /// over the whole retained history") is a different construct and is **not** what
    /// `since[lo..hi]` means: it adds matches on exactly the no-anchor traces, which is
    /// an under-deny for a `Require` rule. An author who wants it writes it as
    /// separate construct — "body holds everywhere" is `star(body)`, i.e. a `Star` over
    /// the body test — and gate G21 asserts that the two answers differ on
    /// no-anchor row. `state::SinceState` (`in_range >= 1`), the decision paths
    /// `eval`, and the reference oracle (`oracle::lang`) all answer "no match",
    /// G21's mutation control (`--features fault-weak-since`) makes the carrier answer
    /// "match" on a missing anchor to prove the gate can go red.
    ///
    /// Declared asymmetry, not fixed here: the anchored counter
    /// `#(g) since a cmp k` keeps the **weak** region reading — while no anchor has
    /// ever matched, the counted region extends back over the whole retained history
    /// ([`state::CountState::counted`], pinned by `tests/state_commit_paths.rs`). That parameter
    /// bounds a *region of counting*, it is not a match condition, and changing it
    /// would change verdicts, so the G21 ruling is scoped to `Since`.
    Since {
        lo: usize,
        hi: Option<usize>,
        anchor: GuardId,
        body: GuardId,
    },
    /// `#(g) cmp k`, whole-history (`anchor: None`) or anchored at the most recent
    /// `g_anchor` position (`anchor: Some`). Anchored windows are not supported
    /// this slice — see [`Pattern::Count`] use in `admit`.
    Count {
        guard: GuardId,
        cmp: CountCmp,
        k: usize,
        anchor: Option<GuardId>,
    },
}

// ---- builder helpers: the only way to build a policy in this slice (no parser) ----

pub fn test(g: GuardId) -> Pattern {
    Pattern::Test(g)
}
pub fn all() -> Pattern {
    Pattern::All
}
pub fn epsilon() -> Pattern {
    Pattern::Epsilon
}
pub fn empty() -> Pattern {
    Pattern::Empty
}
pub fn seq(a: Pattern, b: Pattern) -> Pattern {
    Pattern::Seq(Box::new(a), Box::new(b))
}
pub fn seq3(a: Pattern, b: Pattern, c: Pattern) -> Pattern {
    seq(seq(a, b), c)
}
pub fn union(a: Pattern, b: Pattern) -> Pattern {
    Pattern::Union(Box::new(a), Box::new(b))
}
pub fn star(p: Pattern) -> Pattern {
    Pattern::Star(Box::new(p))
}
pub fn not(p: Pattern) -> Pattern {
    Pattern::Not(Box::new(p))
}
pub fn intersect(a: Pattern, b: Pattern) -> Pattern {
    Pattern::Intersect(Box::new(a), Box::new(b))
}
pub fn past(lo: usize, hi: usize, g: GuardId) -> Pattern {
    Pattern::Past { lo, hi: Some(hi), guard: g }
}
pub fn past_open(lo: usize, g: GuardId) -> Pattern {
    Pattern::Past { lo, hi: None, guard: g }
}
pub fn prev(k: usize, g: GuardId) -> Pattern {
    Pattern::Prev { k, guard: g }
}
pub fn since(lo: usize, hi: usize, anchor: GuardId, body: GuardId) -> Pattern {
    Pattern::Since { lo, hi: Some(hi), anchor, body }
}
pub fn since_open(lo: usize, anchor: GuardId, body: GuardId) -> Pattern {
    Pattern::Since { lo, hi: None, anchor, body }
}
pub fn count(g: GuardId, cmp: CountCmp, k: usize) -> Pattern {
    Pattern::Count { guard: g, cmp, k, anchor: None }
}
pub fn count_since(g: GuardId, cmp: CountCmp, k: usize, anchor: GuardId) -> Pattern {
    Pattern::Count { guard: g, cmp, k, anchor: Some(anchor) }
}

/// `span(P) = (lo, hi)`, `hi: None` = unbounded above. `unsatisfiable` propagates
/// `Empty` leaf so that `Seq(Empty, X)` is not reported as a matchable pattern.
///
/// # The span unit: positions of *which* stream?
///
/// `Span` and everything derived from it — `CompiledRule::build_depth` (the fold quota,
/// same value as `Carrier::covers`'s `needed_folds` argument), `admit`'s `WindowParams`
/// refusal, `eval::required_span`/`required_through` — count **positions of the stream
/// carrier reads**. Which stream that is depends on the rule, and mixing the two readings is
/// the mistake this note exists to prevent
///
/// * an **unpartitioned** rule reads the store, so one position is one store entry
///   `build_depth = hi` store entries, `WindowParams` refuses a window the store horizon
///   cannot supply in that same unit, `required_through` is a store position, and the bounded
///   build starts at store index `len - hi` (arithmetic — nothing has to be probed);
/// * a **partitioned** rule reads **one key's own feed stream**, so one position is one event
///   of that key: `build_depth = hi` *feed events*. The rings are key-local
///   (`state::WindowState::keyed`), which is why `prev[k]` on a keyed carrier means "
///   event k back in this key's stream", not "k store positions back".
///
/// For a keyed rule those two counts differ by the feed **sparsity** — store entries per feed
/// event for that key. In the binding-churn shape (: 17 keys,
/// one event per key per commit) sparsity is 17, so a declared span of 1 024 costs at most
/// `1 024 × 17 = 17 408` **probed store positions** while requiring exactly 1 024 **folds**.
/// The kernel reports them as different counters and never conflates them
/// `Report::key_commits`/`event_visits` are folds, `Report::rebuild_events` is store entries
/// build touched, and gate G33 ties out each against the declared span separately — folds
/// against `bindings × hi`, probes against `bindings × hi × sparsity` — with
/// predicted-vs-measured line for each.
///
/// Which unit is authoritative where: the **fold quota** is the soundness quantity (it is
/// what [`state::Carrier::covers`] requires before a verdict may be definite); the **probe
/// count** is the cost quantity (what a build walked); and the **reserve** plus
/// `WindowParams` horizon refusals speak the *declared* unit `hi` alone, never
/// sparsity-multiplied one, because a carrier's memory is bounded by what its rings can hold,
/// not by how far a build had to look to fill them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Span {
    pub lo: usize,
    pub hi: Option<usize>,
    pub unsatisfiable: bool,
}

impl Span {
    pub fn bounded(lo: usize, hi: usize) -> Span {
        Span { lo, hi: Some(hi), unsatisfiable: false }
    }
    pub fn unbounded(lo: usize) -> Span {
        Span { lo, hi: None, unsatisfiable: false }
    }
    pub const BOTTOM: Span = Span { lo: 0, hi: Some(0), unsatisfiable: true };

    pub fn is_bounded(&self) -> bool {
        self.hi.is_some() && !self.unsatisfiable
    }
    pub fn hi_or_inf(&self) -> Option<usize> {
        self.hi
    }
    fn sum(a: Option<usize>, b: Option<usize>) -> Option<usize> {
        match (a, b) {
            (Some(x), Some(y)) => {
                let s = x.saturating_add(y);
                if s > SPAN_SATURATE_HI {
                    None
                } else {
                    Some(s)
                }
            }
            _ => None,
        }
    }
    fn max_opt(a: Option<usize>, b: Option<usize>) -> Option<usize> {
        match (a, b) {
            (Some(x), Some(y)) => Some(x.max(y).min(SPAN_SATURATE_HI)),
            _ => None,
        }
    }
    /// `min` with `None` = ∞: this is the `Intersect` narrowing arm, where an
    /// unbounded operand contributes nothing (T5). Not the same as `max_opt`.
    fn min_opt(a: Option<usize>, b: Option<usize>) -> Option<usize> {
        match (a, b) {
            (Some(x), Some(y)) => Some(x.min(y)),
            (Some(x), None) => Some(x),
            (None, Some(y)) => Some(y),
            (None, None) => None,
        }
    }
}

/// Bottom-up structural fold.
pub fn span(p: &Pattern) -> Span {
    match p {
        Pattern::Empty => Span::BOTTOM,
        Pattern::Epsilon => Span::bounded(0, 0),
        Pattern::All => Span::unbounded(0),
        Pattern::Test(_) => Span::bounded(1, 1),

        Pattern::Seq(a, b) => {
            let (sa, sb) = (span(a), span(b));
            if sa.unsatisfiable || sb.unsatisfiable {
                return Span::BOTTOM;
            }
            Span {
                lo: sa.lo.saturating_add(sb.lo),
                hi: Span::sum(sa.hi, sb.hi),
                unsatisfiable: false,
            }
        }
        Pattern::Union(a, b) => {
            let (sa, sb) = (span(a), span(b));
            if sa.unsatisfiable {
                return sb;
            }
            if sb.unsatisfiable {
                return sa;
            }
            Span {
                lo: sa.lo.min(sb.lo),
                hi: Span::max_opt(sa.hi, sb.hi),
                unsatisfiable: false,
            }
        }
        // T1 + T6: Star is ALWAYS (0, ∞). Do not special-case "star of a nullable /
        // zero-length body". Star(Epsilon) and Star(Test) are both unbounded.
        Pattern::Star(_) => Span::unbounded(0),
        // T3: an unbounded operand hidden inside `~` is decisive for span; hi(~P)=∞
        // unconditionally. In this slice this node is refused below the root anyway.
        Pattern::Not(_) => Span::unbounded(0),
        // T5: narrowing bounds the *result*, never the operands. Kept for the shape
        // corpus; this slice refuses the node, so this arm never reaches an evaluator.
        Pattern::Intersect(a, b) => {
            let (sa, sb) = (span(a), span(b));
            if sa.unsatisfiable || sb.unsatisfiable {
                return Span::BOTTOM;
            }
            Span {
                lo: sa.lo.max(sb.lo),
                hi: Span::min_opt(sa.hi, sb.hi),
                unsatisfiable: false,
            }
        }

        // Anchored nodes: span = lookback reach (module header).
        Pattern::Past { lo, hi, .. } => match hi {
            // T2: an open upper window is ∞, not `lo`.
            Some(h) => Span::bounded(*lo, *h),
            None => Span::unbounded(*lo),
        },
        Pattern::Prev { k, .. } => Span::bounded(*k + 1, *k + 1),
        Pattern::Since { lo, hi, .. } => match hi {
            Some(h) => Span::bounded(*lo + 1, *h + 1),
            None => Span::unbounded(*lo + 1),
        },
        // "counts, not lengths": a whole-history count has no length bound even
        // though its state is O(1). Same for the anchored form (via its anchor).
        Pattern::Count { .. } => Span::unbounded(0),
    }
}

/// **Is this tail a claim about the whole word**, rather than about distances from the read point?
///
/// The bare-word factorization nodes — `Test`, `All`, `Epsilon`, `Empty`, `Seq`, `Star`, `Not`,
/// `Intersect` — are evaluated over the word as a unit: `Test(g)` is "the word is exactly one event
/// satisfying g", `Epsilon` is "the word is empty", `Seq` splits the word in two. Their answer can be
/// falsified by an event *anywhere* in the word, so their reach is the whole word, and `span(p).lo` does
/// not state it: `span(Test) = (1, 1)` counts the events the match needs, not the events the answer
/// depends on.
///
/// The read-point-anchored nodes — `past[lo..hi]`, `prev[k]`, `since[lo..hi]`, `#(g)` — are the opposite:
/// their answer is a function of a declared region behind the read point, so `false` here, and their
/// completeness question is the fold quota (`needed_folds`), not the word.
///
/// Why this is asked at all: for a **keyed** rule the word is every event this key ever fed. Retention
/// that drops positions the store can no longer name shrinks that word without saying so, and an answer
/// taken from the shortened word is an answer to a different claim — the (c) law's refusal case. Gate:
/// `tests/fault_retention_polarity::the_keyed_route_across_a_harmless_cut_answers_what_the_keyed_reference_answers`
/// (the r77 / r268 / r328 arms, where a `Deny` and an `Allow` were both certified across a cut that kept
/// the position the `Deny` cited).
pub fn whole_word_claim(p: &Pattern) -> bool {
    match p {
        Pattern::Test(_) | Pattern::All | Pattern::Epsilon | Pattern::Empty => true,
        Pattern::Seq(a, b) | Pattern::Union(a, b) | Pattern::Intersect(a, b) => {
            whole_word_claim(a) || whole_word_claim(b)
        }
        Pattern::Star(_) | Pattern::Not(_) => true,
        Pattern::Past { .. } | Pattern::Prev { .. } | Pattern::Since { .. } | Pattern::Count { .. } => false,
    }
}

/// is this pattern's carrier **suffix-local** — does its state at the read point
/// depend on nothing older than the pattern's own declared span?
///
/// True exactly for the temporal carriers with a declared upper bound (`past[lo..hi]`,
/// `prev[k]`, `since[lo..hi]`) and root `|` combinations of them: each keeps a ring whose
/// length the construct itself declares, so a carrier that folded the newest `span.hi`
/// positions (for a keyed carrier, the newest `span.hi` events *of its own key*) is in
/// same state as one that folded the whole retained store.
///
/// False for a **regex subtree**: `RegexState` runs its NFA over the whole retained word
/// (`cur = epsilon_closure(move(cur))` from the start set), so its accept bit depends on
/// where the word begins — trimming the front of the store would change the answer, which
/// is exactly the class gate G28 keeps dead. Also false for anything with an unbounded span
/// (`#` counters, `all`, `star`, open windows), whose carriers hold whole-history state.
///
/// `admit` uses this with `span(p).hi` to decide whether a metered carrier build may stop at
/// the declared span (gates G33 / G34); a pattern that is not suffix-local is built
/// old way, oldest→newest over the whole retained store.
pub fn suffix_local_bounded(p: &Pattern) -> bool {
    match p {
        Pattern::Union(a, b) => suffix_local_bounded(a) && suffix_local_bounded(b),
        Pattern::Past { hi: Some(_), .. } => true,
        Pattern::Prev { .. } => true,
        Pattern::Since { hi: Some(_), .. } => true,
        _ => false,
    }
}

// ---- state representation -------------------------------------

/// **Which per-key state a construct is allowed to hold**, chosen from the *declared pattern*
/// (plus whether the carrier names witness positions), never from the data. This is
/// classification `admit` runs at plan time and `state::build_tree` obeys at build time;
/// two call the same pure function, so "the representation depends on what the history looked
/// like" is not expressible: the bound is
/// number decided at load, and `state_bytes_predicted == state_bytes_measured ==
/// state_bytes_held` still has to come out 1.000).
///
/// The rule, in one sentence: **a construct gets window-independent state exactly when its
/// verdict is a threshold over the window and its carrier names no per-position witness set;
/// otherwise it gets one slot per position its own declaration says it can read.**
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StateRepr {
    /// A count over the carrier's own stream, no per-position state. `#(g) op k` (saturating
    /// at `k+1`) and an **open** window `past[lo..]`, whose count never needs an eviction.
    Counter,
    /// `past[lo..hi]` on a carrier that names no witness positions (a keyed carrier, whose
    /// slots are key-local — see the declared deviation in `state::WindowState::witnesses`).
    /// The verdict is "at least `lo` matches inside the last `hi` positions", which is decided
    /// exactly by the **`lo`-th newest match**: it is inside the window iff every match older
    /// than it is too. So the carrier keeps the positions of the newest `lo` matches — `lo ×
    /// 4 B`, independent of `hi`. This is the same threshold-bounding argument
    ///  `#(distinct x) >= n`, applied to window counts.
    /// The payload is the number of positions it holds = the author's `lo`.
    Threshold(usize),
    /// `body since[lo..hi] anchor` on a witness-silent carrier. `since` is an **existential**
    /// over anchors, so only the *newest* anchor at distance `>= lo` can witness it: a body
    /// violation disqualifies everything older than itself, and an anchor farther than `hi`
    /// rules out every anchor older than it. Keeping that one anchor needs a `delay`-slot
    /// delay line — the anchor bits of the last `delay = lo + 1` positions, which is how
    /// carrier learns when an anchor reaches distance `lo` — and no window-sized table.
    AnchorDelay(usize),
    /// One slot per position the construct declares it can read: `prev[k]` -> `k+1`;
    /// windowed `past`/`since` on a carrier that **does** name witness positions (an
    /// unpartitioned carrier) -> its own window length. `R` is the pattern's parameter, never
    /// the store's length.
    Slots(usize),
    /// A regex subtree: the active-position NFA bitset plus the fired-edge witness ring
    /// (`state::RegexState`). Its accept bit is a whole-word property, so it is neither
    /// suffix-local nor aggregatable, and its witness ring is horizon-sized — the term,
    /// which is refused and priced rather than silently shrunk (shrinking it drops witnesses).
    Nfa,
}

impl StateRepr {
    pub fn glyph(&self) -> &'static str {
        match self {
            StateRepr::Counter => "counter",
            StateRepr::Threshold(_) => "threshold",
            StateRepr::AnchorDelay(_) => "anchor-delay",
            StateRepr::Slots(_) => "slots",
            StateRepr::Nfa => "nfa",
        }
    }

    /// True when the representation's bytes do not grow with the rule's declared window.
    /// `Slots` is window-proportional **by declaration** (it is what the construct says it
    /// reads); `Nfa` is horizon-proportional (the term).
    pub fn window_independent(&self) -> bool {
        matches!(
            self,
            StateRepr::Counter | StateRepr::Threshold(_) | StateRepr::AnchorDelay(_)
        )
    }

    /// Summary slots this representation holds, charged against
    /// `Caps::max_summary_slots_per_key`: `lo` positions for a threshold ring, `delay` slots
    /// for an anchor delay line. `Counter` needs none.
    pub fn summary_slots(&self) -> usize {
        match self {
            StateRepr::Threshold(n) => *n,
            StateRepr::AnchorDelay(d) => *d,
            _ => 0,
        }
    }
}

/// The load-time switch that keeps the earlier representation reachable as a **control arm**
/// (`Caps::window_repr`, same shape as `Caps::build_direction`
/// `Caps::key_materialization`: declared at load, frozen into the policy, never noticed at
/// decide time). `Ring` is what gates G38 / G39 run to show the aggregate carriers are doing
/// work, and to reproduce the `window + 49` B / key red baseline in the same process.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WindowRepr {
    /// Classify per construct (`state_repr` below) and build the smallest exact carrier
    /// classification allows. The default.
    Aggregate,
    /// Every windowed construct keeps its per-position bit ring, keyed or not — the earlier
    /// shape, `window + 49` B per key carrier. The control arm; never the shipping default.
    Ring,
}

impl WindowRepr {
    /// One-column tag for published tables (G38, `examples/windowed_carrier_bytes.rs`).
    pub fn glyph(&self) -> &'static str {
        match self {
            WindowRepr::Aggregate => "aggregate",
            WindowRepr::Ring => "ring",
        }
    }
}

/// Classify **one construct**. `keyed` says the carrier belongs to one key of a partitioned
/// rule, which is what makes it witness-silent (a keyed ring indexes that key's own stream
/// names no store position — the deviation `state::WindowState::witnesses` documents). Kept
/// `pub` because `admit` (reserve, refusal, published classification) and `state::build_tree`
/// (the allocation) must both read this one function.
pub fn state_repr(p: &Pattern, keyed: bool, choice: WindowRepr) -> StateRepr {
    if choice == WindowRepr::Ring {
        // The control arm: the earlier per-position shape, sized by the construct's own
        // declared window, whatever the classification would have said.
        return match p {
            Pattern::Past { hi, .. } => match hi {
                Some(h) => StateRepr::Slots((*h).max(1)),
                None => StateRepr::Counter,
            },
            Pattern::Prev { k, .. } => StateRepr::Slots(k + 1),
            Pattern::Since { lo, hi, .. } => StateRepr::Slots(match hi {
                Some(h) => h + 1,
                None => lo + 1,
            }),
            Pattern::Count { .. } => StateRepr::Counter,
            _ => StateRepr::Nfa,
        };
    }
    match p {
        Pattern::Past { lo, hi: Some(h), .. } if keyed && threshold_smaller(*lo, *h) => {
            StateRepr::Threshold(*lo)
        }
        Pattern::Past { hi: None, .. } => StateRepr::Counter,
        Pattern::Past { hi: Some(h), .. } => StateRepr::Slots((*h).max(1)),
        Pattern::Prev { k, .. } => StateRepr::Slots(k + 1),
        Pattern::Since { lo, hi: Some(h), .. } if keyed && anchor_delay_smaller(*lo, *h) => {
            StateRepr::AnchorDelay(lo + 1)
        }
        Pattern::Since { hi: Some(h), .. } => StateRepr::Slots(h + 1),
        Pattern::Since { lo, .. } => StateRepr::Slots(lo + 1),
        Pattern::Count { .. } => StateRepr::Counter,
        _ => StateRepr::Nfa,
    }
}

// The **crossover**, in declared bytes. Both representations are exact; they differ in what they
// charge. A threshold ring costs 4 B per position of the author's `lo` plus a fixed bookkeeping
// charge; a bit ring costs 1 B per position of the author's `hi` plus a smaller one. Below
// crossover the ring is simply the smaller exact carrier, and taking it is not a fallback
// aggregate exists to delete window-proportional growth, not to add fixed cost to a narrow rule.
// Inputs are the declared parameters only, so the choice is still made from the pattern, never
// from a history.

/// Bookkeeping a bit-ring window carrier charges beyond its slots (`state::WindowState`).
pub const RING_FIXED_BYTES: usize = 16;
/// Bookkeeping a `since` anchor-ring carrier charges beyond its slots (`state::SinceState`).
pub const SINCE_RING_FIXED_BYTES: usize = 32;
/// Bookkeeping a threshold carrier charges beyond its `lo` positions
/// (`state::WindowAggState`).
///  note:** the carrier gained a second `lo`-sized ring (`match_pos`, the store positions
/// the feeds behind each match slot) and a newest-own-feed tag that `last_pos` already carries, so
/// the tags are charged as `lo * 4` next to this constant and the **fixed** part does not move
/// unlike the earlier `ANCHOR_DELAY_FIXED_BYTES` bump, no new scalar field was needed.
pub const THRESHOLD_FIXED_BYTES: usize = 40;
/// Bookkeeping an anchor-delay carrier charges beyond its `lo + 1` slots
/// (`state::SinceAggState`). moved this from 40 to 48: the carrier now carries the delay
/// line's **write slot** (`committed % dlen`) so the per-event fold does an add-and-compare
/// instead of a hardware divide — a carrier's `dlen` is a runtime field, so the compiler cannot
/// strength-reduce `(cur % dlen)`. The 8 B is charged here, not absorbed (gate G44).
pub const ANCHOR_DELAY_FIXED_BYTES: usize = 48;

/// the ONE load-time decision that arms the keyed threshold carrier's position tags**
/// (`state::WindowAggState::match_pos`, the store position of the feed behind each held match).
/// It is the declared keyed window posture: with `Caps::key_state_window == 0` (the shipped
/// default, the count posture) nothing can read a tag, so nothing is allocated and nothing is
/// charged — the carrier is byte-for-byte the shipped and keeps the shipped admissibility headroom at
/// `Caps::max_state_bytes_per_rule`. Every site that allocates the ring or prices it consults this
/// one function, which is what keeps the pair from drifting (the G45 unpriced-carrier defect)
/// what makes the cost land only where the feature is opted.
pub const fn position_tags_armed(key_window: usize) -> bool {
    key_window > 0
}

/// Bytes a threshold ring holds for `past[lo..hi]`: one `u32` per position of the threshold.
pub fn threshold_bytes(lo: usize) -> usize {
    lo * 4 + THRESHOLD_FIXED_BYTES
}

/// Bytes the bit ring holds for the same construct.
pub fn window_ring_bytes(hi: usize) -> usize {
    hi.max(1) + RING_FIXED_BYTES
}

pub fn threshold_smaller(lo: usize, hi: usize) -> bool {
    threshold_bytes(lo) < window_ring_bytes(hi)
}

/// Bytes an anchor delay line holds for `since[lo..hi]`: one slot per position of `lo`, plus
/// newest counted anchor, which is a scalar (charged in the fixed part).
pub fn anchor_delay_bytes(lo: usize) -> usize {
    lo + 1 + ANCHOR_DELAY_FIXED_BYTES
}

pub fn since_ring_bytes(hi: usize) -> usize {
    hi + 1 + SINCE_RING_FIXED_BYTES
}

pub fn anchor_delay_smaller(lo: usize, hi: usize) -> bool {
    anchor_delay_bytes(lo) < since_ring_bytes(hi)
}

/// The classification of every **leaf** construct of a rule, in the pre-order
/// `state::build_tree` walks it. Published at load (`CompiledRule::state_reprs`) so a reader
/// can see which representation a rule got without re-deriving it, and asserted against
/// measured bytes by gate G38.
pub fn state_repr_tree(p: &Pattern, keyed: bool, choice: WindowRepr) -> Vec<StateRepr> {
    let mut out: Vec<StateRepr> = Vec::new();
    repr_walk(p, keyed, choice, &mut out);
    out
}

fn repr_walk(p: &Pattern, keyed: bool, choice: WindowRepr, out: &mut Vec<StateRepr>) {
    match p {
        // `Union` costs a child vector (`+ 8 B` in the reserve), not a carrier of its own.
        Pattern::Union(a, b) => {
            repr_walk(a, keyed, choice, out);
            repr_walk(b, keyed, choice, out);
        }
        // A regex subtree is one carrier for the whole contiguous subtree, and the subtree may
        // not contain a temporal node (`shape_error` refuses that at load), so stopping here
        // matches `build_tree`'s `other =>` arm exactly.
        other => out.push(state_repr(other, keyed, choice)),
    }
}

/// The largest **threshold ring** (`lo` positions) and the largest **anchor delay line**
/// (`lo + 1` slots) the rule declares, over the keyed carriers it will build. `None` =
/// rule has no summary carrier. `admit` charges these in the reserve and refuses a rule whose
/// need exceeds `Caps::max_summary_slots_per_key` — the cap is what makes "O(1) per key"
/// bound rather than a hope.
pub fn summary_slots_needed(p: &Pattern, keyed: bool, choice: WindowRepr) -> Option<usize> {
    let mut worst: Option<usize> = None;
    summary_walk(p, keyed, choice, &mut worst);
    worst
}

fn summary_walk(p: &Pattern, keyed: bool, choice: WindowRepr, worst: &mut Option<usize>) {
    match p {
        Pattern::Union(a, b) => {
            summary_walk(a, keyed, choice, worst);
            summary_walk(b, keyed, choice, worst);
        }
        other => {
            // The threshold ring's `lo` is charged next to the pattern (`Pattern::Past`), not
            // through `StateRepr`, because the refusal payload has to name the author's own
            // number.
            let need = state_repr(other, keyed, choice).summary_slots();
            if need > 0 {
                *worst = Some(match *worst {
                    Some(cur) => cur.max(need),
                    None => need,
                });
            }
        }
    }
}

/// `P` is nullable — it can match `ε`. Kept separate from `span` because `Star` needs
/// it for the nullable-star *warning* while `span` must still report `∞` (T1).
pub fn nullable(p: &Pattern) -> bool {
    match p {
        Pattern::Empty => false,
        Pattern::Epsilon | Pattern::All => true,
        Pattern::Test(_) => false,
        Pattern::Seq(a, b) => nullable(a) && nullable(b),
        Pattern::Union(a, b) => nullable(a) || nullable(b),
        Pattern::Star(_) => true,
        Pattern::Not(_) => false,
        Pattern::Intersect(a, b) => nullable(a) && nullable(b),
        Pattern::Past { lo, .. } => *lo == 0,
        Pattern::Prev { .. } => false,
        Pattern::Since { lo, .. } => *lo == 0,
        Pattern::Count { cmp, k, .. } => *cmp != CountCmp::Ge || *k == 0,
    }
}

/// True when `P` contains a `Star` whose body is nullable — the warning the design
/// requires surfaced at load (`Star(Epsilon)`, `Star(All)`, `Star(nullable)` are all
/// language-preserving but signal an authoring mistake, and a bench rule can be vacuous
/// exactly this way).
pub fn nullable_star_warning(p: &Pattern, out: &mut Vec<String>) {
    match p {
        Pattern::Star(inner) => {
            if nullable(inner) {
                out.push(format!(
                    "Star over a nullable operand (`{}`) is language-equal to Star over its \
                     non-empty part: the construct adds no reach and usually signals a vacuity",
                    render(inner)
                ));
            }
            nullable_star_warning(inner, out);
        }
        Pattern::Seq(a, b) | Pattern::Union(a, b) | Pattern::Intersect(a, b) => {
            nullable_star_warning(a, out);
            nullable_star_warning(b, out);
        }
        Pattern::Not(a) => nullable_star_warning(a, out),
        _ => {}
    }
}

pub fn node_count(p: &Pattern) -> usize {
    match p {
        Pattern::Test(_) | Pattern::All | Pattern::Epsilon | Pattern::Empty | Pattern::Past { .. }
        | Pattern::Prev { .. } | Pattern::Since { .. } | Pattern::Count { .. } => 1,
        Pattern::Seq(a, b) | Pattern::Union(a, b) | Pattern::Intersect(a, b) => {
            1 + node_count(a) + node_count(b)
        }
        Pattern::Star(a) | Pattern::Not(a) => 1 + node_count(a),
    }
}

pub fn depth(p: &Pattern) -> usize {
    match p {
        Pattern::Test(_) | Pattern::All | Pattern::Epsilon | Pattern::Empty | Pattern::Past { .. }
        | Pattern::Prev { .. } | Pattern::Since { .. } | Pattern::Count { .. } => 1,
        Pattern::Seq(a, b) | Pattern::Union(a, b) | Pattern::Intersect(a, b) => {
            1 + depth(a).max(depth(b))
        }
        Pattern::Star(a) | Pattern::Not(a) => 1 + depth(a),
    }
}

/// Every guard id referenced by the pattern, in first-visit order.
pub fn guard_ids(p: &Pattern, out: &mut Vec<GuardId>) {
    let add = |g: GuardId, out: &mut Vec<GuardId>| {
        if !out.contains(&g) {
            out.push(g);
        }
    };
    match p {
        Pattern::Test(g) => add(*g, out),
        Pattern::Past { guard, .. } | Pattern::Prev { guard, .. } => add(*guard, out),
        Pattern::Since { anchor, body, .. } => {
            add(*anchor, out);
            add(*body, out);
        }
        Pattern::Count { guard, anchor, .. } => {
            add(*guard, out);
            if let Some(a) = anchor {
                add(*a, out);
            }
        }
        Pattern::All | Pattern::Epsilon | Pattern::Empty => {}
        Pattern::Seq(a, b) | Pattern::Union(a, b) | Pattern::Intersect(a, b) => {
            guard_ids(a, out);
            guard_ids(b, out);
        }
        Pattern::Star(a) | Pattern::Not(a) => guard_ids(a, out),
    }
}

/// The certified shape rule: temporal surface nodes may appear only at the tail
/// root or beneath root-level `Union`. Regex nodes are unconstrained.
///
/// Why: the temporal nodes' resumable state is anchored at the read point (the end
/// the committed word). Inside `Seq`/`Star`/`Intersect`/`Not`, the sub-pattern is
/// matched against a *substring* whose end is a split point the engine does not know,
/// so it would need one state instance per split point — the product / determinization
/// cost this slice refuses.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ShapeError {
    /// A temporal node sits inside `Seq` / `Star` / `&` / mid-stream `~`.
    NestedTemporal { path: String },
    /// A `~` below the tail root.
    MidStreamNot { path: String },
    /// A `&` anywhere (this slice has no position product).
    MidStreamIntersect { path: String },
    /// A `~` at a non-root position reached through `Union` only after `Not`.
    NotOperandNotRoot { path: String },
}

impl fmt::Display for ShapeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ShapeError::NestedTemporal { path } => write!(
                f,
                "temporal construct at `{path}` is not at the tail root: its resumable state \
                 is anchored at the read point, so inside a sequence it would need one instance \
                 per split point (position product, not admitted in this slice)"
            ),
            ShapeError::MidStreamNot { path } => write!(
                f,
                "complement `~` at `{path}` is below the tail root: this slice admits no `~` \
                 there; lift it into the rule mode instead"
            ),
            ShapeError::MidStreamIntersect { path } => write!(
                f,
                "intersection `&` at `{path}` is not admitted in this slice: it needs the \
                 position product over active-position sets"
            ),
            ShapeError::NotOperandNotRoot { path } => write!(
                f,
                "complement operand at `{path}` is not the whole tail: only a root-level `~` \
                 can be eliminated into the mode by law L1"
            ),
        }
    }
}

/// Check the shape, root first. `root_not_used` tracks that at most one root-level `~`
/// is consumed by the L1 polarity rewrite.
pub fn shape_error(p: &Pattern) -> Option<ShapeError> {
    check(p, true, "tail", &mut false)
}

fn check(p: &Pattern, at_root: bool, path: &str, not_used: &mut bool) -> Option<ShapeError> {
    match p {
        Pattern::Test(_) | Pattern::All | Pattern::Epsilon | Pattern::Empty => None,
        Pattern::Past { .. } | Pattern::Prev { .. } | Pattern::Since { .. } | Pattern::Count { .. } => {
            if at_root {
                None
            } else {
                Some(ShapeError::NestedTemporal { path: path.to_string() })
            }
        }
        Pattern::Seq(a, b) => check(a, false, &format!("{path};1"), not_used)
            .or_else(|| check(b, false, &format!("{path};2"), not_used)),
        Pattern::Star(a) => check(a, false, &format!("{path}*"), not_used),
        Pattern::Union(a, b) => check(a, at_root, &format!("{path}|1"), not_used)
            .or_else(|| check(b, at_root, &format!("{path}|2"), not_used)),
        Pattern::Intersect(..) => Some(ShapeError::MidStreamIntersect { path: path.to_string() }),
        Pattern::Not(a) => {
            if at_root && !*not_used {
                *not_used = true;
                // L1: a single root-level `~` is eliminated into the mode, so its
                // operand is re-checked as a root tail.
                check(a, true, &format!("~{path}"), not_used)
            } else if at_root {
                Some(ShapeError::NotOperandNotRoot { path: format!("~{path}") })
            } else {
                Some(ShapeError::MidStreamNot { path: path.to_string() })
            }
        }
    }
}

/// Render a pattern in surface-ish syntax (refusal payloads, reports). A *printer*,
/// not a parser: this slice has neither lexer nor parser (see).
pub fn render(p: &Pattern) -> String {
    match p {
        Pattern::Test(g) => format!("g{}", g),
        Pattern::All => "all".into(),
        Pattern::Epsilon => "eps".into(),
        Pattern::Empty => "none".into(),
        Pattern::Seq(a, b) => format!("({} ; {})", render(a), render(b)),
        Pattern::Union(a, b) => format!("({} | {})", render(a), render(b)),
        Pattern::Star(a) => format!("{}*", render(a)),
        Pattern::Not(a) => format!("~{}", render(a)),
        Pattern::Intersect(a, b) => format!("({} & {})", render(a), render(b)),
        Pattern::Past { lo, hi, guard } => match hi {
            Some(h) => format!("past[{}..{}] g{}", lo, h, guard),
            None => format!("past[{}..] g{}", lo, guard),
        },
        Pattern::Prev { k, guard } => format!("prev[{}] g{}", k, guard),
        Pattern::Since { lo, hi, anchor, body } => match hi {
            Some(h) => format!("g{body} since[{}..{}] g{}", lo, h, anchor),
            None => format!("g{body} since[{}..] g{}", lo, anchor),
        },
        Pattern::Count { guard, cmp, k, anchor } => match anchor {
            None => format!("#(g{}) {} {}", guard, cmp.glyph(), k),
            Some(a) => format!("#(g{}) since g{} {} {}", guard, a, cmp.glyph(), k),
        },
    }
}
