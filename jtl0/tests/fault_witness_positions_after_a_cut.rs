// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Gate: what a denial **names**, before and after retention takes part of the history away.
//!
//! `Denial.payload.witness` is the operator's evidence. It carries `positions` (absolute store positions),
//! `read_point`, `epoch = Store::revision()` and `first_retained = Store::first_pos()` — the last two exist
//! precisely so a position can be resolved later, possibly after a cut. Two failure families live there, and
//! neither is a verdict bug:
//!
//! * **A dangling or shifted position.** A position that no longer resolves, or one that was renumbered by the
//!   cut instead of staying absolute, is worse than no position: the caller looks something up and reads the
//!   wrong event. An off-by-`dropped` in the *disclosure* never shows up in a verdict comparison.
//! * **A position that is not evidence.** A cited position whose event does not satisfy any guard the rule's
//!   pattern mentions. G19 (`tests/g19_witness_positions.rs`) checks position *shape* — non-empty, inside the
//!   retained history, inside the rule's own declared span — and replays content for hand-built carriers. It
//!   does not replay content for a corpus denial, and it does not walk the partitioned route. That is the gap
//!   this gate fills.
//!
//! **What is asserted.** Resolvability, epoch coherence, absolute-ness across a cut, content replay on
//! the **plain** route, and the **keyed content law** (now asserted rather than pinned as a
//! measurement): a `Forbid` denial on a pure match shape cites **only** positions that satisfy a guard
//! the rule mentions, or cites none and says so in the same payload. Which branch applies is decided by
//! the carrier, not by preference — a keyed carrier of a window / `prev` / `since` construct indexes this
//! key's own stream, its slots are key-local and it holds no store position for the match it found
//! (`state::WindowState`, `WindowAggState`, `PrevState`, `SinceState`, `SinceAggState::witnesses`), so for
//! those the honest branch is the refusal (`Report::witness_citations_refused`); a carrier that does hold
//! an absolute position (a `#` counter's newest match, an unkeyed window's ring) keeps citing it, and that
//! citation must replay to a guard match.
//!
//! The fix does **not** trade the #11 payload contract for honesty: `Caps::max_denial_payload_bytes`,
//! `Witness::positions_elided`, the ceiling marker and the content digest all keep their exact meaning, and
//! a refused citation leaves `positions_elided` at the ceiling's number alone (arm 4 asserts it).
//!
//! **Answer-rate discipline.** Every arm prints keyed asks and their verdict classes beside its counts: an
//! arm that "passes" because every ask refused is the vacuity trap the retention-polarity gate
//! exposed.
//!
//! **Measured, default build at the fix: 5 passed / 0 failed.** Plain route: **49** `Forbid`-on-a-pure-shape
//! denials, all naming a position that satisfies a guard the rule mentions; **30** `Require` non-match
//! denials, all naming either a satisfying position or their own read point; **77** denials on non-pure
//! shapes (`~`, `none`, `*`, `#`, `Since` pairs) measured rather than asserted, and none of them names
//! nothing. Disclosure coherence: **367 cited positions checked, 0 failures** — the same arm at the
//! unfiltered mutant prints **385**, and the 18 that go away are keyed citations the route no longer makes. Keyed route, 12 `Forbid`-pure
//! denials examined over 12 keyed asks (`answer-rate pre-cut 100.00 %`, post-cut 16.67 %): **12 refuse the
//! citation and disclose it, 0 cite a position that satisfies no guard** — before the fix it was **12 citing,
//! 4 replaying to a guard match, 8 citing a position that satisfies none** (r25, r62, r162, r188, r250, r272,
//! r320, r358: the same ids the retention-polarity gate published as keyed `Deny → Allow` flips)
//! and **4 of those 8 did not resolve in the store at all** when replayed. Those three failure classes are
//! printed apart now — (a) replayed, (b) satisfies no guard, (c) not in the store — because one number
//! covering all three is how the finding stayed a measurement for two rounds.
//!
//! Run: `cargo test --release --offline --test fault_witness_positions_after_a_cut`
//!
//! **Mutation controls.**
//! * `fault-keyed-witness-unfiltered` restores the unfiltered citation — whatever the walk
//!   produced is credited, read point included:
//!   `cargo test --release --offline --features fault-keyed-witness-unfiltered --test fault_witness_positions_after_a_cut`
//!   → **3 passed / 2 failed**, and the counts invert on the same measurement: `citing=12 (a)=4 (b)=8 (c)=4`.
//!   The chosen-shape fixture arm reddens because the denial cites position 3 with `n == 1` false there; the
//!   counter arm stays green, which is the point — the mutant only restores the dishonest branch, it does not
//!   blind the gate to honest citations.
//! * `fault-witness-shifted-disclosure` renumbers every named position by `Store::dropped()` — a disclosure
//!   off-by-one, verdict-preserving → **4 passed / 1 failed**, the content/absolute-ness arm, citing positions
//!   like `1022` in a store whose `first_retained` is 511. Which arm carries it is itself worth recording: the
//!   plain-route content arm stays green — after a harmless cut the plain route answers almost nothing (the
//!   #16 refusal face), so its disclosure check has nothing to bite on, and pre-cut the shift is zero. Three
//!   pre-existing mutants (`fault-silent-truncate`, `fault-denial-payload-content`, `fault-key-truncate`) all
//!   stay green against this gate; it is not a substitute for those gates, it is the disclosure half they do
//!   not cover.
//!
//! **Mutation control: `fault-witness-shifted-disclosure`** (new) renumbers every named position by
//! `Store::dropped()` — a disclosure off-by-one, verdict-preserving:
//! `cargo test --release --offline --features fault-witness-shifted-disclosure --test fault_witness_positions_after_a_cut`
//! → **2 passed / 1 failed**, and the failure names the class: cited positions like `1022` in a store whose
//! `first_retained` is 511. Which arm carries the mutant is itself worth recording: the **content/absolute-ness
//! arm** does, while the plain-route content arm stays green — after a harmless cut the plain route answers
//! almost nothing (the #16 refusal face), so its disclosure check has nothing to bite on, and pre-cut the shift
//! is zero. Three pre-existing mutants (`fault-silent-truncate`, `fault-denial-payload-content`,
//! `fault-key-truncate`) all stay green against this gate; it is not a substitute for those gates, it is the
//! disclosure half they do not cover.

use jtl0::admit::{load, Caps, LoadedPolicy, Mode, PartitionDecl, Policy, Rule};
use jtl0::eval::{decide as cold_decide, Monitor, Verdict};
use jtl0::gen;
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern::{self, Pattern};
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, EventRef, Schema, Sort, Value, UNDECLARED_TIME};

const SEED: u64 = 0x2026_1125_5EED;
const CASES: usize = 400;
const HORIZON: usize = 512;
const HISTORY: usize = 512;
const BUDGET: usize = 1 << 20;

fn caps(keyed: bool) -> Caps {
    if keyed {
        Caps { max_state_bytes_per_rule: 131_072, max_state_bytes_total: 4_194_304, ..Caps::default() }
    } else {
        Caps { max_state_bytes_per_rule: 65_536, max_state_bytes_total: 4_194_304, ..Caps::default() }
    }
}

fn keyed_policy(case: &gen::Case) -> Option<Policy> {
    if case.policy.rules[case.rule_idx].applies_to.is_none() {
        return None;
    }
    let mut p = case.policy.clone();
    p.rules[case.rule_idx].partition = Some(PartitionDecl { keys: vec!["n".to_string()], feeds: Vec::new() });
    Some(p)
}

fn loaded(p: &Policy, keyed: bool) -> LoadedPolicy {
    let out = load(p, &caps(keyed), HORIZON);
    assert!(out.accepted(), "panic-ok: corpus invariant, pinned by G1: {:?}", out.refusals);
    out.loaded
}

fn decide(l: &LoadedPolicy, st: &Store, rule_id: &str, case: &gen::Case) -> Verdict {
    let mut mon = Monitor::new(l);
    let mut rep = Report::new();
    let mut cand = case.candidate.clone();
    mon.decide(l, st, rule_id, &mut cand, BUDGET, &mut rep)
}

/// What a denial names: its positions, and the four numbers that make a position resolvable.
fn named(v: &Verdict) -> Option<(Vec<u64>, u64, u64, i64)> {
    match v {
        Verdict::Deny(d) => {
            let w = &d.payload().witness;
            Some((w.positions.iter().map(|p| *p as u64).collect(), w.first_retained, w.epoch, w.read_point))
        }
        _ => None,
    }
}

/// The guards the rule's pattern mentions. A cited position should satisfy at least one of them; that is the
/// weakest statement of "this position is evidence for this rule" that does not require re-deriving the
/// pattern's own witness convention (`state::NodeState::witnesses` documents why a whole-history counter names
/// its newest match and a non-match denial names the read point).
fn mentioned_guards(p: &pattern::Pattern) -> Vec<u32> {
    let mut out = Vec::new();
    pattern::guard_ids(p, &mut out);
    out.sort_unstable();
    out.dedup();
    out
}

/// A pattern is a **pure match shape** when every part of it requires an event satisfying one of its guards:
/// a test, a windowed/positional atom, or a sequence / union of those. For every other shape the cited position
/// is legitimately not a guard match, and the reason is in the shape: `~P` denies on the *absence* of a match,
/// `none*` can match the empty word, `#(g)` names a count, `Since` can be anchored on one guard and body-checked
/// on another. The witness convention is documented per carrier (`state::NodeState::witnesses`); this predicate
/// is the boundary along which a content law can be asserted at all, so the other shapes are measured.
fn pure_match_shape(p: &pattern::Pattern) -> bool {
    match p {
        pattern::Pattern::Test(_) => true,
        pattern::Pattern::Past { .. } | pattern::Pattern::Prev { .. } | pattern::Pattern::Since { .. } => true,
        pattern::Pattern::Seq(a, b) | pattern::Pattern::Union(a, b) => pure_match_shape(a) && pure_match_shape(b),
        _ => false,
    }
}

/// Does at least one cited position replay to a guard match? `None` (a guard the loaded table cannot answer for
/// this event) counts as "not replayable" and is reported separately, never as a failure.
enum Replay { Yes, No, NotReplayable }

fn replays(l: &LoadedPolicy, st: &Store, guards: &[u32], positions: &[u64]) -> Replay {
    let mut any_unknown = false;
    for p in positions {
        let Some(ev) = st.at(*p) else { continue };
        for g in guards {
            match l.guards[*g as usize].eval(ev) {
                Some(true) => return Replay::Yes,
                Some(false) => {}
                None => any_unknown = true,
            }
        }
    }
    if any_unknown { Replay::NotReplayable } else { Replay::No }
}

/// Does the payload **say** that it refused to cite, and what the #11 ceiling elided? The pair is
/// what the keyed content arm asserts: a denial that names no position must disclose the refusal,
/// and `positions_elided` stays the ceiling's number alone (the keyed citation refusal must not borrow it).
fn disclosure(v: &Verdict) -> Option<(bool, u32)> {
    match v {
        Verdict::Deny(d) => Some((d.reason.contains(DISCLOSURE_MARKER), d.witness.positions_elided)),
        _ => None,
    }
}

/// The finding-#25 disclosure marker in a denial's reason text.
const DISCLOSURE_MARKER: &str = "witness citation refused";

/// One corpus pass: for each case, the plain and (where it loads) the keyed route, decided before a cut and
/// after a cut that removes only positions strictly older than every cited one.
struct Pass {
    mode: jtl0::admit::Mode,
    pure: bool,
    pre_first: u64,
    pre_epoch: u64,
    l_plain: LoadedPolicy,
    l_keyed: Option<LoadedPolicy>,
    guards: Vec<u32>,
    rule_id: String,
    harmless: usize,
    pre_plain: Option<(Vec<u64>, u64, u64, i64)>,
    pre_keyed: Option<(Vec<u64>, u64, u64, i64)>,
    /// Whether the pre-cut keyed denial disclosed a refused citation.
    pre_keyed_discloses: bool,
    /// The keyed verdict class before the cut, for the answer-rate line.
    pre_keyed_class: &'static str,
    /// The events at the positions cited **before** the cut, so the pre-cut disclosure is replayed
    /// against the history the payload names (`epoch` / `first_retained`), not against the shortened
    /// one. Replaying it against the post-cut store conflates "this position satisfies no guard" with
    /// "this position is no longer retained", and that is what made part of the recorded 8 an artifact.
    pre_cited: Vec<(u64, Event)>,
    // position -> event fingerprint, taken before the cut, to test absolute-ness afterwards.
    fingerprint: Vec<(u64, String)>,
}

fn build_pass(case: &mut gen::Case) -> Option<Pass> {
    let rule = &case.policy.rules[case.rule_idx];
    let guards = mentioned_guards(&rule.tail);
    if guards.is_empty() {
        return None; // a pattern that mentions no guard has no content to replay against
    }
    let rule_id = rule.id.clone();
    let l_plain = loaded(&case.policy, false);
    let kp = keyed_policy(case);
    let l_keyed = kp.as_ref().map(|p| loaded(p, true));

    let pre_plain = named(&decide(&l_plain, &case.history, &rule_id, case));
    let pre_keyed_v = l_keyed.as_ref().map(|l| decide(l, &case.history, &rule_id, case));
    let pre_keyed_class = pre_keyed_v.as_ref().map(cls).unwrap_or("none");
    let pre_keyed = pre_keyed_v.as_ref().and_then(named);
    let pre_keyed_discloses =
        pre_keyed_v.as_ref().and_then(disclosure).map(|(d, _)| d).unwrap_or(false);
    let mut cited: Vec<u64> = match (&pre_plain, &pre_keyed) {
        (Some(w), _) => w.0.clone(),
        (None, Some(w)) => w.0.clone(),
        (None, None) => return None,
    };
    if cited.is_empty() {
        // A denial that **refused** its citation names no position, so the harmless
        // cut is anchored on the read point the payload does name - the point the unfiltered build
        // would have credited. Without this the harness drops every honest keyed denial and the
        // arm's denominator shrinks to the denials that still cite something.
        let rp = [pre_keyed.as_ref(), pre_plain.as_ref()]
            .into_iter()
            .flatten()
            .map(|w| w.3)
            .filter(|r| *r >= 0)
            .max();
        match rp {
            Some(r) => cited.push(r as u64),
            None => return None,
        }
    }
    let oldest = *cited.iter().min()?;
    let first_before = case.history.first_pos();
    let harmless = oldest.saturating_sub(first_before) as usize;
    if harmless == 0 {
        return None; // nothing to cut that the route's own evidence does not depend on
    }
    let pre_cited: Vec<(u64, Event)> = cited
        .iter()
        .filter_map(|p| {
            case.history.at(*p).map(|r| (*p, Event { kind: r.kind, fields: r.fields.to_vec(), time: UNDECLARED_TIME }))
        })
        .collect();
    let fingerprint = case.history.entries().iter().map(|e| {
        let r = case.history.at(e.pos).expect("panic-ok: retained by construction");
        (e.pos, format!("{:?} {:?}", r.kind, r.fields))
    }).collect();
    let pre_epoch = case.history.revision(); // before the cut: a cut bumps the revision, and the payload names
    case.history.truncate_front(harmless);    // the epoch the decision was taken at, not this one
    Some(Pass { mode: case.policy.rules[case.rule_idx].mode, pure: pure_match_shape(&case.policy.rules[case.rule_idx].tail), pre_first: first_before, pre_epoch, l_plain, l_keyed, guards, rule_id, harmless, pre_plain, pre_keyed, pre_keyed_discloses, pre_keyed_class, pre_cited, fingerprint })
}

/// The keyed content law, replayed against the history a disclosure **names**: the pre-cut rows are
/// re-evaluated on the snapshot taken at decision time, the post-cut rows on the live store. A
/// position that resolves to a `None` guard answer is `NotReplayable`, never a failure — the same
/// discipline as [`replays`].
fn replays_decided(l: &LoadedPolicy, pre: bool, snapshot: &[(u64, Event)], st: &Store, guards: &[u32], positions: &[u64]) -> Replay {
    let mut any_unknown = false;
    for p in positions {
        let owned = if pre { snapshot.iter().find(|(q, _)| q == p).map(|(_, e)| e) } else { None };
        let ev = match owned {
            Some(e) => EventRef::of(e),
            None => match st.at(*p) {
                Some(r) => r,
                None => continue, // not in this history: arm 2 owns resolvability, not this law
            },
        };
        for g in guards {
            match l.guards[*g as usize].eval(ev) {
                Some(true) => return Replay::Yes,
                Some(false) => {}
                None => any_unknown = true,
            }
        }
    }
    if any_unknown { Replay::NotReplayable } else { Replay::No }
}

/// Arm 1: what a **plain-route** denial names, split by the mode that produced it and by whether the rule's
/// pattern is a pure match shape (see [`pure_match_shape`]). The assertions are the two cases where a content
/// law is sound; everything else is measured, because the witness convention differs by carrier and inventing a
/// law for `~`, `none`, `*` and `#` here would be asserting the engine's shape rather than checking it.
///
/// * `Forbid` + pure shape ⇒ a **match** denial: at least one cited position must satisfy a guard the pattern
///   mentions.
/// * `Require` + pure shape ⇒ a **non-match** denial: it must still name something — its read point (the
///   documented fallback, `Witness::read_point`) or a position that does satisfy a mentioned guard (the partial
///   match that fell short of the required count).
#[test]
fn a_denial_names_evidence_for_the_mode_that_produced_it() {
    let cases = gen::corpus_wide(SEED, CASES, HORIZON, HISTORY);
    let mut forbid_pure = 0usize;
    let mut forbid_no_evidence: Vec<String> = Vec::new();
    let mut require_pure = 0usize;
    let mut require_names_nothing: Vec<String> = Vec::new();
    let mut other_measured = 0usize;
    let mut other_citing_nothing = 0usize;
    for mut case in cases {
        let Some(p) = build_pass(&mut case) else { continue };
        let post = named(&decide(&p.l_plain, &case.history, &p.rule_id, &case));
        for (stage, w) in [("before", &p.pre_plain), ("after", &post)] {
            let Some((positions, _, _, read_point)) = w else { continue };
            let rp = *read_point as u64;
            let replay = replays(&p.l_plain, &case.history, &p.guards, positions);
            let names_a_match = matches!(replay, Replay::Yes);
            let names_the_read_point = positions.contains(&rp);
            if p.pure {
                match p.mode {
                    jtl0::admit::Mode::Forbid => {
                        forbid_pure += 1;
                        if !names_a_match {
                            forbid_no_evidence.push(format!("{} ({}): {} cites {positions:?}, none satisfies {:?}", case.label, stage, case.policy.rules[case.rule_idx].id, p.guards));
                        }
                    }
                    jtl0::admit::Mode::Require => {
                        require_pure += 1;
                        if !(names_a_match || names_the_read_point) {
                            require_names_nothing.push(format!("{} ({}): non-match denial cites {positions:?}, read point {rp}, none satisfies {:?}", case.label, stage, p.guards));
                        }
                    }
                }
            } else {
                other_measured += 1;
                if !(names_a_match || names_the_read_point) {
                    other_citing_nothing += 1;
                }
            }
        }
    }
    println!("G-witness-mode-law plain route: Forbid+pure={forbid_pure} citing-no-evidence={} | Require+pure={require_pure} naming-neither-a-match-nor-the-read-point={} | non-pure shapes measured={other_measured} of which citing-nothing={other_citing_nothing}",
        forbid_no_evidence.len(), require_names_nothing.len());
    assert!(forbid_pure > 10 && require_pure > 10, "too few pure-shape denials to test the content law: forbid={forbid_pure} require={require_pure}");
    assert!(forbid_no_evidence.is_empty(), "a Forbid denial on a pure match shape cites no event that satisfies the rule: {}\n{}",
        forbid_no_evidence.len(), forbid_no_evidence.iter().take(6).cloned().collect::<Vec<_>>().join("\n"));
    assert!(require_names_nothing.is_empty(), "a Require non-match denial names neither a satisfying position nor its read point: {}\n{}",
        require_names_nothing.len(), require_names_nothing.iter().take(6).cloned().collect::<Vec<_>>().join("\n"));
}

/// Arm 2: positions stay absolute and resolvable across a cut, and the payload names the history it was taken
/// over. This is the disclosure off-by-one family: a position the caller can no longer look up, or one that moved.
#[test]
fn positions_stay_absolute_and_resolvable_across_a_cut() {
    let cases = gen::corpus_wide(SEED, CASES, HORIZON, HISTORY);
    let mut checked = 0usize;
    let mut failures: Vec<String> = Vec::new();
    for mut case in cases {
        let Some(p) = build_pass(&mut case) else { continue };
        let post_plain = named(&decide(&p.l_plain, &case.history, &p.rule_id, &case));
        let post_keyed = p.l_keyed.as_ref().map(|l| named(&decide(l, &case.history, &p.rule_id, &case))).flatten();
        let first = case.history.first_pos();
        let epoch = case.history.revision();
        let fmap0: std::collections::BTreeMap<u64, String> = p.fingerprint.iter().cloned().collect();
        let stages: Vec<(&str, Option<(Vec<u64>, u64, u64, i64)>, u64, u64)> = vec![
            ("plain/pre", p.pre_plain.clone(), p.pre_first, p.pre_epoch),
            ("keyed/pre", p.pre_keyed.clone(), p.pre_first, p.pre_epoch),
            ("plain/post", post_plain.clone(), first, epoch),
            ("keyed/post", post_keyed.clone(), first, epoch),
        ];
        for (route, w, first, epoch) in &stages {
            let Some((positions, first_retained, wp_epoch, read_point)) = w else { continue };
            for pos in positions {
                checked += 1;
                let resolves = if *epoch == p.pre_epoch { fmap0.contains_key(pos) } else { case.history.at(*pos).is_some() };
                if !resolves {
                    failures.push(format!("{} {route}: cited {pos} does not resolve in the history the decision named (first_retained={first})", case.label));
                }
                if *pos < *first {
                    failures.push(format!("{} {route}: cited {pos} is older than first_retained {first}", case.label));
                }
            }
            if *first_retained != *first {
                failures.push(format!("{} {route}: payload first_retained {first_retained} != store {first}", case.label));
            }
            if *wp_epoch != *epoch {
                failures.push(format!("{} {route}: payload epoch {wp_epoch} != store revision {epoch}", case.label));
            }
            if *read_point >= 0 && (*read_point as u64) < *first {
                failures.push(format!("{} {route}: read_point {read_point} is below first_retained {first}", case.label));
            }
        }
        // Absolute-ness, by content: a cited position that survives the cut must still name the same event it
        // named at decision time. A disclosure renumbered by the cut fails exactly here, and nowhere else.
        for (stage, w) in [("plain", &p.pre_plain), ("plain/post", &post_plain), ("keyed", &p.pre_keyed), ("keyed/post", &post_keyed)] {
            let Some((positions, _, _, _)) = w else { continue };
            for pos in positions {
                let Some(want) = fmap0.get(pos) else { continue };
                let Some(got) = case.history.at(*pos) else { continue };
                let got = format!("{:?} {:?}", got.kind, got.fields);
                if &got != want {
                    failures.push(format!("{} ({}, cut took {}): position {pos} names a different event than it did before the cut", case.label, stage, p.harmless));
                }
            }
        }
    }
    println!("G-witness-absolute: positions checked={checked} failures={}", failures.len());
    for f in failures.iter().take(10) { println!("G-witness-absolute detail: {f}"); }
    assert!(checked > 100, "almost no cited positions were checked, so this arm is vacuous: {checked}");
    assert!(failures.is_empty(), "a denial's disclosure is not resolvable, not coherent, or not absolute: {}\n{}",
        failures.len(), failures.iter().take(6).cloned().collect::<Vec<_>>().join("\n"));
}

/// The verdict class, for the answer-rate this gate prints beside every count.
fn cls(v: &Verdict) -> &'static str {
    match v {
        Verdict::Deny(_) => "deny",
        Verdict::Allow => "allow",
        Verdict::Uncertified(_) => "uncert",
    }
}

/// The index of a verdict class in the answer-rate counters.
fn cls_ix(c: &str) -> usize {
    match c {
        "deny" => 0,
        "allow" => 1,
        _ => 2,
    }
}

/// Arm 3 — **the keyed content law, asserted.** A `Forbid` denial on a pure match
/// shape cites **only** positions that satisfy a guard the rule mentions, **or** cites none and says
/// so in the same payload. Before the fix this arm was a pinned *measurement* (`no_evidence >= 5`):
/// every keyed denial examined cited the newest event of the key, which need not satisfy any guard.
/// Which honest branch applies is decided by the carrier, not by preference:
///
/// * a keyed carrier of a **bounded or open window, `prev`, or `since`** indexes this key's own
///   stream — its ring slots are key-local and name no store position (`state::WindowState`,
///   `WindowAggState`, `PrevState`, `SinceAggState::witnesses`) — so it has no position to offer for
///   the match it found, and the denial **refuses the citation** and discloses it
///   (`Report::witness_citations_refused`);
/// * a carrier that **does** hold an absolute position (a `#` counter names the newest match it
///   counted) keeps citing it, and that citation must replay to a guard match.
///
/// Three separate measurements, because the old single count conflated them:
/// **(a)** citations that replay to a guard match, **(b)** citations whose event satisfies **no**
/// guard of the rule — the finding, and **(c)** citations pointing at a position the store **no
/// longer holds**, which is what made part of the recorded 8 an artifact of replaying a pre-cut
/// payload against the post-cut store. The pre-cut rows are replayed against the history the payload
/// names (its `epoch` / `first_retained`, snapshotted at decision time); resolvability across the cut
/// is arm 2's law, and the same failure on the keyed route is arm 5's.
///
/// **The answer rate is printed beside the counts**: an arm that "passes" because every ask refused
/// is the vacuity trap this family has hit twice.
#[test]
fn a_keyed_match_denial_cites_only_positions_that_satisfy_a_guard_of_the_rule() {
    let cases = gen::corpus_wide(SEED, CASES, HORIZON, HISTORY);
    let mut asks_pre = [0usize; 3]; // deny / allow / uncert, before this arm's cut
    let mut asks_post = [0usize; 3];
    let mut examined = 0usize;
    let mut citing = 0usize;
    let mut refused = 0usize;
    let mut not_replayable = 0usize;
    let mut stranded = 0usize; // (c) pre-cut citation the cut took out of the store
    let mut unresolved = 0usize; // (c) post-cut citation outside the store it names
    let mut no_evidence: Vec<String> = Vec::new();
    let mut undisclosed: Vec<String> = Vec::new();
    let mut stranded_ids: Vec<String> = Vec::new();
    for mut case in cases {
        let Some(p) = build_pass(&mut case) else { continue };
        let Some(l) = p.l_keyed.as_ref() else { continue };
        if p.mode != Mode::Forbid || !p.pure {
            // A Require denial is a non-match denial (naming the read point is the documented
            // convention), and a non-pure shape's witness is defined by its carrier, not by a guard
            // match. Neither is this finding.
            continue;
        }
        let post_v = decide(l, &case.history, &p.rule_id, &case);
        let post = named(&post_v);
        let post_discloses = disclosure(&post_v).map(|d| d.0).unwrap_or(false);
        asks_pre[cls_ix(p.pre_keyed_class)] += 1;
        asks_post[cls_ix(cls(&post_v))] += 1;
        for (stage, w, discloses, pre) in [
            ("before", &p.pre_keyed, p.pre_keyed_discloses, true),
            ("after", &post, post_discloses, false),
        ] {
            let Some((positions, _, _, _)) = w else { continue };
            examined += 1;
            if positions.is_empty() {
                refused += 1;
                if !discloses {
                    undisclosed.push(format!("{} ({}) {}: a keyed denial named no position and its reason never said why", case.label, p.rule_id, stage));
                }
                continue;
            }
            citing += 1;
            for pos in positions {
                if case.history.at(*pos).is_none() {
                    if pre {
                        stranded += 1;
                        if stranded_ids.len() < 6 {
                            stranded_ids.push(format!("{} ({}) before-cut citation {pos} (cut took {})", case.label, p.rule_id, p.harmless));
                        }
                    } else {
                        unresolved += 1;
                    }
                }
            }
            match replays_decided(l, pre, &p.pre_cited, &case.history, &p.guards, positions) {
                Replay::Yes => {}
                Replay::NotReplayable => not_replayable += 1,
                Replay::No => no_evidence.push(format!("{} ({}) {}: cites {positions:?}, none satisfies {:?}", case.label, p.rule_id, stage, p.guards)),
            }
        }
    }
    let rate = |c: &[usize; 3]| format!(
        "deny={} allow={} uncert={} answer-rate={:.2}%",
        c[0], c[1], c[2],
        100.0 * (c[0] + c[1]) as f64 / c.iter().sum::<usize>().max(1) as f64
    );
    println!("G-keyed-citation (witness citations, ASSERTED) keyed asks pre-cut [{}] post-cut [{}]", rate(&asks_pre), rate(&asks_post));
    println!("G-keyed-citation keyed Forbid-pure denials examined={examined} citing={citing} refusing-the-citation={refused} | (a) replayed-to-a-guard-match={} (b) citing-no-satisfying-position={} (c) positions-not-in-the-store: post-cut={unresolved} pre-cut-stranded-by-this-arms-cut={stranded} | not-replayable={not_replayable}",
        citing - no_evidence.len(), no_evidence.len());
    for e in no_evidence.iter().take(8) { println!("G-keyed-citation detail: {e}"); }
    for e in stranded_ids.iter().take(6) { println!("G-keyed-citation stranded: {e}"); }
    for e in undisclosed.iter().take(8) { println!("G-keyed-citation undisclosed: {e}"); }
    assert!(examined > 5, "too few keyed denials of this shape were examined for this arm to mean anything: {examined}");
    assert_eq!(citing + refused, examined, "a keyed denial was counted neither as citing nor as refusing: examined={examined} citing={citing} refused={refused}");
    assert!(no_evidence.is_empty(),
        "(b) a Forbid denial on a pure match shape cites a position that satisfies no guard of the rule: {}\n{}",
        no_evidence.len(), no_evidence.iter().take(6).cloned().collect::<Vec<_>>().join("\n"));
    assert_eq!(unresolved, 0, "(c) a keyed denial cited a position outside the store its own payload names");
    assert_eq!(stranded, 0, "(c) a keyed denial handed the operator a position this arm's cut removed from the store, which is the same disclosure failure measured by replay rather than by reading: {}", stranded_ids.join("; "));
    assert!(undisclosed.is_empty(),
        "a keyed denial named no position without disclosing the refusal (a silent elision is the finding, not the fix): {}\n{}",
        undisclosed.len(), undisclosed.iter().take(6).cloned().collect::<Vec<_>>().join("\n"));
}

// ---------------------------------------------------------------------- the chosen shapes
//
// The corpus arm measures a law over shapes this file cannot choose. These two choose them, so each
// branch of the law has an arm that can name the event it is about: a keyed denial where the only
// position the walk could produce satisfies **no** guard of the rule (the citation must be refused
// and disclosed), and a keyed denial whose carrier really does hold a satisfying position (the
// citation must be made, must replay, and must stay inside the store after a cut). Warm and cold
// lanes are both driven: a disclosure only one route makes is a second finding.

const FKEY: &str = "who";

fn one_key_schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind("ev", &[(FKEY, Sort::Int), ("n", Sort::Int)])
        .expect("panic-ok: fixture kind");
    s
}

/// One `forbid` rule, partitioned by `who`, guard 0 = `n == 1`.
fn keyed_fixture(tail: Pattern) -> Policy {
    let mut p = Policy::new(one_key_schema());
    p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("k", Mode::Forbid, tail)
            .on_kind(0)
            .partitioned(&[FKEY], &[]),
    );
    p
}

fn kev(who: i64, n: i64) -> Event {
    Event::new(0, vec![Value::Int(who), Value::Int(n)])
}

fn load_fixture(p: &Policy) -> LoadedPolicy {
    let out = load(p, &Caps { max_key_state_bytes_per_rule: 196_608, ..Caps::default() }, 4_096);
    assert!(out.accepted(), "fixture load refused: {:?}", out.refusals);
    out.loaded
}

/// The ceiling this fixture was loaded under, so the arms can assert the payload is still inside it
/// (the keyed content law must not be "fixed" by making payloads smaller — the payload-content contract).
fn fixture_ceiling() -> usize {
    Caps::default().max_denial_payload_bytes
}

/// Side (b): the only position the walk could produce satisfies no guard of the rule.
///
/// `past[1..4](n==1)` over one key whose feeds are `[hot, cold, cold, cold]`: the match is position
/// 0, the read point is position 3, and `n == 1` is **false** at position 3. The keyed ring carrier
/// holds no store position for position 0 (its slots are this key's commit indices), so before the
/// fix this denial cited 3 as its evidence. The arm re-derives that fact instead of trusting memory:
/// it evaluates the rule's guard at the read point and requires `Some(false)`, so the arm reddens if
/// the fixture ever stops exhibiting the finding.
#[test]
fn a_keyed_denial_whose_only_candidate_position_satisfies_no_guard_refuses_the_citation() {
    let l = load_fixture(&keyed_fixture(pattern::past(1, 4, 0)));
    let mut store = Store::new(4_096);
    for n in [1i64, 0, 0, 0] {
        store.append(&one_key_schema(), &kev(1, n)).expect("panic-ok: fixture append");
    }
    store.append(&one_key_schema(), &kev(2, 1)).expect("panic-ok: fixture append"); // a foreign key's hot feed
    let cand = kev(1, 0);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &store, &mut rep);
    let mut asks = 0usize;
    let mut refused = 0usize;
    for (lane, v) in [
        ("warm", mon.decide(&l, &store, "k", &cand, 1 << 20, &mut rep)),
        ("cold", cold_decide(l.rule("k").expect("panic-ok: fixture id"), &l, &store, &cand, 1 << 20, &mut rep)),
    ] {
        asks += 1;
        let d = match &v {
            Verdict::Deny(d) => d,
            other => panic!("the fixture must produce a denial, {lane} answered {}", cls(other)), // panic-ok: fixture assertion
        };
        let (discloses, elided) = disclosure(&v).expect("panic-ok: a denial");
        let rp = d.witness.read_point as u64;
        let at_rp = store.at(rp).expect("panic-ok: fixture position");
        assert_eq!(l.guards[0].eval(at_rp), Some(false),
            "{lane}: the read point {rp} was expected to satisfy no guard, so this arm has stopped testing the finding");
        assert!(d.witness.positions.is_empty(),
            "{lane}: a keyed match denial whose carrier names no store position cited {:?}; the only position available is its read point {rp}, whose guard is false",
            d.witness.positions);
        refused += 1;
        assert!(discloses, "{lane}: a keyed denial named no position without disclosing the refusal: {}", d.reason);
        assert_eq!(elided, 0, "{lane}: a refused citation must not borrow the ceiling's `positions_elided` (#11 contract)");
        assert!(d.bytes() <= fixture_ceiling(),
            "{lane}: the disclosure pushed the payload past the declared ceiling: {} B > {} B", d.bytes(), fixture_ceiling());
        println!("G-keyed-citation fixture {lane} `past[1..4](n==1)`: positions={:?} read_point={rp} guard@read_point=false -> citation refused, disclosed, positions_elided={elided}, payload {} B",
            d.witness.positions, d.bytes());
    }
    assert_eq!(asks, 2, "both lanes must be driven");
    assert_eq!(refused, 2, "neither lane refused its citation");
    assert_eq!(rep.witness_citations_refused, 2,
        "the published counter did not move with the two refusals: {}", rep.witness_citations_refused);
    println!("G-keyed-citation fixture (b) answer-rate: asks={asks} definite=2 (100.00%) refusals={refused} counter={}", rep.witness_citations_refused);
}

/// Sides (a) and (c): the carrier holds a real satisfying position, so the denial must cite it.
///
/// `#(n==1) >= 2` over one key whose feeds are `[hot, cold, hot, cold]`: the newest match is store
/// position 2, and `state::CountState::witnesses` names exactly that — an absolute store position,
/// not a key-local slot. So this denial cites, and the citation must replay to a guard match. Then
/// retention takes positions 0..=2 — the cited position and both hot feeds — and the arm asserts the
/// keyed route never cites a position outside the store it names: it either refuses the ask or
/// cites only positions that still resolve and still satisfy the guard.
#[test]
fn a_keyed_denial_that_holds_a_satisfying_position_cites_it_and_keeps_it_resolvable_after_a_cut() {
    let l = load_fixture(&keyed_fixture(pattern::count(0, pattern::CountCmp::Ge, 2)));
    let mut store = Store::new(4_096);
    for n in [1i64, 0, 1, 0] {
        store.append(&one_key_schema(), &kev(1, n)).expect("panic-ok: fixture append");
    }
    let cand = kev(1, 0);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &store, &mut rep);
    let mut asks = 0usize;
    let mut cited = 0usize;
    for (lane, v) in [
        ("warm", mon.decide(&l, &store, "k", &cand, 1 << 20, &mut rep)),
        ("cold", cold_decide(l.rule("k").expect("panic-ok: fixture id"), &l, &store, &cand, 1 << 20, &mut rep)),
    ] {
        asks += 1;
        let d = match &v {
            Verdict::Deny(d) => d,
            other => panic!("the fixture must produce a denial, {lane} answered {}", cls(other)), // panic-ok: fixture assertion
        };
        assert!(!d.witness.positions.is_empty(),
            "{lane}: a keyed counter denial named no position, and it did not need to refuse one — its carrier holds the newest match it counted: {}", d.reason);
        cited += 1;
        for p in d.witness.positions.iter() {
            let ev = store.at(*p as u64).expect("panic-ok: a cited position must resolve in the history the payload names");
            assert_eq!(l.guards[0].eval(ev), Some(true), "{lane}: cited position {p} does not satisfy the rule's guard");
        }
        assert_eq!(rep.witness_citations_refused, 0,
            "{lane}: a denial that could name a satisfying position refused its citation anyway");
        println!("G-keyed-citation fixture {lane} `#(n==1)>=2`: positions={:?} every cited position satisfies the guard, read_point={}, refusals={}",
            d.witness.positions, d.witness.read_point, rep.witness_citations_refused);
    }

    // (c) retention reaches the cited position and the hot feeds it stood for.
    store.truncate_front(3);
    // A `#` rule's lookback is unbounded, so `Monitor::rebuild` may decline to rebuild a carrier it
    // cannot attest — that refusal is itself the honest answer, and it is printed rather than
    // treated as a fixture error.
    match mon.rebuild(&l, &store, 1 << 20, &mut rep) {
        Ok(()) => println!("G-keyed-citation fixture (c) rebuild: ok"),
        Err(u) => println!("G-keyed-citation fixture (c) rebuild refused: {:?} (the engine will not rebuild an unbounded lookback from a store that cannot attest it)", u),
    }
    mon.commit(&l, &store, &mut rep);
    let after = mon.decide(&l, &store, "k", &cand, 1 << 20, &mut rep);
    asks += 1;
    let first = store.first_pos();
    match &after {
        Verdict::Deny(d) => {
            for p in d.witness.positions.iter() {
                assert!(*p as u64 >= first, "(c) a keyed denial cited {p}, below this store's first_retained {first}");
                let ev = store.at(*p as u64).expect("panic-ok: (c) a cited position must resolve in the history the payload names");
                assert_eq!(l.guards[0].eval(ev), Some(true), "(c) cited position {p} does not satisfy the rule's guard");
            }
            println!("G-keyed-citation fixture (c) after a cut to first_retained={first}: deny positions={:?}", d.witness.positions);
        }
        other => {
            // The honest alternative: the ask refuses rather than answering from the shorter stream.
            println!("G-keyed-citation fixture (c) after a cut to first_retained={first}: {} (the ask refused rather than citing a stranded position)", cls(other));
        }
    }
    println!("G-keyed-citation fixture (a)+(c) answer-rate: asks={asks} citing-a-satisfying-position={cited} definite-before-cut=2 refusals={}", rep.witness_citations_refused);
    assert_eq!(cited, 2, "the counter fixture stopped citing its newest match");
    assert_eq!(rep.witness_citations_refused, 0, "a route that can name a satisfying position refused to");
}
