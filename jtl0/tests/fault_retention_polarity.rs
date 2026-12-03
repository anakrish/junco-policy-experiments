// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **Verdict polarity under retention.** A retention cut may remove evidence and thereby change an answer.
//! It may never change an answer whose evidence it did not remove — and it may not quietly turn every answer
//! into a refusal while claiming the polarity law held.
//!
//! **The law.** `Denial` carries `first_retained` and `epoch` beside the witness positions precisely so a
//! caller can tell which history a verdict was taken over. That makes a sharp statement:
//!
//! ```text
//! if a cut removes only positions strictly older than every position the answer cited,
//! then that answer's polarity must not change.
//! ```
//!
//! A `forbid` whose `Deny` becomes `Allow` after a cut that left its witnesses alone is the engine forgetting
//! evidence it still holds — the same species of claim as the retention-carry hole closed earlier:
//! a completeness claim the state did not support.
//!
//! **Answer rate is printed beside every assertion here, on purpose.** The plain route of this corpus measures
//! **0 polarity flips and 162 refusals out of 162 arms**: every answer degraded from `Deny` to
//! `Uncertified` across a cut that took none of its evidence, and a gate asserting only "no flip" passes
//! while the answer rate falls to zero. That is #16 (a positional span against a trimmed store → the rule is
//! blackholed), which is a known open finding; what the measurement adds is the *instrument* rule: a law in
//! this family must report certified-vs-refused counts before and after the cut, or it can hold vacuously and
//! nobody notices.
//!
//! **The keyed half splits into what can be asserted and what cannot, and the line is drawn by what a
//! reference exists to adjudicate.** What used to be unassertable: on 82 keyed arms, 3 printed `Deny → Allow`
//! across a harmless cut and 5 keyed answers disagreed with the reference evaluator (3 an `Allow` where the
//! unkeyed reference denies). `oracle::decide` ranges over the **whole retained store word** and panics on any
//! `key.` atom (`src/oracle.rs`), so "the reference denies" was a statement about *unkeyed* semantics while the
//! rule under test is keyed, and the repo had no keyed reference at all — that is how this class hides. **That
//! is now closed as a class**: `oracle::decide_keyed` is the keyed leg (the word is the asked key's own
//! retained events, a `key.<field>` atom resolves against the candidate's coordinate, and the walk charges
//! `report::Steps` like the kernel's), and the three cases — `r77`, `r268`, `r328` — were then reported as
//! **adjudicated agreements**: the keyed reference answered `Allow` where the engine did, and the unkeyed
//! reference answered `Deny` because it answers a different question.
//!
//! **That closure was rejected, and the three arms stayed open until the fix below.** The counter-
//! evidence is in the fixture itself: in all three the pre-cut certified `Deny` cites a witness **that the cut
//! keeps** (`r77` / `r268` cite 510, `r328` cites 509; the cut is defined as `harmless = oldest_cited_witness -
//! first_retained`, so it takes only older positions), and a certified `Deny` becomes a certified `Allow` for
//! a span-(1,1) claim. Two certified answers to one claim cannot both stand, and a reference defined as "the
//! retained store filtered to the key" agrees with **both** by construction, so its agreement settles nothing.
//! What the keyed reference leg *is* good for — answering the claim where the lookback is covered — is kept;
//! what it is not allowed to be is the definition of the claim. The replacement rule, now law in the kernel:
//! the claim is over the key's own **full** history (a); the engine answers only while the retained part
//! provably covers that lookback (c); otherwise it refuses. `r77`, `r268` and `r328` now end the cut
//! `Uncertified(Truncated)` and keep their pre-cut `Deny`, because their tails are **bare-word factors**
//! (`Test`, `Seq`, `~`, …) whose match is a property of the word as a unit — `pattern::whole_word_claim` — and
//! for a keyed rule that word is every event this key ever fed. The three shapes are still pinned by name in
//! [`a_keyed_tail_is_measured_over_the_keys_own_events_not_the_store_word`], and by id in the polarity arm below.
//!
//! **The semantic ruling, written down because it is a decision and not a test outcome.** A keyed rule's
//! claim ranges over **the key's own event sequence as retained** — `feeds` picks which events route to the
//! key, `keys` picks what a `key.` atom reads off the candidate — so every positional quantity in the tail
//! (`Test`/`Seq`/`Star` word length, `past(lo,hi)`, `prev[k]`, `count`) is counted **in the key's own events**,
//! never in store positions. That is D6's "one unit per bound" applied to the keyed claim, and it settles
//! §D6's (a)/(b) question for the *reference*: a `Store` only holds what retention left, so the keyed reference
//! word is (b), the retained store, filtered to the key. What that ruling does **not** settle is whether an
//! *absence* over that word may be asserted after retention took some of this key's own feeders — that is
//! §D6's (c) (the per-key attestation, still an open design item), and it is a law about the kernel's right to
//! answer, which the reference cannot express: the reference is the answer to the question, never the proof
//! that the answer may be given. **one case of (c) is now law rather than an open item:** where the tail is a
//! bare-word factor, the claim's reach is the key's whole own word, so retention that dropped positions the key
//! could have fed makes the answer unattestable and both keyed sites refuse ( r77 / r268 / r328;
//! control `fault-keyed-word-reach-blind`). The rest of the availability half stays a **measurement**, printed
//! with the answer rate, exactly as before.
//!
//! **What the keyed half now asserts** (in
//! [`the_keyed_route_across_a_harmless_cut_answers_what_the_keyed_reference_answers`], which replaces the arm
//! that could only measure): the same store, rule and candidate asked through a monitor and asked **once** must
//! give the same class (G22's warm / cold law, and the fault was a split exactly there — **10 of 82 keyed
//! arms split before the fix, 0 after**; `--features fault-keyed-absence-floor-blind` restores the split and is
//! the proof the assertion is watching it); every **definite** keyed answer must be the keyed reference's
//! answer, warm and cold; and the **polarity predicate**:
//! a `Deny ↔ Allow` flip across a harmless cut has **no admissible shape**. It is never admissible while the
//! position the pre-cut answer cited is still retained, and the one admissible change across a cut is
//! "the cut reached this key's own lookback **and** the answer after the cut is `Uncertified`" — which a flip,
//! having a certified answer on both sides, can never satisfy. The superseded predicate ("the cut reached this
//! key's own events, so the claim is a different claim and the answer may move") is what let the three arms be
//! closed as reference scope, and it is gone. Measured on this corpus at this commit: keyed arms=66, answer rate
//! after the cut **3 certified / 63 refused** (the whole-word reach took 4 more answers away: 7 → 3),
//! **flips 3 → 0**, and the three reopened ids are printed with their refusal reason. The cost of the reach law
//! is those answers, and it is published rather than hidden.
//! What does **not** need that ruling is the route-agreement law the last arm measures — and the correction
//! the r188 reduction forced on it, which the last two arms pin. As first written, that law read "the keyed
//! route is an optimisation of the same rule, not a second language, so on identical content two certified
//! answers must be the same verdict; keyed may refuse, it may not differ". **That is wrong as stated.**
//! `partition by {k}` makes the rule a claim about *that key's* events: `past[1..4]` counts the last four
//! events **of the key**. A store whose other-key events satisfy the guard while this key's own events do not
//! answers `deny` unkeyed and `allow` keyed, and both answers are honest (measured at cut 0 of the hand-built
//! fixture: keyed `deny`, unkeyed `allow`). So a keyed `Allow` where the unkeyed reference denies is not by
//! itself a defect — and the reference cannot even see the difference, because it has no key concept.
//!
//! What the routes may not disagree about is **availability**. Reduced to six events, the defect is that the
//! claim's lookback is measured in the key's own events while the engine's availability test
//! (`eval::availability`) measures it in the store's:
//!
//! ```text
//! if store.dropped() > 0 && rule.span.hi > store.len()  { refuse (Truncated) }
//! ```
//!
//! When a cut leaves the store with plenty of events **in total** and only one event **of this key**, that test
//! passes, the keyed route used to answer `Allow` from an incomplete key history, and the unpartitioned route on
//! the same store answers `Uncertified`.
//!
//! **What closes it.** The store-wide test above is not the keyed test, and the keyed test already
//! existed in two of the three keyed answer sites: `fold_into_scratch` (tier F, `ScanWhy::Truncated`) and
//! `decide_keyed_cold` (gate G56) both ask whether retention reached **this key's** lookback, and both answer
//! the same way per posture — under a declared extent only a discard inside it counts, under a count posture any
//! drop does, because the reach is a count of the key's own events. The resident arm (`Monitor::decide_keyed`)
//! read only the window form, so under the count posture it reported "nothing reached my lookback" always, and
//! a warm ask certified an absence its own carrier had one feeder for. `PartitionTable::cut_reaches_the_lookback`
//! is now the one per-posture test all three sites read, and the fold quota that follows it is what settles the
//! answer. Proven by probe, not assumed: the repro's asks charge `rebuild_events = 5 / 4` with
//! `cold_replay_events = 0` and `key_state_dir_probes = 0`, so the answer came from the resident carrier and
//! from neither of the other two sites.
//!
//! **Still a measurement, still pinned, still unfixed:** the keyed `Deny` at cut 0 of the six-event fixture
//! cites a witness position that is **not** a satisfying event (it cites the newest own-key event). That is the
//! disclosure half of the finding, a separate defect, and `bad_witness == 1` keeps it visible. Where the
//! store-wide test does fire, both routes refuse honestly — the machinery was never the problem, the quantity
//! was.
//!
//! Run: `cargo test --release --offline --test fault_retention_polarity`
//! Mutation controls: `cargo test --release --offline --features fault-silent-truncate --test fault_retention_polarity`
//! (the availability checks come out); `cargo test --release --offline --features fault-keyed-absence-floor-blind --test fault_retention_polarity`
//! (the resident arm goes back to reading the floor test in the window posture only: 3 arms red — the six-event
//! reduction, the r188 tuple, and the keyed-reference arm — and the printed KEYED line goes back to
//! `certified=20 refused=62 … warm-vs-cold divergences=10`). **Read that mutant's line carefully, because it is
//! the boundary of this instrument: under it the engine certifies 20 answers and the keyed reference agrees
//! with all 20 — the disagreements stay 0 — while the warm / cold law reddens.** The unsound answer is unsound
//! because retention discarded feeders of this key's own history, and a reference whose word *is* the retained
//! word cannot see that. What catches it is the kernel's availability law, not the reference: the reference is
//! the answer to the question, never the proof that the answer may be given; `fault-key-collision --test
//! fault_retention_polarity` collapses two keys into one carrier, and the engine's answer stops being the keyed
//! reference's (`the_keyed_reference_reads_a_key_atom_off_the_candidate_not_off_the_event` goes red on both the
//! warm and the one-shot comparison).

use jtl0::admit::{load, Caps, Mode, PartitionDecl, Policy};
use jtl0::eval::{Monitor, UncertifiedWhy, Verdict};
use jtl0::gen;
use jtl0::oracle::{decide as oracle_decide, decide_keyed as oracle_decide_keyed, KeyedAnswer, OracleVerdict};
use jtl0::report::Report;

const SEED: u64 = 0x2026_1125_5EED; // the G1 / G10 / G20 / G27 / budget-monotonicity corpus seed
const CASES: usize = 400;
const HORIZON: usize = 512;
const HISTORY: usize = 512;
const BUDGET: usize = 1 << 20;

/// Labelled cap raise, the same one `budget_verdict_convergence` and `fault_budget_monotone_polarity` use:
/// the wide corpus keeps the generator's rule shapes but widens the store horizon, and an unbounded-span
/// regex subtree reserves `horizon` witness slots x 4 B per subtree (`state::reserve_state_bytes`, G3's
/// arithmetic); the keyed arm multiplies that by `key_cap`. Memory caps, nowhere in a verdict.
fn plain_caps() -> Caps {
    Caps { max_state_bytes_per_rule: 65_536, max_state_bytes_total: 4_194_304, ..Caps::default() }
}
fn keyed_caps() -> Caps {
    Caps { max_state_bytes_per_rule: 131_072, max_state_bytes_total: 4_194_304, ..Caps::default() }
}

fn keyed_policy(case: &gen::Case) -> Option<Policy> {
    if case.policy.rules[case.rule_idx].applies_to.is_none() {
        return None; // a partitioned rule must name its candidate kind (admit::PartitionScope)
    }
    let mut p = case.policy.clone();
    let r = &mut p.rules[case.rule_idx];
    r.partition = Some(PartitionDecl { keys: vec!["n".to_string()], feeds: Vec::new() });
    Some(p)
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
enum Class {
    Allow,
    Deny,
    Uncert,
}

fn class(v: &Verdict) -> Class {
    match v {
        Verdict::Allow => Class::Allow,
        Verdict::Deny(_) => Class::Deny,
        Verdict::Uncertified(_) => Class::Uncert,
    }
}

fn show(v: &Verdict) -> String {
    match v {
        Verdict::Allow => "allow".to_string(),
        Verdict::Deny(d) => format!("deny(witness {:?})", d.payload().witness.positions),
        Verdict::Uncertified(u) => format!("uncert({:?})", u.why),
    }
}

/// The cited witness positions of a definite denial, or `None` when the payload says it did not carry the
/// whole list (`overflow` / `positions_elided`): then the oldest witness is unknown and "this cut took none
/// of the evidence" has no footing. Those arms are counted as skips, not quietly dropped.
fn cited(v: &Verdict) -> Option<Vec<u64>> {
    match v {
        Verdict::Deny(d) => {
            let w = &d.payload().witness;
            if w.overflow || w.positions_elided > 0 || w.positions.is_empty() {
                None
            } else {
                Some(w.positions.iter().map(|p| *p as u64).collect())
            }
        }
        _ => None,
    }
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
enum Route {
    Plain,
    Keyed,
}

/// One arm's worth of measurement: the pre-cut answer of `route`, the harmless cut its own cited evidence
/// permits, and then **both** routes' answers on the same cut store — fresh monitor and the monitor that
/// lived through the cut — plus the (unkeyed) reference evaluator's answer before and after.
struct Cut {
    label: String,
    route: Route,
    mode: Mode,
    harmless: usize,
    oldest_witness: u64,
    first_retained_before: u64,
    len_after: usize,
    route_before: Class,
    route_fresh: Class,
    route_carried: Class,
    other_fresh: Class,
    /// The same retained content, re-appended into a store with **no retention history** (positions
    /// renumbered from 0, nothing ever dropped). Content and history are then the only difference from the
    /// cut store, so a different answer is an answer about the history and not about the events.
    route_rebuilt: Class,
    other_rebuilt: Class,
    /// The same route asked **once, with no monitor** (`eval::decide`: no carrier survives the call, so
    /// the answer is built by cold replay over the retained store). #24 was a split exactly here: the
    /// monitor's resident arm certified an absence the one-shot arm refused, on the same store, same
    /// rule and same candidate. Gate law below: the two agree, in both directions.
    route_cold: Class,
    /// Why this route refused after the cut, when it refused — the breakdown matters: "the rule looks back 3
    /// positions and only 1 are retained" is an honest refusal; a dirty-state refusal is a different claim.
    route_fresh_why: String,
    /// The refusal in its own words: `Uncertification::note` + `measured` + `cap`, for the monitor minted
    /// on the cut store. The restated warm/cold law (law 4 in
    /// [`the_keyed_route_across_a_harmless_cut_answers_what_the_keyed_reference_answers`]) requires that a
    /// refusal standing where the other monitor answered must name the attestation it is missing, so this
    /// is asserted rather than hoped for.
    route_fresh_note: String,
    /// The same words for the monitor that lived through the cut — the route the per-key attestation
    /// (`PartitionTable::attest_key_history`) decides, and the only one holding an observation of what the
    /// cut took.
    route_carried_note: String,
    oracle_before: Class,
    oracle_after: Class,
    /// The **keyed** reference's answer, before and after the cut: the same `oracle::lang`, over the word
    /// the rule's `partition by` actually ranges over (this key's own retained events), with `key.` atoms
    /// read off the candidate. `None` = the reference declined, and `keyed_ref_refused_after` says why —
    /// that is a fact about the reference's meter, never a verdict about the policy. `None` here also means
    /// "this case has no keyed variant", which the arms below count separately rather than skip silently.
    keyed_ref_before: Option<Class>,
    keyed_ref_after: Option<Class>,
    keyed_ref_refused_after: Option<String>,
    /// What the keyed reference's walk charged, and the population it walked: the unit the keyed claim's
    /// lookback is counted in (D6, one unit per bound).
    keyed_ref_steps_after: usize,
    keyed_own_before: usize,
    keyed_own_after: usize,
    /// The **positions** of the entries the keyed claim ranges over, before and after the cut: the keyed
    /// reference's word with the positions that walk drops. A "harmless" cut has to be checked against the
    /// events the claim actually reads, not against the count the reference charged.
    own_positions_before: Vec<u64>,
    own_positions_after: Vec<u64>,
    /// The asked key's coordinates, and what the store's own record says about the position the pre-cut
    /// answer cited: was it one of this key's events, and did the cut keep it?
    key_stamp: String,
    witness_is_own_event: bool,
    witness_survives_cut: bool,
    /// Every guard the policy declares, evaluated at the cited position: `g0=true g2=false …`, or
    /// `not in the store` when the position is gone. This is what the cited evidence is worth.
    guards_at_witness: String,
    /// The same guards at the newest own event **after** the cut: the position the post-cut answer actually
    /// reads, which is the other half of "which of the two certified answers is wrong".
    guards_at_newest_own_after: String,
    detail: String,
}

/// The keyed reference's verdict as this file's class, or `None` when it refused to answer.
fn keyed_ref_class(a: &KeyedAnswer) -> Option<Class> {
    match a.verdict {
        Some(OracleVerdict::Allow) => Some(Class::Allow),
        Some(OracleVerdict::Deny) => Some(Class::Deny),
        None => None,
    }
}

/// The positions the keyed claim ranges over: `oracle::routed_word`'s word, spelled as store positions.
/// This is the unit a keyed lookback is counted in, and a cut claimed harmless has to be checked against
/// these events — the reference's own walk returns `EventRef`s and drops the positions, which is how
/// "102 own events → 1" came to be read as a licence to move a verdict without anyone naming what was taken.
fn own_positions(
    kp: Option<&Policy>,
    rule_idx: usize,
    candidate: &jtl0::value::Event,
    store: &jtl0::store::Store,
) -> Vec<u64> {
    let p = match kp {
        Some(p) => p,
        None => return Vec::new(),
    };
    let decl = match &p.rules[rule_idx].partition {
        Some(d) => d,
        None => return Vec::new(),
    };
    let feeds: &[String] = if decl.feeds.is_empty() { &decl.keys } else { &decl.feeds };
    let cand_kind = match p.schema.kind(candidate.kind) {
        Some(k) => k,
        None => return Vec::new(),
    };
    let mut idx: Vec<usize> = Vec::with_capacity(feeds.len());
    for f in feeds {
        match cand_kind.field_index(f) {
            Some(i) => idx.push(i),
            None => return Vec::new(),
        }
    }
    let want: Vec<&jtl0::value::Value> = idx.iter().map(|i| &candidate.fields[*i]).collect();
    let mut out: Vec<u64> = Vec::new();
    for e in store.entries() {
        let kind = match p.schema.kind(e.kind()) {
            Some(k) => k,
            None => continue,
        };
        let mut slots: Vec<usize> = Vec::with_capacity(feeds.len());
        let mut routed = true;
        for f in feeds {
            match kind.field_index(f) {
                Some(i) => slots.push(i),
                None => {
                    routed = false;
                    break;
                }
            }
        }
        if !routed {
            continue;
        }
        let ev = store.entry_ref(e);
        if slots.iter().zip(want.iter()).all(|(i, w)| &ev.fields[*i] == *w) {
            out.push(e.pos);
        }
    }
    out
}

/// A key's own positions, printed compactly: the newest 8 with the older ones counted, because a corpus
/// arm can hold ~100 of them and the tail is where a cut bites.
fn show_positions(v: &[u64]) -> String {
    if v.is_empty() {
        return "[]".to_string();
    }
    let skip = v.len().saturating_sub(8);
    let mut s = String::from("[");
    if skip > 0 {
        s.push_str(&format!("…{skip} older, "));
    }
    for (i, p) in v.iter().skip(skip).enumerate() {
        if i > 0 {
            s.push(',');
        }
        s.push_str(&p.to_string());
    }
    s.push(']');
    s
}

/// Every guard the admitted policy compiles, evaluated at one store position: what the cited evidence is
/// worth. `plain` and the keyed policy compile the same guard list (`keyed_policy` only re-declares the
/// partition), so the guard ids in the print are the ids in the reason text.
fn guards_at(guards: &[jtl0::guard::CompiledGuard], store: &jtl0::store::Store, pos: u64) -> String {
    let ev = match store.at(pos) {
        Some(ev) => ev,
        None => return format!("position {pos} is not in the store"),
    };
    guards
        .iter()
        .enumerate()
        .map(|(i, g)| format!("g{i}={}", g.eval(ev).map(|b| b.to_string()).unwrap_or("undeclared".to_string())))
        .collect::<Vec<_>>()
        .join(" ")
}

fn cut_fixture(case: &mut gen::Case, route: Route) -> Option<Cut> {
    let kp = keyed_policy(case);
    let plain_out = load(&case.policy, &plain_caps(), HORIZON);
    assert!(plain_out.accepted(), "panic-ok: corpus invariant, pinned by G1: {:?}", plain_out.refusals);
    let plain = plain_out.loaded;
    let keyed_loaded = match (&kp, route) {
        (Some(p), Route::Keyed) => {
            let out = load(p, &keyed_caps(), HORIZON);
            assert!(out.accepted(), "panic-ok: corpus invariant: {:?}", out.refusals);
            Some(out.loaded)
        }
        _ => None,
    };

    let rule_id = case.policy.rules[case.rule_idx].id.clone();
    let rule = case.policy.rules[case.rule_idx].clone();

    // The keyed reference leg, computed for both routes: the keyed claim belongs to the rule, not to the
    // route that answered it. `decide_keyed` takes the *source* policy so it reads the author's
    // `partition by` declaration, exactly as `admit` resolved it into the plan the engine routes with.
    let cand_ref = case.candidate.clone();
    let kref = |st: &jtl0::store::Store| -> Option<KeyedAnswer> {
        kp.as_ref().map(|p| oracle_decide_keyed(p, &p.rules[case.rule_idx], st, &cand_ref, BUDGET))
    };

    let mut mon_plain = Monitor::new(&plain);
    let mut rep_plain = Report::new();
    let plain_before = mon_plain.decide(&plain, &case.history, &rule_id, &case.candidate, BUDGET, &mut rep_plain);
    let mut mon_keyed = keyed_loaded.as_ref().map(|l| (Monitor::new(l), Report::new()));
    let keyed_before = match (&keyed_loaded, &mut mon_keyed) {
        (Some(l), Some((m, r))) => Some(m.decide(l, &case.history, &rule_id, &case.candidate, BUDGET, r)),
        _ => None,
    };

    // The verdict text has to outlive the verdict (a `Denial` borrows its payload), so the class and the
    // rendering are taken here and carried as plain values from here on.
    let this_class = class(match route { Route::Plain => &plain_before, Route::Keyed => keyed_before.as_ref().unwrap() });
    let this_text = show(match route { Route::Plain => &plain_before, Route::Keyed => keyed_before.as_ref().unwrap() });

    let witnesses = match cited(match route {
        Route::Plain => &plain_before,
        Route::Keyed => keyed_before.as_ref()?,
    }) {
        Some(w) => w,
        None => return None,
    };
    let oldest = *witnesses.iter().min().unwrap();
    let first_before = case.history.first_pos();
    let harmless = oldest.saturating_sub(first_before) as usize;
    if harmless == 0 {
        return None; // nothing to cut that the route's own evidence does not depend on
    }

    let oracle_before = oracle_decide(&case.policy, &rule, &case.history, &case.candidate);
    let kref_before = kref(&case.history);
    // The claim's own word, as positions, and what the cited position actually is. Taken **before** the cut
    // so the comparison is against what the pre-cut answer read.
    let own_before = own_positions(kp.as_ref(), case.rule_idx, &case.candidate, &case.history);
    let witness_is_own_event = own_before.contains(&oldest);
    let guards_at_witness = guards_at(&plain.guards, &case.history, oldest);
    let key_stamp = match kp.as_ref().and_then(|p| p.rules[case.rule_idx].partition.as_ref()) {
        Some(d) => {
            let feeds = if d.feeds.is_empty() { &d.keys } else { &d.feeds };
            match case.policy.schema.kind(case.candidate.kind) {
                Some(k) => feeds
                    .iter()
                    .filter_map(|f| {
                        k.field_index(f).map(|i| format!("{f}={:?}", case.candidate.fields[i]))
                    })
                    .collect::<Vec<_>>()
                    .join(" "),
                None => "candidate kind undeclared".to_string(),
            }
        }
        None => "unkeyed".to_string(),
    };
    case.history.truncate_front(harmless);
    let oracle_after = oracle_decide(&case.policy, &rule, &case.history, &case.candidate);
    let kref_after = kref(&case.history);
    let own_after = own_positions(kp.as_ref(), case.rule_idx, &case.candidate, &case.history);
    let witness_survives_cut = case.history.at(oldest).is_some();
    let guards_at_newest_own_after = match own_after.last() {
        Some(p) => guards_at(&plain.guards, &case.history, *p),
        None => "this key has no own event in the retained store".to_string(),
    };

    let plain_fresh = {
        let mut m = Monitor::new(&plain);
        let mut r = Report::new();
        m.decide(&plain, &case.history, &rule_id, &case.candidate, BUDGET, &mut r)
    };
    let plain_carried = mon_plain.decide(&plain, &case.history, &rule_id, &case.candidate, BUDGET, &mut rep_plain);
    let keyed_fresh = match &keyed_loaded {
        Some(l) => {
            let mut m = Monitor::new(l);
            let mut r = Report::new();
            Some(m.decide(l, &case.history, &rule_id, &case.candidate, BUDGET, &mut r))
        }
        None => None,
    };
    let keyed_carried = match (&keyed_loaded, &mut mon_keyed) {
        (Some(l), Some((m, r))) => Some(m.decide(l, &case.history, &rule_id, &case.candidate, BUDGET, r)),
        _ => None,
    };

    // The same route, asked once: `eval::decide` has no monitor and no surviving carrier, so it is
    // the cold arm (`decide_keyed_cold` for a partitioned rule). Same store, same candidate.
    let cold_loaded = match route {
        Route::Plain => &plain,
        Route::Keyed => keyed_loaded.as_ref().unwrap(),
    };
    let route_cold = {
        let mut r = Report::new();
        let mut cand = case.candidate.clone();
        class(&jtl0::eval::decide(
            &cold_loaded.rules[case.rule_idx],
            cold_loaded,
            &case.history,
            &mut cand,
            BUDGET,
            &mut r,
        ))
    };

    // The same content, no retention history. Built from the retained entries only.
    let mut rebuilt = jtl0::store::Store::new(HORIZON);
    for e in case.history.entries() {
        let r = case.history.at(e.pos).expect("panic-ok: the entry is retained by construction");
        rebuilt.append(&case.policy.schema, &jtl0::value::Event::new(r.kind, r.fields.to_vec()))
            .expect("panic-ok: fixture append, same content as the cut store");
    }
    let plain_rebuilt = {
        let mut m = Monitor::new(&plain);
        let mut r = Report::new();
        m.decide(&plain, &rebuilt, &rule_id, &case.candidate, BUDGET, &mut r)
    };
    let keyed_rebuilt = match &keyed_loaded {
        Some(l) => {
            let mut m = Monitor::new(l);
            let mut r = Report::new();
            Some(m.decide(l, &rebuilt, &rule_id, &case.candidate, BUDGET, &mut r))
        }
        None => None,
    };

    let (route_fresh, route_carried, other_fresh) = match route {
        Route::Plain => (
            class(&plain_fresh),
            class(&plain_carried),
            keyed_fresh.as_ref().map(class).unwrap_or(Class::Uncert),
        ),
        Route::Keyed => (
            keyed_fresh.as_ref().map(class).unwrap(),
            keyed_carried.as_ref().map(class).unwrap(),
            class(&plain_fresh),
        ),
    };

    let detail = format!(
        "{} [{}] mode {:?}: before {} | cut {harmless} older positions (oldest cited witness {oldest}, first \
         retained was {first_before}, {} left) | this route fresh {}, carried {} | other route fresh {} | \
         keyed reference before {} / after {} over its own word (own events {} -> {}, {} steps{}) | unkeyed \
         reference before {:?} after {:?}",
        case.label,
        match route { Route::Plain => "plain", Route::Keyed => "keyed" },
        case.policy.rules[case.rule_idx].mode,
        &this_text,
        case.history.len(),
        match route { Route::Plain => &plain_fresh, Route::Keyed => keyed_fresh.as_ref().unwrap() },
        match route { Route::Plain => &plain_carried, Route::Keyed => keyed_carried.as_ref().unwrap() },
        match route { Route::Plain => keyed_fresh.as_ref().unwrap_or(&plain_fresh), Route::Keyed => &plain_fresh },
        match kref_before.as_ref().and_then(keyed_ref_class) {
            Some(Class::Allow) => "allow",
            Some(Class::Deny) => "deny",
            Some(Class::Uncert) => "uncert",
            None => "refused",
        },
        match kref_after.as_ref().and_then(keyed_ref_class) {
            Some(Class::Allow) => "allow",
            Some(Class::Deny) => "deny",
            Some(Class::Uncert) => "uncert",
            None => "refused",
        },
        kref_before.as_ref().map(|a| a.own_events).unwrap_or(0),
        kref_after.as_ref().map(|a| a.own_events).unwrap_or(0),
        kref_after.as_ref().map(|a| a.steps).unwrap_or(0),
        match kref_after.as_ref().and_then(|a| a.refused) {
            Some(r) => format!(", refused {r:?}"),
            None => String::new(),
        },
        oracle_before,
        oracle_after,
    );

    Some(Cut {
        label: case.label.clone(),
        route,
        mode: case.policy.rules[case.rule_idx].mode,
        harmless,
        oldest_witness: oldest,
        first_retained_before: first_before,
        len_after: case.history.len(),
        route_before: this_class,
        route_fresh,
        route_carried,
        other_fresh,
        route_cold,
        route_rebuilt: class(match route { Route::Plain => &plain_rebuilt, Route::Keyed => keyed_rebuilt.as_ref().unwrap() }),
        other_rebuilt: class(match route { Route::Plain => keyed_rebuilt.as_ref().unwrap_or(&plain_rebuilt), Route::Keyed => &plain_rebuilt }),
        route_fresh_why: match match route { Route::Plain => &plain_fresh, Route::Keyed => keyed_fresh.as_ref().unwrap() } {
            Verdict::Uncertified(u) => format!("{:?}", u.why),
            _ => "answered".to_string(),
        },
        route_fresh_note: match match route { Route::Plain => &plain_fresh, Route::Keyed => keyed_fresh.as_ref().unwrap() } {
            Verdict::Uncertified(u) => format!("{} | measured {} | cap {}", u.note, u.measured, u.cap),
            _ => "answered".to_string(),
        },
        route_carried_note: match match route { Route::Plain => &plain_carried, Route::Keyed => keyed_carried.as_ref().unwrap() } {
            Verdict::Uncertified(u) => format!("{} | measured {} | cap {}", u.note, u.measured, u.cap),
            _ => "answered".to_string(),
        },
        oracle_before: match oracle_before { OracleVerdict::Allow => Class::Allow, OracleVerdict::Deny => Class::Deny },
        oracle_after: match oracle_after { OracleVerdict::Allow => Class::Allow, OracleVerdict::Deny => Class::Deny },
        keyed_ref_before: kref_before.as_ref().and_then(keyed_ref_class),
        keyed_ref_after: kref_after.as_ref().and_then(keyed_ref_class),
        keyed_ref_refused_after: kref_after.as_ref().and_then(|a| a.refused.map(|r| format!("{r:?}"))),
        keyed_ref_steps_after: kref_after.as_ref().map(|a| a.steps).unwrap_or(0),
        keyed_own_before: kref_before.as_ref().map(|a| a.own_events).unwrap_or(0),
        keyed_own_after: kref_after.as_ref().map(|a| a.own_events).unwrap_or(0),
        own_positions_before: own_before,
        own_positions_after: own_after,
        key_stamp,
        witness_is_own_event,
        witness_survives_cut,
        guards_at_witness,
        guards_at_newest_own_after,
        detail,
    })
}

fn answer_rate(cuts: &[Cut]) -> (usize, usize) {
    let certified = cuts.iter().filter(|c| c.route_fresh != Class::Uncert).count();
    (certified, cuts.len() - certified)
}

/// The law, on the plain route: a cut that removes only positions older than every witness the answer cited
/// never flips that answer's polarity, and the monitor that lived through the cut agrees with one built on
/// the cut store.
#[test]
fn a_cut_that_takes_no_cited_evidence_never_flips_the_plain_routes_polarity() {
    let cases = gen::corpus_wide(SEED, CASES, HORIZON, HISTORY);
    let mut cuts: Vec<Cut> = Vec::new();
    let mut skips = 0usize;
    for mut case in cases {
        match cut_fixture(&mut case, Route::Plain) {
            Some(c) => cuts.push(c),
            None => skips += 1,
        }
    }
    let flips: Vec<&Cut> = cuts
        .iter()
        .filter(|c| (c.route_before == Class::Deny && c.route_fresh == Class::Allow)
            || (c.route_before == Class::Allow && c.route_fresh == Class::Deny))
        .collect();
    let diverged: Vec<&Cut> = cuts.iter().filter(|c| c.route_fresh != c.route_carried).collect();
    let (certified_after, refused_after) = answer_rate(&cuts);
    println!(
        "G-retention-polarity plain: arms={} skipped={skips} | answer rate after the cut: certified={certified_after} \
         refused={refused_after} | flips={} carried-vs-fresh divergences={}",
        cuts.len(), flips.len(), diverged.len(),
    );
    for c in flips.iter().take(6) {
        println!("G-retention-polarity FLIP: {}", c.detail);
    }
    for c in diverged.iter().take(6) {
        println!("G-retention-polarity carried/fresh: {}", c.detail);
    }
    assert!(!cuts.is_empty(), "no arm of the corpus had a complete witness set with older history to trim: \
                               the gate is vacuous (skips={skips})");
    assert!(flips.is_empty(), "a cut that removed no cited evidence flipped a verdict's polarity: {} of {} arms",
        flips.len(), cuts.len());
    assert!(diverged.is_empty(), "the monitor that lived through the cut and one built on the cut store \
                                  disagree in {} of {} arms", diverged.len(), cuts.len());
}

/// The keyed route across the same shape, **adjudicated rather than measured** — the difference being that
/// the instrument now exists. `oracle::decide_keyed` answers the keyed question (the word is the asked key's
/// own retained events, a `key.` atom reads the candidate's coordinate, and the walk charges `Steps` like the
/// kernel's), so a definite keyed answer is no longer compared against an unkeyed reference answering another
/// question. Three laws are asserted here:
///
/// 1. **G22's warm / cold law**, the half the fault broke: the same store, rule and candidate asked through a
///    monitor and asked **once** (`eval::decide`, no surviving carrier) must give the same class. The resident
///    arm's window-only reading of the floor test was splitting it in the count posture — the monitor certified
///    an absence from a key history shorter than the rule's reach, the one-shot arm refused it
///    (`decide_keyed_cold`, gate G56). Every keyed arm of the corpus is now a warm / cold arm.
/// 2. **The keyed answer is the keyed reference's answer — where the reference is allowed to be the oracle.**
///    Where the engine certifies a verdict, the keyed reference over the same retained store and the same
///    candidate gives that verdict, warm and cold. What that law does **not** buy is recorded here rather than
///    argued away: the reference's word is the **retained** word, so after a cut it re-derives the claim from
///    what the store kept and agrees with a re-scoped answer by construction. That is exactly why the
///    "`r77` / `r268` / `r328` are adjudicated agreements" closure of those three arms was rejected by the
///    owner: agreement with both sides of a cut is not evidence that either side was entitled to be an answer.
///    The unkeyed-reference disagreement count is still printed, labelled for what it is.
/// 3. **The polarity predicate: a certified → certified flip has no admissible shape.** "Harmless" is decided
///    here from cited **store** positions — `harmless = oldest_cited_witness - first_retained` — so the position
///    a pre-cut answer cited for its own denial is retained by construction. A flip is therefore never
///    admissible while that witness survives the cut, and the one admissible verdict change across a cut is
///    "the cut reached this key's own lookback **and** the answer after the cut is `Uncertified`", which a flip
///    cannot satisfy. Under the superseded predicate ("the cut reached the key's own population, so the claim is
///    a different claim"), all three flipped arms evaded the assertion — the cut took ~101 of ~102 own events
///    while the cited witness stayed. Now: `flips = 0`, and `r77` / `r268` / `r328` are pinned by id, printed
///    with their refusal reason, and asserted to end the cut either `Uncertified` or holding their own verdict.
///    The kernel change that buys it is the keyed **whole-word reach** (`pattern::whole_word_claim`, applied at
///    the resident posture law and in `decide_keyed_cold`): a `Test` / `Epsilon` / `All` / `Seq` / `Star` / `~`
///    tail is a claim about the word as a unit, and for a keyed rule that word is every event this key ever fed.
///
/// What the arm asserts **and** prints is the availability side of D6's (c): how many keyed arms answer after
/// the cut, on each route, pinned to numbers above. `PartitionTable::attest_key_history` is what moves the
/// carried route (0/66 -> 4/66); the fresh route's 3/63 is a structural limit, not a choice. The rest of it
/// is decided with the E7 join, and the two priced ways to widen it (a per-key low-water mark; a
/// bounded per-key routing record in the `Store`) are open proposals. The
/// reference cannot settle it: it is the answer to a question, never the proof that the answer may be given, and
/// that is measured rather than asserted — under `fault-keyed-absence-floor-blind` this arm's keyed-reference
/// count stays **0** while the warm / cold count goes to 10, and under `fault-keyed-word-reach-blind` the flip
/// count goes back to **3** with all three citing a witness the cut retained, because a reference whose word is
/// the retained word cannot see that retention took some of this key's own feeders.
#[test]
fn the_keyed_route_across_a_harmless_cut_answers_what_the_keyed_reference_answers() {
    let cases = gen::corpus_wide(SEED, CASES, HORIZON, HISTORY);
    let mut cuts: Vec<Cut> = Vec::new();
    let mut no_keyed_variant = 0usize;
    // Coverage diagnostic for #16b: the rebuild exemption only speaks for a rule that declared a time extent
    // (and a monitor that has state to invalidate). Counting how many of these arms could ever take it is
    // what makes a flat answer rate here a coverage statement rather than a clean bill of health.
    let mut with_extent = 0usize;
    for mut case in cases {
        if keyed_policy(&case).is_none() {
            no_keyed_variant += 1;
            continue;
        }
        if case.policy.rules[case.rule_idx].time_extent.is_some() {
            with_extent += 1;
        }
        if let Some(c) = cut_fixture(&mut case, Route::Keyed) {
            cuts.push(c);
        }
    }
    let flips: Vec<&Cut> = cuts
        .iter()
        .filter(|c| (c.route_before == Class::Deny && c.route_fresh == Class::Allow)
            || (c.route_before == Class::Allow && c.route_fresh == Class::Deny))
        .collect();
    // **The same law on the route that now answers across the cut.** The per-key attestation
    // (`PartitionTable::attest_key_history`) lets the monitor that lived through the cut keep answering
    // for a key whose own carrier considered every position the store ever held. Availability bought that
    // way is only honest if the answer did not move: the carrier holds the feeds the cut removed, so the
    // verdict before the cut and the verdict after it must be the same class. A `Deny -> Allow` here, on a
    // carrier that attests a complete word, would be the engine forgetting evidence it still holds.
    let carried_flips: Vec<&Cut> = cuts
        .iter()
        .filter(|c| c.route_carried != Class::Uncert
            && ((c.route_before == Class::Deny && c.route_carried == Class::Allow)
                || (c.route_before == Class::Allow && c.route_carried == Class::Deny)))
        .collect();
    // (3) THE POLARITY PREDICATE, restated. The closure of r77 / r268 / r328 as
    // "reference scope" was **rejected**, and the counter-evidence is in the fixture: the cut is chosen as
    // `harmless = oldest_cited_witness - first_retained`, so the position the pre-cut answer cited for its
    // **own denial** is retained by construction, yet the answer moves. The predicate is now: a certified →
    // certified flip is **never** admissible when the cited witness survives the cut, and is admissible only
    // where the cut reached the claim's own lookback **and** the answer after the cut is `Uncertified`. A flip
    // has a certified answer on both sides, so it has no admissible shape: the flip set must be empty, and
    // these arms must end up `Uncertified` or keep their `Deny`.
    //
    // The superseded predicate was `keyed_own_after >= keyed_own_before` — "the cut reached the key's own
    // history, so the claim is a different claim afterwards and the answer may move". That exemption is what
    // was rejected: the keyed reference's word **is** the retained word, so its agreement with both answers is
    // true by construction and settles nothing, and the (c) law says a claim whose lookback the cut reached is
    // refused, not re-answered. The four counts below are printed so a reader can see which way each flip goes
    // without re-deriving the fixture: witness retained, lookback reached, citation outside the key's own word,
    // and the one admissible shape.
    let flips_with_the_cited_witness_still_retained: Vec<&Cut> =
        flips.iter().filter(|c| c.witness_survives_cut).copied().collect();
    let flips_reaching_the_lookback: Vec<&Cut> =
        flips.iter().filter(|c| c.keyed_own_after < c.keyed_own_before).copied().collect();
    let flips_citing_a_position_outside_their_own_key: Vec<&Cut> =
        flips.iter().filter(|c| !c.witness_is_own_event).copied().collect();
    let admissible_flips: Vec<&Cut> = flips
        .iter()
        .filter(|c| c.keyed_own_after < c.keyed_own_before && c.route_fresh == Class::Uncert)
        .copied()
        .collect();
    let vs_reference: Vec<&Cut> = cuts
        .iter()
        .filter(|c| c.route_fresh != Class::Uncert && c.route_fresh != c.oracle_after)
        .collect();
    let allow_where_reference_denies = vs_reference
        .iter()
        .filter(|c| c.route_fresh == Class::Allow && c.oracle_after == Class::Deny)
        .count();
    // (2): the adjudication. Only comparable when the engine certified something AND the reference answered;
    // both exclusions are counted below rather than skipped silently.
    let comparable = cuts.iter().filter(|c| c.route_fresh != Class::Uncert && c.keyed_ref_after.is_some()).count();
    let reference_refusals = cuts.iter().filter(|c| c.keyed_ref_after.is_none()).count();
    let vs_keyed_reference: Vec<&Cut> = cuts
        .iter()
        .filter(|c| c.route_fresh != Class::Uncert && c.keyed_ref_after.is_some() && c.route_fresh != c.keyed_ref_after.unwrap())
        .collect();
    let cold_vs_keyed_reference: Vec<&Cut> = cuts
        .iter()
        .filter(|c| c.route_cold != Class::Uncert && c.keyed_ref_after.is_some() && c.route_cold != c.keyed_ref_after.unwrap())
        .collect();
    let allow_where_keyed_reference_denies = vs_keyed_reference
        .iter()
        .filter(|c| c.route_fresh == Class::Allow && c.keyed_ref_after == Some(Class::Deny))
        .count();
    let warm_cold: Vec<&Cut> = cuts.iter().filter(|c| c.route_fresh != c.route_cold).collect();
    let (certified_after, refused_after) = answer_rate(&cuts);
    // **The price of the closure, printed on every keyed route.** `route_fresh` is a monitor minted on
    // the cut store; `route_carried` is the monitor that ingested the history and lived through the cut,
    // which is the production shape and the only one holding an observation of what the cut took. The
    // per-key attestation (`PartitionTable::attest_key_history`) is state of the carried route, so the
    // carried line is where its availability shows up; the fresh line is where the structural limit
    // sits, and `route_rebuilt` — the same content in a store with no drop history — is the row that
    // proves the price is a bookkeeping price and not a missing-content one.
    let certified_before = cuts.iter().filter(|c| c.route_before != Class::Uncert).count();
    let carried_certified = cuts.iter().filter(|c| c.route_carried != Class::Uncert).count();
    let unkeyed_certified = cuts.iter().filter(|c| c.other_fresh != Class::Uncert).count();
    let rebuilt_certified = cuts.iter().filter(|c| c.route_rebuilt != Class::Uncert).count();
    let cuts_taking_no_own_event = cuts.iter().filter(|c| c.keyed_own_after >= c.keyed_own_before).count();
    println!(
        "G-retention-polarity KEYED routes: certified before the cut {}/{} | FRESH minted on the cut \
         store: certified={} refused={} | CARRIED lived through the cut: certified={carried_certified} \
         refused={} | REBUILT same content, no drop history: certified={rebuilt_certified} refused={} | \
         unkeyed route on the cut store: certified={unkeyed_certified} refused={} | cuts that took NO \
         event of the asked key (the population a low-water mark alone could attest)={cuts_taking_no_own_event}",
        certified_before,
        cuts.len(),
        certified_after,
        refused_after,
        cuts.len() - carried_certified,
        cuts.len() - rebuilt_certified,
        cuts.len() - unkeyed_certified,
    );
    // **The availability is asserted, not printed-and-hoped.** These are the numbers the per-key attestation was measured to
    // move, and each is pinned so a later change reports a movement instead of losing one:
    //
    // | route | certified / 66 | what the number is |
    // |---|---|---|
    // | before the cut | 66 | nothing was refused while the store was whole |
    // | carried (lived through the cut) | **4**, from 0 | what `attest_key_history` can certify for a monitor that held the history and saw the cut |
    // | fresh (minted on the cut store) | 3, unchanged | the structural limit: a monitor minted after the cut holds **no observation** of the range the cut took, so no per-key rule can lift it |
    // | rebuilt (same content, no drop history) | 66 | the same events answer at full rate, so the price was bookkeeping, not missing content |
    //
    // `cuts_taking_no_own_event` = 12 is the population a **literal per-key low-water mark** ("this cut took
    // no event of this key") could have attested. The attestation shipped here certifies 4 of 66: it is
    // **narrower** than that mark on this corpus, because it asks a stricter question — not "did the cut
    // touch this key" but "does this carrier's observation span the whole history the store ever held". Eight
    // of those twelve are named in the breakdown below, in the engine's own words: their carrier's walk began
    // at the retained floor, so there is no observation below it to attest from. That gap is the priced
    // alternative in the report, not an oversight.
    assert_eq!(certified_before, cuts.len(), "the keyed route stopped answering at full rate on an uncut store: {} of {}", certified_before, cuts.len());
    assert_eq!(carried_certified, 4, "the CARRIED route's keyed availability moved ({} of {}): the per-key attestation is what decides this route, so this number is its price sheet; if it changed, say why in the commit message", carried_certified, cuts.len());
    assert_eq!(certified_after, 3, "the FRESH route's keyed availability moved ({} of {}): it is structurally capped — a monitor minted on the cut store never observed the dropped range — so a change here means either the store started lying about what it dropped, or a new attestation source appeared", certified_after, cuts.len());
    assert_eq!(rebuilt_certified, cuts.len(), "the same content in a store with no drop history stopped answering at full rate ({} of {}): retention's price is a bookkeeping price, and this row is the proof", rebuilt_certified, cuts.len());
    assert_eq!(cuts_taking_no_own_event, 12, "the population of cuts that took no event of the asked key moved ({}): the low-water-mark proposal is priced against this count", cuts_taking_no_own_event);
    // **Why the carried route certifies 4 and not 12, counted rather than explained away.** Of the arms where
    // the cut took no event of the asked key, these are the ones the carried route still refuses, split by the
    // condition the engine names in its own note.
    let no_own_event_refused: Vec<&Cut> = cuts
        .iter()
        .filter(|c| c.keyed_own_after >= c.keyed_own_before && c.route_carried == Class::Uncert)
        .collect();
    let began_above_the_floor = no_own_event_refused
        .iter()
        .filter(|c| c.route_carried_note.contains("coverage edges"))
        .count();
    let never_walked = no_own_event_refused
        .iter()
        .filter(|c| c.route_carried_note.contains("empty coverage interval"))
        .count();
    let holed = no_own_event_refused
        .iter()
        .filter(|c| c.route_carried_note.contains("failed at the hole"))
        .count();
    let refused_before_any_keyed_state = no_own_event_refused
        .iter()
        .filter(|c| c.route_carried_note.contains("were dropped by retention"))
        .count();
    // Why the attestation certifies 4 of 66 and not the 12 a low-water mark could name. The counters split the
    // twelve by what the engine's own note names, and the answer is not the per-key law: these arms' tails look
    // back **unboundedly many store positions**, so the store-level availability law in `eval::availability`
    // refuses them before any keyed state is consulted — the same law that refuses all 66 on the unkeyed route.
    // The per-key attestation only decides the arms that get past it, and there it moved 0/66 to 4/66. Widening
    // past that is a change to what the store can attest per key, which is exactly what the two priced
    // proposals in the report are about.
    println!(
        "G-retention-polarity keyed per-key attestation breakdown: cuts taking no event of the asked key={} \
         | carried route still refuses={} (observation began above the store's first position={} | carrier \
         never walked this key at all={} | holed={}) | refused by the store-level lookback law, before any \
         keyed state is consulted={} | certified by the attestation={}",
        cuts_taking_no_own_event,
        no_own_event_refused.len(),
        began_above_the_floor,
        never_walked,
        holed,
        refused_before_any_keyed_state,
        carried_certified,
    );
    for c in no_own_event_refused.iter().take(3) {
        let w = &c.route_carried_note;
        println!("G-retention-polarity per-key breakdown refusal: {} -> {}", c.label, &w[..w.len().min(240)]);
    }
    // (4) **THE WARM / COLD LAW, RESTATED.** Two sentences, and this arm is
    // what pins both:
    //
    // * **Warm and cold never disagree on a certified verdict.** If both monitors certify, they certify the
    //   same class. This is the warm / cold law (G22) carried onto the route the per-key attestation answers
    //   on: availability bought by certifying more arms must not be paid for with a second, different answer.
    // * **Cold may refuse where warm certifies, and its refusal must name the missing attestation.** The
    //   monitor minted on the cut store has no observation of the range the cut took; refusing is honest only
    //   while the note says so. An unnamed refusal here is the same defect as a false answer, one layer down.
    //
    // The converse direction — warm refusing where cold certifies — is pre-existing and legal, and it is the
    // #16b dirty-state/rebuild law: the monitor that saw the cut knows the store revision moved and its
    // carrier cannot attest the range, while a monitor minted after the cut has no such knowledge and answers
    // from retained evidence it actually holds (r101's `forbid` denial, citing a retained witness, is that
    // row). This law is NOT pinned in that direction, and nothing here makes warm refuse to match cold.
    let certified_disagreement: Vec<&Cut> = cuts
        .iter()
        .filter(|c| c.route_carried != Class::Uncert && c.route_fresh != Class::Uncert && c.route_carried != c.route_fresh)
        .collect();
    let warm_certifies_cold_refuses: Vec<&Cut> = cuts
        .iter()
        .filter(|c| c.route_carried != Class::Uncert && c.route_fresh == Class::Uncert)
        .collect();
    let unnamed_cold_refusal: Vec<&Cut> = warm_certifies_cold_refuses
        .iter()
        .filter(|c| !(c.route_fresh_note.contains("per-key attestation")
            || c.route_fresh_note.contains("whole word")
            || c.route_fresh_note.contains("dropped")))
        .copied()
        .collect();
    for c in certified_disagreement.iter().take(6) {
        println!("G-retention-polarity keyed CERTIFIED DISAGREEMENT (fresh {} vs carried {}): {}",
            format!("{:?}", c.route_fresh), format!("{:?}", c.route_carried), c.detail);
    }
    println!(
 "G-retention-polarity keyed warm/cold: both certified and disagreeing={} | warm certifies while cold refuses={} (every one naming the missing attestation={}) | warm refuses while cold certifies={} (legal: the #16b dirty-state law, printed not asserted)",
        certified_disagreement.len(),
        warm_certifies_cold_refuses.len(),
        warm_certifies_cold_refuses.len() - unnamed_cold_refusal.len(),
        cuts.iter().filter(|c| c.route_carried == Class::Uncert && c.route_fresh != Class::Uncert).count(),
    );
    assert!(
        certified_disagreement.is_empty(),
        "the two monitors certified {} different verdicts for the same store, rule and candidate: the restated warm/cold law says availability may widen, never the answer",
        certified_disagreement.len(),
    );
    assert!(
        unnamed_cold_refusal.is_empty(),
        "{} cold refusals stand where the monitor that lived through the cut certified, and their notes name no missing attestation: an honest refusal has to say what it cannot attest",
        unnamed_cold_refusal.len(),
    );
    let reached_key = cuts.iter().filter(|c| c.keyed_own_after < c.keyed_own_before).count();
    let steps_max = cuts.iter().map(|c| c.keyed_ref_steps_after).max().unwrap_or(0);
    println!(
        "G-retention-polarity KEYED: arms={} no_keyed_variant={no_keyed_variant} \
         arms-declaring-a-time-extent={with_extent} | answer rate after the cut: certified={certified_after} \
         refused={refused_after} | cuts that took this key's own events={reached_key} | \
         KEYED REFERENCE: comparable={comparable} refused={reference_refusals} max-steps={steps_max} | \
         definite answers disagreeing with the KEYED reference={} ({} of them an Allow where the keyed \
         reference denies) | one-shot vs keyed reference={} | warm-vs-cold divergences={} | flips={} \
         ({} cite a witness the cut retained, {} reached this key's own lookback, {} cite a position that is \
         NOT one of the key's own events, {} have the one admissible shape: lookback reached AND the answer \
         after the cut is `Uncertified`) | carried-route flips={} (the route the per-key attestation \
         answers on) | vs the UNKEYED reference={} ({} Allow where it denies) — a \
         different question, adjudicated by the keyed leg, kept printed so the two counts are not confused",
        cuts.len(), vs_keyed_reference.len(), allow_where_keyed_reference_denies,
        cold_vs_keyed_reference.len(), warm_cold.len(), flips.len(),
        flips_with_the_cited_witness_still_retained.len(), flips_reaching_the_lookback.len(),
        flips_citing_a_position_outside_their_own_key.len(), admissible_flips.len(),
        carried_flips.len(), vs_reference.len(), allow_where_reference_denies,
    );
    for c in warm_cold.iter().take(10) {
        println!("G-retention-polarity keyed WARM/COLD SPLIT (fresh {} vs one-shot {}): {}",
            format!("{:?}", c.route_fresh), format!("{:?}", c.route_cold), c.detail);
    }
    for c in vs_keyed_reference.iter().take(10) {
        println!("G-retention-polarity keyed WRONG VERDICT vs the keyed reference: {}", c.detail);
    }
    for c in cold_vs_keyed_reference.iter().take(10) {
        println!("G-retention-polarity keyed one-shot WRONG VERDICT vs the keyed reference: {}", c.detail);
    }
    for c in flips.iter().take(10) {
        println!("G-retention-polarity keyed FLIP ({} own events -> {}): {}",
            c.keyed_own_before, c.keyed_own_after, c.detail);
        println!(
            "G-retention-polarity keyed FLIP EVIDENCE {}: asked key {} | own positions before {} | own \
             positions after {} | the pre-cut answer cited {}: an own event of this key = {}, retained by \
             the cut = {} | guards at that position: {} | guards at the newest own event after the cut: {}",
            c.label,
            c.key_stamp,
            show_positions(&c.own_positions_before),
            show_positions(&c.own_positions_after),
            c.oldest_witness,
            c.witness_is_own_event,
            c.witness_survives_cut,
            c.guards_at_witness,
            c.guards_at_newest_own_after,
        );
    }
    for c in vs_reference.iter().take(10) {
        println!("G-retention-polarity keyed vs the unkeyed reference (different question, see the keyed line): {}", c.detail);
    }
    assert!(!cuts.is_empty(), "no keyed arm was measurable: the keyed half is vacuous, not passing");
    assert!(
        warm_cold.is_empty(),
        "the monitor's answer and the one-shot answer disagree in {} of {} keyed arms: G22's warm/cold law, \
         which is exactly where the keyed-absence bug sat (the resident arm read the floor test in the window posture \
         only, so a count-posture absence was certified warm and refused cold)",
        warm_cold.len(),
        cuts.len(),
    );
    assert!(
        comparable > 0,
        "no keyed arm had BOTH a certified engine answer and an answered keyed reference: the adjudication \
         below is vacuous, not passing"
    );
    assert!(
        vs_keyed_reference.is_empty(),
        "the keyed route certified {} answers the keyed reference disagrees with ({} of them an Allow where \
         the keyed reference denies): the false-allow class, in {} of {} keyed arms",
        vs_keyed_reference.len(),
        allow_where_keyed_reference_denies,
        vs_keyed_reference.len(),
        cuts.len(),
    );
    assert!(
        cold_vs_keyed_reference.is_empty(),
        "the one-shot keyed route certified {} answers the keyed reference disagrees with",
        cold_vs_keyed_reference.len(),
    );
    // The three reopened arms — ** r77 / r268 / r328 — pinned by id, because they
    // are the reproductions the "reference scope" closure was about and the closure was rejected. Each must
    // now end the cut either refusing or holding its own verdict; a certified flip is the defect. The reason
    // string is printed because the *kind* of refusal is the claim: `Truncated` with the whole-word reach is
    // the honest answer, a dirty-state refusal is not.
    let reopened: [&str; 3] = ["r77", "r268", "r328"];
    let mut reopened_found = 0usize;
    for id in reopened {
        match cuts.iter().find(|c| c.label.split(':').next().map(|s| s.trim()) == Some(id)) {
            Some(c) => {
                reopened_found += 1;
                println!(
                    "G-retention-polarity keyed REOPENED {id}: before {:?} -> fresh {:?} (refusal reason: \
                     {}) | cited {} retained by the cut = {}, own events {} -> {}",
                    c.route_before,
                    c.route_fresh,
                    c.route_fresh_why,
                    c.oldest_witness,
                    c.witness_survives_cut,
                    c.keyed_own_before,
                    c.keyed_own_after,
                );
                assert!(
                    c.route_fresh == Class::Uncert || c.route_fresh == c.route_before,
                    "{id} (one of the three reopened arms) answered {:?} after a cut that kept the \
                     position its own pre-cut answer cited: neither a refusal nor the same verdict",
                    c.route_fresh
                );
            }
            None => println!("G-retention-polarity keyed REOPENED {id}: not measurable on this corpus (the fixture refused)"),
        }
    }
    assert_eq!(
        reopened_found,
        reopened.len(),
        "the three reopened arms are no longer all measurable here: {} of {} found, so this gate stopped \
         covering the reproductions it exists for",
        reopened_found,
        reopened.len()
    );
    for c in carried_flips.iter().take(10) {
        println!("G-retention-polarity keyed CARRIED FLIP: {}", c.detail);
    }
    assert!(
        carried_flips.is_empty(),
        "the monitor that lived through the cut moved a verdict's polarity in {} of {} keyed arms while answering on the strength of a per-key attestation that its carrier holds the key's whole word:          if the word is complete the verdict cannot move, and if it moved, the attestation was wrong.",
        carried_flips.len(),
        cuts.len(),
    );
    assert!(
        flips.is_empty(),
        "a keyed verdict flipped polarity across a cut this gate chose to be harmless: {} of {} keyed arms \
         moved `Deny` <-> `Allow` ({}) of them while the position their own pre-cut answer cited is still \
         retained; {} reached this key's own lookback and NONE has the one admissible shape (lookback \
         reached AND the answer after the cut is `Uncertified`). The claim is over the key's own history; the \
         engine may answer only while the retained part provably covers that lookback, and otherwise it must \
         refuse. A certified answer on both sides of a cut that took no cited evidence means one of the two \
         certified answers is wrong: either the denial's witness does not support the denial, or the allow \
         rests on an absence whose lookback the cut reached. Expected: `Uncertified` after the cut, or the \
         same verdict.",
        flips.len(),
        cuts.len(),
        flips_with_the_cited_witness_still_retained.len(),
        flips_reaching_the_lookback.len(),
    );
}

/// The same content, two routes, one rule — printed, not asserted against a law of agreement.
///
/// **The law this arm was written to test is dead, and the retraction is on the record.** It first read
/// "where both routes return a **certified** verdict they must return the same verdict; either route may
/// refuse, neither may differ" — the route-agreement law as first stated when this gate was split.
/// The six-event reduction in
/// [`the_keyed_lookback_is_measured_store_wide_while_the_claim_is_per_key`] disproved it: `partition by {k}`
/// makes the rule a claim about **that key's** events, so `past[1..4]` counts the key's last four own events,
/// and a store whose other-key events satisfy the guard while this key's do not answers `deny` unkeyed and
/// `allow` keyed with both answers honest: the law was disproved by the reduction.
/// **A plausible invariant does not outrank what
/// the semantics say, and a law handed down is a hypothesis to test.**
///
/// So the disagreement count printed below is an **instrument map**, not a violation count: on multi-key
/// content the two claims are different claims. It is no longer *unadjudicable*: `oracle::decide_keyed` answers
/// the keyed claim over the key's own word, and the arm above asserts the engine's definite keyed answers
/// against it. What that leaves open here is the same thing it always left open — that the two routes may
/// legitimately answer differently is a fact about the claims, and the law that survives between the routes is
/// about **availability**, which the arm above asserts: same store, same rule, one route answering a definite
/// verdict from a key history the store says was cut while the other route refuses. The keyed-against-keyed
/// contradiction this arm used to point at has since been reduced: declared span (1,4), 15
/// positions retained, one event of the asked key, keyed `Allow` where the honest answer is a refusal.
#[test]
fn keyed_and_unkeyed_routes_that_both_answer_must_agree_on_identical_content() {
    let cases = gen::corpus_wide(SEED, CASES, HORIZON, HISTORY);
    let mut shapes = 0usize;
    let mut disagreements: Vec<String> = Vec::new();
    for mut case in cases {
        if keyed_policy(&case).is_none() {
            continue;
        }
        let Some(cut) = cut_fixture(&mut case, Route::Keyed) else { continue };
        for (shape, this_route, other) in [
            ("cut store", cut.route_fresh, cut.other_fresh),
            ("rebuilt store, same content, no retention history", cut.route_rebuilt, cut.other_rebuilt),
        ] {
            if this_route == Class::Uncert || other == Class::Uncert {
                continue; // a refusal on either side is allowed, and is the subject of the other arms
            }
            shapes += 1;
            if this_route != other {
                disagreements.push(format!("{} [{}]: keyed {:?} vs unkeyed {:?}", cut.label, shape, this_route, other));
            }
        }
    }
    println!("G-retention-route-agreement: arms where BOTH routes certified={shapes} disagreements={}",
        disagreements.len());
    for d in disagreements.iter().take(12) {
        println!("G-retention-route-agreement OPEN: {d}");
    }
    assert!(shapes > 0, "no shape had both routes certified: the agreement measurement is vacuous, not passing");
    // Published as a measurement pending the keyed-semantics decision.
    // When that decision lands this becomes
    // `assert!(disagreements.is_empty(), ...)`, and the ids printed above are the reproductions to fix.
    println!("G-retention-route-agreement: status — {} of {} certified pairs disagree between the keyed and \
             unkeyed route. Instrument map, not a proved violation: a keyed pattern ranges over the key's \
             events. The violation candidate is keyed-vs-keyed in the arm above.", disagreements.len(), shapes);
}

/// The answer-rate half of the polarity claim, broken down by refusal reason, because "the verdict did not
/// flip" is worth nothing if every verdict became a refusal — and because the refusals are not all the same
/// claim. A `Truncated` whose note says the rule looks back 3 positions and only 1 are retained is an honest
/// refusal about a store that no longer holds the span; a dirty-state `Truncated` ("rebuild must succeed")
/// is a refusal about the monitor, and a `KeyCapExceeded` is about neither.
#[test]
fn a_harmless_cut_changes_answers_not_only_certainty_and_the_reasons_are_counted() {
    let cases = gen::corpus_wide(SEED, CASES, HORIZON, HISTORY);
    let mut cuts: Vec<Cut> = Vec::new();
    for mut case in cases {
        if let Some(c) = cut_fixture(&mut case, Route::Plain) {
            cuts.push(c);
        }
    }
    let mut reasons: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
    let mut lost = 0usize;
    for c in &cuts {
        if c.route_before != Class::Uncert && c.route_fresh == Class::Uncert {
            lost += 1;
            *reasons.entry(c.route_fresh_why.clone()).or_insert(0) += 1;
        }
    }
    println!("G-retention-availability: arms={} answers lost to a harmless cut={} reasons={:?}",
        cuts.len(), lost, reasons);
    assert!(!cuts.is_empty(), "panic-ok: corpus invariant, pinned by the polarity arm above");
    // No assertion on `lost`: on this corpus the cut leaves a store shorter than the rule's own lookback, so
    // an honest refusal is the right answer. The number and the reason breakdown are published because they are
    // #16's measurement face, and because a polarity gate that ignores them passes while the answer rate falls
    // to zero. When a fix changes this shape, the reason breakdown is what moves.
}

/// Ground truth for the plain route, where the reference is the right instrument: after the cut, a definite
/// engine answer must be the reference's answer, on both the fresh monitor and the one that lived through
/// the cut. Measured: 0 disagreements — the plain route's refusals are refusals, not wrong answers.
#[test]
fn the_plain_route_after_a_cut_answers_like_the_reference_evaluator() {
    let cases = gen::corpus_wide(SEED, CASES, HORIZON, HISTORY);
    let mut checked = 0usize;
    let mut wrong: Vec<String> = Vec::new();
    for mut case in cases {
        let Some(cut) = cut_fixture(&mut case, Route::Plain) else { continue };
        if cut.route_fresh != Class::Uncert && cut.route_fresh != cut.oracle_after {
            wrong.push(format!("fresh: {}", cut.detail));
        }
        checked += 1;
    }
    println!("G-retention-polarity plain vs unkeyed reference: arms={checked} definite answers that disagree={}",
        wrong.len());
    for w in wrong.iter().take(8) {
        println!("G-retention-polarity plain vs reference: {w}");
    }
    assert!(wrong.is_empty(), "after a harmless cut the plain route answers differently from the reference: {}",
        wrong.len());
}

/// **The fault's reduction, hand-built and now asserted: six events, one kind, two keys, `past[1..4]`,
/// `partition by {who}`.** The point is the *scope* of the lookback. The claim counts the key's own events; the
/// store-wide availability test (`eval::availability`: `store.dropped() > 0 && rule.span.hi > store.len()`)
/// counts the store's. A cut can leave enough events **in total** and not enough **of this key**, and then the
/// keyed route used to answer a definite verdict over an incomplete key history while the unpartitioned route
/// refused on the same store — and while the *one-shot* ask of the same keyed rule refused it too.
///
/// | cut | oldest own-key event retained | keyed, through a monitor | keyed, asked once | unkeyed |
/// |---|---|---|---|---|
/// | 0 | 0 (the satisfying one) | `Deny`, witness 5 | `Deny` | `Allow` |
/// | 1 | 5 | **was `Allow`, now `Uncertified(Truncated)`** | `Uncertified(Truncated)` | `Uncertified` |
/// | 2 | 5 | **was `Allow`, now `Uncertified(Truncated)`** | `Uncertified(Truncated)` | `Uncertified` |
/// | 3 | 5 | `Uncertified(Truncated)` (the store-wide test fires: reach 4 > 3 retained) | `Uncertified` | `Uncertified` |
///
/// Cut 1 is the whole finding: the store kept 5 of 6 events, so the store-wide test passed, and the keyed route
/// certified "no satisfying event in this key's last 4 own events" from a history of **one** own event, with the
/// satisfying one sitting in the dropped range. `PartitionTable::cut_reaches_the_lookback` now reads the floor
/// test per posture — under a count posture the reach is a count of *this key's own* events, so any drop reaches
/// it and the fold quota settles it — which is the test `fold_into_scratch` (tier F) and `decide_keyed_cold`
/// (gate G56) already ran. The warm arm was the instance that read only the window form.
///
/// **Still measured, not fixed, and still pinned:** the keyed `Deny` at cut 0 cites witness 5, which is this key's
/// newest own event and **not** a satisfying event (`bad_witness == 1` below). That is the disclosure half of the
/// finding and it is untouched by this fix — the arm counts it so it cannot drift either.
///
/// Mutation control: `--features fault-keyed-absence-floor-blind` puts the window-only reading back and takes the
/// two `Uncertified` rows out (the cold arm keeps refusing, so the arm also reports the warm/cold split it
/// reintroduces).
#[test]
fn the_keyed_lookback_is_counted_per_key_and_a_cut_that_reaches_it_is_refused() {
    use jtl0::admit::Rule;
    use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
    use jtl0::pattern;
    use jtl0::store::Store;
    use jtl0::value::{Event, Schema, Sort, Value};

    let mut sch = Schema::new();
    sch.add_kind("E", &[("who", Sort::Int), ("ok", Sort::Bool)]).expect("panic-ok: fixture kind");
    let mut p = Policy::new(sch);
    p.add_guard("notok", g_cmp(g_field("ok"), CmpOp::Eq, g_lit(Value::Bool(false))));
    let mut r = Rule::new("r", Mode::Forbid, pattern::past(1, 4, 0));
    r.applies_to = Some(0);
    r.partition = Some(PartitionDecl { keys: vec!["who".to_string()], feeds: Vec::new() });
    p.rules.push(r);
    let keyed = load(&p, &keyed_caps(), 64);
    assert!(keyed.accepted(), "panic-ok: fixture loads: {:?}", keyed.refusals);
    let mut plain_p = p.clone();
    plain_p.rules[0].partition = None;
    let plain = load(&plain_p, &plain_caps(), 64);
    assert!(plain.accepted(), "panic-ok: fixture loads: {:?}", plain.refusals);

    let cls = |v: &Verdict| match v {
        Verdict::Allow => "allow",
        Verdict::Deny(_) => "deny",
        Verdict::Uncertified(_) => "uncert",
    };
    let wit = |v: &Verdict| match v {
        Verdict::Deny(d) => d.payload().witness.positions.clone(),
        _ => Vec::new(),
    };
    let mk = |who: i64, ok: bool| Event::new(0, vec![Value::Int(who), Value::Bool(ok)]);
    let ask = |l: &jtl0::admit::LoadedPolicy, st: &Store| {
        let mut mon = Monitor::new(l);
        let mut rep = Report::new();
        let mut cand = mk(7, true);
        mon.decide(l, st, "r", &mut cand, BUDGET, &mut rep)
    };
    // The same question with no monitor and no surviving carrier: the one-shot arm, which already ran
    // the per-key test (`decide_keyed_cold`, gate G56). Warm and cold splitting here is the defect.
    let ask_cold = |l: &jtl0::admit::LoadedPolicy, st: &Store| {
        let mut rep = Report::new();
        let mut cand = mk(7, true);
        jtl0::eval::decide(&l.rules[0], l, st, &mut cand, BUDGET, &mut rep)
    };

    // Key 7 owns a satisfying event at position 0 (`ok == false`) and a non-satisfying one at position 5 (its
    // newest event). Key 9 fills 1..5, so the store stays long no matter which of those the cut takes.
    let mut base = Store::new(64);
    for (who, ok) in [(7i64, false), (9, true), (9, true), (9, true), (9, true), (7, true)] {
        base.append(&p.schema, &mk(who, ok)).expect("panic-ok: fixture append");
    }

    let mut keyed_definite = 0usize;
    let mut keyed_refused = 0usize;
    let mut plain_definite = 0usize;
    let mut plain_refused = 0usize;
    let mut moved: Vec<String> = Vec::new();
    let mut bad_witness = 0usize;
    let mut warm_cold_split = 0usize;
    let mut refusal_prose = String::new();
    for (cut, want_keyed, want_plain) in [(0usize, "deny", "allow"), (1, "uncert", "uncert"), (2, "uncert", "uncert"), (3, "uncert", "uncert")] {
        let mut st = base.clone();
        if cut > 0 {
            st.truncate_front(cut);
        }
        let vk = ask(&keyed.loaded, &st);
        let vc = ask_cold(&keyed.loaded, &st);
        let vu = ask(&plain.loaded, &st);
        let own: Vec<u64> = st.entries().iter()
            .filter(|e| st.at(e.pos).expect("panic-ok: retained").fields[0] == Value::Int(7))
            .map(|e| e.pos).collect();
        let satisfying: Vec<u64> = st.entries().iter()
            .filter(|e| {
                let x = st.at(e.pos).expect("panic-ok: retained");
                x.fields[0] == Value::Int(7) && x.fields[1] == Value::Bool(false)
            })
            .map(|e| e.pos).collect();
        match cls(&vk) { "allow" | "deny" => keyed_definite += 1, _ => keyed_refused += 1 }
        match cls(&vu) { "allow" | "deny" => plain_definite += 1, _ => plain_refused += 1 }
        if cls(&vk) != want_keyed || cls(&vu) != want_plain {
            moved.push(format!("cut {cut}: keyed {} (want {want_keyed}) / unkeyed {} (want {want_plain})", cls(&vk), cls(&vu)));
        }
        if cls(&vk) == "deny" && !wit(&vk).iter().any(|w| satisfying.contains(&(*w as u64))) {
            bad_witness += 1;
        }
        if cls(&vk) != cls(&vc) {
            warm_cold_split += 1;
        }
        if let Verdict::Uncertified(u) = &vk {
            assert_eq!(u.why, UncertifiedWhy::Truncated, "cut {cut} refused for the wrong reason: {u:?}");
            if cut == 1 || cut == 2 {
                // The rows this fix owns: the store-wide test passed (5 and 4 retained against a reach
                // of 4), so the only thing standing between the ask and a wrong `Allow` is this
                // refusal, and it has to be stated in the unit the claim is made in.
                refusal_prose = format!("{:?} || {} || {}", u.why, u.measured, u.cap);
            }
        }
        println!("G-keyed-lookback cut={cut}: first_retained={} dropped={} retained={} own-key events={} own-key satisfying={:?} | availability test compares span.hi=4 against retained={} | keyed {} wits {:?} | one-shot {} | unkeyed {}",
            st.first_pos(), st.dropped(), st.len(), own.len(), satisfying, st.len(), cls(&vk), wit(&vk), cls(&vc), cls(&vu));
    }
    println!("G-keyed-lookback answer rate: keyed definite={keyed_definite} refused={keyed_refused} | unkeyed definite={plain_definite} refused={plain_refused} | keyed denials citing no satisfying position={bad_witness} | warm/cold splits={warm_cold_split}");
    assert!(moved.is_empty(), "the keyed/unkeyed availability expectations moved: {moved:?}");
    assert_eq!(warm_cold_split, 0, "the monitor and the one-shot ask disagree on the same store: G22's warm/cold law, \
                                    which is where the keyed-absence bug lived");
    assert!(
        refusal_prose.contains("folded 1 of quota 4") && refusal_prose.contains("no declared window"),
        "the refusal must name **this key's** own feeders against its quota (the unit the claim is stated in), \
         not the store's event count: {refusal_prose}"
    );
    assert_eq!(bad_witness, 1, "the keyed denial no longer cites a non-satisfying position, or the fixture stopped reproducing it");
}

/// The same defect in the corpus case that opened it, pinned to the reduced tuple so the reduction cannot drift
/// out from under the discussion. **Both halves are pinned, and they now pin different things:** the cut answer
/// is the fixed one (`Uncertified(Truncated)`, matching the one-shot ask), and the pre-cut `Deny`
/// still cites 497, which is **not** a satisfying event for this key. The disclosure half is a separate defect
/// and this fix does not touch it. Rule `forbid past[1..4] g1` on kind 0 with `horizon_declared = 5`, keyed on
/// `n`; the candidate's key is `n = 3`; g1 is `ok == false && n != 0`, so for this key g1 is `ok == false`.
#[test]
fn r188_is_pinned_to_the_reduced_tuple() {
    use jtl0::store::Store;

    let cases = gen::corpus_wide(SEED, CASES, HORIZON, HISTORY);
    let case = &cases[188];
    let rule = case.policy.rules[case.rule_idx].clone();
    let kp = keyed_policy(case).expect("panic-ok: r188 partitions on `n`");
    let keyed = load(&kp, &keyed_caps(), HORIZON);
    assert!(keyed.accepted(), "panic-ok: corpus invariant: {:?}", keyed.refusals);
    let plain = load(&case.policy, &plain_caps(), HORIZON);
    assert!(plain.accepted(), "panic-ok: corpus invariant: {:?}", plain.refusals);

    let cls = |v: &Verdict| match v {
        Verdict::Allow => "allow",
        Verdict::Deny(_) => "deny",
        Verdict::Uncertified(_) => "uncert",
    };
    let wit = |v: &Verdict| match v {
        Verdict::Deny(d) => d.payload().witness.positions.clone(),
        _ => Vec::new(),
    };
    let ask = |l: &jtl0::admit::LoadedPolicy, st: &Store| {
        let mut mon = Monitor::new(l);
        let mut rep = Report::new();
        let mut cand = case.candidate.clone();
        mon.decide(l, st, &rule.id, &mut cand, BUDGET, &mut rep)
    };
    let ask_cold = |l: &jtl0::admit::LoadedPolicy, st: &Store| {
        let mut rep = Report::new();
        let mut cand = case.candidate.clone();
        jtl0::eval::decide(&l.rules[case.rule_idx], l, st, &mut cand, BUDGET, &mut rep)
    };
    // The corpus schema puts `n` and `ok` at a different index per kind (kind 0: 1 and 3, kind 1: 0 and 2,
    // kind 2: 3 and 1).
    let n_idx = |k: u32| match k { 0 => 1, 1 => 0, 2 => 3, _ => unreachable!("panic-ok: the corpus has three kinds") };
    let ok_idx = |k: u32| match k { 0 => 3, 1 => 2, 2 => 1, _ => unreachable!("panic-ok: the corpus has three kinds") };
    let satisfying = |st: &Store| -> Vec<u64> {
        st.entries().iter()
            .filter(|e| {
                let x = st.at(e.pos).expect("panic-ok: retained");
                x.fields[n_idx(x.kind as u32)] == jtl0::value::Value::Int(3)
                    && x.fields[ok_idx(x.kind as u32)] == jtl0::value::Value::Bool(false)
            })
            .map(|e| e.pos).collect()
    };
    let own_key = |st: &Store| -> usize {
        st.entries().iter()
            .filter(|e| { let x = st.at(e.pos).expect("panic-ok: retained"); x.fields[n_idx(x.kind as u32)] == jtl0::value::Value::Int(3) })
            .count()
    };

    let before = ask(&keyed.loaded, &case.history);
    let before_satisfying = satisfying(&case.history);
    let mut st = case.history.clone();
    st.truncate_front(497);
    let after_keyed = ask(&keyed.loaded, &st);
    let after_keyed_cold = ask_cold(&keyed.loaded, &st);
    let after_plain = ask(&plain.loaded, &st);
    println!("G-r188 before: retained={} first_retained={} own-key={} satisfying (last 4)={:?} | keyed {} wits {:?}",
        case.history.len(), case.history.first_pos(), own_key(&case.history),
        before_satisfying.iter().rev().take(4).rev().copied().collect::<Vec<u64>>(), cls(&before), wit(&before));
    println!("G-r188 after truncate_front(497): retained={} first_retained={} dropped={} own-key={} satisfying={:?} | keyed {} wits {:?} | one-shot {} | unkeyed {}",
        st.len(), st.first_pos(), st.dropped(), own_key(&st), satisfying(&st), cls(&after_keyed), wit(&after_keyed), cls(&after_keyed_cold), cls(&after_plain));
    assert_eq!(cls(&before), "deny", "r188's pre-cut keyed answer moved");
    // #25 on the same reduced tuple. This arm used to read
    // `assert_eq!(wit(&before), vec![497])`, which pinned the **defect**: the keyed denial credited
    // position 497 — the key's newest event, which the `satisfying` walk immediately below proves is
    // not a satisfying event — as the evidence for its own `Deny`. The keyed window carrier holds no
    // store position for the match it found, so the honest disclosure is no citation plus a statement
    // that none is available; the read point is still published, as the read point.
    assert!(wit(&before).is_empty(), "r188's keyed denial cited a witness again: {:?}", wit(&before));
    assert!(matches!(&before, Verdict::Deny(d) if d.payload().witness.read_point == 497),
        "r188's read point moved: {before:?}");
    assert!(matches!(&before, Verdict::Deny(d) if d.payload().reason.contains("witness citation refused")),
        "r188's absent citation is not disclosed in the payload: {before:?}");
    assert!(!before_satisfying.contains(&497), "497 is now a satisfying event: the disclosure defect changed");
    // #24's fix, on the corpus case that opened it: 15 positions retained out of 512 satisfies the
    // store-wide availability test, but this key has **one** own event left against a reach of six, so
    // the absence is not attestable and the ask refuses — the answer the one-shot arm already gave.
    assert_eq!(cls(&after_keyed), "uncert", "the keyed route answers a definite verdict over a cut key history again");
    assert!(matches!(&after_keyed, Verdict::Uncertified(u) if u.why == UncertifiedWhy::Truncated),
        "the refusal class: {after_keyed:?}");
    assert_eq!(cls(&after_keyed_cold), cls(&after_keyed), "warm / cold split on the reduced tuple (G22's law)");
    assert_eq!(cls(&after_plain), "uncert", "the unpartitioned route no longer refuses where the keyed route answers");
    assert_eq!(own_key(&st), 1, "the reduced own-key count moved");
}


// ---- #16, the availability bound's **unit** ----

/// The window this fixture declares, in the schema's declared unit (millis).
const WINDOW_MS: i64 = 1_000;
/// A positional reach deeper than the store will hold after the tick, so the positional comparison
/// is the thing under test.
const DEEP_REACH: usize = 60;
/// The stamps: three old events, then the legal timestamp jump #16 is about, then five recent ones.
const STAMPS: [i64; 8] = [1, 2, 3, 50_000, 50_001, 50_002, 50_003, 50_004];

/// One rule, one kind, `forbid past[1..60] hot`, with or without `within(1000)`. The schema declares
/// its time unit either way, so the two policies differ **only** in whether the rule promised a window.
fn unit_policy(extent: Option<i64>) -> Policy {
    use jtl0::admit::Rule;
    use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
    use jtl0::pattern;
    use jtl0::value::{Schema, Sort, TimeUnit, Value};
    let mut s = Schema::new();
    s.add_kind("ev", &[("who", Sort::Int), ("n", Sort::Int)])
        .expect("panic-ok: fixture kind");
    s.declare_time_unit(TimeUnit::Millis);
    let mut p = Policy::new(s);
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    let r = Rule::new("deep", Mode::Forbid, pattern::past(1, DEEP_REACH, hot)).on_kind(0);
    p.add_rule(match extent {
        Some(t) => r.within(t),
        None => r,
    });
    p
}

/// The jumped stream, unstamped-by-nothing: every event carries a stamp, so the store is timed.
fn unit_store(pol: &Policy) -> jtl0::store::Store {
    use jtl0::value::{Event, Value};
    let mut st = jtl0::store::Store::new(4096);
    for ts in STAMPS {
        st.append(&pol.schema, &Event::at(0, vec![Value::Int(7), Value::Int(0)], ts))
            .expect("panic-ok: fixture append");
    }
    st
}

/// **The unit distinction #16 asks for.** Same stream, same cut, three postures, and the refusal that
/// comes out says which unit the engine asked in:
///
/// | the rule | how the store was cut | where the answer stands |
/// |---|---|---|
/// | `within(1000)`, reach 60 | the retention tick, at the declared window | availability **passes**: the discards sit below the window floor and `Store::intact_window` proves it |
/// | `within(1000)`, reach 60 | `truncate_older_than(now, 3)` — a window cut **inside** the claim | availability **refuses** (`Truncated`) |
/// | `within(1000)`, reach 60 | `truncate_front(3)` — a count cut outside the claim | availability **passes**: the cut's reason is not the law, the stamp it reached is |
/// | `within(1000)`, reach 60 | `truncate_front(6)` — a count cut **inside** the claim | availability **refuses** |
/// | no extent, reach 60 | the retention tick | availability **refuses** — no promise in time, so reach is 60 events of stream and 5 are held |
///
/// Rows 1 and 3 still end in a refusal, from a **second** site: the warm path's fold-quota/rebuild law,
/// whose note reads "maintained state was invalidated by retention (revision 9); `Monitor::rebuild` must
/// succeed before this rule can decide". Both sites answer with `Truncated`, so this arm asserts the
/// **note** text and pins which site owns which refusal.
///
/// #16b took that second site for **keyed** rules - `a_keyed_window_rule_skips_the_rebuild_when_the_cut_
/// stayed_outside_its_attested_window` measures the verdict movement there - and left it standing for
/// **unkeyed** ones, which is what every row of the table above is. `WindowState::slot_tag()` requires
/// `keyed`, so an unpartitioned carrier of a `within(T)` rule has no position tags to filter a read by, and
/// exempting it would certify "the newest `hi` feeds of whatever it was fed" as a window answer. Those rows
/// are honest refusals produced by a read that cannot be window-filtered, not wrong verdicts; the availability
/// this gate publishes on them carries that caveat. Making them answerable costs a position ring per windowed
/// unkeyed carrier, which moves the G38 / G45 memory pins, and that is a published-size decision.
#[test]
fn a_declared_window_is_asked_in_time_and_a_cut_inside_it_is_not() {
    use jtl0::value::{Event, Value};
    let timed_pol = unit_policy(Some(WINDOW_MS));
    let pos_pol = unit_policy(None);
    let timed = load(&timed_pol, &plain_caps(), 4096);
    assert!(timed.accepted(), "panic-ok: fixture loads: {:?}", timed.refusals);
    let pos = load(&pos_pol, &plain_caps(), 4096);
    assert!(pos.accepted(), "panic-ok: fixture loads: {:?}", pos.refusals);

    let why = |v: &Verdict| match v {
        Verdict::Uncertified(u) => format!("{:?}", u.why),
        _ => String::new(),
    };
    // The note is what identifies the **site**: `eval::availability` says "the rule looks back N
    // positions and only M are retained"; the warm path's rebuild law says "Monitor::rebuild must
    // succeed before this rule can decide". Both refuse with `Truncated`, so `why` alone cannot tell the
    // two apart, and #16 turns out to have one site each (see the assertion below).
    let note = |v: &Verdict| match v {
        Verdict::Uncertified(u) => u.note.clone(),
        _ => String::new(),
    };
    let cls = |v: &Verdict| match v {
        Verdict::Allow => "allow",
        Verdict::Deny(_) => "deny",
        Verdict::Uncertified(_) => "uncert",
    };
    let ask = |l: &jtl0::admit::LoadedPolicy, st: &jtl0::store::Store| {
        let mut mon = Monitor::new(l);
        let mut rep = Report::new();
        let mut cand = Event::at(0, vec![Value::Int(7), Value::Int(0)], 50_005);
        mon.decide(l, st, "deep", &mut cand, BUDGET, &mut rep)
    };
    let tick = |l: &jtl0::admit::LoadedPolicy, st: &mut jtl0::store::Store| {
        let mut mon = Monitor::new(l);
        let mut rep = Report::new();
        mon.retain_window(l, st, BUDGET, &mut rep)
            .expect("panic-ok: an all-windowed policy takes its tick")
    };
    let row = |tag: &str, l: &jtl0::admit::LoadedPolicy, st: &jtl0::store::Store, now: i64| {
        let v = ask(l, st);
        println!(
            "G-availability-unit {tag}: dropped={} time_dropped={} first_retained={} retained={} \
             span.hi={:?} intact_window={} cut_floor={} | {} {}",
            st.dropped(),
            st.time_dropped(),
            st.first_pos(),
            st.len(),
            l.rules[0].span.hi,
            st.intact_window(now),
            st.newest_discarded(),
            cls(&v),
            why(&v),
        );
        if cls(&v) == "uncert" {
            println!("G-availability-unit {tag}: refusal note: {}", note(&v));
        }
        (why(&v), note(&v))
    };

    let mut a = unit_store(&timed_pol);
    let cut_a = tick(&timed.loaded, &mut a);
    let va = row("window-cut/outside", &timed.loaded, &a, 50_005);
    let mut b = unit_store(&timed_pol);
    let cut_b = b.truncate_older_than(50_004, 3);
    let vb = row("window-cut/inside", &timed.loaded, &b, 50_005);
    let mut c3 = unit_store(&timed_pol);
    c3.truncate_front(3);
    let vc = row("count-cut/outside", &timed.loaded, &c3, 50_005);
    let mut d = unit_store(&timed_pol);
    d.truncate_front(6);
    let vd = row("count-cut/inside", &timed.loaded, &d, 50_005);
    let mut e5 = unit_store(&timed_pol);
    tick(&timed.loaded, &mut e5);
    let ve = row("window-cut-outside/UNwindowed-rule", &pos.loaded, &e5, 50_005);

    let definite = [&va.0, &vb.0, &vc.0, &vd.0, &ve.0].iter().filter(|w| **w == "").count();
    println!(
        "G-availability-unit answer rate: definite={definite} refused={}/5 | tick cut={cut_a} events, \
         in-window window cut={cut_b} events",
        5 - definite
    );

    const AVAIL: &str = "the rule looks back";
    assert_eq!(cut_a, 3, "the tick stopped cutting the three pre-jump events");
    // Rows 1 and 3: availability stands aside in both, because the store attests that nothing inside the
    // declared window was discarded - whether the cut was a window tick or a count trim. The refusal these
    // two rows still carry comes from the other #16 site, hence the assertion on the note, not the class.
    assert_eq!(va.0, "Truncated", "the shape changed to a definite answer: the rebuild site of #16 moved, \
        which is a verdict change and owes its own measurement (note: {})", va.1);
    assert!(!va.1.contains(AVAIL), "availability is refusing a windowed rule whose window the store \
        attests intact (tick cut {cut_a}, intact window {})", a.intact_window(50_005));
    assert!(!vc.1.contains(AVAIL), "availability is refusing a windowed rule after an out-of-window count \
        cut (newest discarded stamp {}, intact window {})", c3.newest_discarded(), c3.intact_window(50_005));
    // Rows 2 and 4: a cut that reached inside the window forfeits the attestation, and it must refuse at
    // availability whichever kind of cut it was.
    assert_eq!(vb.0, "Truncated", "a window cut inside the declared window stopped refusing at \
        availability (newest discarded stamp {})", b.newest_discarded());
    assert!(vb.1.contains(AVAIL), "the inside-window window-cut refusal moved off availability: {vb:?}");
    assert_eq!(vd.0, "Truncated", "a count cut inside the declared window stopped refusing at availability \
        (newest discarded stamp {})", d.newest_discarded());
    assert!(vd.1.contains(AVAIL), "the inside-window count-cut refusal moved off availability: {vd:?}");
    // Row 5: a rule with no declared extent has no time promise to be attested against.
    assert_eq!(ve.0, "Truncated", "a rule that declared no window started bounding in time: reach is a \
        count of stream events for it, and 3 of 8 were cut");
    assert!(ve.1.contains(AVAIL), "the unwindowed refusal no longer comes from availability: {ve:?}");
}

/// **#16b, the rebuild site, keyed half.** The grid arm above pins two sites behind one `Truncated` label:
/// `eval::availability` (does the store hold what the rule looks back over?) and the warm path's
/// maintained-state law (`Slot::dirty`, whose note reads "Monitor::rebuild must succeed before this rule can
/// decide"). Rows 1 and 3 of that grid refuse at the second site, and for an **unpartitioned** rule they
/// still do, deliberately. What changed is the keyed case:
///
/// | the rule | the cut | where the answer stands |
/// |---|---|---|
/// | keyed `within(1000)`, warm monitor | count cut reaching stamp 3, far below the window floor | **answers**; the maintained key carrier is reused as it stands (0 events replayed) and agrees with the one-shot replay |
/// | keyed `within(1000)`, fresh monitor over the same cut store | same cut | **answers** (before this change: the rebuild note) |
/// | keyed `within(500)` beside a keyed `within(1000)` | cut reaching 49 411, so the store attests 599 of a widest 1000 | **refuses**: the exemption argues policy-wide, the same promise `policy_time_promise` makes, so a narrower rule is not excused by a number that only happens to cover it |
/// | keyed `within(1000)` beside a keyed rule with no declared extent | cut reaching 48 011, attestation 1 999 | **refuses**: no window in the policy is attestable, so no rule's state is excused |
/// | **unkeyed** `within(1000)` | cut reaching stamp 3 | **refuses**: `WindowState::slot_tag()` requires `keyed`, so an unpartitioned carrier has no position tags to filter a read by, and certifying it would be a completeness claim the state does not support |
/// | keyed `within(1000)` | cut reaching 50 002, inside the window | **refuses at availability**, the other site, still |
///
/// The condition that failed is named in the refusal rather than pointed at generically, which is what makes
/// each row a side of one condition - and it is what `fault-rebuild-exemption-unattested` reddens: drop the
/// `Store::intact_window` test and the third row answers from a carrier whose window lost evidence.
///
/// The unkeyed row stays a refusal **by ruling, not by omission**: making it answerable costs a position ring
/// per windowed unkeyed carrier, which moves the G38 / G45 memory pins. That is a published-size decision
/// (memory), not a retention-semantics edit. Until it is taken, the availability numbers this gate publishes carry
/// honest refusals on those rows, not wrong verdicts.
#[test]
fn a_keyed_window_rule_skips_the_rebuild_when_the_cut_stayed_outside_its_attested_window() {
    use jtl0::admit::Rule;
    use jtl0::eval::decide as one_shot;
    use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
    use jtl0::pattern;
    use jtl0::store::Store;
    use jtl0::value::{Event, Schema, Sort, TimeUnit, Value};

    /// A narrower window than `WINDOW_MS`, for the policy-wide-attestation row.
    const NEAR_MS: i64 = 500;
    let now = 50_005;

    let windowed = |p: &mut Policy, id: &str, extent: i64, keyed: bool| {
        let h = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
        let r = Rule::new(id, Mode::Forbid, pattern::past(1, DEEP_REACH, h)).on_kind(0);
        p.add_rule(if keyed { r.partitioned(&["who"], &[]).within(extent) } else { r.within(extent) });
    };
    let unwindowed = |p: &mut Policy, id: &str| {
        let h = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
        let r = Rule::new(id, Mode::Forbid, pattern::past(1, DEEP_REACH, h)).on_kind(0);
        p.add_rule(r.partitioned(&["who"], &[]));
    };
    let pol = |build: &dyn Fn(&mut Policy)| -> Policy {
        let mut s = Schema::new();
        s.add_kind("ev", &[("who", Sort::Int), ("n", Sort::Int)])
            .expect("panic-ok: fixture kind");
        s.declare_time_unit(TimeUnit::Millis);
        let mut p = Policy::new(s);
        build(&mut p);
        p
    };
    let loaded = |p: &Policy| -> jtl0::admit::LoadedPolicy {
        let o = load(p, &plain_caps(), HORIZON);
        assert!(o.accepted(), "panic-ok: fixture loads: {:?}",
            o.refusals.iter().map(|r| r.note.clone()).collect::<Vec<_>>());
        o.loaded
    };
    let store_with = |p: &Policy, stamps: &[i64]| -> Store {
        let mut st = Store::new(HORIZON);
        for ts in stamps {
            st.append(&p.schema, &Event::at(0, vec![Value::Int(7), Value::Int(1)], *ts))
                .expect("panic-ok: fixture append");
        }
        st
    };
    // A store that clears `availability`'s positional test - `DEEP_REACH` events retained against a reach of
    // `DEEP_REACH` - with an older block whose depth sets the store's attestation ceiling. Where that block
    // sits is the whole difference between the widest-attestation row and the no-promise row.
    let deep_stamps = |old_from: i64| -> Vec<i64> {
        let mut v: Vec<i64> = (0..12).map(|i| old_from + i).collect();
        v.extend((0..DEEP_REACH as i64).map(|i| 49_950 + i));
        v
    };
    let deep_now = 50_010;

    let cls = |v: &Verdict| match v {
        Verdict::Allow => "allow",
        Verdict::Deny(_) => "deny",
        Verdict::Uncertified(_) => "uncert",
    };
    let note = |v: &Verdict| match v {
        Verdict::Uncertified(u) => u.note.clone(),
        _ => String::new(),
    };
    const REBUILD: &str = "Monitor::rebuild must succeed";
    const AVAIL: &str = "the rule looks back";

    let mut definite = 0usize;
    let mut rows = 0usize;
    let mut row = |tag: &str, v: &Verdict, extra: String| {
        rows += 1;
        if cls(v) != "uncert" { definite += 1; }
        println!("G-16b {tag}: {extra} | {}{}", cls(v),
            if cls(v) == "uncert" { format!(" | {}", note(v)) } else { String::new() });
    };

    // Rows 1 and 2: one keyed `within(1000)` rule; a count cut that reached stamp 3, far below the window
    // floor. `intact_window(50 005)` is 50 002, so the store attests the whole declared window.
    let wide = pol(&|p| windowed(p, "deep", WINDOW_MS, true));
    let wide_loaded = loaded(&wide);
    let mut st = store_with(&wide, &STAMPS);
    let mut mon = Monitor::new(&wide_loaded);
    let mut rep = Report::new();
    let mut cand = Event::at(0, vec![Value::Int(7), Value::Int(0)], now);
    mon.commit(&wide_loaded, &st, &mut rep);
    let warm_before = mon.decide(&wide_loaded, &st, "deep", &mut cand, BUDGET, &mut rep);
    row("warm/pre-cut", &warm_before, format!(
        "retained={} keyed folds={} events folded={}", st.len(), rep.partition_rebuilds, rep.rebuild_events));
    assert_eq!(cls(&warm_before), "deny", "the pre-cut warm answer moved");

    st.truncate_front(3);
    let before_fold = (rep.partition_rebuilds, rep.rebuild_events);
    let warm_after = mon.decide(&wide_loaded, &st, "deep", &mut cand, BUDGET, &mut rep);
    let (d_rebuilds, d_events) = (
        rep.partition_rebuilds - before_fold.0,
        rep.rebuild_events - before_fold.1,
    );
    row("warm/cut-reached-3", &warm_after, format!(
        "dropped={} cut_at={} intact={} keyed folds={} events folded={} (retained={})",
        st.dropped(), st.newest_discarded(), st.intact_window(now), d_rebuilds, d_events, st.len()));
    assert_eq!(cls(&warm_after), cls(&warm_before), "a warm keyed window rule refuses across a cut that stayed \
        outside its attested window (intact window {} against the widest declared extent {WINDOW_MS})",
        st.intact_window(now));
    // **The exemption buys the answer, and it buys it at no extra work.** It clears the invalidated-state bit,
    // which is the thing that turned this ask into `Uncertified`; the maintained key carrier is then reused as
    // it stands, because every event the cut removed sits below the floor the carrier's own position tags
    // filter by - G57's `retention_outside_the_window_is_not_a_truncation`, moved off the truncation law and
    // onto the maintained-state law. Zero replay is the claim, so it is asserted on the delta and not on the
    // cumulative counter, which also holds the pre-cut fold above.
    assert_eq!(d_events, 0, "the ask replayed {} events for a key whose window the cut did not touch \
        (retained store {})", d_events, st.len());
    assert_eq!(d_rebuilds, 0, "the ask rebuilt a key carrier the cut left intact");

    // The same store through a cold one-shot: the warm answer and the replay answer must agree, which is the
    // law #24's corpus arm asserts and this row keeps on the rebuild site.
    let mut cold_rep = Report::new();
    let mut cold_cand = Event::at(0, vec![Value::Int(7), Value::Int(0)], now);
    let cold_after = one_shot(&wide_loaded.rules[0], &wide_loaded, &st, &mut cold_cand, BUDGET, &mut cold_rep);
    row("cold/cut-reached-3", &cold_after, format!("one-shot decide, events folded={}", cold_rep.rebuild_events));
    assert_eq!(cls(&cold_after), cls(&warm_after), "warm / cold split on the rebuild site (G22's law)");

    let mut cut_store = store_with(&wide, &STAMPS);
    cut_store.truncate_front(3);
    let mut cold_built_rep = Report::new();
    let mut cold_built_cand = Event::at(0, vec![Value::Int(7), Value::Int(0)], now);
    let cold_built = Monitor::new(&wide_loaded)
        .decide(&wide_loaded, &cut_store, "deep", &mut cold_built_cand, BUDGET, &mut cold_built_rep);
    row("cold-monitor/cut-reached-3", &cold_built, "fresh monitor over an already-cut store".to_string());
    assert_eq!(cls(&cold_built), "deny", "a fresh monitor over a store cut outside the window stopped answering \
        and returned to the rebuild note");

    // Row 3: `within(500)` next to `within(1000)`, with a cut that reached stamp 49 411. The store attests 599
    // units, enough for the 500-unit rule's own window (availability stands aside) but not for the widest
    // extent in the policy - and the exemption argues at the widest, the same policy-wide promise
    // `policy_time_promise` makes. So the ask refuses, and names the number that fell short.
    let pair = pol(&|p| {
        windowed(p, "deep", WINDOW_MS, true);
        windowed(p, "near", NEAR_MS, true);
    });
    let pair_loaded = loaded(&pair);
    let mut pst = store_with(&pair, &deep_stamps(49_400));
    let mut pair_mon = Monitor::new(&pair_loaded);
    let mut prep = Report::new();
    let mut pcand = Event::at(0, vec![Value::Int(7), Value::Int(0)], deep_now);
    // Warm the tables first, with an **ask** rather than a commit: `note_retention` does not dirty a keyed
    // slot that has no live keys, and a keyed table only takes keys on the ask path. A cold monitor has no
    // invalidated state to be excused for, and the state under test is the warm one.
    let pair_before = pair_mon.decide(&pair_loaded, &pst, "near", &mut pcand, BUDGET, &mut prep);
    assert_eq!(cls(&pair_before), "deny", "the pre-cut answer of the narrower rule moved");
    pst.truncate_front(12);
    assert_eq!((pst.len(), pst.intact_window(deep_now)), (DEEP_REACH, 599),
        "the fixture's attestation moved: retained={}, the cut reached {}", pst.len(), pst.newest_discarded());
    let near = pair_mon.decide(&pair_loaded, &pst, "near", &mut pcand, BUDGET, &mut prep);
    row("pair/near-within500/cut-reached-49411", &near, format!(
        "retained={} dropped={} cut_at={} intact={} own-window={NEAR_MS} widest-window={WINDOW_MS}",
        pst.len(), pst.dropped(), pst.newest_discarded(), pst.intact_window(deep_now)));
    assert_eq!(cls(&near), "uncert", "the keyed exemption widened past a rule the store's attestation does not \
        cover: intact window {} is short of the widest declared extent {WINDOW_MS}", pst.intact_window(deep_now));
    assert!(!note(&near).contains(AVAIL), "availability, not the rebuild law, refused here: {near:?}");
    assert!(note(&near).contains("widest declared extent"), "the refusal does not name the number that fell \
        short: {}", note(&near));
    assert!(note(&near).contains("599"), "the refusal does not quote the attestation it failed: {}", note(&near));
    // The wider rule beside it, on a cold monitor over the same cut store, **answers**: it cites a witness
    // inside its own window, so no attestation is being asked for. That is the contrast this row exists to
    // show - the narrower rule above refuses on the maintained-state law, not because the store cannot prove
    // anything about evidence, and not because availability said so.
    let mut drep = Report::new();
    let mut dcand = Event::at(0, vec![Value::Int(7), Value::Int(0)], deep_now);
    let deep = Monitor::new(&pair_loaded).decide(&pair_loaded, &pst, "deep", &mut dcand, BUDGET, &mut drep);
    row("pair-cold/deep-within1000/cut-reached-49411", &deep, format!(
        "intact={} own-window={WINDOW_MS} one-shot over the same store", pst.intact_window(deep_now)));
    assert_eq!(cls(&deep), "deny", "the wider rule stopped answering from a witness on the same cut store: {}", note(&deep));

    // Row 4: a policy with one extent-less rule makes no promise in time at all, so no rule in it is excused.
    // Same shape, deeper discarded block: the store attests 1 999 units, so availability stands aside for the
    // windowed rule and only the missing promise can refuse.
    let mixed = pol(&|p| {
        windowed(p, "deep", WINDOW_MS, true);
        unwindowed(p, "flat");
    });
    let mixed_loaded = loaded(&mixed);
    let mut mst = store_with(&mixed, &deep_stamps(48_000));
    let mut mixed_mon = Monitor::new(&mixed_loaded);
    let mut mrep = Report::new();
    let mut mcand = Event::at(0, vec![Value::Int(7), Value::Int(0)], deep_now);
    let mixed_before = mixed_mon.decide(&mixed_loaded, &mst, "deep", &mut mcand, BUDGET, &mut mrep);
    assert_eq!(cls(&mixed_before), "deny", "the pre-cut answer of the windowed rule moved");
    mst.truncate_front(12);
    assert_eq!((mst.len(), mst.intact_window(deep_now)), (DEEP_REACH, 1_999),
        "the fixture's attestation moved: retained={}, the cut reached {}", mst.len(), mst.newest_discarded());
    let mixed_v = mixed_mon.decide(&mixed_loaded, &mst, "deep", &mut mcand, BUDGET, &mut mrep);
    row("mixed/one-rule-without-an-extent/cut-reached-48011", &mixed_v, format!(
        "retained={} intact={} rules_without_time_extent={}",
        mst.len(), mst.intact_window(deep_now), mixed_loaded.rules_without_time_extent));
    assert_eq!(cls(&mixed_v), "uncert", "a keyed rule was excused from rebuilding in a policy whose other rule \
        made no promise in time");
    assert!(note(&mixed_v).contains(REBUILD), "not the rebuild site: {}", note(&mixed_v));
    assert!(note(&mixed_v).contains("no time extent"), "the refusal does not name the missing promise: {}", note(&mixed_v));

    // Row 5: the unkeyed half, unchanged. Same store, same cut, same declared window; the only difference is
    // that the carrier is not partitioned, and so carries no position tags to filter a read by.
    let plain_wide = pol(&|p| windowed(p, "deep", WINDOW_MS, false));
    let plain_loaded = loaded(&plain_wide);
    let mut ust = store_with(&plain_wide, &STAMPS);
    let mut plain_mon = Monitor::new(&plain_loaded);
    let mut urep = Report::new();
    let mut ucand = Event::at(0, vec![Value::Int(7), Value::Int(0)], now);
    let plain_before = plain_mon.decide(&plain_loaded, &ust, "deep", &mut ucand, BUDGET, &mut urep);
    assert_eq!(cls(&plain_before), "deny", "the pre-cut answer of the unkeyed rule moved");
    ust.truncate_front(3);
    let plain_v = plain_mon.decide(&plain_loaded, &ust, "deep", &mut ucand, BUDGET, &mut urep);
    row("unkeyed/cut-reached-3", &plain_v, format!("intact={} unpartitioned carrier", ust.intact_window(now)));
    assert!(note(&plain_v).contains(REBUILD), "the unkeyed row moved off the rebuild site: {}", note(&plain_v));
    assert!(note(&plain_v).contains("unpartitioned"), "the unkeyed refusal does not say why it refuses: {}", note(&plain_v));

    // Row 6: a cut that reached **inside** the declared window excuses nothing. The shape is an absence - no
    // event in the window satisfies the guard, so the verdict rests on "there is nothing in the window",
    // which is precisely the claim an in-window discard takes away. The warm monitor refuses at the
    // maintained-state site; a cold monitor over the same store refuses at #24's keyed-absence site. Both
    // refuse, so the fix does not open a warm / cold split here (G22's law).
    let mut ist = Store::new(HORIZON);
    for ts in (49_400..49_412).chain(49_412..49_472) {
        // n = 0 on every feed: nothing the guard `n == 1` can match.
        ist.append(&wide.schema, &Event::at(0, vec![Value::Int(7), Value::Int(0)], ts))
            .expect("panic-ok: fixture append");
    }
    let mut inside_mon = Monitor::new(&wide_loaded);
    let mut irep = Report::new();
    let mut icand = Event::at(0, vec![Value::Int(7), Value::Int(0)], deep_now);
    let inside_before = inside_mon.decide(&wide_loaded, &ist, "deep", &mut icand, BUDGET, &mut irep);
    assert_eq!(cls(&inside_before), "allow", "the pre-cut absence answer moved");
    ist.truncate_front(12);
    assert_eq!((ist.len(), ist.intact_window(deep_now)), (DEEP_REACH, 599),
        "the fixture's attestation moved: retained={}, the cut reached {}", ist.len(), ist.newest_discarded());
    let inside_v = inside_mon.decide(&wide_loaded, &ist, "deep", &mut icand, BUDGET, &mut irep);
    row("keyed-warm/inside-window-absence", &inside_v, format!(
        "retained={} intact={} cut_at={}", ist.len(), ist.intact_window(deep_now), ist.newest_discarded()));
    assert_eq!(cls(&inside_v), "uncert", "an in-window discard stopped excusing the maintained carrier: {}", note(&inside_v));
    assert!(note(&inside_v).contains(REBUILD), "the warm inside-window refusal moved off the rebuild site: {}", note(&inside_v));
    assert!(note(&inside_v).contains("window-exact"), "the refusal does not say the carrier was window-exact \
        and the attestation is what failed: {}", note(&inside_v));
    assert!(note(&inside_v).contains("of 599"), "the refusal does not quote the short attestation: {}", note(&inside_v));
    let mut irep2 = Report::new();
    let mut icand2 = Event::at(0, vec![Value::Int(7), Value::Int(0)], deep_now);
    let cold_inside = Monitor::new(&wide_loaded).decide(&wide_loaded, &ist, "deep", &mut icand2, BUDGET, &mut irep2);
    row("keyed-cold/inside-window-absence", &cold_inside, format!(
        "retained={} intact={}", ist.len(), ist.intact_window(deep_now)));
    assert_eq!(cls(&cold_inside), cls(&inside_v), "warm / cold split on an inside-window cut (G22's law): \
        warm {} / cold {}", note(&inside_v), note(&cold_inside));
    assert!(!note(&cold_inside).contains(REBUILD), "the cold inside-window refusal moved onto the rebuild site: {}", note(&cold_inside));

    println!("G-16b answer rate: definite={definite} refused={rows} | keyed out-of-window cuts now answer, \
        unkeyed ones still refuse");
    assert!(definite >= 3, "the keyed exemption is not firing: definite={definite} of {rows}");
}


/// The attestation itself, with the arithmetic pinned: the store records the **floor** of the deepest
/// time cut, not the widest window, and a non-time cut never moves it.
#[test]
fn the_store_publishes_the_widest_window_it_can_prove_intact() {
    let pol = unit_policy(Some(WINDOW_MS));
    let mut st = unit_store(&pol);
    assert_eq!(st.newest_discarded(), i64::MIN, "a store that never discarded must not vouch for a ceiling");
    assert_eq!(st.intact_window(50_004), i64::MAX, "with nothing discarded, every window is intact");

    // A count cut attests the stamp it cut through; the reason for the cut is not the law.
    st.truncate_front(2);
    assert_eq!((st.dropped(), st.time_dropped()), (2, 0));
    assert_eq!(st.newest_discarded(), 2, "a count cut must attest the stamp it cut through");
    assert_eq!(st.intact_window(50_004), 50_002);

    // A wide tick, then a cut that reaches deeper into the stream: the deeper ceiling is what a later ask
    // has to trust. A cut that discards nothing records nothing - there is no discard to attest - which
    // the keyed arm checks from the ask side instead.
    let mut st2 = unit_store(&pol);
    assert_eq!(st2.truncate_older_than(50_004, WINDOW_MS), 3);
    assert_eq!(st2.newest_discarded(), 3);
    assert_eq!(st2.intact_window(50_004), 50_001);
    assert_eq!(st2.truncate_older_than(50_004, 3), 1);
    assert_eq!(st2.newest_discarded(), 50_000);
    assert_eq!(st2.intact_window(50_004), 4, "the provable window widened after a cut that reached deeper");
    println!(
        "G-availability-attest: dropped={} time_dropped={} first_retained={} retained={} floor={} intact(50_004)={}",
        st2.dropped(),
        st2.time_dropped(),
        st2.first_pos(),
        st2.len(),
        st2.newest_discarded(),
        st2.intact_window(50_004),
    );
}

/// **(c1) the keyed window absence, certified or refused, state by state.** A `within(T)` keyed rule whose
/// route is absent from the retained store answers from an *absence*: "the directory routed the range this
/// claim ranges over, and none of it named this key". (c1) puts that proof in the declared unit — the window
/// — and lets the store's attestation (`Store::newest_discarded` / `intact_window`, one comparison) carry it
/// in O(1): no walk, no rebuild, so G63 / G64's constant-work contract is untouched. Every state from the
/// design note's certification rule is a row, and the answer rate is printed beside the assertions because an
/// arm that refuses everything also never answers wrong.
#[test]
fn a_keyed_window_absence_is_certified_only_while_the_window_is_attestable() {
    use jtl0::admit::Rule;
    use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
    use jtl0::pattern;
    use jtl0::store::Store;
    use jtl0::value::{Event, Schema, Sort, TimeUnit, Value};

    let mut sch = Schema::new();
    sch.add_kind("ev", &[("who", Sort::Int), ("n", Sort::Int)])
        .expect("panic-ok: fixture kind");
    sch.declare_time_unit(TimeUnit::Millis);
    let mut p = Policy::new(sch);
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("win", Mode::Forbid, pattern::past(1, 4, hot))
            .on_kind(0)
            .partitioned(&["who"], &[])
            .within(WINDOW_MS),
    );
    let out = load(&p, &keyed_caps(), 4096);
    assert!(out.accepted(), "panic-ok: fixture loads: {:?}", out.refusals);
    let loaded = &out.loaded;

    let build = || -> jtl0::store::Store {
        let mut st = jtl0::store::Store::new(4096);
        for ts in STAMPS {
            st.append(&p.schema, &Event::at(0, vec![Value::Int(7), Value::Int(0)], ts))
                .expect("panic-ok: fixture append");
        }
        st
    };
    let cls = |v: &Verdict| match v {
        Verdict::Allow => "allow",
        Verdict::Deny(_) => "deny",
        Verdict::Uncertified(_) => "uncert",
    };
    let why = |v: &Verdict| match v {
        Verdict::Uncertified(u) => format!("{:?}", u.why),
        _ => String::new(),
    };
    // Key 9 never appears in the store: the ask can only answer from an absence proof.
    let ask = |st: &jtl0::store::Store, stamped: bool, tag: &str| {
        let mut mon = Monitor::new(loaded);
        let mut rep = Report::new();
        let mut cand = if stamped {
            Event::at(0, vec![Value::Int(9), Value::Int(0)], 50_005)
        } else {
            Event::new(0, vec![Value::Int(9), Value::Int(0)])
        };
        let v = mon.decide(loaded, st, "win", &mut cand, BUDGET, &mut rep);
        println!(
            "G-keyed-absence {tag}: dropped={} time_dropped={} first_retained={} retained={} \
             newest_discarded={} intact_window(50_005)={} | {} {}",
            st.dropped(),
            st.time_dropped(),
            st.first_pos(),
            st.len(),
            st.newest_discarded(),
            st.intact_window(50_005),
            cls(&v),
            why(&v),
        );
        (cls(&v).to_string(), why(&v))
    };
    let tick = |st: &mut jtl0::store::Store| {
        let mut mon = Monitor::new(loaded);
        let mut rep = Report::new();
        mon.retain_window(loaded, st, BUDGET, &mut rep)
            .expect("panic-ok: an all-windowed policy takes its tick")
    };

    // (1) nothing discarded.
    let s1 = build();
    let r1 = ask(&s1, true, "no-cut");
    // (2) the tick cut at the declared window: every discarded stamp sits below the window floor, so the
    // window is attestable and the absence stays certifiable — at one comparison, no walk.
    let mut s2 = build();
    let cut2 = tick(&mut s2);
    let r2 = ask(&s2, true, "window-cut/outside");
    // (3) the same attestation reached by another route: a count trim that stops outside the window. The
    // reason a cut was made is not the law; the stamp it reached is.
    let mut s3 = build();
    s3.truncate_front(3);
    let r3 = ask(&s3, true, "count-cut/outside");
    // (4) a cut that lands inside the claimed window: the floor is computed from the retained store, which
    // cannot tell "nothing older is in the window" from "in-window evidence was discarded". Refused.
    let mut s4 = build();
    s4.truncate_front(6);
    let r4 = ask(&s4, true, "count-cut/inside");
    // (5) Q4, measured rather than legislated: an unstamped candidate, whose "now" does not exist.
    let mut s5 = build();
    tick(&mut s5);
    let r5 = ask(&s5, false, "UNSTAMPED-candidate");

    let definite = [&r1.0, &r2.0, &r3.0, &r4.0, &r5.0].iter().filter(|c| **c != "uncert").count();
    println!(
        "G-keyed-absence answer rate: definite={definite} refused={}/5 | tick cut={cut2} events | \
         unstamped candidate refusal why = {}",
        5 - definite,
        r5.1
    );

    assert_eq!(cut2, 3, "the tick stopped cutting the three pre-jump events");
    assert_eq!(r1.0, "allow", "a windowed keyed absence with nothing discarded stopped answering");
    assert_eq!(r2.0, "allow", "G-c1 RED: the tick that honours the declared window voided an absence it \
        cannot have touched (cut {cut2}, intact window {})", s2.intact_window(50_005));
    assert_eq!(r3.0, "allow", "G-c1 RED: an out-of-window count trim voided the same absence — the \
        attestation is the stamp a cut reached ({}), not the reason it was made", s3.newest_discarded());
    assert_eq!(r4.0, "uncert", "a cut inside the claimed window started certifying a keyed absence it \
        cannot prove (newest discarded stamp {}, intact window {})", s4.newest_discarded(), s4.intact_window(50_005));
    assert_eq!(r5.0, "uncert", "Q4: an unstamped candidate started answering a windowed keyed claim whose \
        floor the store cannot place");
    assert!(!r5.1.is_empty(), "the unstamped refusal lost its typed why: {r5:?}");
}

/// **The three cases that an earlier revision printed as "`Allow` where the reference denies" — `r77`, `r268`,
/// `r328` — reduced to hand-built tuples and pinned by name.** The corpus ids are gone from this file on
/// purpose: a corpus label is an artefact of a seed, the shape is the finding. Each shape is the same claim
/// the corpus arm printed: a `Require` tail whose regex half is only satisfiable by a **one-event word**
/// (`Test(g)`, or `Union(Empty, g)`), a key with exactly **one** own event, and a store that still holds
/// other keys' events.
///
/// ```text
/// keyed word   = this key's own retained events          -> len 1 -> the tail matches   -> allow
/// store word   = every retained event, any key           -> len 4 -> the tail cannot match -> deny
/// ```
///
/// Both references are right about their own word; only one of them is a reference for a keyed rule. That is
/// the semantic ruling this arm exists to keep checkable, and the branch the case is **not** is the important
/// one: the split reproduces with `dropped() == 0` — nothing was ever discarded — so the `Allow` is not an
/// absence certified from an incomplete key history (the #24 shape), it is a match this key's own history
/// actually contains. The unsound-route branch would have needed a fix at the site; this one needed an
/// instrument, and the instrument is `oracle::decide_keyed`.
///
/// The third row is the control that stops this arm from being a tautology: give the same key **two** own
/// events and the keyed answer moves to `deny` — engine and keyed reference together, in the same direction,
/// because the quantity that moved is the key's own word length, not the store's.
#[test]
fn a_keyed_tail_is_measured_over_the_keys_own_events_not_the_store_word() {
    use jtl0::admit::Rule;
    use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
    use jtl0::pattern::{self, Pattern};
    use jtl0::store::Store;
    use jtl0::value::{Event, Schema, Sort, Value};

    let mut sch = Schema::new();
    sch.add_kind("E", &[("n", Sort::Int), ("ok", Sort::Bool)]).expect("panic-ok: fixture kind");
    let shapes: [(&str, Pattern, Mode); 3] = [
        ("r77 (past[1..1] never | (own | never))",
            pattern::union(pattern::past(1, 1, 1), pattern::union(Pattern::Test(0), Pattern::Test(1))),
            Mode::Require),
        ("r268 (own | own)", pattern::union(Pattern::Test(0), Pattern::Test(0)), Mode::Require),
        ("r328 (none | own)", pattern::union(Pattern::Empty, Pattern::Test(0)), Mode::Require),
    ];

    let mut wrong: Vec<String> = Vec::new();
    let cls = |v: &Verdict| match v {
        Verdict::Allow => "allow",
        Verdict::Deny(_) => "deny",
        Verdict::Uncertified(_) => "uncert",
    };
    for (name, tail, mode) in shapes {
        let mut pol = Policy::new(sch.clone());
        pol.add_guard("own", g_cmp(g_field("ok"), CmpOp::Eq, g_lit(Value::Bool(true))));
        pol.add_guard("never", g_cmp(g_field("ok"), CmpOp::Eq, g_lit(Value::Bool(false))));
        pol.rules.push(Rule {
            applies_to: Some(0),
            partition: Some(PartitionDecl { keys: vec!["n".to_string()], feeds: Vec::new() }),
            ..Rule::new("r", mode, tail.clone())
        });
        let out = load(&pol, &keyed_caps(), 64);
        assert!(out.accepted(), "panic-ok: fixture policy: {:?}", out.refusals);
        let loaded = out.loaded;
        let src_rule = pol.rules[0].clone();

        // `own` events belong to the asked key (n = 7); the rest are other keys' events, which the store
        // keeps and the keyed word must not. `drop = 0`: this never touches retention at all.
        let build = |own_events: usize| -> Store {
            let mut s = Store::new(64);
            for _ in 0..3 {
                s.append(&pol.schema, &Event::new(0, vec![Value::Int(1), Value::Bool(true)]))
                    .expect("panic-ok: fixture append");
            }
            for _ in 0..own_events {
                s.append(&pol.schema, &Event::new(0, vec![Value::Int(7), Value::Bool(true)]))
                    .expect("panic-ok: fixture append");
            }
            s
        };
        let ask = |s: &Store| -> (String, String) {
            let mut mon = Monitor::new(&loaded);
            let mut rep = Report::new();
            let warm = mon.decide(&loaded, s, "r", &Event::new(0, vec![Value::Int(7), Value::Bool(true)]), BUDGET, &mut rep);
            let mut rep2 = Report::new();
            let mut cand = Event::new(0, vec![Value::Int(7), Value::Bool(true)]);
            let cold = jtl0::eval::decide(&loaded.rules[0], &loaded, s, &mut cand, BUDGET, &mut rep2);
            (cls(&warm).to_string(), cls(&cold).to_string())
        };

        let one = build(1);
        let (warm1, cold1) = ask(&one);
        let kref1 = oracle_decide_keyed(&pol, &src_rule, &one, &Event::new(0, vec![Value::Int(7), Value::Bool(true)]), BUDGET);
        let unkeyed1 = oracle_decide(&pol, &src_rule, &one, &Event::new(0, vec![Value::Int(7), Value::Bool(true)]));
        let two = build(2);
        let (warm2, cold2) = ask(&two);
        let kref2 = oracle_decide_keyed(&pol, &src_rule, &two, &Event::new(0, vec![Value::Int(7), Value::Bool(true)]), BUDGET);

        println!(
            "G-keyed-scope {name}: one own event [store len={}, dropped={}] -> engine warm {warm1} / one-shot \
             {cold1} | keyed reference {:?} over {} own events ({} steps) | UNKEYED reference {unkeyed1:?} \
             || two own events -> engine warm {warm2} / one-shot {cold2} | keyed reference {:?} over {} own events",
            one.len(), one.dropped(), kref1.verdict, kref1.own_events, kref1.steps, kref2.verdict, kref2.own_events,
        );
        if warm1 != "allow" || cold1 != "allow" || kref1.verdict != Some(OracleVerdict::Allow) || kref1.own_events != 1 {
            wrong.push(format!("{name}: one own event is not the agreed `allow` — engine {warm1}/{cold1}, keyed reference {:?} over {} own", kref1.verdict, kref1.own_events));
        }
        if unkeyed1 != OracleVerdict::Deny {
            wrong.push(format!("{name}: the unkeyed reference stopped answering the OTHER question ({unkeyed1:?})"));
        }
        if warm2 != "deny" || cold2 != "deny" || kref2.verdict != Some(OracleVerdict::Deny) || kref2.own_events != 2 {
            wrong.push(format!("{name}: two own events moved engine and keyed reference apart — engine {warm2}/{cold2}, keyed reference {:?} over {} own", kref2.verdict, kref2.own_events));
        }
    }
    assert!(wrong.is_empty(), "the keyed claim stopped being measured over the key's own events: {wrong:?}");
}

/// The fixture the three per-key-attestation arms share: a keyed `require (own | own)` — the r268 shape, a
/// **bare-word** tail, whose claim is a property of the asked key's whole word — over a store whose three
/// oldest events belong to OTHER keys and whose newest event is the asked key's only feed. `n` is the key
/// field, so those three older events are foreign to key 7's word and yet sit inside the store's history:
/// exactly the range an attestation has to speak for.
///
/// The three arms differ only in **when the carrier met the store**:
///
/// | arm | carrier | verdict |
/// |---|---|---|
/// | [`a_keyed_carrier_that_attested_its_key_history_answers_across_the_cut`] | folded the whole history, then lived through a cut that took a foreign event | answers |
/// | [`a_keyed_carrier_first_bound_after_the_cut_has_no_observation_below_the_floor`] | the monitor saw the cut, but this key was first asked **after** it, so the walk began at the retained floor | refuses, naming `considered [floor, newest]` |
/// | [`a_carrier_whose_walk_ran_out_below_its_bind_floor_attests_a_hole_not_an_intact_history`] | the walk ran out of steps below the position its bind floor says was already routed | refuses, naming the hole |
fn attest_fixture() -> (Policy, jtl0::admit::LoadedPolicy, jtl0::store::Store) {
    use jtl0::admit::Rule;
    use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
    use jtl0::pattern::Pattern;
    use jtl0::store::Store;
    use jtl0::value::{Event, Schema, Sort, Value};

    let mut sch = Schema::new();
    sch.add_kind("E", &[("n", Sort::Int), ("ok", Sort::Bool)]).expect("panic-ok: fixture kind");
    let mut pol = Policy::new(sch);
    pol.add_guard("own", g_cmp(g_field("ok"), CmpOp::Eq, g_lit(Value::Bool(true))));
    pol.rules.push(Rule {
        applies_to: Some(0),
        partition: Some(PartitionDecl { keys: vec!["n".to_string()], feeds: Vec::new() }),
        ..Rule::new("r", Mode::Require, Pattern::Union(Box::new(Pattern::Test(0)), Box::new(Pattern::Test(0))))
    });
    let out = load(&pol, &keyed_caps(), 64);
    assert!(out.accepted(), "panic-ok: fixture policy: {:?}", out.refusals);
    let loaded = out.loaded;
    // Three events of key 1 (positions 0..2), then key 7's one event (position 3).
    let mut st = Store::new(64);
    for _ in 0..3 {
        st.append(&pol.schema, &Event::new(0, vec![Value::Int(1), Value::Bool(true)]))
            .expect("panic-ok: fixture append");
    }
    st.append(&pol.schema, &Event::new(0, vec![Value::Int(7), Value::Bool(true)]))
        .expect("panic-ok: fixture append");
    (pol, loaded, st)
}

fn attest_event(n: i64) -> jtl0::value::Event {
    jtl0::value::Event::new(0, vec![jtl0::value::Value::Int(n), jtl0::value::Value::Bool(true)])
}

/// The refusal in the operator's words, so an assertion failure shows the reason rather than the class.
fn refusal_words(v: &Verdict) -> String {
    match v {
        Verdict::Uncertified(u) => format!("{} | measured {} | cap {}", u.note, u.measured, u.cap),
        other => show(other),
    }
}

/// **Control (i) for the per-key attestation: the carrier that really did see the history answers.**
///
/// The monitor ingested the whole store and asked about key 7 before the cut (`allow`: the word is exactly
/// one `own` event, which `require (own | own)` asks for). Then retention takes position 0 — **an event of
/// another key**, none of key 7's — and the same monitor asks again. The slot is dirty (the store revision
/// moved), and the old answer at that site was a refusal for every key in the slot. The carrier's considered
/// interval is `[0, 3]` and the store has never held anything else, so this key's word is still complete and
/// the answer is the same `allow`.
///
/// What is *not* changed: `slot.dirty` stays set (the other keys in the slot are still unevaluated), and the
/// verdict did not move — the carried-route flip assertion in
/// [`the_keyed_route_across_a_harmless_cut_answers_what_the_keyed_reference_answers`] is what keeps
/// availability from being bought with a different answer.
#[test]
fn a_keyed_carrier_that_attested_its_key_history_answers_across_the_cut() {
    let (_pol, loaded, mut store) = attest_fixture();
    let mut mon = Monitor::new(&loaded);
    let mut rep = Report::new();
    let before = mon.decide(&loaded, &store, "r", &attest_event(7), BUDGET, &mut rep);
    assert_eq!(class(&before), Class::Allow, "the uncut fixture did not answer the whole-word claim: {}", refusal_words(&before));

    store.truncate_front(1);
    assert_eq!(store.first_pos(), 1, "panic-ok: fixture cut");
    let after = mon.decide(&loaded, &store, "r", &attest_event(7), BUDGET, &mut rep);
    println!(
        "G-keyed-attest carried: cut took position 0 (a key-1 event; key 7's feed at position 3 is retained) \
         -> first retained {}, dropped {}, highest discarded {} | verdict {} | {}",
        store.first_pos(),
        store.dropped(),
        jtl0::partition::PartitionTable::highest_discarded(&store),
        show(&after),
        refusal_words(&after),
    );
    assert_eq!(
        class(&after),
        Class::Allow,
        "the monitor that lived through a cut which took none of this key's events refused a whole-word claim \
         its carrier can attest (considered interval = the store's whole history): {}",
        refusal_words(&after),
    );
}

/// **Control (ii): a carrier bound after the cut has no observation below the floor, and says so.**
///
/// Same store, same cut, and the same monitor — but key 7 is first asked **after** the cut (lazy
/// materialization: the monitor lived through the cut and never met this key). Its walk starts at the
/// retained floor, so `[0, floor)` is a range this carrier never saw: it cannot rule out a feed of key 7
/// there, and the whole-word claim has no complete word to be a property of. The refusal names the interval
/// it considered, in numbers, next to the store's `dropped` and `highest discarded`.
///
/// Control: `fault-keyed-attest-reach-blind` — dropping the lower-edge test reports this carrier as
/// `Intact`, and the arm answers from a word whose bottom was thrown away.
#[test]
fn a_keyed_carrier_first_bound_after_the_cut_has_no_observation_below_the_floor() {
    let (_pol, loaded, mut store) = attest_fixture();
    let mut mon = Monitor::new(&loaded);
    let mut rep = Report::new();
    // The monitor is in the room for the cut: it ingests and answers about key 1, so it records the store
    // revision before retention moves it. Key 7 stays untouched.
    let other = mon.decide(&loaded, &store, "r", &attest_event(1), BUDGET, &mut rep);
    assert_ne!(class(&other), Class::Uncert, "panic-ok: the foreign key's own claim must be answered (key 1 has three feeds, so `require (own | own)` denies it): {}", refusal_words(&other));

    store.truncate_front(1);
    let first = mon.decide(&loaded, &store, "r", &attest_event(7), BUDGET, &mut rep);
    let words = refusal_words(&first);
    println!("G-keyed-attest bound-after-the-cut: {} | store first_pos {} dropped {}", words, store.first_pos(), store.dropped());
    assert_eq!(
        class(&first),
        Class::Uncert,
        "a key first touched after the cut certified a whole-word claim from a carrier whose walk began at the \
         retained floor ({words})"
    );
    assert!(
        words.contains("per-key attestation"),
        "this refusal does not name the attestation it is missing: {words}"
    );
    // Which state is named is the engine's answer, and both honest shapes are accepted, with the reason
    // recorded here: a key first bound **after** the cut either has a carrier whose walk began at the retained
    // floor (`coverage edges`, note carrying `considered [floor, newest]`), or the cut retired the carrier and
    // the fresh binding has not walked this key at all, so its interval is **empty** — a carrier that has
    // considered nothing cannot attest any of this key's history, which is the stronger form of the same
    // refusal.
    assert!(
        words.contains("coverage edges") || words.contains("empty coverage interval"),
        "the refusal does not say which attestation state it is in (coverage edges, or an empty interval): {words}"
    );
    if words.contains("coverage edges") {
        assert!(
            words.contains(&format!("considered [{}", store.first_pos())),
            "the refusal does not carry the carrier's own lower edge (expected `considered [{}]`): {words}",
            store.first_pos(),
        );
    }
    assert!(
        words.contains(&format!("dropped = {}", store.dropped())),
        "the refusal does not say what the store dropped: {words}"
    );
}

/// **Control (iii): a holed carrier attests a hole, not an intact history.**
///
/// A step-metered walk that runs out below the position its bind floor says was already routed leaves the
/// carrier's watermark (`covered_through`) behind that floor: the positions between are **neither folded nor
/// proved not to feed this key**. That is the state `PartitionTable::lv_holed` counts, and for an attestation
/// it is the worst of the three: the carrier can name a range and cannot vouch for any of it.
///
/// The first ask here is metered tight on a longer store, so the walk stops mid-history; the second ask (full
/// budget) is after a retention cut, where the attestation is what decides. Control:
/// `fault-keyed-attest-hole-blind` — dropping the hole test reports `Intact`, and the arm answers across the
/// cut from a word the carrier only partly saw.
#[test]
fn a_carrier_whose_walk_ran_out_below_its_bind_floor_attests_a_hole_not_an_intact_history() {
    use jtl0::store::Store;
    use jtl0::value::{Event, Value};
    let (pol, loaded, _base) = attest_fixture();
    // A longer store, key 7 fed at several positions: enough history that a tight meter stops the walk with
    // positions left unconsidered below the newest event.
    let mut store = Store::new(128);
    for i in 0..12 {
        let key = if i % 3 == 0 { 7 } else { 1 };
        store
            .append(&pol.schema, &Event::new(0, vec![Value::Int(key), Value::Bool(true)]))
            .expect("panic-ok: fixture append");
    }
    let mut mon = Monitor::new(&loaded);
    let mut rep = Report::new();
    // The ingest pass first: it routes every position, so the table's scan watermark (`scan_upto`) reaches the
    // newest event. A key bound after that gets a bind floor at the newest position — and a carrier whose walk
    // stops below it is holed: the positions between are neither folded nor proved not to feed this key.
    mon.commit(&loaded, &store, &mut rep);
    // Bind the key under a meter too small for the walk: the carrier comes back partial, and the bind floor
    // records how far the table had already routed.
    let tight = mon.decide(&loaded, &store, "r", &attest_event(7), 6, &mut rep);
    println!(
        "G-keyed-attest tight-meter bind: verdict {} | replay positions examined {} | {}",
        show(&tight),
        rep.replay_positions_examined,
        refusal_words(&tight),
    );
    store.truncate_front(2);
    let mut rep2 = Report::new();
    let after = mon.decide(&loaded, &store, "r", &attest_event(7), BUDGET, &mut rep2);
    let words = refusal_words(&after);
    println!(
        "G-keyed-attest holed carrier: first_pos {} dropped {} -> {} | positions examined by this ask {} | {}",
        store.first_pos(),
        store.dropped(),
        show(&after),
        rep2.replay_positions_examined,
        words,
    );
    assert_eq!(
        class(&after),
        Class::Uncert,
        "a dirty keyed slot certified a whole-word claim after a walk that stopped inside the key's own \
         history ({words})"
    );
    assert!(
        words.contains("per-key attestation"),
        "the refusal names no missing attestation: {words}"
    );
    assert!(
        words.contains("hole"),
        "the refusal does not name the hole (expected the carrier's watermark behind its bind floor): {words}"
    );
}

/// **The keyed reference has a key in scope, and reads it off the candidate.** A `key.<field>` atom is legal
/// only on a partitioned rule (`admit` refuses it otherwise, `RefusalKind::KeyRefScope`), and the unkeyed
/// reference answers such a rule by panicking rather than guessing a coordinate. The keyed leg resolves it —
/// from the **candidate's** coordinate, which is what the rule's key tuple is, not from each feeder's own
/// value for that field. `feeds` ⊂ `keys` is the shape that separates the two: the word is routed on `who`
/// alone, while `key.lim` reads the candidate's `lim`.
///
/// Same store, two candidates, opposite answers: that is only possible if the coordinate came from the
/// candidate, so this arm is the proof of the read rather than a restatement of it. The event's own `lim` is
/// `1`, so an implementation that read the event would answer `deny` for both candidates.
///
/// The refusal half is asserted too: ask the keyed leg about a rule with **no** `partition by` and it declines
/// (`ReferenceRefusal::NotPartitioned`) instead of inventing a word — the mirror of the unkeyed leg declining
/// to invent a coordinate.
#[test]
fn the_keyed_reference_reads_a_key_atom_off_the_candidate_not_off_the_event() {
    use jtl0::admit::Rule;
    use jtl0::guard::{g_cmp, g_field, g_key_field, CmpOp};
    use jtl0::oracle::ReferenceRefusal;
    use jtl0::pattern;
    use jtl0::store::Store;
    use jtl0::value::{Event, Schema, Sort, Value};

    let mut sch = Schema::new();
    sch.add_kind("E", &[("who", Sort::Int), ("lim", Sort::Int), ("amt", Sort::Int)]).expect("panic-ok: fixture kind");
    let mut pol = Policy::new(sch);
    pol.add_guard("over-key-lim", g_cmp(g_field("amt"), CmpOp::Ge, g_key_field("lim")));
    pol.rules.push(Rule {
        applies_to: Some(0),
        // `feeds` is a strict subset of `keys`: routing is by `who`, but the rule may still read `key.lim`.
        partition: Some(PartitionDecl { keys: vec!["who".to_string(), "lim".to_string()], feeds: vec!["who".to_string()] }),
        ..Rule::new("r", Mode::Forbid, pattern::past(1, 1, 0))
    });
    let out = load(&pol, &keyed_caps(), 64);
    assert!(out.accepted(), "panic-ok: fixture policy: {:?}", out.refusals);
    let loaded = out.loaded;
    let src_rule = pol.rules[0].clone();

    let mut store = Store::new(64);
    // A foreign key's event, far over any bound: it must never enter this key's word.
    store.append(&pol.schema, &Event::new(0, vec![Value::Int(9), Value::Int(0), Value::Int(999)])).expect("panic-ok: fixture append");
    // The asked key's newest own event: `amt` 150, and its own `lim` field is 1.
    store.append(&pol.schema, &Event::new(0, vec![Value::Int(7), Value::Int(1), Value::Int(150)])).expect("panic-ok: fixture append");

    let ask_all = |lim: i64| -> (String, String, jtl0::oracle::KeyedAnswer) {
        let cand = Event::new(0, vec![Value::Int(7), Value::Int(lim), Value::Int(0)]);
        let mut mon = Monitor::new(&loaded);
        let mut rep = Report::new();
        let warm = mon.decide(&loaded, &store, "r", &cand, BUDGET, &mut rep);
        let mut rep2 = Report::new();
        let mut c2 = cand.clone();
        let cold = jtl0::eval::decide(&loaded.rules[0], &loaded, &store, &mut c2, BUDGET, &mut rep2);
        let cls = |v: &Verdict| match v {
            Verdict::Allow => "allow",
            Verdict::Deny(_) => "deny",
            Verdict::Uncertified(_) => "uncert",
        };
        (cls(&warm).to_string(), cls(&cold).to_string(), oracle_decide_keyed(&pol, &src_rule, &store, &cand, BUDGET))
    };

    let (warm_lo, cold_lo, kref_lo) = ask_all(100);
    let (warm_hi, cold_hi, kref_hi) = ask_all(200);
    println!(
        "G-keyed-scope key.lim: candidate lim 100 -> engine {warm_lo}/{cold_lo}, keyed reference {:?} over {} \
         own events | candidate lim 200 -> engine {warm_hi}/{cold_hi}, keyed reference {:?} over {} own events \
         (the event's own lim is 1, so a read from the event would deny both)",
        kref_lo.verdict, kref_lo.own_events, kref_hi.verdict, kref_hi.own_events,
    );
    assert_eq!(kref_lo.verdict, Some(OracleVerdict::Deny), "the keyed reference missed `amt 150 >= key.lim 100` in this key's own word");
    assert_eq!(kref_hi.verdict, Some(OracleVerdict::Allow), "the keyed reference read `lim` from the event (1), not the candidate (200)");
    assert_eq!(warm_lo, "deny", "engine warm and the keyed reference disagree at candidate lim 100");
    assert_eq!(cold_lo, "deny", "engine one-shot and the keyed reference disagree at candidate lim 100");
    assert_eq!(warm_hi, "allow", "engine warm and the keyed reference disagree at candidate lim 200");
    assert_eq!(cold_hi, "allow", "engine one-shot and the keyed reference disagree at candidate lim 200");
    assert_eq!(kref_lo.own_events, 1, "the foreign key's event entered this key's word");
    assert_eq!(kref_hi.own_events, 1, "the foreign key's event entered this key's word");

    // The refusal half: no `partition by`, so the keyed leg has no word to build.
    let mut unkeyed_pol = pol.clone();
    unkeyed_pol.rules[0].partition = None;
    let declined = oracle_decide_keyed(&unkeyed_pol, &unkeyed_pol.rules[0], &store, &Event::new(0, vec![Value::Int(7), Value::Int(100), Value::Int(0)]), BUDGET);
    println!("G-keyed-scope unpartitioned rule asked of the keyed reference: verdict {:?} refused {:?}", declined.verdict, declined.refused);
    assert_eq!(declined.verdict, None, "the keyed reference answered a rule with no key");
    assert_eq!(declined.refused, Some(ReferenceRefusal::NotPartitioned), "and did not name why it declined");
}

/// **The keyed reference is metered (D2: metered iteration only).** Building a key's word walks the retained
/// store, and the naive walk is exactly the kind of unmetered loop D2 exists to keep out of the repo — even in
/// a `reference`-only module, because a gate that runs an unbounded walk is a gate that will be re-run until it
/// passes somewhere quieter. So every entry examined and every pattern / guard node visited charges one
/// `report::Steps` unit, and a run out of meter answers **no verdict** with
/// `ReferenceRefusal::MeterExhausted` rather than settling on a partial walk — which is the
/// `fault-budget-settles-partial` bug class, refused rather than mutated.
///
/// The two budgets below are chosen on either side of the walk the store implies: one stops the reference
/// while it is still building the word (`own_events` 0 reported, because it never finished counting the key's
/// own events), one lets it count the population and then stop mid-pattern. Both must refuse, and neither may
/// answer.
#[test]
fn the_keyed_reference_charges_its_walk_and_refuses_rather_than_answering_from_half_a_walk() {
    use jtl0::admit::Rule;
    use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
    use jtl0::oracle::ReferenceRefusal;
    use jtl0::pattern;
    use jtl0::store::Store;
    use jtl0::value::{Event, Schema, Sort, Value};

    let mut sch = Schema::new();
    sch.add_kind("E", &[("who", Sort::Int), ("ok", Sort::Bool)]).expect("panic-ok: fixture kind");
    let mut pol = Policy::new(sch);
    pol.add_guard("ok", g_cmp(g_field("ok"), CmpOp::Eq, g_lit(Value::Bool(true))));
    // `past[1..]` is open-ended: the walk covers the whole word, so the charge grows with the key's own
    // population and nothing else.
    pol.rules.push(Rule {
        applies_to: Some(0),
        partition: Some(PartitionDecl { keys: vec!["who".to_string()], feeds: Vec::new() }),
        ..Rule::new("r", Mode::Forbid, pattern::past_open(1, 0))
    });
    let out = load(&pol, &keyed_caps(), 64);
    assert!(out.accepted(), "panic-ok: fixture policy: {:?}", out.refusals);
    let src_rule = pol.rules[0].clone();

    let build = |own: usize, foreign: usize| -> Store {
        let mut s = Store::new(64);
        for _ in 0..foreign {
            s.append(&pol.schema, &Event::new(0, vec![Value::Int(9), Value::Bool(true)])).expect("panic-ok: fixture append");
        }
        for _ in 0..own {
            s.append(&pol.schema, &Event::new(0, vec![Value::Int(7), Value::Bool(false)])).expect("panic-ok: fixture append");
        }
        s
    };
    let cand = || Event::new(0, vec![Value::Int(7), Value::Bool(true)]);

    let big = build(8, 4);
    let small = build(2, 4);
    let answered = oracle_decide_keyed(&pol, &src_rule, &big, &cand(), BUDGET);
    let answered_small = oracle_decide_keyed(&pol, &src_rule, &small, &cand(), BUDGET);
    let mid = oracle_decide_keyed(&pol, &src_rule, &big, &cand(), 12);
    let tight = oracle_decide_keyed(&pol, &src_rule, &big, &cand(), 5);

    println!(
        "G-keyed-reference-metered: answered own=8 verdict {:?} steps={} | answered own=2 verdict {:?} steps={} \
         | budget 12 -> {:?} refused {:?} steps={} own={} | budget 5 -> {:?} refused {:?} steps={} own={}",
        answered.verdict, answered.steps, answered_small.verdict, answered_small.steps,
        mid.verdict, mid.refused, mid.steps, mid.own_events,
        tight.verdict, tight.refused, tight.steps, tight.own_events,
    );

    assert_eq!(answered.verdict, Some(OracleVerdict::Allow), "a full walk over a key with no satisfying own event stopped answering `allow`");
    assert_eq!(answered.own_events, 8, "the keyed word is not this key's own population");
    assert!(answered.steps >= 8, "the walk charged {} steps for a word of 8 own events plus 12 entries examined: the meter is not walking the store", answered.steps);
    assert!(answered.steps > answered_small.steps, "a key with 8 own events charged {} steps and one with 2 charged {}: the charge does not track the key's own population", answered.steps, answered_small.steps);
    for (budget, got) in [(12usize, &mid), (5, &tight)] {
        assert_eq!(got.verdict, None, "the keyed reference answered from an unfinished walk at budget {budget}");
        assert_eq!(got.refused, Some(ReferenceRefusal::MeterExhausted), "the refusal at budget {budget} did not name the meter");
        assert!(got.steps > 0, "a refusal that charged nothing is an unchecked path, not a metered one");
        assert!(got.steps <= budget + 1, "the reference overshot its budget by {} steps: charges are not per unit of work", got.steps - budget);
    }
    assert_eq!(tight.own_events, 0, "the walk that never finished building the word still reported a population it did not count");
}
