// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! G58 — **path equivalence for keyed temporal rules**: every answering path must give the same
//! verdict as the reference path, on every enumeration of a key's own event pattern, across tail
//! shapes and with the state directory armed and disarmed.
//!
//! Why this gate exists. Three reviews in a row found an answer-rate or correctness hole that only
//! a hand-written probe found, and the migration touches 44 `partitioned(` call sites. The
//! `zz_mono` and `zz_more` probes from those reviews are promoted here rather than left
//! in a scratchpad that does not survive a reboot.
//!
//! The shape of every arm: enumerate **every pattern of key 7's own events** (lengths 0.=7, each
//! interleaved with another key's event so every walk is sparse), ask each case several ways
//! resident with the posture off (the reference), resident with the posture on, and **over the key
//! cap** (other keys bound first, so the answer must come from a walk) — taking a warm answer and
//! cold answer each time, and compare. Two failure kinds are kept apart on purpose
//!
//! * **wrong verdict** — a path answers with a different definite class than the reference. Never
//!   allowed; this is the under-deny / over-deny class G22 / G54 / G56 exist for.
//! * **refusal** — a path answers `Uncertified` where the reference answered. Allowed only when there
//!   is genuinely no settling proof, so the arms that can prove a settling proof assert **zero**
//!   refusals rather than tolerating them.

use jtl0::admit::{load, Caps, Mode, Policy, Rule};
use jtl0::eval::{decide as cold_decide, Monitor, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, Value};

/// The tail shapes under test. The first two are witness-monotone (`past(lo,hi)` in `Forbid` mode
/// settles on `lo` witnesses, and on the newest `hi` own feeds); the rest are **not**, and are here
/// because the monotone family alone let the hole through and because a rule that cannot
/// settle early must still be answered by every path.
#[derive(Copy, Clone, Debug)]
enum Tail {
    Past(usize, usize),
    NotPast(usize, usize),
    Prev(usize),
    Since(usize, usize),
    CountAtLeast(usize),
}

impl Tail {
    fn name(&self) -> String {
        match self {
            Tail::Past(lo, hi) => format!("past({lo},{hi})"),
            Tail::NotPast(lo, hi) => format!("not(past({lo},{hi}))"),
            Tail::Prev(k) => format!("prev({k})"),
            Tail::Since(lo, hi) => format!("since({lo},{hi})"),
            Tail::CountAtLeast(k) => format!("count(hot>={k})"),
        }
    }
    /// Whether a `Forbid` rule with this tail can settle on a witness (used only to phrase failures,
    /// never to change what the arms assert).
    fn span(&self) -> usize {
        match self {
            Tail::Past(_, hi) | Tail::NotPast(_, hi) | Tail::Since(_, hi) => *hi,
            Tail::Prev(k) => k + 1,
            Tail::CountAtLeast(_) => 8,
        }
    }
}

fn schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind(
        "ev",
        &[("who", Sort::Int), ("where", Sort::Int), ("n", Sort::Int)],
    )
    .unwrap();
    s
}

fn policy_of(tail: Tail) -> Policy {
    let mut p = Policy::new(schema());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    let quiet = p.add_guard("quiet", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(0))));
    let pat = match tail {
        Tail::Past(lo, hi) => pattern::past(lo, hi, hot),
        Tail::NotPast(lo, hi) => pattern::not(pattern::past(lo, hi, hot)),
        Tail::Prev(k) => pattern::prev(k, hot),
        Tail::Since(lo, hi) => pattern::since(lo, hi, hot, quiet),
        Tail::CountAtLeast(k) => pattern::count(hot, pattern::CountCmp::Ge, k),
    };
    p.add_rule(
        Rule::new("r", Mode::Forbid, pat)
            .on_kind(0)
            .partitioned(&["who", "where"], &[]),
    );
    p
}

/// `dir_bytes` is the state-directory byte cap: `0` disarms the directory (the answer must come
/// the resident carrier or a walk), non-zero arms it (the answer may come from postings). The
/// review ran both; the hole lived on the walk side only.
fn caps_of(window: usize, dir_bytes: usize) -> Caps {
    Caps {
        key_state_window: window,
        max_key_state_bytes_per_rule: dir_bytes,
        ..Caps::default()
    }
}

fn ev(who: i64, n: i64) -> Event {
    Event::new(0, vec![Value::Int(who), Value::Int(0), Value::Int(n)])
}

fn cls(v: &Verdict) -> &'static str {
    match v {
        Verdict::Allow => "A",
        Verdict::Deny(_) => "D",
        Verdict::Uncertified(_) => "U",
    }
}

fn label(v: &Verdict) -> String {
    match v {
        Verdict::Uncertified(u) => format!("uncert({:?})", u.why),
        other => format!("{other:?}")
            .split('(')
            .next()
            .unwrap_or("?")
            .to_lowercase(),
    }
}

/// (path name, window posture, over the key cap?)
const PATHS: [(&str, usize, bool); 3] = [
    ("W0-resident", 0, false),
    ("W128-resident", 128, false),
    ("W128-over-cap", 128, true),
];
const TAILS: [Tail; 8] = [
    Tail::Past(1, 4),
    Tail::Past(2, 4),
    Tail::Past(1, 2),
    Tail::Past(3, 4),
    Tail::NotPast(1, 4),
    Tail::Prev(2),
    Tail::Since(1, 4),
    Tail::CountAtLeast(2),
];

/// One case. Key 7's own events are the bits of `pat` (oldest first, 1 = hot), each interleaved with
/// another key's event. `truncate` drops the oldest `t` store positions before the decision.
fn run_case(
    tail: Tail,
    len: usize,
    pat: u32,
    truncate: usize,
    dir_bytes: usize,
    paths: &[(&'static str, usize, bool)],
) -> Vec<(&'static str, String)> {
    let mut out = Vec::new();
    for &(name, window, over) in paths {
        let loaded_out = load(&policy_of(tail), &caps_of(window, dir_bytes), 4_096);
        assert!(
            loaded_out.accepted(),
            "{} {:?}: {:?}",
            tail.name(),
            tail.span(),
            loaded_out.refusals
        );
        let l = &loaded_out.loaded;
        let mut st = Store::new(4_096);
        for k in 100..120i64 {
            st.append(&schema(), &ev(k, 0)).unwrap();
        }
        for b in 0..len {
            st.append(&schema(), &ev(7, ((pat >> (len - 1 - b)) & 1) as i64))
                .unwrap();
            st.append(&schema(), &ev(200 + b as i64, 0)).unwrap();
        }
        let mut mon = Monitor::new(l);
        let mut rep = Report::new();
        mon.commit(l, &st, &mut rep);
        if truncate > 0 {
            st.truncate_front(truncate);
            mon.rebuild(l, &st, 4_000_000, &mut rep).ok();
            mon.commit(l, &st, &mut rep);
        }
        if over {
            for k in 100..120i64 {
                let _ = mon.decide(l, &st, "r", &ev(k, 0), 1_000_000, &mut rep);
            }
        }
        let warm = mon.decide(l, &st, "r", &ev(7, 0), 1_000_000, &mut rep);
        let cold = cold_decide(l.rule("r").unwrap(), l, &st, &ev(7, 0), 1_000_000, &mut rep);
        out.push((name, format!("{}{}", cls(&warm), cls(&cold))));
    }
    out
}

/// The reference is the count posture, resident: the shipped semantics, unchanged by the posture knob
/// (G57 arm 2 pins that). Every other path must answer the same, warm and cold, with the directory
/// disarmed and armed.
#[test]
fn every_answering_path_agrees_with_the_reference_on_every_own_event_pattern() {
    let mut cases = 0usize;
    let mut mismatches = 0usize;
    let mut refusals = 0usize;
    let mut wrong = Vec::new();
    for tail in TAILS {
        for len in 0..=7usize {
            for pat in 0..(1u32 << len) {
                for dir_bytes in [0usize, 196_608] {
                    let got = run_case(tail, len, pat, 0, dir_bytes, &PATHS);
                    cases += 1;
                    let reference = &got[0].1;
                    for (name, ans) in &got[1..] {
                        if ans == reference {
                            continue;
                        }
                        mismatches += 1;
                        for (slot, (ch, ref_ch)) in ans.chars().zip(reference.chars()).enumerate() {
                            if ch == ref_ch {
                                continue;
                            }
                            let dir = if dir_bytes == 0 { "dir-off" } else { "dir-on" };
                            let where_ = format!(
                                "{} {dir} {name}{}",
                                tail.name(),
                                ["warm", "cold"][slot]
                            );
                            if ch == 'U' {
                                refusals += 1;
                                wrong.push(format!("{where_} REFUSED (reference {ref_ch})"));
                            } else {
                                wrong.push(format!(
                                    "{where_} = {ch}, reference = {ref_ch}  ** WRONG VERDICT **"
                                ));
                            }
                        }
                    }
                }
            }
        }
    }
    println!("G58 mono: {cases} cases x 2 directory settings, {mismatches} mismatching cases, {refusals} slot refusals");
    let hard: Vec<&String> = wrong.iter().filter(|w| w.contains("WRONG VERDICT")).collect();
    assert!(
        hard.is_empty(),
        "G58 RED: {} paths gave a DIFFERENT DEFINITE VERDICT than the reference\n{}",
        hard.len(),
        hard.iter().map(|s| s.as_str()).take(12).collect::<Vec<_>>().join("\n")
    );
    assert_eq!(
        refusals, 0,
        "G58 RED: {refusals} slots refused where the reference answered definitely (no wrong \
         verdicts). An answer-rate hole is still a hole: it breaks warm == cold (G22), and it hits \
         precisely the long-lived keys that overflow the table in steady state.\n{}",
        wrong.iter().take(12).cloned().collect::<Vec<_>>().join("\n")
    );
}

/// A **settled** key must be answered, not refused, even when retention cut the window from under it.
/// Key 7 has four older own feeds, then fillers, then four newer ones; the cut drops the fillers
/// two of the older feeds, inside the window, so the key's newest four own feeds — the whole set
/// automaton's ring can hold — are retained. That is the quota proof, so refusing here means
/// proof the walk already produced was thrown away.
///
/// **All 16 suffix patterns are enumerated, on purpose.** The first version of this arm used one
/// suffix (`1,0,1,0`), which contains hot feeds, so the deny was settled by the *witness* proof
/// and the arm never reached the quota proof — it stayed green under the `quota_proved = false`
/// mutant, as the review demonstrated. The quiet suffixes are the ones that exercise
/// there is no witness, and the only proof available is "newest `hi` own feeds collected inside
/// window". Every path must also give the reference's verdict, not merely some verdict.
#[test]
fn a_settled_key_is_answered_even_when_the_cut_lands_inside_the_window() {
    for tail in [Tail::Past(1, 4), Tail::Past(2, 4)] {
        for suffix in 0..16u32 {
            let quiet = (0..4).map(|b| (suffix >> (3 - b)) & 1).collect::<Vec<_>>();
            let mut row = Vec::new();
            for dir_bytes in [0usize, 196_608] {
                for &(path_name, window, over) in &PATHS {
                    let loaded_out = load(&policy_of(tail), &caps_of(window, dir_bytes), 4_096);
                    assert!(loaded_out.accepted(), "{:?}", loaded_out.refusals);
                    let l = &loaded_out.loaded;
                    let mut st = Store::new(4_096);
                    // Four older own feeds (all hot: a below-floor witness the posture must not read),
                    // then fillers, then the four newer own feeds under test.
                    for _ in 0..4 {
                        st.append(&schema(), &ev(7, 1)).unwrap();
                    }
                    for k in 0..30i64 {
                        st.append(&schema(), &ev(300 + k, 0)).unwrap();
                    }
                    for (b, bit) in quiet.iter().enumerate() {
                        st.append(&schema(), &ev(7, *bit as i64)).unwrap();
                        st.append(&schema(), &ev(400 + b as i64, 0)).unwrap();
                    }
                    // The cut lands inside the older group: two of those feeds go, the newest four
                    // own feeds survive intact, and the window floor sits above the gone ones.
                    st.truncate_front(6);
                    let mut mon = Monitor::new(l);
                    let mut rep = Report::new();
                    mon.commit(l, &st, &mut rep);
                    if over {
                        for k in 100..120i64 {
                            let _ = mon.decide(l, &st, "r", &ev(k, 0), 1_000_000, &mut rep);
                        }
                    }
                    let warm = mon.decide(l, &st, "r", &ev(7, 0), 1_000_000, &mut rep);
                    let cold = cold_decide(l.rule("r").unwrap(), l, &st, &ev(7, 0), 1_000_000, &mut rep);
                    row.push((path_name, window, dir_bytes, cls(&warm).to_string(), cls(&cold).to_string()));
                }
            }
            let reference = (row[0].3.as_str(), row[0].4.as_str()); // W=0 resident, dir off
            for (path_name, window, dir_bytes, warm, cold) in &row {
                let dir = if *dir_bytes == 0 { "dir-off" } else { "dir-on" };
                println!(
                    "G58 settled-under-cut {} suffix={quiet:?} {dir} {path_name}: warm {warm} cold {cold}",
                    tail.name()
                );
                assert!(
                    warm != "U",
                    "G58 RED: {} suffix={quiet:?} {dir} {path_name} refused a key whose newest `hi` \
                     own feeds are all retained. With no hot feed in that suffix the ONLY proof is the \
                     quota proof, so refusing discards a proof the walk produced.",
                    tail.name()
                );
                assert!(cold != "U", "G58 RED: {} suffix={quiet:?} {dir} {path_name} cold refused the same key", tail.name());
                assert_eq!(
                    (warm.as_str(), cold.as_str()),
                    reference,
                    "G58 RED: {} suffix={quiet:?} {dir} {path_name} (W={window}) disagrees with the \
                     W=0 resident reference on a key the cut did not deprive of its newest `hi` feeds",
                    tail.name()
                );
            }
        }
    }
}

/// With retention inside the window the two postures legitimately differ on **refusals**, so this arm
/// asserts the part that must never bend: no path may give a definite verdict the reference path did
/// not give. Refusals are counted and printed, and the arm above is what pins which of them are wrong.
#[test]
fn truncation_never_produces_a_different_verdict_only_maybe_a_refusal() {
    let mut total = 0usize;
    let mut refused = 0usize;
    let mut wrong = Vec::new();
    for tail in TAILS {
        for len in 0..=6usize {
            for pat in 0..(1u32 << len) {
                for cut in [12usize, 24, 40] {
                    let got = run_case(tail, len, pat, cut, 196_608, &PATHS);
                    total += 1;
                    for (name, ans) in &got {
                        for (slot, ch) in ans.chars().enumerate() {
                            if ch == 'U' {
                                refused += 1;
                                continue;
                            }
                            let ref_ch = got[0].1.chars().nth(slot).unwrap();
                            if ref_ch != 'U' && ch != ref_ch {
                                wrong.push(format!(
                                    "{} len={len} pat={pat:0len$} cut={cut}: {name}{} = {ch}, reference = {ref_ch}",
                                    tail.name(),
                                    ["warm", "cold"][slot]
                                ));
                            }
                        }
                    }
                }
            }
        }
    }
    println!("G58 truncated: {total} cases, {refused} refusals across all paths and slots");
    assert!(
        wrong.is_empty(),
        "G58 RED: a truncated-window path gave a DEFINITE verdict the reference path did not give \
         (the under-deny G56 exists to prevent)\n{}",
        wrong.iter().take(12).cloned().collect::<Vec<_>>().join("\n")
    );
}

/// The quota proof leans on one semantic claim: the newest `hi` own feeds **inside the window** are
/// the set the automaton's ring holds, because the posture refuses to read anything older than
/// floor. Two consequences, and the arm pins both — together they are what makes the proof observable
/// rather than lucky.
///
/// * When the window holds at least `hi` of the key's own feeds, the newest `hi` the ring can hold are
///   exactly those, and both postures agree (`allow` here: the in-window feeds are quiet).
/// * When the window holds FEWER than `hi`, the two languages genuinely differ: the key also has hot
///   feeds below the floor, the count posture counts them (`deny`) and the window posture cannot read
///   them (`allow`). Nothing was truncated — the window is complete — so this is not a G56 refusal, it
///   is the boundary between the two languages, and it is the reason makes the extent mandatory
///   instead of keeping both readings alive. Warm and cold agree in every row.
#[test]
fn evidence_below_the_window_floor_is_not_evidence_under_the_posture() {
    // (quiet_in_window, want_window_posture, want_count_posture)
    for (quiet_in, want_windowed, want_count) in [(4usize, "allow", "allow"), (2, "allow", "deny")] {
        for window in [32usize, 0usize] {
            let out = load(&policy_of(Tail::Past(1, 4)), &caps_of(window, 196_608), 4_096);
            assert!(out.accepted(), "{:?}", out.refusals);
            let l = &out.loaded;
            let mut st = Store::new(4_096);
            // Key 7's hot feeds, deliberately at the very oldest positions.
            for _ in 0..4 {
                st.append(&schema(), &ev(7, 1)).unwrap();
            }
            // 75 other keys' events, so the hot feeds are far below a 32-position window floor.
            for k in 0..75i64 {
                st.append(&schema(), &ev(300 + k, 0)).unwrap();
            }
            // Key 7's quiet feeds, at the newest end: inside the window in both rows.
            for k in 0..quiet_in {
                st.append(&schema(), &ev(7, 0)).unwrap();
                st.append(&schema(), &ev(400 + k as i64, 0)).unwrap();
            }
            let newest = st.entries().last().unwrap().pos as i64;
            let mut mon = Monitor::new(l);
            let mut rep = Report::new();
            mon.commit(l, &st, &mut rep);
            for k in 100..120i64 {
                let _ = mon.decide(l, &st, "r", &ev(k, 0), 1_000_000, &mut rep);
            }
            let warm = mon.decide(l, &st, "r", &ev(7, 0), 1_000_000, &mut rep);
            let cold = cold_decide(l.rule("r").unwrap(), l, &st, &ev(7, 0), 1_000_000, &mut rep);
            let want = if window == 0 { want_count } else { want_windowed };
            println!(
                "G58 floor boundary: W={window} newest={newest} floor={} quiet_in_window={quiet_in} -> warm {} cold {}",
                (newest - window as i64 + 1).max(0),
                cls(&warm),
                cls(&cold)
            );
            assert_eq!(label(&warm), want, "warm, W={window}, {quiet_in} quiet feeds in the window");
            assert_eq!(label(&cold), want, "cold, W={window}, {quiet_in} quiet feeds in the window");
        }
    }
}

/// **A long stream with retention must match a model of the rule, not just agree with itself.**
/// Promoted from the review's `zz_stream` probe, with two changes that give it teeth.
///
/// (1) It **asserts**. The probe printed disagreements and always returned `Ok`, so it could never go
///     red; a diagnostic printer is not a net.
/// (2) It compares against an **independent model** of the rule, not against the other answering path.
///     That distinction matters more than it looks: the window check lives in `state::holds_at`, which
///     the resident (warm) and replay (cold) reads **share**, so a wrong window bound makes both wrong
///     the same way and no warm-vs-cold equivalence test can see it. Measured at this pin: dropping
///     tag check, using `>` instead of `>=`, and even disabling the resident answer path entirely
///     (`eval.rs` `resident_exact = false`, which costs 9.00 steps and 5,800 rebuild events per ask) all
///     leave every warm / cold equivalence check green. Only an absolute expectation catches them.
///
/// The model for a `Forbid` rule with tail `past(lo,hi)` over a window of `W` store positions: count
/// asked key's own feeds inside `[newest - W + 1, newest]` whose guard matches; deny iff that count lies
/// in `[lo, hi]`. An ask is **skipped** (counted, not asserted) when the model needs a feed the store no
/// longer retains, because there the designed answer is a refusal, and `G56` pins which one.
#[test]
fn a_long_stream_with_retention_matches_a_model_of_the_window_rule() {
    let mut seed: u64 = 0x9e37_79b9_7f4a_7c15;
    let mut rnd = move |n: u64| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed % n
    };
    let mut total = 0usize;
    let mut skipped = 0usize;
    let mut skipped_refused = 0usize;
    let mut skipped_answered = 0usize;
    let mut wrong = Vec::new();
    for tail in [Tail::Past(1, 4), Tail::Past(2, 4), Tail::Past(1, 2), Tail::Past(3, 4)] {
        let (lo, hi) = match tail {
            Tail::Past(lo, hi) => (lo, hi),
            _ => unreachable!(),
        };
        for w in [8usize, 32, 128] {
            for nkeys in [4i64, 24] {
                for dir_bytes in [0usize, 196_608] {
                    let out = load(&policy_of(tail), &caps_of(w, dir_bytes), 4_096);
                    assert!(out.accepted(), "{:?} {:?}", tail.name(), out.refusals);
                    let l = &out.loaded;
                    let mut st = Store::new(4_096);
                    let mut mon = Monitor::new(l);
                    let mut rep = Report::new();
                    // The model's own memory of every feed: (store position, hot?) per key.
                    let mut model: std::collections::BTreeMap<i64, Vec<(i64, bool)>> =
                        std::collections::BTreeMap::new();
                    for round in 0..600 {
                        let burst = 1 + rnd(4);
                        for _ in 0..burst {
                            let k = rnd(nkeys as u64) as i64;
                            let hot = rnd(3) == 0;
                            st.append(&schema(), &ev(k, hot as i64)).unwrap();
                            model.entry(k).or_default().push((st.entries().last().unwrap().pos as i64, hot));
                        }
                        if round % 97 == 96 {
                            // Alternate a small and a large cut: the small one keeps the window intact,
                            // the large one deletes evidence the model still expects, which is where G56's
                            // refusal is the right answer and the ask must be skipped rather than asserted.
                            st.truncate_front(if round % 194 == 96 { 400 } else { 40 });
                            mon.rebuild(l, &st, 100_000_000, &mut rep).ok();
                        }
                        mon.commit(l, &st, &mut rep);
                        let k = rnd(nkeys as u64 + 2) as i64; // includes two never-fed keys
                        let newest = st.entries().last().map(|e| e.pos as i64).unwrap_or(-1);
                        let oldest = st.entries().first().map(|e| e.pos as i64).unwrap_or(0);
                        let floor = newest - w as i64 + 1;
                        let feeds = model.get(&k).cloned().unwrap_or_default();
                        let in_window: Vec<(i64, bool)> =
                            feeds.iter().copied().filter(|f| f.0 >= floor).collect();
                        // In-window evidence the store no longer holds => refusal is the designed answer.
                        let gone_in_window = in_window.iter().any(|f| f.0 < oldest);
                        if gone_in_window {
                            // The model needs in-window evidence the store no longer retains. Asserting
                            // "the engine must refuse here" would be wrong: retained evidence can settle
                            // a verdict on its own. The two-sided form asserted below is the stronger one
                            // the review asked for: where the engine answers at all, the answer must match
                            // the FULL model - what actually happened in the window, including the feeds
                            // the store dropped. Comparing only against the retained evidence (an earlier
                            // version here) would accept an answer that is right about what the engine
                            // kept and wrong about the window. It costs nothing: at this pin 0 of
                            // answered asks disagree with the full model, so every definite answer in this
                            // region is a true answer about the window, not just about the residue.
                            skipped += 1;
                            let read_full: Vec<(i64, bool)> =
                                in_window.iter().rev().take(hi).rev().copied().collect();
                            let want_full = if read_full.iter().filter(|f| f.1).count() >= lo {
                                "D"
                            } else {
                                "A"
                            };
                            let kept: Vec<(i64, bool)> = in_window
                                .iter()
                                .copied()
                                .filter(|f| f.0 >= oldest)
                                .collect();
                            let retained: Vec<(i64, bool)> =
                                kept.iter().rev().take(hi).rev().copied().collect();
                            let rcnt = retained.iter().filter(|f| f.1).count();
                            let want_ret = if rcnt >= lo { "D" } else { "A" };
                            for (way, got) in [
                                ("warm", cls(&mon.decide(l, &st, "r", &ev(k, 0), 10_000_000, &mut rep))),
                                (
                                    "cold",
                                    cls(&cold_decide(l.rule("r").unwrap(), l, &st, &ev(k, 0), 10_000_000, &mut rep)),
                                ),
                            ] {
                                if got == "U" {
                                    skipped_refused += 1;
                                } else {
                                    skipped_answered += 1;
                                    if got != want_full {
                                        wrong.push(format!(
                                            "{} W={w} keys={nkeys} dir={} {way} round={round} key={k}: answered {got}, the FULL window model says {want_full}, while the retained evidence alone would support {want_ret} - the answer is right about the residue and wrong about the window ({} retained of {} read, {} hot)",
                                            tail.name(),
                                            dir_bytes,
                                            retained.len(),
                                            in_window.len().min(hi),
                                            rcnt,
                                        ));
                                    }
                                }
                            }
                        } else {
                            // `past(lo,hi)` under a window reads the key's newest `hi` own feeds
                            // **inside the window** and denies when at least `lo` of those match. `hi`
                            // is not an upper bound on the number of matches - a first attempt that
                            // treated it as one disagreed with the engine 7,910 times out of 57,600.
                            let read: Vec<(i64, bool)> = in_window
                                .iter()
                                .rev()
                                .take(hi)
                                .rev()
                                .copied()
                                .collect();
                            let cnt = read.iter().filter(|f| f.1).count();
                            let want = if cnt >= lo { "D" } else { "A" };
                            for (way, got) in [
                                ("warm", cls(&mon.decide(l, &st, "r", &ev(k, 0), 10_000_000, &mut rep))),
                                (
                                    "cold",
                                    cls(&cold_decide(l.rule("r").unwrap(), l, &st, &ev(k, 0), 10_000_000, &mut rep)),
                                ),
                            ] {
                                total += 1;
                                if got != "U" && got != want {
                                    wrong.push(format!(
                                        "{} W={w} keys={nkeys} dir={} {way} round={round} key={k}: got {got}, model says {want} ({} own feeds in window, of its newest {} read: {} hot, floor={floor})",
                                        tail.name(),
                                        dir_bytes,
                                        in_window.len(),
                                        read.len(),
                                        cnt,
                                    ));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    println!(
        "G58 stream model: {total} asks asserted, {skipped} asks over non-retained in-window evidence \
         ({skipped_refused} refused, {skipped_answered} answered, each matching the FULL window model)"
    );
    assert!(
        skipped_refused > 0 && skipped_answered > 0,
        "G58 RED: the retention arm produced {skipped_refused} refusals and {skipped_answered} \
         answers over non-retained in-window evidence - both branches must be reachable, or this arm is \
         not testing the G56 boundary at all"
    );
    assert!(
        wrong.is_empty(),
        "G58 RED: {} asks disagreed with a model of the rule on a 600-round stream with retention\n{}",
        wrong.len(),
        wrong.iter().take(8).cloned().collect::<Vec<_>>().join("\n")
    );
}

/// Diagnostic (ignored): the refusal class and note for the shape that the answer-rate hole
/// reproduced — a key with at least `hi` own events, no match, asked over the cap under the posture.
#[ignore]
#[test]
fn print_the_refusal_for_a_quota_overflowing_absent_witness_key() {
    let l = load(&policy_of(Tail::Past(1, 4)), &caps_of(128, 0), 4_096).loaded;
    let mut st = Store::new(4_096);
    for k in 100..120i64 {
        st.append(&schema(), &ev(k, 0)).unwrap();
    }
    for b in 0..5 {
        st.append(&schema(), &ev(7, if b == 0 { 1 } else { 0 })).unwrap();
        st.append(&schema(), &ev(200 + b as i64, 0)).unwrap();
    }
    let mut mon = Monitor::new(&l);
    let mut rep = Report::new();
    mon.commit(&l, &st, &mut rep);
    for k in 100..120i64 {
        let _ = mon.decide(&l, &st, "r", &ev(k, 0), 1_000_000, &mut rep);
    }
    match mon.decide(&l, &st, "r", &ev(7, 0), 1_000_000, &mut rep) {
        Verdict::Uncertified(u) => println!("WHY {:?} | {}", u.why, u.note.replace('\n', " ")),
        other => println!("ANSWERED {other}"),
    }
}
