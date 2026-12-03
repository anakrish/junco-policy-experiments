// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G55 — the exact-scan fallback tier: an over-cap key gets an answer, priced at load.**
//!
//! G54 owns the *state* half of the key-overflow law: an over-cap key is answered from
//! load-priced per-key representation (the residency table, or the state directory). This gate
//! owns the half G54's fourth arm used to forbid: **when no per-key state exists for a key at all,
//! the engine must recompute the answer from the retained store** — the cold arm's own algorithm,
//! metered into the warm path — rather than answer `Uncertified(KeyCapExceeded)`.
//!
//! The tier is `Caps::max_fallback_scan_bytes_per_rule` (**4 096 B, armed by default**; 0 turns it
//! off and gives the shipped build back). One scan carrier per **keyed rule**, not per key, charged at load
//! numbers the loader already has (`per_key_reserve` + the two reused tuple buffers + bookkeeping),
//! and bounded in **time** by a load-declared worst case (`2 × store_horizon`, or
//! `Caps::max_fallback_scan_steps_per_rule`). What this gate keeps honest
//!
//! The tiers run in cost order, and this fixture crosses all three: the residency table
//! materializes a carrier for the first `max_keys_per_rule` keys **it is asked about** (lazy
//! posture, so a key no one asks about never costs one), the directory answers what was
//! posted at commit (disarmed here), and **this gate's tier** recomputes the rest from the retained
//! store. Every arm therefore saturates residency first (`saturate`) before asserting that the scan
//! tier is what answered — otherwise the arm silently measures tier A.
//!
//! 1. **Answered** — with the shipped defaults, a key past `max_keys_per_rule` gets a verdict.
//! 2. **Not contradictory** — every fallback verdict equals the cold replay's class *and* its
//!    carrier fragment. The scan is exact, so an over-cap answer may never be a guess (G24's law).
//! 3. **Metered, and honest about the meter** — a budget too small for the walk refuses
//!    `BudgetExhausted`, **not** `KeyCapExceeded`: the key was not the problem, the budget was,
//!    the note prints the load-declared bound that would have been enough. Refusal work is billed
//!    and no verdict comes from a partial scan (G28's law).
//! 4. **Priced at load, never discovered at decide** — the held scan bytes equal the declared
//!    reserve and do not move with the number of asks; a rule the cap would not pay for is unarmed
//!    at load and says so in its refusal.
//! 5. **Not the cold arm** — the walk is counted in `fallback_scan_*`, and `cold_replay_events`
//!    stays 0: the answer is a store scan of the keyed fold, not a per-decision replay cache.
//! 6. **Closed taxonomy** — the tier mints no `UncertifiedWhy` outside the declared set, and
//!    disarmed posture is the shipped build exactly.
//!
//! Red at the shipped build (the posture this gate prices, probed on the build that added the fallback
//! tier — `cargo test --release --test g55_fallback_tier_verdicts`): with the directory disarmed
//! a 4 096-position store holding 200 distinct keys, the shipped build answers **16 / 200** (the resident keys)
//! refuses 184 with `KeyCapExceeded`; this tier answers **200 / 200** — 184 scans, 73 600 probes,
//! 73 600 folds, `cold_replay_events = 0`, reserve 228 B for the G54-fixture carrier, and a scan
//! bound of 8 192 steps published at load. With a per-decision budget of 40 the same posture answers
//! 16 and refuses 184 — now as `BudgetExhausted` with the bound in the note, which is the class the shipped build
//! got wrong.

use jtl0::admit::{load, Caps, Mode, Policy, Rule};
use jtl0::eval::{decide, Monitor, UncertifiedWhy, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, Value};

const D: i64 = 40; // distinct keys, 40 > Caps:max_keys_per_rule (16)

fn schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind(
        "ev",
        &[("who", Sort::Int), ("where", Sort::Int), ("n", Sort::Int)],
    )
    .expect("kind");
    s
}

fn policy() -> Policy {
    let mut p = Policy::new(schema());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("hot_key", Mode::Forbid, pattern::past(1, 4, hot))
            .on_kind(0)
            .partitioned(&["who", "where"], &[]),
    );
    p
}

fn ev(who: i64, n: i64) -> Event {
    Event::new(0, vec![Value::Int(who), Value::Int(0), Value::Int(n)])
}

/// One `hot` feed and one quiet feed per key: the shape where the answer is a fact about the key's
/// past, and the ask itself is not a match.
fn load_store(st: &mut Store, keys: std::ops::Range<i64>) {
    for k in keys {
        st.append(&schema(), &ev(k, 1)).expect("append"); // panic-ok: fixture store
        st.append(&schema(), &ev(k, 0)).expect("append");
    }
}

/// Fill the residency cap with the first `max_keys_per_rule` keys, so every ask after this point is
/// a key the table cannot materialize and the tier under test is the one answering.
fn saturate(l: &jtl0::admit::LoadedPolicy, st: &Store, mon: &mut Monitor, rep: &mut Report) {
    for k in 0..16 {
        mon.decide(l, st, "hot_key", &ev(k, 0), 1_000_000, rep);
    }
    assert_eq!(
        mon.keys_live(),
        16,
        "the fixture did not saturate the residency cap"
    ); // panic-ok: fixture precondition
}

/// Verdict class plus the `carrier state:` fragment — the same comparison G54's
/// amendment settled on: positions differ legitimately between stores, the carrier content does not.
fn cls(v: &Verdict) -> String {
    match v {
        Verdict::Uncertified(u) => format!("uncertified({:?})", u.why),
        Verdict::Allow => "allow".to_string(),
        Verdict::Deny(_) => {
            let s = format!("{v}");
            let frag = match (s.find("carrier state: "), s.find("; read point")) {
                (Some(a), Some(b)) if b > a => s[a + 15..b].to_string(),
                _ => "<no carrier fragment>".to_string(),
            };
            format!("deny[{frag}]")
        }
    }
}

/// The posture this gate is about: **no per-key state at all** (the shipped default leaves
///  directory unarmed), so every over-cap key is answered by the fallback tier or not at all.
fn shipped_defaults() -> Caps {
    Caps::default()
}

// ------------------------------------------------------------------ 1. the guarantee
#[test]
fn an_over_cap_key_answers_at_the_shipped_default() {
    let out = load(&policy(), &shipped_defaults(), 4_096);
    assert!(
        out.accepted(),
        "G55: the default posture refused: {:?}",
        out.refusals
    );
    assert_eq!(
        out.report.key_state_rules, 0,
        "the fixture must hold no state directory, or the tier under test is not the one answering"
    );
    assert_eq!(
        out.report.fallback_rules_armed, 1,
        "G55 RED: the shipped default disarmed the fallback tier — over-cap keys are refusals again"
    );
    assert!(
        out.report.fallback_scan_worst_case_steps > 0,
        "G55 RED: no load-declared scan bound, so the tier's cost is discoverable only at decide"
    );

    let l = out.loaded;
    let mut st = Store::new(4_096);
    load_store(&mut st, 0..D);
    st.append(&schema(), &ev(1_000, 0)).expect("append"); // control: never hot
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);

    let mut answered = 0usize;
    let mut refused = Vec::new();
    for k in 0..D {
        let v = mon.decide(&l, &st, "hot_key", &ev(k, 0), 1_000_000, &mut rep);
        if v.is_uncertified() {
            refused.push(format!("key {k}: {}", cls(&v)));
        } else {
            answered += 1;
        }
    }
    assert_eq!(
        refused,
        Vec::<String>::new(),
        "G55 RED: {answered}/{D} answered; the rest refused\n{}",
        refused.join("\n")
    );
    // The control key — no feed at all — must still be an ALLOW, not a scan failure: absence is
    // verdict, and the tier may not turn "I found nothing" into uncertainty.
    let control = mon.decide(&l, &st, "hot_key", &ev(1_000, 0), 1_000_000, &mut rep);
    assert!(
        matches!(control, Verdict::Allow),
        "G55: absence of history answered as {control}"
    );
    println!(
        "G55 answered {answered}/{D} (16 resident + {} by scan); scans={} probes={} folds={} \
         reserve={} B held={} bound={} steps={}",
        rep.fallback_answers,
        rep.fallback_scans,
        rep.fallback_scan_probes,
        rep.fallback_scan_folds,
        out.report.fallback_scan_reserve_bytes,
        mon.fallback_scan_bytes(),
        out.report.fallback_scan_worst_case_steps,
        rep.decision_steps,
    );
}

// ------------------------------------------------------- 2. exactness against the replay
#[test]
fn the_fallback_answer_matches_a_cold_replay_for_every_over_cap_key() {
    let out = load(&policy(), &shipped_defaults(), 4_096);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let mut st = Store::new(4_096);
    load_store(&mut st, 0..D);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    let rule = l.rule("hot_key").expect("rule");
    saturate(&l, &st, &mut mon, &mut rep);

    let mut mismatch = Vec::new();
    let mut scanned = 0usize;
    for k in 0..D {
        let warm = mon.decide(&l, &st, "hot_key", &ev(k, 0), 1_000_000, &mut rep);
        let cold = decide(rule, &l, &st, &ev(k, 0), 1_000_000, &mut rep);
        if cls(&warm) != cls(&cold) {
            mismatch.push(format!(
                "key {k}: warm {} vs cold {}",
                cls(&warm),
                cls(&cold)
            ));
        }
        if k >= 16 {
            scanned += 1;
        }
    }
    assert_eq!(
        mismatch,
        Vec::<String>::new(),
        "G55 RED: a fallback verdict disagrees with the replay of the same store\n{}",
        mismatch.join("\n")
    );
    assert_eq!(
        rep.fallback_answers, scanned as u64,
        "G55: {} scans answered, expected {scanned}",
        rep.fallback_answers
    );
    assert!(
        rep.fallback_answers as usize >= scanned,
        "G55 RED: only {} scans answered for {scanned} keys past the residency cap — the agreement \
         above was bought with resident state, not with the tier under test",
        rep.fallback_answers
    );
}

// ---------------------------------------------------------------- 3. the meter is honest
#[test]
fn a_budget_below_the_declared_scan_bound_refuses_budget_not_key_cap() {
    let out = load(&policy(), &shipped_defaults(), 4_096);
    assert!(out.accepted(), "{:?}", out.refusals);
    let bound = out.report.fallback_scan_worst_case_steps;
    let l = out.loaded;
    let mut st = Store::new(4_096);
    load_store(&mut st, 0..D);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);

    // A budget that answers a resident key (a handful of steps) but cannot pay for a scan.
    // 8 steps is enough to pay for a scan that stops at a witness near the newest position,
    // but nowhere near enough for one whose witness sits across the store — which is the point:
    // refusal class, not the split, is what this arm pins.
    let small = 8usize;
    let mut resident = 0usize;
    let mut notes = 0usize;
    let mut wrong_class = Vec::new();
    for k in 0..D {
        let v = mon.decide(&l, &st, "hot_key", &ev(k, 0), small, &mut rep);
        match &v {
            Verdict::Uncertified(u) if k >= 16 => {
                if u.why != UncertifiedWhy::BudgetExhausted {
                    wrong_class.push(format!("key {k}: {:?}", u.why));
                }
                if u.note.contains(&bound.to_string()) {
                    notes += 1;
                }
            }
            Verdict::Uncertified(u) => wrong_class.push(format!("resident key {k}: {:?}", u.why)),
            _ => resident += 1,
        }
    }
    assert_eq!(
        wrong_class,
        Vec::<String>::new(),
        "G55 RED: the refusal class is wrong\n{}",
        wrong_class.join("\n")
    );
    //  moved the SPLIT between these two groups: a scan that stops at a witness near the newest
    // position can pay for itself inside `small`, so which over-cap asks refuse is now a function
    // how far back that key's newest witness sits. The law this arm exists for did not move, and is
    // asserted below: an unpaid scan refuses **Budget**, never KeyCap, and prints the number
    // raise. Both halves must be non-empty or the arm proves nothing.
    assert!(
        resident > 0,
        "G55 RED: no resident ask answered at budget {small}, so the arm cannot tell a resident
         answer from a scanned one"
    );
    assert!(
        rep.fallback_refusals_budget > 0,
        "G55 RED: not one scan refused at budget {small} — the budget knob binds nothing"
    );
    assert_eq!(
        resident + rep.fallback_refusals_budget as usize,
        D as usize,
        "G55 RED: {resident} answered and {} refused on budget, of {D} asks — every ask must do one
         or the other",
        rep.fallback_refusals_budget
    );
    assert_eq!(
        rep.uncertified_key_cap, 0,
        "G55 RED: {} refusals still blame the key cap — the key was not the problem, the budget was",
        rep.uncertified_key_cap
    );
    assert_eq!(
        notes,
        rep.fallback_refusals_budget as usize,
        "G55 RED: only {notes}/{} refusals print the load-declared bound ({bound} steps) that \
         would have been enough; the operator cannot find the number to raise",
        rep.fallback_refusals_budget
    );
    assert!(
        rep.fallback_scan_probes > 0 && rep.decision_steps > 0,
        "G55 RED: a refused scan charged nothing (probes={} steps={}) — refusal work is billed, \
         and an unbilled refusal makes the budget a fiction",
        rep.fallback_scan_probes,
        rep.decision_steps,
    );
    println!(
        "G55 budget arm: bound={} steps, budget={}, resident={}/16, probes_charged={}, steps={}",
        bound, small, resident, rep.fallback_scan_probes, rep.decision_steps
    );
}

// --------------------------------------------------------- 4. disarming gives the shipped build back
#[test]
fn disarming_the_tier_restores_the_refusal_and_names_the_number() {
    let caps = Caps {
        max_fallback_scan_bytes_per_rule: 0,
        ..Caps::default()
    };
    let out = load(&policy(), &caps, 4_096);
    assert!(
        out.accepted(),
        "a disarmed tier must never be a load refusal: {:?}",
        out.refusals
    );
    assert_eq!(out.report.fallback_rules_armed, 0);
    assert_eq!(out.report.fallback_rules_disarmed, 1);
    assert_eq!(
        out.report.fallback_scan_reserve_bytes, 0,
        "a disarmed tier pays nothing"
    );
    assert!(
        out.report.fallback_scan_charge_refused > 0,
        "G55 RED: the load does not publish what the cap would have cost, so the refusal's number \
         cannot be checked against a ceiling"
    );

    let l = out.loaded;
    let mut st = Store::new(4_096);
    load_store(&mut st, 0..D);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    assert_eq!(
        mon.fallback_scan_bytes(),
        0,
        "a disarmed tier holds nothing"
    );

    let mut answered = 0usize;
    let mut named = 0usize;
    for k in 0..D {
        let v = mon.decide(&l, &st, "hot_key", &ev(k, 0), 1_000_000, &mut rep);
        match &v {
            Verdict::Uncertified(u) if k >= 16 => {
                assert_eq!(
                    u.why,
                    UncertifiedWhy::KeyCapExceeded,
                    "G55 RED: the disarmed posture minted {:?}",
                    u.why
                );
                if u.note.contains("max_fallback_scan_bytes_per_rule") {
                    named += 1;
                }
            }
            _ => answered += 1,
        }
    }
    assert_eq!(
        answered, 16,
        "G55 RED: the disarmed posture answered {answered}; HEAD answered 16 of {D}"
    );
    assert_eq!(
        named, 24,
        "G55 RED: only {named}/24 refusals name the ceiling that disarmed the tier"
    );
    for (what, n) in [
        ("fallback_scans", rep.fallback_scans),
        ("fallback_scan_probes", rep.fallback_scan_probes),
        ("fallback_answers", rep.fallback_answers),
    ] {
        assert_eq!(n, 0, "G55 RED: {what} = {n} with the tier disarmed");
    }
}

// --------------------------------------------------- 5. priced at load, flat under asks
#[test]
fn the_tier_is_priced_at_load_and_does_not_grow_with_asks() {
    let out = load(&policy(), &shipped_defaults(), 4_096);
    assert!(out.accepted(), "{:?}", out.refusals);
    let declared = out.report.fallback_scan_reserve_bytes;
    assert!(declared > 0, "G55 RED: an armed tier published no reserve");

    let l = out.loaded;
    let mut st = Store::new(4_096);
    load_store(&mut st, 0..D);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    let held_after_commit = mon.fallback_scan_bytes();
    assert_eq!(
        held_after_commit as u64, declared,
        "G55 RED: the armed tier holds {held_after_commit} B but the load declared {declared} B — \
         the cost was found at decide, not bought at load"
    );

    // 200 asks, 5× the key count: the carrier is per **rule**, so held bytes must not move.
    for round in 0..5 {
        for k in 0..D {
            mon.decide(&l, &st, "hot_key", &ev(k, 0), 1_000_000, &mut rep);
        }
        assert_eq!(
            mon.fallback_scan_bytes() as u64,
            declared,
            "G55 RED: held scan bytes grew on round {round} ({} B vs declared {declared} B)",
            mon.fallback_scan_bytes()
        );
    }
    println!(
        "G55 price arm: declared={declared} B held={} after 200 asks; keys_live={}",
        mon.fallback_scan_bytes(),
        mon.keys_live()
    );
}

// ---------------------------------------- 6. a refused scan leaves nothing to trust later
#[test]
fn a_refused_scan_leaves_no_state_a_later_answer_trusts() {
    let out = load(&policy(), &shipped_defaults(), 4_096);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let mut st = Store::new(4_096);
    load_store(&mut st, 0..D);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    let rule = l.rule("hot_key").expect("rule");
    saturate(&l, &st, &mut mon, &mut rep);
    let k = 30; // past the residency cap: answered only by the scan

    let first = mon.decide(&l, &st, "hot_key", &ev(k, 0), 8, &mut rep);
    assert!(
        matches!(&first, Verdict::Uncertified(u) if u.why == UncertifiedWhy::BudgetExhausted),
        "G55: the first ask was not a budget refusal: {first}"
    );
    // The same key, same store, paid budget: the second scan must reproduce the replay, not answer
    // from the partial fold the refused scan left behind. This is the G28 law, on the new tier.
    let second = mon.decide(&l, &st, "hot_key", &ev(k, 0), 1_000_000, &mut rep);
    let cold = decide(rule, &l, &st, &ev(k, 0), 1_000_000, &mut rep);
    assert_eq!(
        cls(&second),
        cls(&cold),
        "G55 RED: after a refused scan the next answer is {} but the replay says {}",
        cls(&second),
        cls(&cold)
    );
    assert_eq!(
        rep.fallback_answers, 1,
        "G55 RED: {} answers recorded, one of them from a scan that had been refused",
        rep.fallback_answers
    );
    assert_eq!(
        rep.fallback_refusals_budget, 1,
        "G55: the refused scan was not counted"
    );
}

// --------------------------------------------- 7. the carrier is not shared between keys
#[test]
fn two_over_cap_keys_interleave_without_sharing_a_carrier() {
    let out = load(&policy(), &shipped_defaults(), 4_096);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let mut st = Store::new(4_096);
    // Key 30 is hot twice, key 31 once: their carrier fragments differ, so a scan that answered one
    // key from the other's ring cannot hide.
    for _ in 0..2 {
        st.append(&schema(), &ev(30, 1)).expect("append"); // panic-ok: fixture store
    }
    st.append(&schema(), &ev(30, 0)).expect("append");
    st.append(&schema(), &ev(31, 1)).expect("append");
    st.append(&schema(), &ev(31, 0)).expect("append");
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    let rule = l.rule("hot_key").expect("rule");
    saturate(&l, &st, &mut mon, &mut rep);

    let mut mismatch = Vec::new();
    for round in 0..3 {
        for k in [30, 31] {
            let warm = mon.decide(&l, &st, "hot_key", &ev(k, 0), 1_000_000, &mut rep);
            let cold = decide(rule, &l, &st, &ev(k, 0), 1_000_000, &mut rep);
            if cls(&warm) != cls(&cold) {
                mismatch.push(format!(
                    "round {round} key {k}: warm {} vs cold {}",
                    cls(&warm),
                    cls(&cold)
                ));
            }
        }
    }
    assert_eq!(
        mismatch,
        Vec::<String>::new(),
        "G55 RED: interleaved over-cap keys disagree with the replay\n{}",
        mismatch.join("\n")
    );
    assert!(
        rep.fallback_answers >= 6,
        "G55 RED: only {} answers came from the tier; the comparison above is not testing interleaving",
        rep.fallback_answers
    );
}

// ----------------------------------------- 8. the walk is counted, and is not a cold replay
#[test]
fn the_walk_is_counted_and_is_not_a_cold_replay() {
    let out = load(&policy(), &shipped_defaults(), 4_096);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let mut st = Store::new(4_096);
    load_store(&mut st, 0..D);
    let retained = st.entries().len();
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    saturate(&l, &st, &mut mon, &mut rep);

    for k in 16..D {
        mon.decide(&l, &st, "hot_key", &ev(k, 0), 1_000_000, &mut rep);
    }
    assert_eq!(
        rep.fallback_scans, 24,
        "G55: {} scans for 24 over-cap asks",
        rep.fallback_scans
    );
    assert_eq!(rep.fallback_answers, 24);
    //  changed this law, so the arm changed with it. For a **witness-monotone** tail the walk may
    // stop at the newest witness (older evidence cannot unsettle a match), so the charge is
    // Θ(distance back to that witness), not Θ(retained). What did NOT move: every scan is metered,
    // and an ABSENCE verdict still owes the whole store. The control half below pins that half.
    assert!(
        rep.fallback_scan_probes >= 24,
        "G55 RED: {} probes over 24 scans — a scan that reads nothing is not a walk, it is a guess",
        rep.fallback_scan_probes
    );
    let absent_probes = rep.fallback_scan_probes;
    for k in 5_000i64..5_024i64 {
        mon.decide(&l, &st, "hot_key", &ev(k, 0), 1_000_000, &mut rep);
    }
    assert!(
        rep.fallback_scan_probes - absent_probes >= 24 * retained as u64,
        "G55 RED: {} probes to answer 24 keys the store never fed, of a {retained}-position store — \
         an ABSENCE verdict must read the whole retained store; only a proved witness may stop early",
        rep.fallback_scan_probes - absent_probes,
    );
    assert_eq!(
        rep.cold_replay_events, 0,
        "G55 RED: the answers came from cold replay ({}) — the tier must scan the keyed fold itself, \
         and the cold arm must not become the fallback",
        rep.cold_replay_events
    );
    assert_eq!(
        rep.fallback_refusals_short
            + rep.fallback_refusals_not_interned
            + rep.fallback_refusals_copy,
        0,
        "G55 RED: a scan refused on a fully retained store with an ample budget"
    );
    println!(
        "G55 walk arm: retained={retained}, scans=24, probes={}, folds={}",
        rep.fallback_scan_probes, rep.fallback_scan_folds
    );
}

// ------------------------------------------------------ 9. the taxonomy stays closed
#[test]
fn the_fallback_mints_no_class_outside_the_declared_taxonomy() {
    let seen = |v: &Verdict| match v {
        Verdict::Uncertified(u) => Some(u.why),
        _ => None,
    };
    let allowed = [
        UncertifiedWhy::KeyCapExceeded,
        UncertifiedWhy::BudgetExhausted,
        UncertifiedWhy::ValueNotInterned,
        UncertifiedWhy::ReplayArenaFull,
        UncertifiedWhy::Truncated,
        UncertifiedWhy::HorizonExceeded,
        UncertifiedWhy::RuleNotLoaded,
    ];
    for caps in [
        shipped_defaults(),
        Caps {
            max_fallback_scan_bytes_per_rule: 0,
            ..Caps::default()
        },
        Caps {
            max_fallback_scan_steps_per_rule: 1,
            ..Caps::default()
        },
        Caps {
            max_fallback_scan_bytes_total: 0,
            ..Caps::default()
        },
    ] {
        let out = load(&policy(), &caps, 4_096);
        assert!(out.accepted(), "{:?}", out.refusals);
        let l = out.loaded;
        let mut st = Store::new(4_096);
        load_store(&mut st, 0..D);
        let mut rep = Report::new();
        let mut mon = Monitor::new(&l);
        mon.commit(&l, &st, &mut rep);
        for k in 0..D {
            let v = mon.decide(&l, &st, "hot_key", &ev(k, 0), 1_000_000, &mut rep);
            if let Some(why) = seen(&v) {
                assert!(
                    allowed.contains(&why),
                    "G55 RED: posture {caps:?} minted {why:?} for key {k}"
                );
            }
        }
    }
}

// ------------------------------------- 10. the walk's cost is declared, and the ceiling binds
#[test]
fn the_walk_charges_at_most_the_load_declared_bound_and_a_tighter_bound_actually_binds() {
    // C7 of the adversarial round: tier F is entered per candidate, so a hostile stream of N
    // distinct over-cap keys costs N x (probes + folds). That is only lawful if the per-decision
    // worst case is a number the load published, and if a smaller declared number actually refuses
    // instead of quietly doing the work anyway. g12 and g33 do not cover this: they hold their own
    // properties, and a tier with new counters passes both.
    let horizon = 4_096usize;
    let out = load(&policy(), &shipped_defaults(), horizon);
    assert!(out.accepted(), "{:?}", out.refusals);
    assert_eq!(
        out.report.fallback_scan_worst_case_steps,
        2 * horizon as u64,
        "G55 RED: the published per-decision bound is not the structural one (2 x store_horizon), \
         so the load does not state the worst case a hostile stream can cost"
    );
    let bound = out.report.fallback_scan_worst_case_steps;

    // Hostile stream: 64 distinct keys, none of them resident (residency saturated first).
    let l = out.loaded;
    let mut st = Store::new(horizon);
    load_store(&mut st, 0..64);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    saturate(&l, &st, &mut mon, &mut rep);

    let mut worst = 0usize;
    let mut total = 0usize;
    let asks = 64 - 16;
    for k in 16..64 {
        let before = rep.decision_steps;
        let v = mon.decide(&l, &st, "hot_key", &ev(k, 0), 1_000_000, &mut rep);
        let used = (rep.decision_steps - before) as usize;
        assert!(
            !v.is_uncertified(),
            "G55: an ample budget still refused key {k}: {v}"
        );
        worst = worst.max(used);
        total += used;
    }
    assert!(
        worst as u64 <= bound,
        "G55 RED: one decision charged {worst} steps against a load-declared bound of {bound} — the \
         worst case the load published is not the worst case the engine spends"
    );
    assert!(
        total as u64 <= asks as u64 * bound,
        "G55 RED: a batch of {asks} hostile asks charged {total} steps, above asks x bound"
    );

    // The ceiling is a real knob: declare a smaller one and the same asks refuse on the meter, with
    // the refusal naming the number that binds. moved the number from 8 to 1 — 8 is enough for
    // scan that stops at a witness near the newest position, so it no longer proves the knob binds;
    // 1 is below the probe-plus-fold floor of any scan.
    let tight = Caps {
        max_fallback_scan_steps_per_rule: 1,
        ..Caps::default()
    };
    let out2 = load(&policy(), &tight, horizon);
    assert!(out2.accepted(), "{:?}", out2.refusals);
    assert_eq!(
        out2.report.fallback_scan_worst_case_steps, 1,
        "G55 RED: the declared step ceiling did not become the bound"
    );
    let l2 = out2.loaded;
    let mut rep2 = Report::new();
    let mut mon2 = Monitor::new(&l2);
    mon2.commit(&l2, &st, &mut rep2);
    saturate(&l2, &st, &mut mon2, &mut rep2);
    let mut refused = 0usize;
    let mut named = 0usize;
    for k in 16..64 {
        let v = mon2.decide(&l2, &st, "hot_key", &ev(k, 0), 1_000_000, &mut rep2);
        if let jtl0::eval::Verdict::Uncertified(u) = &v {
            refused += 1;
            if u.note.contains("1 steps") {
                named += 1;
            }
        }
    }
    assert_eq!(
        refused, asks,
        "G55 RED: with the ceiling declared at 8 steps, {refused}/{asks} over-cap asks were not \
         refused — the declared number did not bind"
    );
    assert_eq!(
        named, asks,
        "G55 RED: only {named}/{asks} refusals name the 8-step bound that caused them"
    );
    println!(
        "G55 ceiling arm: bound={bound}, worst ask={worst}, batch={total} over {asks} asks; \
         declared 8 -> {refused} refused, {named} naming the bound"
    );
}
