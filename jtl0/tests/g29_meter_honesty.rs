// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G29 — a refusal must charge the work it did.**
//!
//! The second defect in the same lines: before the fix the
//! keyed exhaustion path returned *before* `rep.decision_steps += steps.used`, so this slice
//! reproducer's first decision billed **0 steps for 67 event visits**. A caller reading
//! ledger could not see that refusals cost work, retries looked free, and our own rule — one
//! published counter per cost axis — was violated precisely on
//! refusal path.
//!
//! What the gate asserts, per refusal class, measured as a report delta around one call
//!
//! | refusal | must charge |
//! |---|---|
//! | keyed first touch out of budget (`BudgetExhausted`) | steps > 0, and at least one step per event visit it made |
//! | unpartitioned carrier out of budget (`BudgetExhausted`) | steps > 0, matching the replayed events |
//! | `Monitor::rebuild` out of budget | `commit_steps` > 0 (the same invisibility on the repair path) |
//! | `KeyCapExceeded`, `Truncated` (dirty), `ValueNotInterned` | the meter had started, so its steps are visible |
//! | `RuleNotLoaded` | 0, and that is correct: no meter was started, no work was done |
//!
//! The red control is `--features fault-uncounted-refusal`, which switches the refusal-path
//! charging back off; carries that transcript.

use jtl0::admit::{load, Caps, Mode, Policy, Rule};
use jtl0::eval::{Monitor, UncertifiedWhy, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, TextIntern, Value};

fn keyed_policy() -> Policy {
    let mut s = Schema::new();
    s.add_kind("ev", &[("who", Sort::Int), ("n", Sort::Int)]).expect("kind"); // panic-ok: fixture schema
    let mut p = Policy::new(s);
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("kh", Mode::Forbid, pattern::past(1, 8, hot))
            .on_kind(0)
            .partitioned(&["who"], &[]),
    );
    p
}

fn plain_policy() -> Policy {
    let mut s = Schema::new();
    s.add_kind("ev", &[("who", Sort::Int), ("n", Sort::Int)]).expect("kind"); // panic-ok: fixture schema
    let mut p = Policy::new(s);
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(Rule::new("ph", Mode::Forbid, pattern::past(1, 8, hot)).on_kind(0));
    p
}

fn ev(who: i64, n: i64) -> Event {
    Event::new(0, vec![Value::Int(who), Value::Int(n)])
}

fn fill(store: &mut Store, s: &Schema, n: usize) {
    for i in 0..n {
        store.append(s, &ev(1, (i % 3) as i64)).expect("append"); // panic-ok: fixture store, n < horizon
    }
}

/// The keyed exhaustion path: this slice reproducer's own failure mode, meter side.
#[test]
fn g29_a_keyed_budget_refusal_charges_the_steps_it_used() {
    let out = load(&keyed_policy(), &Caps::default(), 64);
    assert!(out.accepted(), "{:?}", out.refusals); // panic-ok: fixture policy
    let loaded = out.loaded;
    let s = loaded.schema.clone();
    let mut st = Store::new(64);
    fill(&mut st, &s, 40);

    let mut mon = Monitor::new(&loaded);
    let mut rep = Report::new();
    let before = rep.clone();
    //  re-arms the budget, and the arm stays a refusal.** Earlier a first touch replayed
    // the whole retained store, so 20 steps could not cover 40 events. A span-bounded build
    // now needs `build_depth` folds — `past[1..8]` needs 8, and that is the whole of its
    // lookback (gate G33 prices it) — so the budget that still cannot finish the build has
    // sit **below the declared span cost**, not below the store length. 5 < 8, and the refusal
    // is the same `BudgetExhausted` path was about: the steps it spent must be billed.
    const SPAN_FOLDS: usize = 8;
    const BUDGET: usize = 5;
    assert!(BUDGET < SPAN_FOLDS, "the budget must sit below the span cost, or the arm is vacuous");
    let v = mon.decide(&loaded, &st, "kh", &ev(1, 0), BUDGET, &mut rep);
    let steps = rep.decision_steps - before.decision_steps;
    let visits = rep.event_visits - before.event_visits;
    let scanned = rep.rebuild_events - before.rebuild_events;
    println!(
        "G29 keyed refusal: verdict={v} decision_steps={steps} event_visits={visits} \
         rebuild_events={scanned} budget_exhausted={} (span folds needed = {SPAN_FOLDS})",
        rep.budget_exhausted
    );
    assert!(v.is_uncertified(), "a {BUDGET}-step budget cannot fold the {SPAN_FOLDS} events this rule's span declares: {v}");
    // The assertion: the refusal is not free in the ledger.
    assert!(steps > 0, "G29 RED: a BudgetExhausted decision charged 0 steps for {visits} event visits");
    assert!(
        steps >= visits,
        "G29 RED: {steps} steps charged for {visits} event visits — visits without steps are \
         uncounted work (the meter charges at least one step per event it folds)"
    );
    assert!(visits > 0, "the arm must genuinely have done work, or the differential is vacuous");
    assert_eq!(rep.budget_exhausted, 1);
    // Charging stays inside the meter it was given (plus the one over-shooting charge).
    assert!(steps <= (BUDGET + 3) as u64, "the refusal charged {steps} steps against a budget of {BUDGET}");
}

/// The unpartitioned carrier path (the earlier own repair site inside `decide`), and the repair
/// path's `commit_steps`, which earlier were dropped on the floor by the same style of early
/// `return`.
#[test]
fn g29_an_unpartitioned_budget_refusal_charges_its_steps_and_its_repair_charges_too() {
    let out = load(&plain_policy(), &Caps::default(), 128);
    assert!(out.accepted(), "{:?}", out.refusals); // panic-ok: fixture policy
    let loaded = out.loaded;
    let s = loaded.schema.clone();
    let mut st = Store::new(128);
    fill(&mut st, &s, 80);

    // Fresh monitor: the carrier covers nothing, so the first decision must build it. The
    // build is span-bounded (8 folds for `past[1..8]`), so the truncating budget is
    // below the span cost rather than below the 80-event store — the same refusal, the same
    // billing claim, one honest re-arm.
    let mut mon = Monitor::new(&loaded);
    let mut rep = Report::new();
    let before = rep.clone();
    let v = mon.decide(&loaded, &st, "ph", &ev(1, 0), 5, &mut rep);
    let steps = rep.decision_steps - before.decision_steps;
    let visits = rep.event_visits - before.event_visits;
    let replayed = rep.cold_replay_events - before.cold_replay_events;
    println!(
        "G29 plain refusal: verdict={v} decision_steps={steps} event_visits={visits} \
         cold_replay_events={replayed}"
    );
    assert!(v.is_uncertified(), "a 5-step budget cannot fold the 8 events this rule's span declares: {v}");
    assert!(steps > 0, "G29 RED: the plain exhaustion path charged 0 for {visits} event visits");
    assert!(steps >= visits && visits > 0, "steps {steps} vs visits {visits}: uncounted work");
    assert!(replayed > 0, "the resume must be counted as a cold replay, not just charged");

    // `Monitor::rebuild` out of budget: the same invisibility on the repair path (swept
    // every metered loop with an early return, not only `decide`).
    let mut rep2 = Report::new();
    let b2 = rep2.commit_steps;
    // 1 step cannot finish a carrier that is still short of its 8 declared folds.
    let r = mon.rebuild(&loaded, &st, 1, &mut rep2);
    let charged = rep2.commit_steps - b2;
    println!(
        "G29 rebuild refusal: ok={} commit_steps={charged} commit_store_scans={}",
        r.is_ok(),
        rep2.commit_store_scans
    );
    assert!(r.is_err(), "1 step cannot finish a carrier short of its 8 declared folds");
    assert!(charged > 0, "G29 RED: a refused rebuild charged 0 commit_steps");
    if let Err(u) = r {
        assert_eq!(u.why, UncertifiedWhy::BudgetExhausted);
        assert!(u.measured.contains("covered_through"), "the repair payload names the watermark: {u:?}");
    }
}

/// The other refusal classes: each had already started its meter, so whatever it spent must
/// be visible; `RuleNotLoaded` is the counter-example that proves the gate is measuring
/// charges and not simply demanding non-zero numbers everywhere.
#[test]
fn g29_every_refusal_that_started_its_meter_charges_it_and_the_one_that_did_not_charges_nothing() {
    // (1) key cap: the table is full, the candidate's key is new.** run disarmed
    // (`max_key_state_bytes_per_rule = 0`), because this part's subject is the *refusal* and its
    // meter. An armed directory answers that key instead of refusing it (gate G54), and then there
    // is no refusal here to charge — a different question with a different gate.
    // **Amendment:** the same reasoning now also disarms the exact-scan fallback
    // (`max_fallback_scan_bytes_per_rule = 0`): armed — which is the shipped default — that third key
    // is ANSWERED from the retained store, so this arm would have no key-cap refusal to meter. The
    // metering of an *armed* scan refusal, including `BudgetExhausted` in place of the shipped
    // `KeyCapExceeded`, is gate G55's budget arm (measured: 24 scans refused on budget at a 40-key
    // fixture, probes charged, `uncertified_key_cap = 0`).
    let caps = Caps {
        max_keys_per_rule: 2,
        max_key_state_bytes_per_rule: 0,
        max_fallback_scan_bytes_per_rule: 0,
        ..Caps::default()
    };
    let out = load(&keyed_policy(), &caps, 64);
    assert!(out.accepted(), "{:?}", out.refusals); // panic-ok: fixture policy
    let loaded = out.loaded;
    let s = loaded.schema.clone();
    let mut st = Store::new(64);
    for who in [1i64, 2, 3] {
        st.append(&s, &ev(who, 1)).expect("append"); // panic-ok: fixture store
    }
    let mut mon = Monitor::new(&loaded);
    let mut rep = Report::new();
    mon.commit(&loaded, &st, &mut rep);
    // Bind the two slots with two decisions, then ask about a third key: the cap refusal is
    // the `over_cap` path reached after a bind, which the sweep had to charge too.
    let mut cap_refusals = 0usize;
    for who in [1i64, 2, 3] {
        let before = rep.clone();
        let v = mon.decide(&loaded, &st, "kh", &ev(who, 1), 64, &mut rep);
        let steps = rep.decision_steps - before.decision_steps;
        println!("G29 keyed decision who={who}: verdict={v} decision_steps={steps}");
        if matches!(&v, Verdict::Uncertified(u) if u.why == UncertifiedWhy::KeyCapExceeded) {
            cap_refusals += 1;
            assert!(steps > 0, "G29 RED: the key-cap refusal hid the steps it had already spent");
        }
    }
    assert_eq!(cap_refusals, 1, "one key over the cap must be refused, not evicted (G24)");
    assert_eq!(rep.uncertified_key_cap, 1);

    // (2) dirty after retention: the refusal is `Truncated`, and the step it charged before
    //     deciding to refuse is still a step. The store keeps enough history for the rule's
    //     span, so this is the dirty-slot path, not the store-level availability check (
    //     `store_with_trailing_edit` retention arm in gate G28 covers that one, where no
    //     meter has started yet and 0 is the honest number).
    let mut st_dirty = Store::new(64);
    fill(&mut st_dirty, &s, 40);
    let mut mon_dirty = Monitor::new(&loaded);
    let mut rep_d = Report::new();
    mon_dirty.commit(&loaded, &st_dirty, &mut rep_d);
    let warm = mon_dirty.decide(&loaded, &st_dirty, "kh", &ev(1, 1), 4_096, &mut rep_d);
    assert!(matches!(warm, Verdict::Deny(_)), "the covered carrier answers first: {warm}");
    st_dirty.truncate_front(20);
    let before = rep_d.clone();
    let v = mon_dirty.decide(&loaded, &st_dirty, "kh", &ev(1, 1), 4_096, &mut rep_d);
    let steps = rep_d.decision_steps - before.decision_steps;
    println!("G29 truncated refusal: verdict={v} decision_steps={steps}");
    assert!(matches!(&v, Verdict::Uncertified(u) if u.why == UncertifiedWhy::Truncated), "{v}");
    assert!(steps > 0, "G29 RED: the dirty-slot refusal hid its step");

    // (3) un-interned key coordinate: refused, meter already running.
    let mut s2 = Schema::new();
    s2.add_kind("ev", &[("who", Sort::Text), ("n", Sort::Int)]).expect("kind"); // panic-ok: fixture schema
    let mut p2 = Policy::new(s2.clone());
    let hot = p2.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p2.add_rule(
        Rule::new("kt", Mode::Forbid, pattern::past(1, 4, hot))
            .on_kind(0)
            .partitioned(&["who"], &[]),
    );
    // **One store, bound once.** This arm used to hand `mon2` a fresh `Store::new(32)` on
    // every call, which is the misuse the engine now refuses: a `Monitor`'s carriers are a cache of one
    // store's history, so the second call would come back `Uncertified(StoreIdentity)` and the arm would
    // be measuring the wrong refusal class. The store is empty here on purpose — the point is that the
    // `ValueNotInterned` refusal happens with the meter already running — so hoisting it changes nothing
    // about what is measured, and one extra arm (`fault_store_identity`) now pins that re-pointing a
    // monitor is a refusal rather than a silent alias.
    let st2 = Store::new(32);
    let tiny = Caps { max_intern_entries: 1, ..Caps::default() };
    let out2 = load(&p2, &tiny, 32);
    assert!(out2.accepted(), "{:?}", out2.refusals); // panic-ok: fixture policy
    let loaded2 = out2.loaded;
    let mut intern = TextIntern::with_caps(&tiny);
    let mut mon2 = Monitor::new(&loaded2);
    let mut rep2 = Report::new();
    // A resident key first (it takes the pool's single slot), so the next value bypasses.
    let resident_sym = intern.candidate("who-resident");
    assert!(matches!(resident_sym, Value::Text(_)), "the first value must be admitted: {resident_sym:?}");
    let resident = Event::new(0, vec![resident_sym, Value::Int(1)]);
    let v0 = mon2.decide(&loaded2, &st2, "kt", &resident, 64, &mut rep2);
    assert!(!v0.is_uncertified(), "the resident spelling must be answered: {v0}");
    let bypassed = intern.candidate("who-not-interned");
    assert!(
        matches!(bypassed, Value::UninternedText(_)),
        "the fixture must exercise the bypass path, got {bypassed:?}"
    );
    let before = rep2.clone();
    let v1 = mon2.decide(&loaded2, &st2, "kt", &Event::new(0, vec![bypassed, Value::Int(1)]), 64, &mut rep2);
    let steps = rep2.decision_steps - before.decision_steps;
    println!("G29 not-interned refusal: verdict={v1} decision_steps={steps}");
    assert!(matches!(&v1, Verdict::Uncertified(u) if u.why == UncertifiedWhy::ValueNotInterned), "{v1}");
    assert!(steps > 0, "G29 RED: the ValueNotInterned refusal hid its step");

    // (4) the honest zero: no meter, no work, no charge.
    let before = rep2.clone();
    let v2 = mon2.decide(&loaded2, &st2, "no_such_rule", &resident, 64, &mut rep2);
    let steps = rep2.decision_steps - before.decision_steps;
    println!("G29 rule-not-loaded refusal: verdict={v2} decision_steps={steps}");
    assert!(matches!(&v2, Verdict::Uncertified(u) if u.why == UncertifiedWhy::RuleNotLoaded), "{v2}");
    assert_eq!(steps, 0, "no meter was started, so the honest number is 0");
}
