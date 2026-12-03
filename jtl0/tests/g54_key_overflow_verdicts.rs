// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G54 — key overflow must yield verdicts, never `Uncertified`, and never a lie.**
//!
//! **DO NOT MODIFY.** This file is the acceptance contract for the key-overflow work; a
//! change that edits it to make itself pass is wrong. Amend it only deliberately, with the measured evidence written
//! into this header.
//!
//! Today (the shipped build, probed 2026-11-27) a partitioned rule with more distinct keys than
//! `Caps::max_keys_per_rule` refuses every decision about a non-resident key
//! `Uncertified(KeyCapExceeded)` (`eval.rs:1354`), while the cold arm (`eval::decide`, no cache)
//! answers the same question by replaying that key's history. This gate says the warm path must
//! answer such keys too — **from state, at a bounded, load-priced cost** — and pins four things
//!
//! 1. **Answered**: every asked key gets a definite verdict, matching the cold replay's class.
//! 2. **Not contradictory**: a key the engine never made state for may be refused, but a definite
//!    verdict may never contradict a cold replay of the retained store (the anti-eviction law,
//!    `partition.rs:51-60`).
//! 3. **Priced, not discovered**: whatever per-key state the fix keeps must sit inside a reserve
//!    the loader declared, so "unbounded keys" never becomes unbounded memory found at runtime.
//! 4. **Paid for on the forward path**: the answers must not come from cold replay or a store
//!    walk. An "answer rate" bought by replaying the store per decision fails this gate.
//!
//! Plus the retention half: a retention must not void a verdict that the retained
//! store alone already supports.
//!
//! Expected at the shipped build (run: `cargo test --release --test
//! g54_key_overflow_verdicts` → **2 passed, 4 failed**)
//! - `ephemeral_keys_get_verdicts_not_uncertainty` RED — 16 / 40 answered, 24
//!   `uncertified(KeyCapExceeded)`.
//! - `the_answers_are_not_bought_with_a_store_walk` RED — fixture sanity, 16 / 40 answered.
//! - `a_retention_does_not_void_a_verdict_the_retained_store_already_supports` RED — after
//!   `truncate_front(16)` **every** key 8.39 answers `uncertified(Truncated)` ("maintained
//!   state was invalidated by retention…; `Monitor::rebuild` must succeed"), even though both
//!   feeds of every one of those keys lie in the retained tail. This is the original bug, named.
//!   **Amended once**: the arm originally compared
//!   *fully rendered* denial across two stores with different position bases, which is
//!   unsatisfiable by any engine change (see `cls`). It now compares the verdict class plus
//!   `carrier state:` fragment. The arm's red-at-the shipped build reason is unchanged: 32 keys went
//!   `deny`/`uncertified(KeyCapExceeded)` → `uncertified(Truncated)`.
//! - `per_key_state_growth_is_priced_at_load_not_discovered_at_decide` RED — **amended after
//!   probing**: at the shipped build `Report::key_table_reserve_bytes == 0` for this (lazy-materialization)
//!   posture, so the original single assertion had a false premise. Restated as flatness-in-asks
//!   (green at the shipped build, teeth) plus "the loader must publish a non-zero reserve for the rule's
//!   per-key state and the held bytes must sit inside it" (red at the shipped build, the real contract).
//! - GREEN at the shipped build by design: `a_key_the_engine_has_no_state_for_is_refused_never_a_contradiction`,
//!   `overflow_never_mints_a_class_outside_the_declared_taxonomy`.

use jtl0::admit::{load, Caps, Mode, Policy, Rule};
use jtl0::eval::{decide, Monitor, UncertifiedWhy, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, Value};

/// **Amendment: the per-key state directory is now opt-in.**
/// `DEFAULT_MAX_KEY_STATE_BYTES_PER_RULE` was 196 608 and is **0** — arming one keyed rule costs
/// 153 996 B at the default horizon (re-priced the table's inline fields; earlier the figure was
/// 153 668 B — and `key_table_bytes` 3 216 B disarmed vs 151 108 B armed
/// on this fixture), which is more than `max_state_bytes_total` declares for a whole policy's carrier
/// state, so the default no longer spends it. Everything in this gate that needs an armed directory
/// buys it by name; the posture arms nothing else,
/// `the_byte_cap_disarms_the_directory_and_keeps_the_refusal_it_replaced` now pins the tightened
/// default as well.
/// Two eligible keyed rules on the same key tuple — the shape the **policy-wide** ceiling exists
/// for. The first rule's charge fits both ceilings; the second fits its own per-rule cap and is
/// refused only by the total. Load order decides, so the outcome is deterministic.
fn policy_two() -> Policy {
    let mut p = policy();
    let hot2 = p.add_guard("hot2", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("hot_key_b", Mode::Forbid, pattern::past(1, 4, hot2))
            .on_kind(0)
            .partitioned(&["who", "where"], &[]),
    );
    p
}

fn armed_caps() -> Caps {
    Caps {
        max_key_state_bytes_per_rule: 196_608,
        ..Caps::default()
    }
}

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

/// `hot` for every asked key, then a quiet probe event for the same key.
fn load_store(st: &mut Store, keys: std::ops::Range<i64>) {
    for k in keys {
        st.append(&schema(), &ev(k, 1)).expect("append"); // panic-ok: fixture store
        st.append(&schema(), &ev(k, 0)).expect("append");
    }
}

fn cls(v: &Verdict) -> String {
    match v {
        Verdict::Uncertified(u) => format!("uncertified({:?})", u.why),
        Verdict::Allow => "allow".to_string(),
        Verdict::Deny(_) => {
            // **Amendment (probe 2026-11-27).** The full rendering of a denial
            // carries `read point N` and `store epoch E (first retained F, K events)`, which differ
            // between a never-truncated store and a truncated one holding the same events: key 8
            // reads `read point 1 | store epoch 64 (first retained 0, 64 events)` against
            // `read point 17 | store epoch 81 (first retained 16, 64 events)`. Comparing those was
            // a false premise in this gate, not an engine defect. What must match is the verdict
            // class and the *carrier content* behind it — the `carrier state: …` fragment, which
            // says how many matches the window holds — so that is what is compared. Absolute
            // positions are pinned by G19 / G22 and the payload by G37 / G48; they are not this arm's
            // job.
            let s = format!("{v}");
            let frag = match (s.find("carrier state: "), s.find("; read point")) {
                (Some(a), Some(b)) if b > a => s[a + 15..b].to_string(),
                _ => "<no carrier fragment>".to_string(),
            };
            format!("deny | carrier {frag}")
        }
    }
}

// ---------------------------------------------------------------- 1. answered
#[test]
fn ephemeral_keys_get_verdicts_not_uncertainty() {
    // The default key cap: the regime is "keys arrive faster than any table can hold them". The
    // state directory is bought explicitly (made it opt-in) at the default horizon.
    let out = load(&policy(), &armed_caps(), 4_096);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    assert_eq!(
        l.rules[0].partition.as_ref().expect("partitioned").key_cap,
        16
    );

    const D: i64 = 40; // distinct keys, 40 > cap 16
    let mut st = Store::new(4_096);
    load_store(&mut st, 0..D);
    st.append(&schema(), &ev(1_000, 0)).expect("append"); // control key: never hot
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);

    let mut definite = 0usize;
    let mut mismatch = Vec::new();
    for k in 0..D {
        let warm = mon.decide(&l, &st, "hot_key", &ev(k, 0), 1_000_000, &mut rep);
        if warm.is_uncertified() {
            mismatch.push(format!("key {k}: warm refused ({})", cls(&warm)));
            continue;
        }
        definite += 1;
        let cold = decide(
            l.rule("hot_key").unwrap(),
            &l,
            &st,
            &ev(k, 0),
            1_000_000,
            &mut rep,
        );
        if !cold.is_deny() {
            mismatch.push(format!("key {k}: cold replay is {cold}, warm is {warm}"));
        }
    }
    assert_eq!(
        mismatch,
        Vec::<String>::new(),
        "G54 RED: {definite}/{D} keys answered; the rest disagree with the replay\n{}",
        mismatch.join("\n")
    );
    assert_eq!(
        definite, D as usize,
        "G54 RED: only {definite} of {D} ephemeral keys answered"
    );
    assert_eq!(
        rep.uncertified_key_cap, 0,
        "a key-cap refusal survives: {}",
        rep.uncertified_key_cap
    );

    // A key with no hot feed must be ALLOWed, not refused: absence is a verdict.
    let control = mon.decide(&l, &st, "hot_key", &ev(1_000, 0), 1_000_000, &mut rep);
    assert!(
        matches!(control, Verdict::Allow),
        "G54: absence of history answered as {control}"
    );
    println!(
        "G54 answered: {definite}/{D} definite, keys_live={}, key_table_bytes={}, key_state_bytes={}, \
         dir_probes={}, dir_inserts={}, decision_steps={}",
        mon.keys_live(),
        mon.key_table_bytes(),
        rep.key_state_bytes,
        rep.key_state_dir_probes,
        rep.key_state_dir_inserts,
        rep.decision_steps
    );
}

// ---------------------------------------------------------------- 7. the arming gate
#[test]
fn the_byte_cap_disarms_the_directory_and_keeps_the_refusal_it_replaced() {
    // **The ruling this arm exists to keep.** `Caps::max_key_state_bytes_per_rule` governs
    // **arming**, never admissibility. A rule whose directory charge exceeds the cap must (a) still
    // LOAD — a newly published ceiling may not revoke a policy that used to load, which is the same
    // law that makes `max_intern_entries` a published slow path instead of a refusal; (b) hold
    // **zero** directory bytes, so the ceiling is real memory policy and not a label; (c) answer
    // exactly what the shipped build answered — the resident keys and no others; and (d) say so at the point
    // the refusal. An earlier change made the over-cap charge a **load** refusal and reddened
    // 12 gate files / 15 arms (G28, G33, G34, G35, G36, G38, G39, G42, G43, G44, G50, G51); this arm
    // is the reason that shape cannot quietly come back.
    //
    // **The harder reading.** "answers exactly what the shipped build answered" is now the *disarmed*
    // law: arms an exact-scan fallback by default that answers the over-cap keys this arm's
    // disarmed directory refused (measured: 40 / 40 answered vs 16 / 40 with both tiers disarmed; 200 / 200
    // vs 16 / 200 at a 200-key fixture, `cold_replay_events = 0` throughout, fallback reserve 404 B per
    // keyed rule). Each posture below therefore pins `max_fallback_scan_bytes_per_rule: 0`, so what
    // this arm checks — the disarm holds zero directory bytes and keeps its refusal — is unchanged.
    // The armed-posture answer-rate law is gate G55.
    const D: i64 = 40;
    let wide = Caps {
        max_horizon: 65_536,
        max_key_state_bytes_per_rule: 196_608,
        max_fallback_scan_bytes_per_rule: 0,
        ..Caps::default()
    };
    let out = load(&policy(), &wide, 65_536);
    assert!(
        out.accepted(),
        "G54 RED: the directory's byte cap became a load refusal: {:?}",
        out.refusals
    );
    assert_eq!(
        out.report.key_state_rules, 0,
        "G54 RED: a rule whose charge exceeds the cap was armed anyway"
    );
    assert_eq!(
        out.report.key_state_disarmed_rules, 1,
        "G54 RED: the disarm is not published, so a caller cannot tell \
         `the cap left it unarmed' from `the rule was never eligible'"
    );
    assert_eq!(
        out.report.key_state_reserve_bytes, 0,
        "G54 RED: a disarmed rule declares {} B of reserve; it must pay nothing, and the published \
         number must be what was actually paid",
        out.report.key_state_reserve_bytes
    );
    let l = out.loaded;

    let mut st = Store::new(65_536);
    load_store(&mut st, 0..D);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    assert_eq!(
        rep.key_state_bytes, 0,
        "G54 RED: a disarmed rule holds {} B of state directory",
        rep.key_state_bytes
    );

    let mut answered = 0usize;
    let mut refused = 0usize;
    let mut disclosed = 0usize;
    for k in 0..D {
        let v = mon.decide(&l, &st, "hot_key", &ev(k, 0), 1_000_000, &mut rep);
        match v {
            Verdict::Deny(_) | Verdict::Allow => answered += 1,
            Verdict::Uncertified(u) => {
                assert_eq!(
                    u.why,
                    UncertifiedWhy::KeyCapExceeded,
                    "a disarmed rule must refuse with the class HEAD used, got {:?}: {}",
                    u.why,
                    u.note
                );
                refused += 1;
                // The refusal is honest only if it names the ceiling that left the rule unarmed.
                if u.note.contains("key_state_bytes_per_rule")
                    && u.note.contains("max_key_state_bytes_per_rule")
                    && !u.measured.is_empty()
                    && !u.cap.is_empty()
                {
                    disclosed += 1;
                }
            }
        }
    }
    assert_eq!(
        refused, 24,
        "G54 RED: a disarmed rule answered {answered} of {D} keys; HEAD answered 16 (the resident \
         table) and refused the other 24, and the disarm is supposed to be exactly that"
    );
    assert_eq!(
        answered, 16,
        "G54 RED: {answered} answered where HEAD answers 16 — the disarm must be byte-for-byte the \
         pre-directory behaviour, not a new answer rate in either direction"
    );
    assert_eq!(
        disclosed, 24,
        "G54 RED: only {disclosed} of {refused} refusals name the cap that left the directory \
         unarmed, so a caller reading the refusal cannot tell the two causes apart"
    );

    // The other side of the same line: arming a wide horizon is a **declared purchase**, and
    // published reserve is the price. Same policy, same corpus, one number raised.
    // ** a wide purchase clears both ceilings now — the per-rule one *and* the new
    // policy-wide one — which is the point of having the pair: one number bounds one rule, the other
    // bounds what a whole load may arm.
    let bought = Caps {
        max_horizon: 65_536,
        max_key_state_bytes_per_rule: 2_400_000,
        max_key_state_bytes_total: 2_400_000,
        max_fallback_scan_bytes_per_rule: 0,
        ..Caps::default()
    };
    let out2 = load(&policy(), &bought, 65_536);
    assert!(out2.accepted(), "{:?}", out2.refusals);
    assert_eq!(out2.report.key_state_rules, 1, "the raised cap must arm the rule");
    assert_eq!(out2.report.key_state_disarmed_rules, 0);
    assert!(
        out2.report.key_state_reserve_bytes > 2_000_000,
        "G54: a wide-horizon directory must publish its real price, got {}",
        out2.report.key_state_reserve_bytes
    );
    let l2 = out2.loaded;
    let mut rep2 = Report::new();
    let mut mon2 = Monitor::new(&l2);
    mon2.commit(&l2, &st, &mut rep2);
    let mut answered2 = 0usize;
    for k in 0..D {
        if !mon2
            .decide(&l2, &st, "hot_key", &ev(k, 0), 1_000_000, &mut rep2)
            .is_uncertified()
        {
            answered2 += 1;
        }
    }
    assert_eq!(
        answered2, D as usize,
        "G54 RED: a purchased wide-horizon directory answered only {answered2}/{D} keys"
    );
    // ---- pins: the tightened default, and the policy-wide ceiling. ----
    // The tightening itself, pinned: `Caps::default()` arms **no state directory**, so upgrading
    // this release costs the same *directory* bytes it cost before the change (G45 measures the inline
    // residue) and the directory remains a declared purchase.
    //
    //  amends what the default posture answers.** With the exact-scan fallback armed by default
    // (`Caps::max_fallback_scan_bytes_per_rule = 4 096`), the same policy answers **every** key. The
    // answer-rate pin below therefore runs both postures: a policy with *both* tiers disarmed must be
    // earlier exactly (16 of 40), and the shipped default must be all of them. If someone restores
    // generous directory default, or silently turns the fallback off, this arm goes red.
    let tight = load(
        &policy(),
        &Caps { max_fallback_scan_bytes_per_rule: 0, ..Caps::default() },
        4_096,
    );
    assert!(
        tight.accepted(),
        "G54 RED: the opt-in posture turned into a load refusal: {:?}",
        tight.refusals
    );
    assert_eq!(
        tight.report.key_state_rules, 0,
        "G54 RED: the default posture armed a state directory — the unwindowed posture is opt-in \
         (DEFAULT_MAX_KEY_STATE_BYTES_PER_RULE = 0)"
    );
    assert_eq!(tight.report.key_state_reserve_bytes, 0);
    assert_eq!(tight.report.key_state_disarmed_rules, 1, "an opt-out must be visible as a count");
    assert_eq!(tight.report.key_state_total_disarmed_rules, 0, "…and by the right cause");
    let lt = tight.loaded;
    let mut rept = Report::new();
    let mut mont = Monitor::new(&lt);
    mont.commit(&lt, &st, &mut rept);
    assert_eq!(rept.key_state_bytes, 0, "the opt-out posture must hold 0 directory bytes");
    let mut answered_t = 0usize;
    let mut opt_out_notes = 0usize;
    for k in 0..D {
        match mont.decide(&lt, &st, "hot_key", &ev(k, 0), 1_000_000, &mut rept) {
            Verdict::Deny(_) | Verdict::Allow => answered_t += 1,
            Verdict::Uncertified(u) => {
                if u.note.contains("max_key_state_bytes_per_rule = 0 B") {
                    opt_out_notes += 1;
                }
            }
        }
    }
    assert_eq!(
        answered_t, 16,
        "G54 RED: the fully-disarmed posture answered {answered_t}; with the directory off **and** the          fallback disarmed it must match the unarmed baseline exactly (16 of {D})"
    );
    // …and the posture the crate actually ships: same policy, same store, fallback armed.
    let shipped = load(&policy(), &Caps::default(), 4_096);
    assert!(shipped.accepted(), "{:?}", shipped.refusals);
    assert_eq!(shipped.report.key_state_rules, 0, "the shipped default must still arm no directory");
    assert_eq!(
        shipped.report.fallback_rules_armed, 1,
        "G54 RED: the shipped default disarmed the fallback tier — every over-cap key would be a          refusal again, which is the hole this change exists to close"
    );
    let ls = shipped.loaded;
    let mut reps = Report::new();
    let mut mons = Monitor::new(&ls);
    mons.commit(&ls, &st, &mut reps);
    let mut answered_s = 0usize;
    for k in 0..D {
        if !mons
            .decide(&ls, &st, "hot_key", &ev(k, 0), 1_000_000, &mut reps)
            .is_uncertified()
        {
            answered_s += 1;
        }
    }
    assert_eq!(
        answered_s, D as usize,
        "G54 RED: the shipped default answered {answered_s}/{D} — a caller who declares nothing must          still get a verdict for every key the retained store can support"
    );
    assert_eq!(
        opt_out_notes, 24,
        "G54 RED: only {opt_out_notes} of 24 refusals name the cap that left it unarmed (= 0, opt-in)"
    );

    // The policy-wide ceiling: this rule's own charge fits its per-rule ceiling, and the **total** is
    // what binds. It still loads (arming, never admissibility), it holds 0 bytes, and the refusal
    // names the ceiling that actually bound it — not the one it did not exceed.
    let bounded = Caps {
        max_key_state_bytes_per_rule: 196_608,
        max_key_state_bytes_total: 120_000,
        max_fallback_scan_bytes_per_rule: 0,
        ..Caps::default()
    };
    let out3 = load(&policy(), &bounded, 4_096);
    assert!(out3.accepted(), "{:?}", out3.refusals);
    assert_eq!(out3.report.key_state_rules, 0);
    assert_eq!(
        out3.report.key_state_total_disarmed_rules, 1,
        "G54 RED: a total-ceiling disarm is not counted separately from a per-rule one"
    );
    let l3 = out3.loaded;
    let mut rep3 = Report::new();
    let mut mon3 = Monitor::new(&l3);
    mon3.commit(&l3, &st, &mut rep3);
    // Drive every key: residency is whoever reaches a free slot first in the `Lazy` posture, so
    // single decide on a fresh monitor would just take one. The unarmed rule must answer the shipped
    // number and refuse the rest with the **total** ceiling named.
    let mut answered3 = 0usize;
    let mut total_notes = 0usize;
    for k in 0..D {
        match mon3.decide(&l3, &st, "hot_key", &ev(k, 0), 1_000_000, &mut rep3) {
            Verdict::Deny(_) | Verdict::Allow => answered3 += 1,
            Verdict::Uncertified(u) => {
                assert!(
                    u.note.contains("max_key_state_bytes_total"),
                    "the refusal must name the ceiling that bound it: {}",
                    u.note
                );
                assert!(
                    !u.note.contains("max_key_state_bytes_per_rule"),
                    "…and must not name the one this rule did not exceed: {}",
                    u.note
                );
                total_notes += 1;
            }
        }
    }
    assert_eq!(
        answered3, 16,
        "G54 RED: a total-ceiling disarm answered {answered3}; it must be HEAD's 16 of {D}"
    );
    assert_eq!(total_notes, 24);

    // The case the ceiling actually exists for: several keyed rules, where the one that crosses it
    // is not the first. It must not refuse at load, the winner keeps its answers, the loser keeps
    // the shipped, and the loser says which ceiling bound it.
    let pair = Caps {
        max_key_state_bytes_per_rule: 196_608,
        max_key_state_bytes_total: 200_000,
        max_fallback_scan_bytes_per_rule: 0,
        ..Caps::default()
    };
    let out4 = load(&policy_two(), &pair, 4_096);
    assert!(
        out4.accepted(),
        "G54 RED: the total ceiling turned into a load refusal: {:?}",
        out4.refusals
    );
    assert_eq!(
        out4.report.key_state_rules, 1,
        "G54: the first keyed rule (154 068 B) fits the 200 000 B total and must stay armed"
    );
    assert_eq!(out4.report.key_state_total_disarmed_rules, 1, "the second is bound by the total");
    // **Amendment.** This pinned reserve moved 154 036 → **154 068 B** (+32 B) for the
    // same reason a third time: the probe posture added four words to `PartitionTable` (`hash_seed`,
    // `max_probe_chain`, the insert-maintained `probe_chain_max`, and the chain refusal tally) and
    // they are priced inside `KEY_TABLE_BOOKKEEPING_BYTES` like every other field. One keyed table in
    // this arm, so the published reserve grows by exactly 4 words x 8 B = 32 B. Nothing else about the
    // arm moves: same directory arithmetic, same arming boundary, same verdicts.
    //
    // **Amendment.** This pinned reserve moved 153 996 → **154 036 B** (+40 B) because
    // the key-content ceilings added five words to `PartitionTable` (the per-key and per-table
    // ceilings, the widest coordinate charge ever bound, and the two content-refusal tallies) and
    // those words are priced inside `KEY_TABLE_BOOKKEEPING_BYTES`, exactly as tier F's inline fields
    // were. This arm has one keyed rule, so the published `key_state_reserve_bytes` grows by exactly
    // 5 words x 8 B = 40 B. The directory arithmetic in this arm is unchanged, and this is a
    // reserve/price literal, not a verdict: the verdicts this gate pins (`KeyCapExceeded`, the
    // directory answers, the cold-replay agreement) are bit-identical.
    //
    // **Amendment.** This pinned reserve moved 153 668 → **153 996 B** because
    //  scan tier's **inline** fields (`scan_scratch` slot, two reused `Vec` headers, two bounds,
    // seven counters, plus the six numbers in the rule's `PartitionPlan`) are now priced by `size_of`
    // inside `KEY_TABLE_BOOKKEEPING_BYTES`. G45 proved the old figure under-charged them: with
    // tier armed by default, a 17-rule grid cell's live heap sat 4 672 B above the published ledger
    // (~275 B / rule) while `fallback_scan_bytes` published 0 for the disarmed posture. The directory
    // arithmetic in this arm is unchanged; the *table* is 328 B bigger per rule and now says so.
    assert_eq!(
        out4.report.key_state_reserve_bytes, 154_068,
        "G54 RED: the published reserve is {} B, not what was actually armed (154 068 B)",
        out4.report.key_state_reserve_bytes
    );
    let l4 = out4.loaded;
    let mut rep4 = Report::new();
    let mut mon4 = Monitor::new(&l4);
    mon4.commit(&l4, &st, &mut rep4);
    let mut armed_answered = 0usize;
    let mut loser_answered = 0usize;
    let mut loser_total_notes = 0usize;
    for k in 0..D {
        if !mon4
            .decide(&l4, &st, "hot_key", &ev(k, 0), 1_000_000, &mut rep4)
            .is_uncertified()
        {
            armed_answered += 1;
        }
        match mon4.decide(&l4, &st, "hot_key_b", &ev(k, 0), 1_000_000, &mut rep4) {
            Verdict::Deny(_) | Verdict::Allow => loser_answered += 1,
            Verdict::Uncertified(u) => {
                if u.note.contains("max_key_state_bytes_total")
                    && !u.note.contains("max_key_state_bytes_per_rule")
                {
                    loser_total_notes += 1;
                }
            }
        }
    }
    assert_eq!(
        armed_answered,
        D as usize,
        "G54 RED: the rule that fits both ceilings answered only {armed_answered}/{D}"
    );
    assert_eq!(
        loser_answered, 16,
        "G54 RED: the rule the total left unarmed answered {loser_answered}; it must be HEAD's 16"
    );
    assert_eq!(
        loser_total_notes, 24,
        "G54 RED: only {loser_total_notes} of 24 refusals name the total that bound this rule"
    );

    println!(
        "G54 arming gate: charge over cap -> armed={} disarmed={} reserve={} held={} -> {}/{} answered (HEAD's number); \
         cap raised to 2_400_000 -> armed={} reserve={} held={} -> {}/{} answered; \
         default posture -> armed={} reserve={} held={} key_table_bytes={}; \
         total ceiling 120_000 -> total_disarmed={}; \
         two rules, total 200_000 -> armed={} total_disarmed={} reserve={} -> winner {}/{} loser {}/{}",
        out.report.key_state_rules,
        out.report.key_state_disarmed_rules,
        out.report.key_state_reserve_bytes,
        rep.key_state_bytes,
        answered,
        D,
        out2.report.key_state_rules,
        out2.report.key_state_reserve_bytes,
        rep2.key_state_bytes,
        answered2,
        D,
        tight.report.key_state_rules,
        tight.report.key_state_reserve_bytes,
        rept.key_state_bytes,
        mont.key_table_bytes(),
        out3.report.key_state_total_disarmed_rules,
        out4.report.key_state_rules,
        out4.report.key_state_total_disarmed_rules,
        out4.report.key_state_reserve_bytes,
        armed_answered,
        D,
        loser_answered,
        D,
    );
}

// ---------------------------------------------------------------- 2. teeth
#[test]
fn a_key_the_engine_has_no_state_for_is_refused_never_a_contradiction() {
    // GREEN at the shipped build and must stay green: the anti-eviction law. A definite verdict for a key
    // must never contradict a cold replay of the retained store. A fix that drops per-key state
    // and answers from what is left fails here, not in arm 1.
    let caps = Caps {
        max_keys_per_rule: 1,
        ..Caps::default()
    };
    let out = load(&policy(), &caps, 4_096);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let mut st = Store::new(64);
    load_store(&mut st, 0..3);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    for k in 0..3 {
        let warm = mon.decide(&l, &st, "hot_key", &ev(k, 0), 1_000_000, &mut rep);
        let cold = decide(
            l.rule("hot_key").unwrap(),
            &l,
            &st,
            &ev(k, 0),
            1_000_000,
            &mut rep,
        );
        match &warm {
            Verdict::Uncertified(u) => {
                assert_eq!(
                    u.why,
                    UncertifiedWhy::KeyCapExceeded,
                    "unexpected class: {warm}"
                );
                assert!(!u.note.is_empty() && !u.cap.is_empty(), "payload: {u:?}");
            }
            Verdict::Deny(_) => assert!(
                cold.is_deny(),
                "warm denies, replay does not: {warm} / {cold}"
            ),
            Verdict::Allow => assert!(
                matches!(cold, Verdict::Allow),
                "warm allows, replay does not: {warm} / {cold}"
            ),
        }
    }
}

// ---------------------------------------------------------------- 3. priced
#[test]
fn per_key_state_growth_is_priced_at_load_not_discovered_at_decide() {
    // Flatness-in-asks is GREEN at the shipped build (the residency table is `key_cap`-sized): it is the teeth
    // that stop the answer-rate fix from being an unbounded map discovered at runtime. The second
    // half is the contract: whatever per-key state the fix keeps must be **reserved where it is
    // knowable**. At the shipped build this posture publishes no reserve at all (probe: `key_table_reserve_bytes
    // == 0`), which is why it is RED and why it belongs here.
    let out = load(&policy(), &armed_caps(), 4_096);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;

    let held_at = |asks: i64| -> usize {
        let mut st = Store::new(4_096);
        load_store(&mut st, 0..asks);
        let mut rep = Report::new();
        let mut mon = Monitor::new(&l);
        mon.commit(&l, &st, &mut rep);
        for k in 0..asks {
            mon.decide(&l, &st, "hot_key", &ev(k, 0), 1_000_000, &mut rep);
        }
        mon.key_table_bytes()
    };
    let (small, big) = (held_at(40), held_at(200));
    assert_eq!(
        small, big,
        "G54: per-key state is {small} B at 40 asks and {big} B at 200 asks — memory grew with \n         asked cardinality, which is the O(cards) rule the queue forbids"
    );

    // **Amended.** `key_table_reserve_bytes` means the **eager residency**
    // ceiling and two green published gates pin it to 0 for a lazy load
    // `tests/g36_eager_first_touch.rs:460` and `tests/g37_eager_mode_bounds.rs:141`. Overloading it
    // would make those sentences lie, so the per-key state directory gets its OWN published number.
    let declared = out.report.key_state_reserve_bytes;
    assert!(
        declared > 0,
        "G54 RED: the loader publishes key_state_reserve_bytes = 0 for a rule that keeps per-key \n         state, so no declared number bounds what the table can hold (held = {big} B)"
    );
    assert!(
        big as u64 <= declared,
        "G54: per-key state grew to {big} B, past the load-declared reserve of {declared} B — \n         growth must be priced where it is knowable"
    );
    let rep = Report::new();
    assert_eq!(
        rep.key_table_bytes, 0,
        "a fresh Report must not carry a level"
    );
    println!(
        "G54 priced: 40 asks -> {small} B, 200 asks -> {big} B, declared directory reserve {declared} B"
    );
}

// ---------------------------------------------------------------- 4. forward path
#[test]
fn the_answers_are_not_bought_with_a_store_walk() {
    // RED with any fix that answers overflow keys by replaying the store: that is the cold path,
    // and the cold path's price is O(retained), which is what this work exists to remove.
    let out = load(&policy(), &armed_caps(), 4_096);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    const D: i64 = 40;
    let mut st = Store::new(4_096);
    load_store(&mut st, 0..D);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    // **Amended.** The commit pass walks the store by design — G17's published
    // identity is `commit_store_scans == events x rules` (`src/eval.rs:862`, `:878`,
    // `tests/g17_scaling.rs:13`) — so what must be zero is what the *decisions* add.
    let scans_after_commit = rep.commit_store_scans;
    let answered = (0..D)
        .filter(|k| {
            !mon.decide(&l, &st, "hot_key", &ev(*k, 0), 1_000_000, &mut rep)
                .is_uncertified()
        })
        .count();
    assert_eq!(
        answered, D as usize,
        "G54 RED (fixture sanity): {answered}/{D} answered"
    );
    assert_eq!(
        rep.cold_replay_events, 0,
        "answers came from cold replay: {}",
        rep.cold_replay_events
    );
    assert_eq!(
        rep.commit_store_scans,
        scans_after_commit,
        "G54: the {D} decisions added {} store scans — answers must come from state, not a walk",
        rep.commit_store_scans - scans_after_commit
    );
    println!(
        "G54 forward path: {answered} answers, 0 cold replays, decision_steps={}",
        rep.decision_steps
    );
}

// ---------------------------------------------------------------- 5. retention
#[test]
fn a_retention_does_not_void_a_verdict_the_retained_store_already_supports() {
    // The retention half. A keyed `past[1..4]` over a window-independent carrier (threshold ring, G38)
    // needs only that key's newest feeds. Today a retention resets the keyed table
    // (`eval.rs:781-791` + the reset in `partition.rs:2489`), so every carrier is re-built
    // then declared partial (`partial_carrier_keys`) even when the retained tail fully supports
    // the verdict. Reference: the same store with no retention at all.
    let out = load(&policy(), &armed_caps(), 4_096);
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;

    // (1) reference: keys 8.40 only, all inside the retained tail, no retention involved.
    let mut fresh = Store::new(4_096);
    load_store(&mut fresh, 8..40);
    let mut fmon = Monitor::new(&l);
    let mut frep = Report::new();
    fmon.commit(&l, &fresh, &mut frep);
    let reference: Vec<String> = (8..40)
        .map(|k| cls(&fmon.decide(&l, &fresh, "hot_key", &ev(k, 0), 1_000_000, &mut frep)))
        .collect();

    // (2) the same retained content reached by a retention instead.
    let mut st = Store::new(4_096);
    load_store(&mut st, 0..40);
    let mut mon = Monitor::new(&l);
    let mut rep = Report::new();
    mon.commit(&l, &st, &mut rep);
    st.truncate_front(16); // drops keys 0.7 entirely
    assert!(st.dropped() == 16);
    mon.commit(&l, &st, &mut rep);

    let after: Vec<String> = (8..40)
        .map(|k| cls(&mon.decide(&l, &st, "hot_key", &ev(k, 0), 1_000_000, &mut rep)))
        .collect();
    let diff: Vec<String> = (0..reference.len())
        .filter(|i| reference[*i] != after[*i])
        .map(|i| {
            format!(
                "key {}: no-retention {} / post-retention {}",
                8 + i,
                reference[i],
                after[i]
            )
        })
        .collect();
    assert_eq!(
        diff,
        Vec::<String>::new(),
        "G54 RED: a retention changed verdicts the retained store supports\n{}",
        diff.join("\n")
    );
    assert_eq!(
        rep.partial_carrier_keys, 0,
        "G54 RED: {} carriers left partial after a retention",
        rep.partial_carrier_keys
    );
    println!(
        "G54 retention: 32 keys agree with the no-retention reference, partial_carrier_keys={}, \n         partition_rebuilds={}, rebuild_events={}",
        rep.partial_carrier_keys, rep.partition_rebuilds, rep.rebuild_events
    );
}

// ---------------------------------------------------------------- 6. no silent class creep
#[test]
fn overflow_never_mints_a_class_outside_the_declared_taxonomy() {
    // GREEN at the shipped build. Any new refusal class the fix introduces must be added to the enum and
    // this arm; a fix that hides an overflow behind an existing-but-wrong class fails here.
    let out = load(
        &policy(),
        &Caps {
            max_keys_per_rule: 1,
            ..Caps::default()
        },
        4_096,
    );
    assert!(out.accepted(), "{:?}", out.refusals);
    let l = out.loaded;
    let mut st = Store::new(4_096);
    load_store(&mut st, 0..24);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    let mut seen: std::collections::BTreeSet<String> = Default::default();
    for k in 0..24 {
        for budget in [8usize, 4_096] {
            if let Verdict::Uncertified(u) =
                mon.decide(&l, &st, "hot_key", &ev(k, 0), budget, &mut rep)
            {
                seen.insert(format!("{:?}", u.why));
            }
        }
    }
    let allowed: std::collections::BTreeSet<String> =
        ["KeyCapExceeded", "RebuildIncomplete", "BudgetExhausted"]
            .iter()
            .map(|s| s.to_string())
            .collect();
    let illegal: Vec<&String> = seen.iter().filter(|s| !allowed.contains(*s)).collect();
    assert!(
        illegal.is_empty(),
        "undeclared uncertification classes: {illegal:?} (all seen: {seen:?})"
    );
    println!("G54 classes seen under overflow: {seen:?}");
}
