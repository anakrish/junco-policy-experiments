// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Gate: the text a **key** carries is bounded, priced in the unit the key table holds it in, and
//! the policy-wide key population has a ceiling of its own.
//!
//! **The defect this owns.** The key-cap family bounded the *count* of keys
//! (`Caps::max_keys_per_rule`), the *tuple blocks* they hold (`Caps::max_route_copy_bytes`:
//! `arity × size_of::<Value>()` per tuple) and the *carrier state* per key
//! (`Caps::max_state_bytes_per_rule`) — and priced no text at all. A bound key whose coordinate is an
//! `Entity` or `UninternedText` retains that string inside the key table, so a table sitting exactly
//! at its declared key cap held `keys × (arity × 32 B + text)` while being charged `keys × arity ×
//! 32 B`, a ratio unbounded in the coordinate length. The adversarial shape: 64 keyed rules × 4 096 keys
//! of 4 KiB coordinates = **262 144 keys, 1 073 741 824 B retained**, every gate green.
//!
//! The second half of the same finding: `Caps::max_key_table_bytes` was **published and never
//! enforced**. The load printed it beside the measured `key_table_bytes`, and
//! `Report::key_table_bytes_over_ceiling` counted every publish where a table was *already* over it —
//! so the excess was a number, never a refusal. Measured here before the fix (and the reason the
//! shipped default is a real ceiling now): a policy that charged `key_table_reserve_bytes = 19 538 808
//! B` under a `max_key_table_bytes = 1 048 576 B` ceiling bound **13 797 of its 65 536 keys**,
//! published `keys_over_cap = 51 739`, and turned 32 definite denials into nothing.
//!
//! Three claims, each with an arm that can fail:
//!
//! 1. **the per-key ceiling bites at the bind funnel** (`Caps::max_key_bytes`, in
//!    `partition::coordinate_charge_bytes` — the coordinate's retained content plus the 16 B key
//!    header, i.e. the unit `key_table_bytes` charges). A key over it is never bound, and the
//!    decision about it is the over-cap refusal the count cap already gives, with the note naming the
//!    ceiling and **this key's** charge — not the count alone.
//! 2. **the per-table ceiling refuses instead of observing** (`Caps::max_key_table_bytes`), so the
//!    table is never measured over its ceiling: the after-the-fact counter
//!    `key_table_bytes_over_ceiling` stays at zero *because the excess never happens*, and
//!    `keys_over_key_table_bytes` counts the binds that were declined instead.
//! 3. **the policy-wide population is charged at load**: `Caps::max_keys_total` and
//!    `Caps::max_key_bytes_total` are compared to the sum over the keyed rules this load compiled
//!    (`keys_total_predicted`, `key_bytes_total_predicted`, `keyed_rules` — published on every
//!    accepted load), and a keyed rule whose reachable key population priced by the loader's own
//!    eager key-table arithmetic exceeds its per-table ceiling is refused at load
//!    (`KeyTableCeilingIncoherent`) rather than allowed to discover the contradiction mid-run.
//!
//! Two mutation controls:
//!
//! * `fault-uncapped-key-content` — both bind-time key-content ceilings stop being enforced: a key's
//!   text is priced as one slot again and `max_key_table_bytes` is observation only. Red on the three
//!   arms that name a refusal (1, 2, 4 of the list below).
//! * `fault-key-table-coherence-unchecked` — the loader stops comparing a keyed rule's reachable key
//!   population against `Caps::max_key_table_bytes`. Red on the coherence arm, which is exactly the
//!   shape that was measured: the policy loads, and the runtime discovers the bound at key 13 798.
//!
//! Run: `cargo test --release --test fault_key_content_uncapped`
//! Red demo: `cargo test --release --features fault-uncapped-key-content --test fault_key_content_uncapped`
//! and `cargo test --release --features fault-key-table-coherence-unchecked --test fault_key_content_uncapped`.

use jtl0::admit::{load, Caps, KeyMaterialization, Mode, Policy, RefusalKind, Rule};
use jtl0::eval::{Monitor, UncertifiedWhy, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, Value};

/// The coordinate every key here carries: an `Entity` keeps its string inside the key table, which
/// is the value form the defect was about. 1 000 B of payload = **1 024 B** of coordinate charge
/// (`len + 8` retained, `+ 16` for the `Key` header — `partition::coordinate_charge_bytes`).
const WIDE_PAYLOAD: usize = 1_000;
const WIDE_CHARGE: usize = WIDE_PAYLOAD + 8 + 16;

/// The per-key ceiling the tight arms declare: a 4 KiB budget admits a 1 000 B coordinate (1 024 B)
/// and refuses nothing; 128 B refuses that same key. Both numbers are the *charge*, not the payload.
const TIGHT_KEY_BYTES: usize = 128;
const ROOMY_KEY_BYTES: usize = 4_096;

/// The count posture (`past(1, window)` with no `within(T)`), so a candidate event needs no clock:
/// these arms are about which keys are resident, not about time bases.
fn schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind("ev", &[("who", Sort::Entity), ("flag", Sort::Int)])
        .expect("panic-ok: fixture kinds are legal");
    s
}

/// A distinct key whose coordinate payload is exactly `WIDE_PAYLOAD` bytes long, so its coordinate
/// charge is exactly `WIDE_CHARGE`.
fn wide_key(name: &str) -> String {
    let mut k = String::from(name);
    k.push_str(&"x".repeat(WIDE_PAYLOAD - name.len()));
    k
}

fn ev(who: &str, flag: i64) -> Event {
    Event::new(
        0,
        vec![Value::Entity(who.to_string()), Value::Int(flag)],
    )
}

/// One keyed `past(1, window)` rule with `within(window)`, so an answer about a key is a question the
/// engine either answers or refuses, and a refusal is visible as a verdict.
fn keyed_policy(window: usize) -> Policy {
    let mut p = Policy::new(schema());
    let hot = p.add_guard("hot", g_cmp(g_field("flag"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("wide_hot", Mode::Forbid, pattern::past(1, window, hot))
            .on_kind(0)
            .partitioned(&["who"], &[]),
    );
    p
}

/// `n` keyed rules, identical shape, for the policy-total arms.
fn keyed_fanout(rules: usize, window: usize) -> Policy {
    let mut p = Policy::new(schema());
    for i in 0..rules {
        let hot = p.add_guard(&format!("hot{i}"), g_cmp(g_field("flag"), CmpOp::Eq, g_lit(Value::Int(1))));
        p.add_rule(
            Rule::new(&format!("wide_hot{i}"), Mode::Forbid, pattern::past(1, window, hot))
                .on_kind(0)
                .partitioned(&["who"], &[]),
        );
    }
    p
}

/// The posture every refusal arm here pins: **both per-key answer tiers disarmed**, so an
/// unbindable key reaches the over-cap refusal rather than the per-key directory (G54) or the exact
/// scan (G55). Those tiers are gated by their own gates; this one is about the ceiling.
fn caps(window: usize, rules: usize, key_cap: usize) -> Caps {
    Caps {
        max_window: window,
        max_rules: rules,
        max_keys_per_rule: key_cap,
        // Named, not inherited: this gate owns the key-content / key-total ceilings, and its refusal
        // ladders run caps up to 16 384 keys per rule. The per-event commit budget
        // (`Caps::max_commit_steps_per_event`, gate `tests/fault_feed_fanout`) is a different law;
        // left at its shipped default it would refuse these fixtures for the wrong reason and the
        // arms below would be grading the wrong refusal.
        max_commit_steps_per_event: usize::MAX,
        max_key_state_bytes_per_rule: 0,
        max_fallback_scan_bytes_per_rule: 0,
        max_state_bytes_per_rule: 1 << 20,
        max_state_bytes_total: 1 << 22,
        ..Caps::default()
    }
}

/// Feed a keyed store `pairs` of events, one per (key, flag), and commit them.
fn feed(mon: &mut Monitor, l: &jtl0::admit::LoadedPolicy, st: &mut Store, rep: &mut Report, pairs: &[(&str, i64)]) {
    let sch = schema();
    for (w, flag) in pairs {
        st.append(&sch, &ev(w, *flag)).expect("panic-ok: fixture append");
    }
    mon.commit(l, st, rep);
}

// ------------------------------------------------- 1. the per-key content ceiling ----

/// A key whose coordinates cost more than `max_key_bytes` never becomes resident, and the decision
/// about it says so with the number that bound it. Before this ceiling existed the same call bound
/// the key and charged it one slot: a 4 KiB coordinate cost 32 B on the ledger.
#[test]
fn a_key_past_the_per_key_ceiling_never_becomes_resident() {
    let window = 8usize;
    let mut c = caps(window, 1, 8);
    c.max_key_bytes = TIGHT_KEY_BYTES;
    let out = load(&keyed_policy(window), &c, 64);
    assert!(out.accepted(), "panic-ok: gate fixture loads: {:?}", out.refusals);
    let l = out.loaded;

    let mut st = Store::new(64);
    let mut mon = Monitor::new(&l);
    let mut rep = Report::new();
    feed(&mut mon, &l, &mut st, &mut rep, &[(&wide_key("wide"), 1)]);
    assert_eq!(mon.keys_live(), 0, "a key over the per-key ceiling must not be bound");

    let v = mon.decide(&l, &st, "wide_hot", &ev(&wide_key("wide"), 1), 64, &mut rep);
    let Verdict::Uncertified(u) = &v else {
        panic!("panic-ok: gate assertion — an unbindable key must be Uncertified, got {v}");
    };
    assert_eq!(u.why, UncertifiedWhy::KeyCapExceeded, "note: {} | measured: {}", u.note, u.measured);
    // The typed part: the refusal names the ceiling AND this key's own charge, computed by the same
    // function the ceiling was compared against. "MAX_KEYS_PER_RULE = 8" alone would be a lie here —
    // the count cap is not what bound it.
    assert!(u.note.contains("MAX_KEY_BYTES = 128 B"), "note: {}", u.note);
    assert!(
        u.note.contains(&format!("{WIDE_CHARGE} B")),
        "note must name this key's charge ({WIDE_CHARGE} B): {}",
        u.note
    );
    assert!(u.cap.contains("MAX_KEYS_PER_RULE = 8"), "cap still names the count cap: {}", u.cap);
    assert_eq!(rep.keys_over_key_bytes, 1, "the content refusal is counted apart from the count cap");
    assert_eq!(rep.key_content_held, 0, "nothing bound, so nothing retained");
    println!(
        "G-key-content per-key: ceiling {} B | key charge {} B | keys_live {} | keys_over_key_bytes {}",
        c.max_key_bytes,
        WIDE_CHARGE,
        mon.keys_live(),
        rep.keys_over_key_bytes
    );

    // Sticky, like the count cap: asking twice is not "now allowed".
    let again = mon.decide(&l, &st, "wide_hot", &ev(&wide_key("wide"), 1), 65, &mut rep);
    assert!(again.is_uncertified(), "the refusal must not turn into an answer: {again}");
    assert_eq!(mon.keys_live(), 0);
}

/// The boundary control: the same 1 000 B coordinate under a ceiling that admits its 1 024 B charge
/// is bound and answered. Without this arm, arm 1 could be measuring a fixture that never binds.
#[test]
fn a_key_at_the_per_key_ceiling_is_bound_and_answered() {
    let window = 8usize;
    let mut c = caps(window, 1, 8);
    c.max_key_bytes = ROOMY_KEY_BYTES;
    let out = load(&keyed_policy(window), &c, 64);
    assert!(out.accepted(), "panic-ok: gate fixture loads: {:?}", out.refusals);
    let l = out.loaded;
    let mut st = Store::new(64);
    let mut mon = Monitor::new(&l);
    let mut rep = Report::new();
    feed(&mut mon, &l, &mut st, &mut rep, &[(&wide_key("wide"), 1)]);
    assert_eq!(mon.keys_live(), 0, "the Lazy posture binds at the decide, not at the commit");
    assert!(
        !mon.decide(&l, &st, "wide_hot", &ev(&wide_key("wide"), 1), 64, &mut rep).is_uncertified(),
        "panic-ok: gate assertion — a resident key is answered"
    );
    assert_eq!(mon.keys_live(), 1, "the same key binds under an honest ceiling");
    assert_eq!(rep.keys_over_key_bytes, 0);
    assert_eq!(rep.keys_over_key_table_bytes, 0);
    // The maintained content level is exactly this key's coordinate charge plus its route entry:
    // 1 024 B of coordinates and 1 036 B of route tuple + slot vector, nothing else.
    assert_eq!(
        mon.key_content_held(),
        mon.key_content_walk(),
        "the content level and its walk must agree on a one-key table"
    );
    assert!(mon.key_content_held() >= 2 * WIDE_CHARGE, "held {} B", mon.key_content_held());
    assert_eq!(rep.key_content_held, mon.key_content_held() as u64);
}

// -------------------------------------------------- 2. the per-table key ceiling ----

/// `Caps::max_key_table_bytes` is a ceiling, not a reading. Sized from the table's own fixed
/// overhead plus two keys' worth of content, it lets two keys in and declines the third — and the
/// after-the-fact counter stays at zero, which is the difference between enforcing and observing.
#[test]
fn the_key_table_ceiling_refuses_before_the_table_goes_over() {
    let window = 8usize;
    // Size the ceiling from a run that binds two keys, not from an empty table: the fixed structure
    // (slot index, route index, level state, free / states / bind_scan capacities) grows when the
    // first keys arrive, and the ceiling is charged against the whole-table quantity the report
    // publishes. Two keys' worth of that quantity is the budget this arm declares.
    let probe_caps = caps(window, 1, 8);
    let probe = load(&keyed_policy(window), &probe_caps, 64);
    assert!(probe.accepted(), "panic-ok: gate fixture loads: {:?}", probe.refusals);
    let mut probe_st = Store::new(64);
    let mut probe_mon = Monitor::new(&probe.loaded);
    let mut probe_rep = Report::new();
    feed(
        &mut probe_mon,
        &probe.loaded,
        &mut probe_st,
        &mut probe_rep,
        &[(&wide_key("k1"), 1), (&wide_key("k2"), 1)],
    );
    probe_mon.decide(&probe.loaded, &probe_st, "wide_hot", &ev(&wide_key("k1"), 1), 60, &mut probe_rep);
    probe_mon.decide(&probe.loaded, &probe_st, "wide_hot", &ev(&wide_key("k2"), 1), 61, &mut probe_rep);
    assert_eq!(probe_mon.keys_live(), 2, "panic-ok: the probe run must bind two keys");
    let two_keys = probe_mon.key_table_bytes();

    let mut c = caps(window, 1, 8);
    let per_key = 2 * WIDE_CHARGE; // coordinate term + route term, both content-priced
    c.max_key_table_bytes = two_keys; // room for exactly two of these keys, and no third
    let out = load(&keyed_policy(window), &c, 64);
    assert!(out.accepted(), "panic-ok: gate fixture loads: {:?}", out.refusals);
    let l = out.loaded;

    let mut st = Store::new(64);
    let mut mon = Monitor::new(&l);
    let mut rep = Report::new();
    feed(
        &mut mon,
        &l,
        &mut st,
        &mut rep,
        &[(&wide_key("k1"), 1), (&wide_key("k2"), 1), (&wide_key("k3"), 1)],
    );
    mon.decide(&l, &st, "wide_hot", &ev(&wide_key("k1"), 1), 60, &mut rep);
    mon.decide(&l, &st, "wide_hot", &ev(&wide_key("k2"), 1), 61, &mut rep);
    assert_eq!(mon.keys_live(), 2, "the ceiling admits two keys and no more");
    let v = mon.decide(&l, &st, "wide_hot", &ev(&wide_key("k3"), 1), 64, &mut rep);
    let Verdict::Uncertified(u) = &v else {
        panic!("panic-ok: gate assertion — the third key must be refused, got {v}");
    };
    assert_eq!(u.why, UncertifiedWhy::KeyCapExceeded);
    assert!(u.note.contains("MAX_KEY_TABLE_BYTES"), "note: {}", u.note);
    assert_eq!(rep.keys_over_key_table_bytes, 1);
    assert_eq!(
        rep.key_table_bytes_over_ceiling, 0,
        "the excess is refused, so the after-the-fact counter must never fire"
    );
    assert!(
        mon.key_table_bytes() <= c.max_key_table_bytes,
        "held {} B must stay inside the declared {} B",
        mon.key_table_bytes(),
        c.max_key_table_bytes
    );
    assert_eq!(mon.key_content_held(), mon.key_content_walk(), "level == walk after a refusal");
    println!(
        "G-key-content per-table: two keys cost {two_keys} B | ceiling {} B | held {} B | one key          costs ~{} B | refused {}",
        c.max_key_table_bytes,
        mon.key_table_bytes(),
        per_key,
        rep.keys_over_key_table_bytes
    );
}

// --------------------------------------------------- 3. no verdict may flip ----

/// The ceiling changes *which keys are resident*; it must not change what the engine concludes about
/// a key it can still answer. The same stream, tight ceiling against honest ceiling: no ask is Allow
/// in one run and Deny in the other, and every difference is a definite verdict replaced by the
/// over-cap refusal.
#[test]
fn a_content_refusal_never_flips_allow_to_deny() {
    let window = 8usize;
    let keys: Vec<String> = ["a", "b", "c", "d", "e"].iter().map(|k| wide_key(k)).collect();
    let run = |key_bytes: usize| -> (Vec<String>, Report) {
        let mut c = caps(window, 1, 8);
        c.max_key_bytes = key_bytes;
        let out = load(&keyed_policy(window), &c, 64);
        assert!(out.accepted(), "panic-ok: gate fixture loads: {:?}", out.refusals);
        let l = out.loaded;
        let mut st = Store::new(64);
        let mut mon = Monitor::new(&l);
        let mut rep = Report::new();
        let pairs: Vec<(&str, i64)> = keys.iter().map(|k| (k.as_str(), 1i64)).collect();
        feed(&mut mon, &l, &mut st, &mut rep, &pairs);
        let mut seen = Vec::new();
        for (i, k) in keys.iter().enumerate() {
            let v = mon.decide(&l, &st, "wide_hot", &ev(k, 1), (100 + i), &mut rep);
            seen.push(match &v {
                Verdict::Allow => "allow".to_string(),
                Verdict::Deny(_) => "deny".to_string(),
                Verdict::Uncertified(_) => "uncertified".to_string(),
            });
        }
        (seen, rep)
    };
    let (roomy, rep_roomy) = run(ROOMY_KEY_BYTES);
    let (tight, rep_tight) = run(TIGHT_KEY_BYTES);
    let flips = roomy
        .iter()
        .zip(tight.iter())
        .filter(|(r, t)| {
            (r.as_str() == "allow" && t.as_str() == "deny")
                || (r.as_str() == "deny" && t.as_str() == "allow")
        })
        .count();
    assert_eq!(flips, 0, "no ask may flip allow<->deny: {roomy:?} vs {tight:?}");
    assert!(
        tight.iter().any(|t| t.as_str() == "uncertified"),
        "the tight run must actually refuse: {tight:?}"
    );
    for (r, t) in roomy.iter().zip(tight.iter()) {
        if r != t {
            assert!(
                t.as_str() == "uncertified",
                "a difference is a definite verdict {r} replaced by a refusal, never by another \
                 answer: {t}"
            );
        }
    }
    assert_eq!(rep_roomy.keys_over_key_bytes, 0);
    assert!(rep_tight.keys_over_key_bytes > 0);
    println!(
        "G-key-content verdicts: roomy {roomy:?} | tight {tight:?} | flips 0 | refused binds {}",
        rep_tight.keys_over_key_bytes
    );
}

// --------------------------------------------------- 4. the policy-wide totals ----

/// The per-rule caps bound one table each. `max_keys_total` bounds the policy: 4 keyed rules × 4 096
/// keys is a 16 384-key population that no cap used to mention, and it is now refused at load with
/// the product in the text.
#[test]
fn the_policy_key_total_is_a_load_refusal_naming_the_product() {
    let window = 8usize;
    let mut c = caps(window, 8, 2_048);
    c.max_keys_total = 8_192;
    let out = load(&keyed_fanout(8, window), &c, 64);
    assert!(!out.accepted(), "the 16 384-key policy must not load under an 8 192-key ceiling");
    let kind_ok = out
        .refusals
        .iter()
        .any(|r| matches!(r.kind, RefusalKind::KeysTotalExceeded));
    assert!(kind_ok, "refusals: {:?}", out.refusals.iter().map(|r| format!("{:?}", r.kind)).collect::<Vec<_>>());
    let text = out.refusals.iter().map(|r| format!("{r}")).collect::<Vec<_>>().join("\n");
    assert!(text.contains("keys_total = 16384"), "measured text: {text}");
    assert!(text.contains("MAX_KEYS_TOTAL = 8192 keys"), "cap text: {text}");

    // Raise the ceiling and the same load is accepted, publishing the total it charged.
    let mut c2 = caps(window, 8, 2_048);
    c2.max_keys_total = 16_384;
    c2.max_key_bytes_total = 16_384 * 8_192;
    let ok = load(&keyed_fanout(8, window), &c2, 64);
    assert!(ok.accepted(), "panic-ok: gate fixture loads: {:?}", ok.refusals);
    assert_eq!(ok.report.keyed_rules, 8);
    assert_eq!(ok.report.keys_total_predicted, 16_384);
    assert_eq!(ok.report.key_bytes_total_predicted, 16_384 * 8_192);
    println!(
        "G-key-content totals: keyed_rules {} | keys_total_predicted {} | ceiling {}",
        ok.report.keyed_rules, ok.report.keys_total_predicted, c2.max_keys_total
    );
}

/// The content-priced twin: the same population priced at the per-key ceiling, not at a slot. The
/// slot view (16 384 × 2 coordinates × 32 B = 1 048 576 B) is two orders of magnitude under the
/// 134 217 728 B this policy is entitled to reach once `max_key_bytes` is declared.
#[test]
fn the_policy_key_content_total_is_a_load_refusal_too() {
    let window = 8usize;
    let mut c = caps(window, 8, 2_048);
    c.max_keys_total = 16_384;
    c.max_key_bytes_total = 1 << 20;
    let out = load(&keyed_fanout(8, window), &c, 64);
    assert!(!out.accepted(), "16 384 keys at 8 192 B each cannot fit a 1 MiB policy budget");
    let kind_ok = out
        .refusals
        .iter()
        .any(|r| matches!(r.kind, RefusalKind::KeyBytesTotalExceeded));
    assert!(kind_ok, "refusals: {:?}", out.refusals.iter().map(|r| format!("{:?}", r.kind)).collect::<Vec<_>>());
    let text = out.refusals.iter().map(|r| format!("{r}")).collect::<Vec<_>>().join("\n");
    assert!(text.contains("134217728"), "the content total must be in the text: {text}");
    // The slot-priced view of the same policy, for the report: what the old arithmetic saw.
    let slot_view = 16_384 * 2 * 32;
    assert!(
        16_384 * 8_192 > 100 * slot_view,
        "the content total must dominate the slot view ({} vs {} B) — that gap is the finding",
        16_384 * 8_192,
        slot_view
    );
}

// ------------------------------------- 5. cap and ceiling must not contradict ----

/// The measured incoherence, turned into a load refusal: a keyed rule whose reachable key
/// population costs more key table than its own per-table ceiling allows. Priced by the loader's own
/// eager key-table arithmetic (`state::reserve_eager_key_table_bytes`), the shape charges 19 538 808 B
/// against a 1 048 576 B ceiling. Left alone it loads, binds 13 797 of 65 536 keys, and answers every
/// later decision about the rest from the over-cap path.
#[test]
fn a_key_cap_whose_key_table_exceeds_its_ceiling_is_refused_at_load() {
    let window = 8usize;
    // Inside `by_route_copy` (16 384 keys at this shape), so the term that binds here is the
    // key-table ceiling and not the route-copy cap.
    let mut c = caps(window, 1, 16_384);
    c.key_materialization = KeyMaterialization::OnCommit;
    // The per-rule state budget has to be big enough that *this* is the term that binds: the eager
    // key table at 65 568 keys is ~19.5 MB, and `max_state_bytes_per_rule` prices the carrier reserve.
    c.max_state_bytes_per_rule = 1 << 26;
    c.max_state_bytes_total = 1 << 27;
    let out = load(&keyed_policy(window), &c, 64);
    let text = out.refusals.iter().map(|r| format!("{r}")).collect::<Vec<_>>().join("\n");
    assert!(
        !out.accepted(),
        "a rule whose key table costs 19 538 808 B must not load under a 1 048 576 B per-table \
         ceiling; it loaded instead, and the runtime would discover the bound at key 13 798"
    );
    let kind_ok = out
        .refusals
        .iter()
        .any(|r| matches!(r.kind, RefusalKind::KeyTableCeilingIncoherent));
    assert!(kind_ok, "refusals: {text}");
    // The exact derivation, in the text: 16 384 reachable keys x 282 B per key = 4 620 288 B of
    // per-key reserve, plus the table's fixed inline bookkeeping, against the declared
    // 1 048 576 B per-table ceiling. The total reads **4 620 928 B** as of the probe-posture commit:
    // four new inline words in `PartitionTable` (`hash_seed`, `max_probe_chain`, `probe_chain_max`,
    // `keys_over_probe_chain`) are priced inside `KEY_TABLE_BOOKKEEPING_BYTES` at +32 B per keyed
    // table, exactly as the key-content words (+40 B) and tier F's fields were. The per-key price —
    // 282 B — is unchanged, and so is everything this arm is about: the refusal kind, the reachable
    // count, and the two remedies. An unpriced word is a hole in the ledger; G45 measures the heap.
    assert!(text.contains("4620928"), "the loader's own key-table price must be in the text: {text}");
    assert!(text.contains("16384"), "the reachable key count must be in the text: {text}");
    assert!(text.contains("MAX_KEY_TABLE_BYTES = 1048576 B"), "the ceiling: {text}");

    // Both remedies, with numbers, in the refusal itself: an operator must not have to read the
    // source to fix this. The first names the ceiling that would admit the policy as declared (and
    // says the checker re-admitted it); the second names the largest key cap the declared ceiling
    // admits, with the per-key price both numbers come from.
    assert!(
        text.contains("MAX_KEY_TABLE_BYTES = 4620928 B for this rule")
            && text.contains("re-admitted")
            && text.contains("16384 reachable"),
        "the ceiling that would admit this policy must be printed and verified: {text}"
    );
    assert!(
        text.contains("MAX_KEYS_PER_RULE = 3718 at MAX_KEY_TABLE_BYTES = 1048576 B")
            && text.contains("282 B per key at key arity"),
        "the largest key cap the declared ceiling admits must be printed with its price: {text}"
    );

    // The rewrite the refusal prints is the one the adversarial fixture needs: declare the ceiling equal
    // to what the loader already charges, and the same policy is admitted.
    // The rewrite: declare the ceiling at or above what the loader charges for this rule's own
    // eager key table, and the same policy is admitted. The reserve it publishes is the number the
    // refusal measured.
    let mut c2 = c.clone();
    c2.max_key_table_bytes = 1 << 24;
    let ok = load(&keyed_policy(window), &c2, 64);
    assert!(ok.accepted(), "panic-ok: gate fixture loads: {:?}", ok.refusals);
    assert!(
        ok.report.key_table_reserve_bytes <= 1 << 24,
        "the admitted policy's own reserve {} B must fit the ceiling it declared",
        ok.report.key_table_reserve_bytes
    );
    println!(
        "G-key-content coherence: 16 384 keys priced {} B against a {} B per-table ceiling",
        ok.report.key_table_reserve_bytes,
        c2.max_key_table_bytes
    );
}

// --------------------------------------- 6. the level is graded against a walk ----

/// Every maintained aggregate is graded against the independent walk. Binds, refusals and a retention
/// cut in one arm: a content level that stops tracking a route reddens here instead of publishing a
/// quietly stale footprint.
#[test]
fn the_maintained_content_level_equals_the_walk_after_binds_refusals_and_a_cut() {
    let window = 8usize;
    let mut c = caps(window, 1, 8);
    c.max_key_bytes = TIGHT_KEY_BYTES;
    c.max_key_table_bytes = 1 << 20;
    let out = load(&keyed_policy(window), &c, 64);
    assert!(out.accepted(), "panic-ok: gate fixture loads: {:?}", out.refusals);
    let l = out.loaded;
    let mut st = Store::new(64);
    let mut mon = Monitor::new(&l);
    let mut rep = Report::new();
    let check = |mon: &mut Monitor, l: &jtl0::admit::LoadedPolicy, st: &Store, rep: &mut Report, at: &str| {
        rep.key_content_held = 0;
        // Publish through the ordinary path (a commit that binds nothing still publishes the
        // levels), then compare the published level against the walk over the same slots.
        mon.commit(l, st, rep);
        assert_eq!(
            mon.key_content_held(),
            mon.key_content_walk(),
            "content level vs walk disagree {at}: {} vs {}",
            mon.key_content_held(),
            mon.key_content_walk()
        );
        assert_eq!(
            rep.key_content_held as usize,
            mon.key_content_walk(),
            "the published content level disagrees with the walk {at}"
        );
    };
    check(&mut mon, &l, &st, &mut rep, "on an empty table");

    // Nothing binds under the tight ceiling, so the level stays zero while refusals accumulate.
    feed(&mut mon, &l, &mut st, &mut rep, &[(&wide_key("w1"), 1), (&wide_key("w2"), 1)]);
    check(&mut mon, &l, &st, &mut rep, "after two refused binds");
    assert_eq!(mon.keys_live(), 0);

    // The same store under an honest ceiling: keys bind, the level moves, the walk follows.
    let mut c2 = caps(window, 1, 8);
    c2.max_key_bytes = ROOMY_KEY_BYTES;
    c2.max_key_table_bytes = 1 << 20;
    let out2 = load(&keyed_policy(window), &c2, 64);
    assert!(out2.accepted(), "panic-ok: gate fixture loads: {:?}", out2.refusals);
    let l2 = out2.loaded;
    let mut mon2 = Monitor::new(&l2);
    let mut rep2 = Report::new();
    check(&mut mon2, &l2, &st, &mut rep2, "on the second table, empty");
    let keys8 = [wide_key("k1"), wide_key("k2"), wide_key("k3")];
    let pairs8: Vec<(&str, i64)> = keys8.iter().map(|k| (k.as_str(), 1i64)).collect();
    feed(&mut mon2, &l2, &mut st, &mut rep2, &pairs8);
    for (i, k) in keys8.iter().enumerate() {
        mon2.decide(&l2, &st, "wide_hot", &ev(k, 1), (60 + i), &mut rep2);
    }
    check(&mut mon2, &l2, &st, &mut rep2, "after three binds");
    assert_eq!(mon2.keys_live(), 3);
    let held_after_binds = mon2.key_content_held();
    assert!(held_after_binds > 3 * WIDE_CHARGE, "held {held_after_binds} B");

    // A cut, and a decision that re-binds: the level must return to the walk either way.
    st.truncate_front(2);
    mon2.rebuild(&l2, &st, 4_000_000, &mut rep2).ok();
    check(&mut mon2, &l2, &st, &mut rep2, "after truncate_front and a rebuild");
    mon2.decide(&l2, &st, "wide_hot", &ev(&keys8[0], 1), 2_000_000, &mut rep2);
    check(&mut mon2, &l2, &st, &mut rep2, "after a decide that re-binds a resident key");
    println!(
        "G-key-content walk: held after binds {held_after_binds} B | after cut {} B | refusals {}",
        mon2.key_content_held(),
        rep.keys_over_key_bytes
    );
}
