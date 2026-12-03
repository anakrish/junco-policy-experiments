// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Gate: an **eager** key refusal latches the table, so the retention carry cannot run on a table that
//! has already refused keys.
//!
//! **The defect.** `PartitionTable::bind_eager` is the eager-materialization path: the
//! commit pass found an event whose feed tuple names no resident key, and the rule's plan guarantees that
//! tuple *is* the key tuple, so the key is bound at commit and a later decision about it is an O(1) read.
//! At the cap, that path counted itself (`keys_eagerly_refused`), advanced the probed run, and **returned
//! without latching `over_cap`** — while its own doc claimed "the refusal is the same refusal lazy
//! binding gives (sticky `over_cap`, `keys_over_cap`, …)". It was not. Every other bind refusal (key
//! count, key content bytes, key-table bytes, probe chain, route-copy budget) sets the sticky flag; only
//! the eager count-cap refusal skipped it.
//!
//! Why the flag matters, in one line of code:
//!
//! ```text
//! retention_may_keep_resident() == window_resident_exact() && !over_cap
//! ```
//!
//! The retention **carry** (`reset_keep_resident`) keeps bindings, route blocks and carriers across a cut
//! and discards only the state directory. It is legal **only** because those carriers expire on their own
//! position tags — and only for a table that is whole. A table that refused a key has a hole: the refused
//! key's feeders were never folded anywhere, and the probed run that ended at the refusal is no longer
//! claimable. Carrying that table across a retention reads an incomplete carrier as complete. This is not
//! a hypothetical: the same class of mistake — a carry that credited coverage it did not have — flipped a
//! published E7 ask from `deny` to `allow` once already, and the note on `reset_keep_resident` records the
//! cell (`arm=T128 round=11 cand=c-hot-103`).
//!
//! **Fixed in the code, not the doc** (the direction on this finding was explicit): the eager refusal now
//! sets `over_cap` and counts `keys_over_cap`, so the consequence — no carry, and every later decision
//! about a non-resident key is `KeyCapExceeded` — is identical to a lazy refusal, while
//! `keys_eagerly_refused` still says *which pass* refused.
//!
//! **Mutation control: `fault-eager-refusal-unlatched`** restores the shipped shape: count the refusal,
//! move the probed run, leave the table un-latched. Same caps, same refusal classes, same counters apart
//! from the latch. Under it the state arms go red (`over_cap` false after an eager refusal, carry still
//! allowed) and the engine arm reports a resident carry taken on a table that had refused keys.
//!
//! Run: `cargo test --release --offline --test fault_eager_refusal_latches_carry`
//! Red demo: `cargo test --release --offline --features fault-eager-refusal-unlatched --test fault_eager_refusal_latches_carry`
//!
//! **Measured both ways, including what the fix did NOT change.** Default build: 5 passed / 0 failed —
//! the state arm prints `over_cap=true keys_over_cap=1 keys_eagerly_refused=1 carry_allowed=false`, the
//! engine arm prints `tight: eagerly_refused=120 kept=0` against `roomy: eagerly_refused=0 kept=20`, and
//! the differential arm prints `divergences=0`. Under the mutant: 1 passed / 4 failed, and the same
//! prints read `over_cap=false keys_over_cap=0 carry_allowed=true` (the finding, in three numbers) and
//! `tight: kept=8` — eight resident carriers carried across a cut by a table that had refused 120 keys.
//! `divergences` is **0 in both modes**: this fixture shows no allow/deny flip, and the gate says so.
//! The flip the finding points at is a historical measurement on a different corpus (the E7 note), and
//! what this fix removes is the *claim* of completeness that made such a flip reachable.

use jtl0::admit::{load, Caps, KeyMaterialization, Mode, Policy, Rule};
use jtl0::eval::Monitor;
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern::{self, WindowRepr};
use jtl0::partition::PartitionTable;
use jtl0::report::{ProbeTally, Report};
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, TimeUnit, Value};

const FIELDS: &[(&str, Sort)] = &[("who", Sort::Int), ("n", Sort::Int)];

fn schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind("e", FIELDS).expect("panic-ok: fixture kind");
    s
}

/// The same kinds, with a declared time unit: the engine arms use a **windowed** keyed rule, and
/// `within` needs a unit. The window is not decoration — see [`run`].
fn schema_time() -> Schema {
    let mut s = Schema::new();
    s.add_kind("e", FIELDS).expect("panic-ok: fixture kind");
    s.declare_time_unit(TimeUnit::Millis);
    s
}

/// The tail every state arm uses: a windowed `past`.
fn tail() -> pattern::Pattern {
    pattern::past(1, 8, 0)
}

/// A table with `key_cap` slots, eager materialization on, the shipped window representation, the
/// declared route-copy ceiling, and the **count-window posture** (`key_window = 8`). The posture is what
/// arms the carrier position tags (`pattern::position_tags_armed`) that the whole carry question depends
/// on; with `key_window = 0` the carriers are untagged, `window_resident_exact()` is false, and every arm
/// below would be measuring the absence of a feature instead of the latch.
fn table(key_cap: usize, materialize: bool) -> PartitionTable {
    let t = tail();
    PartitionTable::new(
        &t,
        64,
        key_cap,
        None,
        4,
        materialize,
        WindowRepr::Aggregate,
        jtl0::admit::DEFAULT_MAX_ROUTE_COPY_BYTES,
        8,
        None,
    )
}

fn coords(k: i64) -> Vec<Value> {
    vec![Value::Int(k), Value::Int(0)]
}

// ------------------------------------------------------- the state-level arms ----

/// The finding, stated as state: a third key arrives through the **eager** path while the table is at its
/// cap. The refusal must latch the table, and the latch must be what stops the carry.
#[test]
fn an_eager_refusal_at_the_key_cap_latches_the_table() {
    let mut table = table(2, true);
    let mut probe = ProbeTally::default();
    for k in 1..=2 {
        assert!(
            table.bind_eager(&coords(k), &mut probe).is_some(),
            "panic-ok: the two keys fit the declared cap"
        );
    }
    assert_eq!(table.keys_live(), 2, "panic-ok: both keys are resident");
    assert!(
        !table.is_over_cap(),
        "panic-ok: before the refusal the table is not flagged, or the assertion below is vacuous"
    );
    assert!(
        table.window_resident_exact() && table.retention_may_keep_resident(),
        "panic-ok: this table is carry-eligible and the carry is allowed before any refusal, so the \
         latch is what changes the answer"
    );

    let refused = table.bind_eager(&coords(3), &mut probe);
    println!(
        "G-eager-latch eager refusal: bound={refused:?} over_cap={} keys_over_cap={} \
         keys_eagerly_refused={} keys_live={} carry_allowed={} resident_exact={}",
        table.is_over_cap(),
        table.keys_over_cap,
        table.keys_eagerly_refused,
        table.keys_live(),
        table.retention_may_keep_resident(),
        table.window_resident_exact(),
    );
    assert!(refused.is_none(), "the third key must be refused");
    assert!(
        table.is_over_cap(),
        "an eager refusal must latch the table, like every other bind refusal — this is the finding"
    );
    assert_eq!(table.keys_over_cap, 1, "and count the consequence, not only the route");
    assert_eq!(table.keys_eagerly_refused, 1, "while still saying which pass refused");
    assert!(
        !table.retention_may_keep_resident(),
        "the carry must be off: a table that refused a key has a hole, and the carry is a claim about \
         the whole table"
    );
    assert_eq!(table.keys_live(), 2, "the refusal bound nothing");
}

/// Same shape, same cap, refusal reached through the **lazy** path instead. The consequence is required to
/// be identical: the counters distinguish the route, the sticky flag and the carry answer do not.
#[test]
fn eager_and_lazy_refusals_are_the_same_refusal() {
    let mut probe = ProbeTally::default();
    let mut lazy = table(2, false);
    for k in 1..=2 {
        assert!(lazy.bind(&coords(k), &coords(k), &mut probe).is_some(), "panic-ok: within cap");
    }
    assert!(lazy.bind(&coords(3), &coords(3), &mut probe).is_none(), "panic-ok: at cap");

    let mut eager = table(2, true);
    for k in 1..=2 {
        assert!(eager.bind_eager(&coords(k), &mut probe).is_some(), "panic-ok: within cap");
    }
    assert!(eager.bind_eager(&coords(3), &mut probe).is_none(), "panic-ok: at cap");

    println!(
        "G-eager-latch eager vs lazy: over_cap {}/{} keys_over_cap {}/{} eagerly_refused {}/{} \
         carry_allowed {}/{}",
        eager.is_over_cap(),
        lazy.is_over_cap(),
        eager.keys_over_cap,
        lazy.keys_over_cap,
        eager.keys_eagerly_refused,
        lazy.keys_eagerly_refused,
        eager.retention_may_keep_resident(),
        lazy.retention_may_keep_resident(),
    );
    assert_eq!(eager.is_over_cap(), lazy.is_over_cap(), "one law, two routes");
    assert_eq!(eager.keys_over_cap, lazy.keys_over_cap);
    assert_eq!(
        eager.retention_may_keep_resident(),
        lazy.retention_may_keep_resident(),
        "both tables are barred from the carry"
    );
    assert_eq!(eager.keys_eagerly_refused, 1, "the route counter is the only difference");
    assert_eq!(lazy.keys_eagerly_refused, 0);
}

/// The control the fix must not break: a table that never refused a key keeps its carry eligibility. If
/// this goes red, the fix has become an over-refusal — a slower engine, and a claim about the carry that
/// was never the finding.
#[test]
fn a_table_that_never_refused_keeps_the_carry() {
    let mut table = table(3, true);
    let mut probe = ProbeTally::default();
    for k in 1..=3 {
        assert!(table.bind_eager(&coords(k), &mut probe).is_some(), "panic-ok: within cap");
    }
    println!(
        "G-eager-latch control: over_cap={} keys_over_cap={} carry_allowed={} resident_exact={}",
        table.is_over_cap(),
        table.keys_over_cap,
        table.retention_may_keep_resident(),
        table.window_resident_exact(),
    );
    assert!(!table.is_over_cap(), "nothing was refused");
    assert_eq!(table.keys_eagerly_refused, 0);
    assert!(
        table.window_resident_exact() && table.retention_may_keep_resident(),
        "an untouched table keeps the carry, or the fix is a tax rather than a latch"
    );
}

// ------------------------------------------------------- the engine-level arms ----

#[derive(Debug)]
struct Run {
    refused_eagerly: u64,
    kept: u64,
    rebuilds: u64,
    verdicts: Vec<String>,
}

/// The fixture shape that makes the carry reachable at all: a **windowed** keyed rule (`within(64)`). A
/// windowed carrier expires on its own position tags (`WindowState::slot_tagged`), and that is what makes
/// it legal to carry a key's binding across a retention cut. An unwindowed keyed rule never takes the
/// carry, and then both engine arms would measure the absence of a feature.
fn engine_policy() -> Policy {
    let mut p = Policy::new(schema_time());
    let g = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    let rule = Rule::new("deny_hot", Mode::Forbid, pattern::past(1, 4, g))
        .on_kind(0)
        .partitioned(&["who"], &[])
        .within(64);
    p.add_rule(rule);
    p
}

fn engine_caps(tight: bool, horizon: usize) -> Caps {
    // The same arming `g63_hot_ask_constant_work` uses — that gate is the one that established the carry
    // happens for a windowed keyed rule, so this fixture borrows its numbers rather than inventing a
    // posture that may never arm. Only `max_keys_per_rule` moves between the two arms, and the key-table
    // ceiling is declared from the loader's own pricing function so the two cannot drift.
    let keys = if tight { 2 } else { 64 };
    Caps {
        max_rules: 4,
        max_keys_per_rule: keys,
        max_key_table_bytes: jtl0::state::reserve_eager_key_table_bytes(keys, 1),
        max_key_state_bytes_per_rule: 8_000_000,
        key_state_window: 0,
        // the eager posture, which is what puts the surplus keys on the `bind_eager` path at commit.
        key_materialization: KeyMaterialization::OnCommit,
        derive_default_rate: true,
        max_fallback_scan_steps_per_rule: 1_000_000,
        max_horizon: horizon,
        max_window: horizon,
        max_state_bytes_per_rule: 262_144,
        max_state_bytes_total: 2_097_152,
        ..Caps::default()
    }
}

/// One run: five subjects all feeding the hot rule, commits in rounds, one retention cut in the middle,
/// then one ask per subject. `tight` puts the key cap under the number of subjects, so the commits for the
/// surplus keys go through the eager path and are refused there.
fn run(tight: bool) -> Run {
    let horizon = 256usize;
    let out = load(&engine_policy(), &engine_caps(tight, horizon), horizon);
    assert!(out.accepted(), "panic-ok: fixture: {:?}", out.refusals);
    let l = out.loaded;
    let sch = schema_time();

    let mut st = Store::new(horizon);
    let mut mon = Monitor::new(&l);
    let mut rep = Report::default();
    let mut stamp = 0i64;
    for round in 0..40 {
        if round % 10 == 7 {
            st.truncate_front(16);
            mon.rebuild(&l, &st, 8_000_000, &mut rep).ok();
        }
        for k in 1..=5i64 {
            let ev = Event::at(0, vec![Value::Int(k), Value::Int(1)], stamp);
            stamp += 1;
            st.append(&sch, &ev).expect("panic-ok: fixture append");
        }
        mon.commit(&l, &st, &mut rep);
    }

    let mut verdicts = Vec::new();
    for who in 1..=6 {
        let mut cand = Event::new(0, vec![Value::Int(who), Value::Int(1)]);
        let v = mon.decide(&l, &st, "deny_hot", &mut cand, 1 << 20, &mut rep);
        verdicts.push(format!(
            "{who}:{}",
            match v {
                jtl0::eval::Verdict::Allow => "allow".to_string(),
                jtl0::eval::Verdict::Deny(_) => "deny".to_string(),
                jtl0::eval::Verdict::Uncertified(u) => format!("uncert({:?})", u.why),
            }
        ));
    }
    Run {
        refused_eagerly: rep.keys_eagerly_refused,
        kept: rep.resident_carriers_kept,
        rebuilds: rep.partition_rebuilds,
        verdicts,
    }
}

/// The finding through the engine, where it actually bites: with the latch, a run that refused keys
/// eagerly keeps **no** resident carriers across the retention cut, while the same run inside the cap does.
/// That is the whole claim — the carry is a statement that the table is whole, and a table that refused a
/// key is not whole.
#[test]
fn a_run_that_refused_keys_eagerly_takes_no_carry_across_a_retention() {
    let tight = run(true);
    let roomy = run(false);
    println!(
        "G-eager-latch engine tight: eagerly_refused={} kept={} rebuilds={} {:?}",
        tight.refused_eagerly, tight.kept, tight.rebuilds, tight.verdicts
    );
    println!(
        "G-eager-latch engine roomy: eagerly_refused={} kept={} rebuilds={} {:?}",
        roomy.refused_eagerly, roomy.kept, roomy.rebuilds, roomy.verdicts
    );
    assert!(
        tight.refused_eagerly > 0,
        "the tight run must reach the eager refusal, or both arms measured the same thing"
    );
    assert_eq!(
        roomy.refused_eagerly, 0,
        "panic-ok: the roomy run is the control, and it must not have refused"
    );
    assert_eq!(
        tight.kept, 0,
        "a table that refused keys eagerly may not carry its carriers across a retention"
    );
    assert!(
        roomy.kept > 0,
        "the control run inside the cap must still take the carry, or the fix is a blanket ban on the \
         carry rather than a latch on a refused table"
    );
    // The verdicts are printed, not equated: a barred carry means an ask after the cut can come back
    // `Truncated` until `rebuild` runs — the honest answer, and an `Uncertified`, not a deny/allow flip.
    // The verdict-equality claim is the differential arm below, where both monitors are put on the same
    // footing first. What IS asserted is the direction that matters: a store of nothing but matching
    // events may not start answering `allow` because a carrier crossed a cut it does not cover.
    assert!(
        !tight.verdicts.iter().any(|v| v.ends_with(":allow")),
        "a carried carrier must not turn a matching store into `allow`: {:?}",
        tight.verdicts
    );
}

/// The differential the finding needs: after an eager refusal and a cut, the monitor that lived through
/// both has to answer like a monitor that only ever saw the retained store. Both are rebuilt to the same
/// coverage first, so a divergence can only mean a carried carrier answered from history the retained
/// store does not hold.
#[test]
fn carried_state_and_rebuilt_state_answer_identically_after_an_eager_refusal() {
    let horizon = 256usize;
    let out = load(&engine_policy(), &engine_caps(true, horizon), horizon);
    assert!(out.accepted(), "panic-ok: fixture: {:?}", out.refusals);
    let l = out.loaded;
    let sch = schema_time();

    let mut st = Store::new(horizon);
    let mut stamp = 0i64;
    for round in 0..30 {
        for k in 1..=5i64 {
            let ev = Event::at(0, vec![Value::Int(k), Value::Int(1)], stamp);
            stamp += 1;
            st.append(&sch, &ev).expect("panic-ok: fixture append");
        }
        if round == 20 {
            st.truncate_front(18);
        }
    }

    // (a) one monitor across the cut: commits, a retention, more commits, then a repair.
    let mut mon = Monitor::new(&l);
    let mut rep_a = Report::default();
    mon.commit(&l, &st, &mut rep_a);
    st.truncate_front(9);
    mon.commit(&l, &st, &mut rep_a);
    mon.rebuild(&l, &st, 1 << 22, &mut rep_a).ok();
    // (b) a monitor that only ever saw the retained store.
    let mut fresh = Monitor::new(&l);
    let mut rep_b = Report::default();
    fresh.commit(&l, &st, &mut rep_b);

    let mut divergences = 0usize;
    let mut seen = Vec::new();
    for round in 0..2 {
        for who in 1..=6 {
            let mut c1 = Event::new(0, vec![Value::Int(who), Value::Int(1)]);
            let mut c2 = Event::new(0, vec![Value::Int(who), Value::Int(1)]);
            let va = mon.decide(&l, &st, "deny_hot", &mut c1, 1 << 20, &mut rep_a);
            let vb = fresh.decide(&l, &st, "deny_hot", &mut c2, 1 << 20, &mut rep_b);
            if format!("{va:?}") != format!("{vb:?}") {
                divergences += 1;
                if seen.len() < 3 {
                    seen.push(format!("round {round} who {who}: carried {va:?} vs fresh {vb:?}"));
                }
            }
        }
    }
    println!(
        "G-eager-latch differential: eagerly_refused={} kept(carried)={} rebuilds(carried)={} \
         kept(fresh)={} divergences={}",
        rep_a.keys_eagerly_refused,
        rep_a.resident_carriers_kept,
        rep_a.partition_rebuilds,
        rep_b.resident_carriers_kept,
        divergences
    );
    assert!(
        rep_a.keys_eagerly_refused > 0,
        "the differential must run over a table that refused keys eagerly, or it is two clean runs"
    );
    assert_eq!(
        rep_a.resident_carriers_kept, 0,
        "the carried run must not have carried a thing"
    );
    assert_eq!(
        divergences, 0,
        "a carried carrier and a rebuilt one must not answer differently: {}",
        seen.join(" | ")
    );
}
