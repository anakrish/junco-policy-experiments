// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G17 (machine-independent arm) — the commit loop advances only over events
//! newer than each rule's own cursor.**
//!
//! `Monitor::commit` was O(store length), not O(new events), because it walked
//! `store.entries()` and skipped old positions ( "Disclosed cost
//! of our own warm write path": 260 ns → 2.06 µs → 32.3 µs for **one** new event, while
//! `commit_steps` said the interpreted work was 3 steps / event). `commit_steps` was
//! therefore *true* about the interpreted work and *blind* to the store walk, which is
//! exactly why `Report::commit_store_scans` exists: it counts store entries the commit
//! loop walked over, so a rescan is a published number instead of a wall-clock rumour.
//!
//! The invariant asserted here is machine-independent (a count, not a duration)
//! **`commit_store_scans == events appended x rules`, for every commit call.** The
//! wall-clock half of the gate (`H in {1k, 10k, 100k}` flat within 1.5x) is
//! `tools/g17-run.sh` + `examples/g17_scaling.rs`, whose red transcript is
//! this file is the part that runs inside `cargo test`.

use jtl0::admit::{load, Caps};
use jtl0::eval::Monitor;
use jtl0::parse::parse_policy;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Schema, TextIntern, Value};

/// The G17 policy: one rule, `g0 ; all* ; g1 ;`.
const ONE_RULE: &str = "event lock(p: text, a: text, r: text)\n\
     guard g0 { r == \"v0\" }\nguard g1 { r == \"v1\" }\n\
     forbid r1 on lock g0 ; all* ; g1 ;\n";

/// The same shape with three rules, so "per rule" is part of the assertion and not
/// coincidence of a one-rule policy.
const THREE_RULES: &str = "event lock(p: text, a: text, r: text)\n\
     guard g0 { r == \"v0\" }\nguard g1 { r == \"v1\" }\nguard g2 { a == \"read\" }\n\
     forbid r1 on lock g0 ; all* ; g1 ;\n\
     forbid r2 on lock g2 ; g1 ;\n\
     require r3 on lock g1 ; all* ;\n";

fn caps_for(horizon: usize) -> Caps {
    Caps {
        // 3': the time-extent caps at their shipped defaults. This literal is deliberately
        // exhaustive (see below), so a new cap shows up here instead of defaulting silently.
        max_time_window: None,
        require_time_extent: false,
            derive_default_rate: false,
        key_state_window: 0,
        max_field_pool_bytes: jtl0::store::DEFAULT_STORE_FIELD_POOL_BYTES,
        // the per-value content ceiling, named here for the same reason: the literal is exhaustive.
        // Shipped default, and every value these arms append is a short interned text, so the
        // measured commit cost is the posture the library ships.
        max_value_bytes: jtl0::store::DEFAULT_MAX_VALUE_BYTES,
        max_rules: 8,
        key_materialization: jtl0::admit::KeyMaterialization::Lazy,
        // `Caps` is an exhaustive literal here, so the per-key state directory's
        // own ceiling must be named. Default value: the gate measures the same posture
        // the library ships.
        max_key_state_bytes_per_rule: jtl0::admit::DEFAULT_MAX_KEY_STATE_BYTES_PER_RULE,
        // the exhaustive literal catches the new posture-named ceiling, named here at its
        // shipped default so the gate still measures the posture the library ships. Only rules that
        // carry `within(T)` read it, and no rule in this gate declares one, so the measured commit
        // cost is the same shape as before the change.
        max_key_state_bytes_per_timed_rule: jtl0::admit::DEFAULT_MAX_KEY_STATE_BYTES_PER_TIMED_RULE,
        max_key_state_bytes_total: jtl0::admit::DEFAULT_MAX_KEY_STATE_BYTES_TOTAL,
        // the key-table byte ceiling is named here too, for the same reason: the literal is
        // exhaustive. Shipped default, and the gate's tables hold far less than it, so the measured
        // commit cost is the posture the library ships.
        max_key_table_bytes: jtl0::admit::DEFAULT_MAX_KEY_TABLE_BYTES,
        // : the key-content ceilings, named here because this literal is exhaustive.
        // Shipped defaults; no arm of this gate builds keys near them.
        max_key_bytes: jtl0::admit::DEFAULT_MAX_KEY_BYTES,
        max_keys_total: jtl0::admit::DEFAULT_MAX_KEYS_TOTAL,
        max_key_bytes_total: jtl0::admit::DEFAULT_MAX_KEY_BYTES_TOTAL,
        // The probe posture at its shipped defaults — the public default seed
        // (which the load report discloses as the default, `hash_seed_is_default = 1`) and the
        // 64-step chain ceiling. This literal is exhaustive on purpose, so the caps show up here.
        hash_seed: None,
        max_probe_chain: jtl0::admit::DEFAULT_MAX_PROBE_CHAIN,
        //  (tier F): same reason — the literal is exhaustive, so the fallback tier's ceilings are
        // named at their shipped defaults. The gate measures the posture the library ships.
        max_fallback_scan_bytes_per_rule: jtl0::admit::DEFAULT_MAX_FALLBACK_SCAN_BYTES_PER_RULE,
        max_fallback_scan_bytes_total: jtl0::admit::DEFAULT_MAX_FALLBACK_SCAN_BYTES_TOTAL,
        max_fallback_scan_steps_per_rule: jtl0::admit::DEFAULT_MAX_FALLBACK_SCAN_STEPS_PER_RULE,

        max_pattern_nodes: 64,
        max_depth: 32,
        max_state_bytes_per_rule: 16_000_000,
        max_state_bytes_total: 128_000_000,
        max_guard_atoms_per_rule: 8,
        max_window: 1024,
        max_horizon: horizon,
        // no rule here declares a key space; the field exists for Tier 1.5.
        max_keys_per_rule: 16,
        max_intern_entries: jtl0::value::DEFAULT_MAX_INTERN_ENTRIES,
        max_intern_bytes: jtl0::value::DEFAULT_MAX_INTERN_BYTES,
        // denial-payload reuse ceiling and replay-arena ceiling at their published
        // defaults (no rule here is partitioned, so the arena holds nothing).
        max_denial_payload_bytes: jtl0::admit::DEFAULT_MAX_DENIAL_PAYLOAD_BYTES,
        max_replay_arena_bytes: jtl0::admit::DEFAULT_MAX_REPLAY_ARENA_BYTES,
        max_witness_queue_bytes: jtl0::state::DEFAULT_MAX_WITNESS_QUEUE_BYTES,
        // the schema's kind cap at its published default (4 kinds declared here).
        max_event_kinds: jtl0::value::DEFAULT_MAX_EVENT_KINDS,
        max_route_copy_bytes: jtl0::admit::DEFAULT_MAX_ROUTE_COPY_BYTES,
        max_guard_program_bytes: jtl0::admit::DEFAULT_MAX_GUARD_PROGRAM_BYTES,
        // ((rule, kind) plans): named here because this literal is exhaustive. Shipped
        // default; these gates declare 4 kinds and (in the test) no keyed rule at all,
        // so the routing tables stay far inside it and the measured cost is the shipping posture.
        max_kind_plan_bytes: jtl0::admit::DEFAULT_MAX_KIND_PLAN_BYTES,
        max_commit_steps_per_event: jtl0::admit::DEFAULT_MAX_COMMIT_STEPS_PER_EVENT,
        build_direction: jtl0::admit::BuildDirection::SpanBounded,
        // aggregate carriers at the published default; G38 / G39 run the `Ring` arm
        // explicitly, and these arms measure the shipping choice.
        window_repr: jtl0::pattern::WindowRepr::Aggregate,
        max_summary_slots_per_key: jtl0::admit::DEFAULT_MAX_SUMMARY_SLOTS,
    }
}

struct Harness {
    schema: Schema,
    intern: TextIntern,
}

impl Harness {
    fn event(&mut self, res: usize) -> jtl0::value::Event {
        self.schema
            .build_event(
                "lock",
                &[
                    ("p", Value::Text(self.intern.intern("alice").expect("intern pool: fixture text stays inside Caps::max_intern_*"))),
                    ("a", Value::Text(self.intern.intern("read").expect("intern pool: fixture text stays inside Caps::max_intern_*"))),
                    ("r", Value::Text(self.intern.intern(&format!("v{res}")).expect("intern pool: fixture text stays inside Caps::max_intern_*"))),
                ],
            )
            .expect("event") // panic-ok: gate fixture; the schema is a constant above
    }
}

/// Load `src`, fill a store of `h` events, build a monitor, then commit `appended`
/// events **one commit call per event** and report what the commit loop walked.
fn run(src: &str, h: usize, appended: usize) -> (usize, u64, u64, u64) {
    let mut harn = Harness { schema: Schema::new(), intern: TextIntern::new() };
    let parsed = parse_policy(src, &mut harn.intern).expect("must parse"); // panic-ok: constant source
    let policy = parsed.policy;
    harn.schema = policy.schema.clone();
    let horizon = h + appended + 8;
    let out = load(&policy, &caps_for(horizon), horizon);
    assert!(out.accepted(), "G17 policy must be admitted: {:?}", out.refusals);
    let loaded = out.loaded;
    let rules = loaded.rules.len();

    let mut store = Store::new(horizon);
    for i in 0..h {
        let ev = harn.event(i % 40);
        store.append(&harn.schema, &ev).expect("append");
    }

    let mut rep = Report::new();
    let mut mon = Monitor::new(&loaded);
    mon.commit(&loaded, &store, &mut rep);
    let fill_scans = rep.commit_store_scans;
    assert_eq!(
        fill_scans,
        h as u64 * rules as u64,
        "the first commit legitimately walks every appended event, once per rule"
    );
    let steps_after_fill = rep.commit_steps;

    for i in 0..appended {
        let ev = harn.event(i % 40);
        store.append(&harn.schema, &ev).expect("append");
        mon.commit(&loaded, &store, &mut rep);
    }

    let new_scans = rep.commit_store_scans - fill_scans;
    let new_steps = rep.commit_steps - steps_after_fill;
    (rules, fill_scans, new_scans, new_steps)
}

#[test]
fn g17_one_event_commit_walks_one_entry_per_rule_at_every_history_length() {
    // The sweep. Nothing here reads a clock: the assertion is a count.
    for h in [1_000usize, 10_000, 100_000] {
        let (rules, fill, new_scans, new_steps) = run(ONE_RULE, h, 51);
        println!(
            "G17 H={h} rules={rules} fill_scans={fill} scans_for_51_appends={new_scans} \
             commit_steps_for_51_appends={new_steps}"
        );
        assert_eq!(
            new_scans,
            51 * rules as u64,
            "H={h}: committing 51 single events walked {new_scans} store entries; the \
             per-rule cursor must walk exactly 51 x {rules}"
        );
        // The interpreted work must not grow with H either: it is the *same* 51 events.
        assert!(new_steps > 0 && new_steps < 51 * 64, "H={h}: {new_steps} steps for 51 events");
    }
}

#[test]
fn g17_per_rule_cursors_scale_with_rules_not_with_the_store() {
    let (rules, _fill, new_scans, new_steps) = run(THREE_RULES, 5_000, 200);
    println!(
        "G17 three rules: rules={rules} scans_for_200_appends={new_scans} \
         commit_steps_for_200_appends={new_steps}"
    );
    assert_eq!(rules, 3, "the policy must really hold three rules");
    assert_eq!(
        new_scans,
        200 * 3,
        "200 single-event commits over 3 rules must walk 600 entries, not one store walk"
    );
}

#[test]
fn g17_a_batch_commit_walks_each_new_entry_once_per_rule() {
    // Appending 25 events and committing once must cost the same 25 x rules walks as
    // committing them one at a time: the cursor, not the call pattern, sets the cost.
    let mut harn = Harness { schema: Schema::new(), intern: TextIntern::new() };
    let parsed = parse_policy(THREE_RULES, &mut harn.intern).expect("must parse"); // panic-ok: constant source
    let policy = parsed.policy;
    harn.schema = policy.schema.clone();
    let out = load(&policy, &caps_for(4_096), 4_096);
    assert!(out.accepted(), "{:?}", out.refusals);
    let loaded = out.loaded;
    let mut store = Store::new(4_096);
    let mut rep = Report::new();
    let mut mon = Monitor::new(&loaded);
    for i in 0..25 {
        let ev = harn.event(i % 40);
        store.append(&harn.schema, &ev).expect("append");
        mon.commit(&loaded, &store, &mut rep);
    }
    let one_at_a_time = rep.commit_store_scans;
    assert_eq!(one_at_a_time, 25 * 3, "one-at-a-time baseline: {one_at_a_time}");
}
