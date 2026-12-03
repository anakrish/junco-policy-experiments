// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G17 (wall-clock arm) — `Monitor::commit` must cost the same per committed
//! event whatever the store length is.**
//!
//! The claim is "one derivative
//! step per rule per committed event, resumed from the rule's own endpoint-free slot".
//! The behaviour this gate was written against was 260 ns / event at H=1 000 and 32.3 µs / event at
//! H=100 000 — a ~124x slope, i.e. the commit loop rescanned the store instead
//! resuming each rule's cursor. That is the same failure class the endpoint-free slot
//! exists to prevent, so it is gated as a design bug.
//!
//! This is the *wall-clock* arm of G17; the machine-independent arm is
//! `tests/g17_scaling.rs` (it asserts the step and store-scan counts). The policy, rule,
//! caps and arms are the same fixture as the external scaling harness, so the numbers stay
//! comparable with it. That harness is frozen, so this binary plus
//! `tools/g17-run.sh` (containment: flock + systemd-run + taskset, 3 reps) is the
//! reproducible form of the gate.
//!
//!   cargo run --release --example g17_scaling -- 1000 10000 100000
//!
//! Exit status: 0 green, 1 red. Red means the median per-event commit cost at
//! H=100 000 is more than 1.5x the median at H=1 000.

use std::time::Instant;

use jtl0::admit::{load, Caps};
use jtl0::eval::Monitor;
use jtl0::parse::parse_policy;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Schema, TextIntern, Value};

const RULE: &str = "r1";
/// Appends per arm. Each append is followed by exactly one `commit` of exactly one new
/// event, which is the arm whose cost must not depend on H.
const APPENDS: usize = 51;
const RATIO_LIMIT: f64 = 1.5;

fn source() -> String {
    "event lock(p: text, a: text, r: text)\nguard g0 { r == \"v0\" }\nguard g1 { r == \"v1\" }\n\
     forbid r1 on lock g0 ; all* ; g1 ;\n"
        .to_string()
}

fn ev(
    schema: &Schema,
    intern: &mut TextIntern,
    who: &str,
    act: &str,
    res: usize,
) -> jtl0::value::Event {
    schema
        .build_event(
            "lock",
            &[
                (
                    "p",
                    Value::Text(
                        intern
                            .intern(who)
                            .expect("intern pool: fixture text stays inside Caps::max_intern_*"),
                    ),
                ),
                (
                    "a",
                    Value::Text(
                        intern
                            .intern(act)
                            .expect("intern pool: fixture text stays inside Caps::max_intern_*"),
                    ),
                ),
                (
                    "r",
                    Value::Text(
                        intern
                            .intern(&format!("v{res}"))
                            .expect("intern pool: fixture text stays inside Caps::max_intern_*"),
                    ),
                ),
            ],
        )
        .expect("event") // panic-ok: gate binary, not a user-input path; the schema is a constant
}

fn median(v: &[u128]) -> u128 {
    let mut v = v.to_vec();
    v.sort_unstable();
    v[v.len() / 2]
}

fn main() {
    let args: Vec<usize> = std::env::args()
        .skip(1)
        .map(|a| a.parse().expect("H must be a number")) // panic-ok: gate binary argument list
        .collect();
    let hs = if args.is_empty() {
        vec![1_000usize, 10_000, 100_000]
    } else {
        args
    };

    let mut intern = TextIntern::new();
    let parsed = parse_policy(&source(), &mut intern).expect("must parse"); // panic-ok: constant source
    let policy = parsed.policy;
    let schema: Schema = policy.schema.clone();

    let mut per_h: Vec<(usize, u128, u64, u64)> = Vec::new();
    let mut n_rules = 0usize;
    for &h in &hs {
        let horizon = h + 1024;
        // Caps raised exactly as `jtl0_e4` does, so the load is admitted at every H.
        let caps = Caps {
            // 3': time-extent caps at their shipped defaults (exhaustive literals stay exhaustive).
            max_time_window: None,
            require_time_extent: false,
            derive_default_rate: false,
            key_state_window: 0,
            // raised with the other state caps, so this runner's posture is fixed across
            // H (the shape G17 prices is commit cost, not the key-state ceiling). The
            // directory is opt-in**, so both ceilings are named here rather than inherited: the pair is
            // per-rule and per-policy, and neither default spends either.
            max_key_state_bytes_per_rule: 64_000_000,
            // the posture-named ceiling for `within(T)` rules is named at the same number,
            // so this runner's posture stays fixed across H and nothing is inherited from a default.
            // No rule in this gate declares a time extent, so the measured commit curve is unchanged.
            max_key_state_bytes_per_timed_rule: 64_000_000,
            max_key_state_bytes_total: 64_000_000,
            // the key-table byte ceiling is named rather than inherited, so this runner's posture is
            // fixed across H. It is published beside the measured `key_table_bytes` and charged by
            // nothing, so the commit curve this lane measures is unchanged.
            max_key_table_bytes: jtl0::admit::DEFAULT_MAX_KEY_TABLE_BYTES,
        // : key-content ceilings at their shipped defaults (this literal is exhaustive).
        max_key_bytes: jtl0::admit::DEFAULT_MAX_KEY_BYTES,
        max_keys_total: jtl0::admit::DEFAULT_MAX_KEYS_TOTAL,
        max_key_bytes_total: jtl0::admit::DEFAULT_MAX_KEY_BYTES_TOTAL,
        // The probe posture at its shipped defaults — the public default seed
        // (which the load report discloses as the default, `hash_seed_is_default = 1`) and the
        // 64-step chain ceiling. This literal is exhaustive on purpose, so the caps show up here.
        hash_seed: None,
        max_probe_chain: jtl0::admit::DEFAULT_MAX_PROBE_CHAIN,
            // **tier F: the exact-scan fallback is named at its shipped default rather than
            // inherited, so this runner's posture is fixed across H. It prices the *decide* path, not
            // commit, so G17's curve is unaffected; a rule whose carrier the default cap would not
            // pay for is unarmed and says so (`fallback_rules_disarmed`).
            max_fallback_scan_bytes_per_rule: jtl0::admit::DEFAULT_MAX_FALLBACK_SCAN_BYTES_PER_RULE,
            max_fallback_scan_bytes_total: jtl0::admit::DEFAULT_MAX_FALLBACK_SCAN_BYTES_TOTAL,
            max_fallback_scan_steps_per_rule: jtl0::admit::DEFAULT_MAX_FALLBACK_SCAN_STEPS_PER_RULE,
            max_field_pool_bytes: jtl0::store::DEFAULT_STORE_FIELD_POOL_BYTES,
        // the per-value content ceiling, named here for the same reason: the literal is exhaustive.
        // Shipped default, and every value these arms append is a short interned text, so the
        // measured commit cost is the posture the library ships.
        max_value_bytes: jtl0::store::DEFAULT_MAX_VALUE_BYTES,
            max_rules: 8,
            key_materialization: jtl0::admit::KeyMaterialization::Lazy,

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
            // the denial-payload reuse ceiling and the replay-arena ceiling, at their
            // published defaults (no rule here is partitioned, so the arena holds nothing).
            max_denial_payload_bytes: jtl0::admit::DEFAULT_MAX_DENIAL_PAYLOAD_BYTES,
            max_replay_arena_bytes: jtl0::admit::DEFAULT_MAX_REPLAY_ARENA_BYTES,
            max_witness_queue_bytes: jtl0::state::DEFAULT_MAX_WITNESS_QUEUE_BYTES,
            max_event_kinds: jtl0::value::DEFAULT_MAX_EVENT_KINDS,
            max_route_copy_bytes: jtl0::admit::DEFAULT_MAX_ROUTE_COPY_BYTES,
            max_guard_program_bytes: jtl0::admit::DEFAULT_MAX_GUARD_PROGRAM_BYTES,
            // ((rule, kind) plans): named here because this literal is exhaustive. Shipped
            // default; these gates declare 4 kinds and (in the test) no keyed rule at all,
            // so the routing tables stay far inside it and the measured cost is the shipping posture.
            max_kind_plan_bytes: jtl0::admit::DEFAULT_MAX_KIND_PLAN_BYTES,
            max_commit_steps_per_event: jtl0::admit::DEFAULT_MAX_COMMIT_STEPS_PER_EVENT,
            build_direction: jtl0::admit::BuildDirection::SpanBounded,
            // aggregate carriers at the published default.
            window_repr: jtl0::pattern::WindowRepr::Aggregate,
            max_summary_slots_per_key: jtl0::admit::DEFAULT_MAX_SUMMARY_SLOTS,
        };
        let out = load(&policy, &caps, horizon);
        assert!(
            out.accepted(),
            "rule must be admitted at H={h}: {:?}",
            out.refusals
        );
        let loaded = out.loaded;
        n_rules = loaded.rules.len();

        let mut store = Store::new(horizon);
        for i in 0..h {
            store
                .append(&schema, &ev(&schema, &mut intern, "alice", "read", i % 40))
                .expect("append"); // panic-ok: horizon is h+1024 by construction
        }

        let mut rep = Report::new();
        let mut mon = Monitor::new(&loaded);
        mon.commit(&loaded, &store, &mut rep);
        let warmup_steps = rep.commit_steps;
        let warmup_scans = rep.commit_store_scans;

        // arm: one append, then one commit of exactly that one event.
        let mut costs: Vec<u128> = Vec::with_capacity(APPENDS);
        for i in 0..APPENDS {
            store
                .append(&schema, &ev(&schema, &mut intern, "carol", "read", i % 40))
                .expect("append");
            let t = Instant::now();
            mon.commit(&loaded, &store, &mut rep);
            costs.push(t.elapsed().as_nanos());
        }
        let med = median(&costs);
        let lo = *costs.iter().min().unwrap_or(&0);
        let hi = *costs.iter().max().unwrap_or(&0);
        let steps = rep.commit_steps - warmup_steps;
        let scans = rep.commit_store_scans - warmup_scans;
        println!(
            "G17 H={h} commit_median_ns={med} commit_min_ns={lo} commit_max_ns={hi} \
             appended={APPENDS} commit_steps={steps} commit_store_scans={scans} \
             ns_per_appended_event={med}"
        );
        println!(
            "KV tag=g17_H{h} H={h} median_ns={med} min_ns={lo} max_ns={hi} append_count={APPENDS} \
             commit_steps={steps} commit_store_scans={scans}"
        );
        per_h.push((h, med, steps, scans));
    }

    let base = per_h.first().expect("at least one H");
    let top = per_h.last().expect("at least one H");
    let ratio = top.1 as f64 / (base.1.max(1)) as f64;
    // Steps must be linear in *appended* events (3 steps per rule per event for this
    // rule), and the scan count must equal the appended count, not the store length.
    let steps_per_event = top.2 as f64 / APPENDS as f64;
    let scans_per_event = top.3 as f64 / APPENDS as f64;
    println!(
        "G17 ratio(H={}/H={}) = {:.3} (limit {RATIO_LIMIT}); steps_per_appended_event = \
         {steps_per_event:.3}; store_scans_per_appended_event = {scans_per_event:.3} \
         (must be 1.0: the commit loop may not rescan the store)",
        top.0, base.0, ratio
    );
    let flat = ratio <= RATIO_LIMIT;
    let no_rescan = scans_per_event <= (n_rules as f64) * 1.001;
    if flat && no_rescan {
        println!("G17 GREEN");
    } else {
        println!(
            "G17 RED: flat={flat} (ratio {ratio:.3} > {RATIO_LIMIT}), no_rescan={no_rescan} \
             (scans/event {scans_per_event:.3} vs {n_rules} rule(s))"
        );
        std::process::exit(1);
    }
}
