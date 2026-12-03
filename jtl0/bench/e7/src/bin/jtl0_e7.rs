// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

// E7 (jtl0 side) — the windowed keyed head-to-head, directory ARMED.
//
// Arm = posture. One process per posture, so RSS is attributable to that posture and to
// nothing else in the process:
//
//   W128     Caps { key_state_window: 128, max_key_state_bytes_per_rule: 8_000_000, .. }
//   W512     the same at W = 512
//   default  Caps::default() plus the declared key cap: key_state_window = 0 and the state
//            directory DISARMED (max_key_state_bytes_per_rule = 0). The count posture: the
//            window is the key's newest own events wherever they sit. Context only — the
//            point of this run is the armed posture above.
//
// Rule (jtl0's own, written in jtl0's surface): `forbid hot_key` =
// `past(1, 4, n == 1)` on kind `ev`, `partitioned(["who","where"], &[])`.
//
//   jtl0_e7 [trace_dir] [arm]     trace_dir default: results/e7-trace, arm default: W128
#[path = "../common.rs"]
mod common;
#[path = "../e7_common.rs"]
mod e7;

use jtl0::admit::{load, Caps, Mode, Policy, Rule};
use jtl0::eval::{Monitor, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::{field_pool_bytes_for, Store};
use jtl0::value::{Event, Schema, Sort, TimeUnit, Value};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::time::Instant;

const HORIZON: usize = 8_448;
const RULE: &str = "hot_key";
const BUDGET: usize = 2_000_000;

/// `timed` declares a millisecond time basis: the T arm's rule is `within(128)` on stamps the harness
/// assigns itself (1 ms per event, oldest first), so the window is exactly 128 positions wide — the same
/// evidence span the W128 arm declares by position. The trace bytes are unchanged: `trace.jsonl` has no
/// timestamp field, so the stamp is derived from append order, which is fixed for both engines.
fn schema(timed: bool) -> Schema {
    let mut s = Schema::new();
    s.add_kind(
        "ev",
        &[("who", Sort::Int), ("where", Sort::Int), ("n", Sort::Int)],
    )
    .unwrap();
    if timed {
        s.declare_time_unit(TimeUnit::Millis);
    }
    s
}

fn policy(timed: bool, t_ms: i64) -> Policy {
    let mut p = Policy::new(schema(timed));
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    let rule = Rule::new(RULE, Mode::Forbid, pattern::past(1, 4, hot))
        .on_kind(0)
        .partitioned(&["who", "where"], &[]);
    p.add_rule(if timed { rule.within(t_ms) } else { rule });
    p
}

/// The window we want is 128 positions; at 1 ms per event that is `within(128)`.
const T_MS: i64 = 128;

/// A `T*` arm's declared extent in ms, read off the arm name: `T128` and `T128R` declare
/// `within(128)`, `T512R` declares `within(512)`, `T4096R` declares `within(4096)`. The published
/// arms (`W128`, `W512`, `D128`, `default`, `T128`) keep the extents they were published with; the
/// `R` arms exist to price the same fixture with the hot keys **resident** (see `caps_for`).
fn t_extent(arm: &str) -> Option<i64> {
    if !arm.starts_with('T') {
        return None;
    }
    let digits: String = arm
        .chars()
        .skip(1)
        .take_while(|c| c.is_ascii_digit())
        .collect();
    digits.parse::<i64>().ok()
}

fn ev3(who: i64, where_: i64, n: i64, stamp: i64, timed: bool) -> Event {
    if timed {
        Event::at(
            0,
            vec![Value::Int(who), Value::Int(where_), Value::Int(n)],
            stamp,
        )
    } else {
        Event::new(0, vec![Value::Int(who), Value::Int(where_), Value::Int(n)])
    }
}

fn caps_for(arm: &str) -> Caps {
    // (window, per-rule state-directory byte cap). The byte cap governs ARMING, not
    // admissibility: `admit` disarms a directory whose charge exceeds it and publishes
    // `key_state_disarmed_rules = 1`. At this run's horizon (8 448 retained positions) the
    // 196_608 B figure that arms a directory at the default 4 096-position horizon does NOT
    // arm one, so `D128` is the measured "the task's cap, disarmed" posture and W128/W512
    // are the armed posture with a cap that fits this horizon.
    let (window, dir_bytes) = match arm {
        "W128" => (128usize, 8_000_000usize),
        "W512" => (512, 8_000_000),
        "D128" => (128, 196_608),
        "default" => (0, 0),
        // S1's posture: NO position window (the floor is time), the directory cap the queue cites, and the
        // derived default rate so the rule's honoured window bounds the directory size.
        "T128" => (0, 196_608),
        // The resident arms: the same T posture with `max_keys_per_rule` raised to 4 096, so the
        // fixture's hot keys are bound (resident tier) rather than over cap (directory tier).
        a if a.starts_with('T') && a.ends_with('R') && t_extent(a).is_some() => (0, 196_608),
        other => panic!(
            "unknown arm `{other}` (W128 | W512 | D128 | default | T128 | T128R | T512R | T4096R)"
        ),
    };
    let resident = arm.ends_with('R');
    let max_window = match t_extent(arm) {
        // A `T*` arm honours its own declared extent; the published T128 keeps 1 024.
        Some(t) if t > 1_024 => t as usize,
        _ => 1_024,
    };
    Caps {
        max_keys_per_rule: if resident { 4_096 } else { 16 },
        max_key_state_bytes_per_rule: dir_bytes,
        key_state_window: window,
        // The T arm arms the directory through S1's bound: rate implied (1 event/ms) x within(128) = 128
        // positions, priced far under the cap named below.
        derive_default_rate: arm.starts_with('T'),
        max_fallback_scan_steps_per_rule: 1_000_000,
        max_horizon: HORIZON,
        max_window,
        max_state_bytes_per_rule: 262_144,
        max_state_bytes_total: 2_097_152,
        max_field_pool_bytes: field_pool_bytes_for(HORIZON, 3),
        ..Caps::default()
    }
}

fn snap(rep: &Report) -> e7::CounterAcc {
    e7::CounterAcc {
        decisions: 1,
        decision_steps: rep.decision_steps,
        rebuild_events: rep.rebuild_events,
        partition_rebuilds: rep.partition_rebuilds,
        dir_probes: rep.key_state_dir_probes,
        dir_reposts: rep.key_state_dir_reposts,
        fallback_scans: rep.fallback_scans,
        fallback_probes: rep.fallback_scan_probes,
        fallback_answers: rep.fallback_answers,
        keys_over_cap: rep.keys_over_cap,
        uncert_key_cap: rep.uncertified_key_cap,
        replay_positions_examined: rep.replay_positions_examined,
        replay_own_events: rep.replay_own_events,
        fold_charges: rep.fold_charges,
        directory_postings_used: rep.directory_postings_used,
    }
}

fn minus(a: &e7::CounterAcc, b: &e7::CounterAcc) -> e7::CounterAcc {
    e7::CounterAcc {
        decisions: a.decisions - b.decisions,
        decision_steps: a.decision_steps - b.decision_steps,
        rebuild_events: a.rebuild_events - b.rebuild_events,
        partition_rebuilds: a.partition_rebuilds - b.partition_rebuilds,
        dir_probes: a.dir_probes - b.dir_probes,
        dir_reposts: a.dir_reposts - b.dir_reposts,
        fallback_scans: a.fallback_scans - b.fallback_scans,
        fallback_probes: a.fallback_probes - b.fallback_probes,
        fallback_answers: a.fallback_answers - b.fallback_answers,
        keys_over_cap: a.keys_over_cap - b.keys_over_cap,
        uncert_key_cap: a.uncert_key_cap - b.uncert_key_cap,
        replay_positions_examined: a.replay_positions_examined - b.replay_positions_examined,
        replay_own_events: a.replay_own_events - b.replay_own_events,
        fold_charges: a.fold_charges - b.fold_charges,
        directory_postings_used: a.directory_postings_used - b.directory_postings_used,
    }
}

fn fnv(text: &str) -> u32 {
    let mut h: u32 = 2_166_136_261;
    for b in text.bytes() {
        h ^= b as u32;
        h = h.wrapping_mul(16_777_619);
    }
    h
}

fn main() {
    common::self_limits();
    let mut args = std::env::args().skip(1);
    let dir = args
        .next()
        .unwrap_or_else(|| "results/e7-trace".to_string());
    let arm = args.next().unwrap_or_else(|| "W128".to_string());
    let trace_dir = format!("{dir}/trace.jsonl");
    let grid_path = format!("{dir}/candidates.json");

    // A `T*` arm is the time posture: stamps assigned by the harness at 1 ms per event, a `within(128)` rule,
    // and retention done by jtl0's own tick (`Monitor::retain_window`) rather than by a hand-placed
    // `truncate_front`. Nothing about the trace bytes or the ask grid changes, so the shapes stay comparable.
    let timed = arm.starts_with('T');
    let t_ms = t_extent(&arm).unwrap_or(T_MS);
    let caps = caps_for(&arm);
    let declared = format!(
        "key_state_window={} max_key_state_bytes_per_rule={} max_keys_per_rule={} max_fallback_scan_steps_per_rule={} max_horizon={} max_window={} max_state_bytes_per_rule={} max_state_bytes_total={} max_field_pool_bytes={} key_materialization={:?} window_repr={:?} build_direction={:?}",
        caps.key_state_window,
        caps.max_key_state_bytes_per_rule,
        caps.max_keys_per_rule,
        caps.max_fallback_scan_steps_per_rule,
        caps.max_horizon,
        caps.max_window,
        caps.max_state_bytes_per_rule,
        caps.max_state_bytes_total,
        caps.max_field_pool_bytes,
        caps.key_materialization,
        caps.window_repr,
        caps.build_direction,
    );
    let out = load(&policy(timed, t_ms), &caps, HORIZON);
    if !out.accepted() {
        println!("FATAL engine=jtl0 arm={arm} refusals={:?}", out.refusals);
        std::process::exit(4);
    }
    let lr = &out.report;
    common::kv(
        "e7_config",
        &format!(
            "engine=jtl0 arm={arm} horizon={HORIZON} caps {{ {declared} }} \
             load_key_state_reserve={} key_state_rules={} key_state_disarmed={} \
             fallback_armed={} fallback_disarmed={} scan_charge_refused={}",
            lr.key_state_reserve_bytes,
            lr.key_state_rules,
            lr.key_state_disarmed_rules,
            lr.fallback_rules_armed,
            lr.fallback_rules_disarmed,
            lr.fallback_scan_charge_refused,
        ),
    );

    let loaded = &out.loaded;
    let mut store = Store::new(HORIZON);
    let mut mon = Monitor::new(loaded);
    let mut rep = Report::new();
    let schema = schema(timed);

    let ops = e7::load_trace(&trace_dir);
    let grid: HashMap<String, e7::Cand> = e7::load_grid(&grid_path)
        .into_iter()
        .map(|c| (c.id.clone(), c))
        .collect();

    let mut shapes: BTreeMap<String, e7::Shape> = BTreeMap::new();
    let mut seen_keys: HashSet<(i64, i64)> = HashSet::new();
    let mut reason_registry: HashSet<(String, u32)> = HashSet::new();

    let mut append_ns: Vec<u128> = Vec::new();
    let mut make_ns: Vec<u128> = Vec::new();
    let mut candidate_make_ns: Vec<u128> = Vec::new();
    let mut commit_ns: Vec<u128> = Vec::new();
    let mut retention_ns: Vec<u128> = Vec::new();
    let mut repost_per_cut: Vec<u64> = Vec::new();
    let mut events = 0usize;
    let mut cuts = 0usize;
    let mut pending = 0usize;
    let mut last_round = usize::MAX;
    let mut asks = 0usize;
    let mut denied = 0usize;
    let mut uncert = 0usize;

    for op in &ops {
        match op {
            e7::Op::Ev(e) => {
                let t = Instant::now();
                let event = ev3(e.who, e.where_, e.n, events as i64, timed);
                make_ns.push(t.elapsed().as_nanos());
                let t = Instant::now();
                store
                    .append_owned(&schema, event)
                    .expect("append must fit the declared pool");
                append_ns.push(t.elapsed().as_nanos());
                events += 1;
                pending += 1;
            }
            e7::Op::Cut { k, .. } => {
                if pending > 0 {
                    let t = Instant::now();
                    mon.commit(loaded, &store, &mut rep);
                    commit_ns.push(t.elapsed().as_nanos());
                    pending = 0;
                }
                let reposts_before = rep.key_state_dir_reposts;
                let t = Instant::now();
                if timed {
                    // The tick, not a hand-placed cut: it cuts to what the policy can honour at the newest
                    // committed stamp, which is the posture S1 is about.
                    mon.retain_window(loaded, &mut store, 8_000_000, &mut rep)
                        .expect("retention tick must finish");
                } else {
                    store.truncate_front(*k);
                    if let Err(error) = mon.rebuild(loaded, &store, 8_000_000, &mut rep) {
                        println!("REFUSE side=jtl0 arm={arm} site=rebuild error={error:?}");
                    }
                }
                retention_ns.push(t.elapsed().as_nanos());
                repost_per_cut.push(rep.key_state_dir_reposts - reposts_before);
                cuts += 1;
            }
            e7::Op::Ask {
                cand,
                round,
                sample,
            } => {
                if *round != last_round {
                    if pending > 0 {
                        let t = Instant::now();
                        mon.commit(loaded, &store, &mut rep);
                        commit_ns.push(t.elapsed().as_nanos());
                        pending = 0;
                    }
                    last_round = *round;
                }
                let c = grid.get(cand).expect("candidate in grid");
                let key = (c.who, c.where_);
                let tier_key = format!(
                    "{}_{}",
                    c.shape,
                    if seen_keys.contains(&key) {
                        "warm"
                    } else {
                        "cold"
                    }
                );
                let shape = shapes
                    .entry(tier_key)
                    .or_insert_with(|| e7::Shape::new(&format!("jtl0 {arm}")));
                let before = snap(&rep);
                let t = Instant::now();
                let cev = ev3(c.who, c.where_, c.n, events as i64, timed);
                candidate_make_ns.push(t.elapsed().as_nanos());
                let t = Instant::now();
                let v = mon.decide(loaded, &store, RULE, &cev, BUDGET, &mut rep);
                let cost = t.elapsed().as_nanos();
                let after = snap(&rep);
                shape.costs.push(cost);
                shape.counters.add(&minus(&after, &before));
                seen_keys.insert(key);
                asks += 1;
                let (label, rendered) = match &v {
                    Verdict::Allow => ("allow", "allow".to_string()),
                    Verdict::Deny(d) => {
                        denied += 1;
                        ("deny", format!("{d:?}"))
                    }
                    Verdict::Uncertified(u) => {
                        uncert += 1;
                        ("uncert", format!("{u:?}"))
                    }
                };
                let rd = fnv(&rendered);
                println!(
                    "VERD side=jtl0 arm={arm} round={round} cand={cand} v={label} rd={rd:x} sample={sample} store_len={}",
                    store.entries().len()
                );
                if !reason_registry.contains(&(cand.clone(), rd)) {
                    reason_registry.insert((cand.clone(), rd));
                    println!(
                        "REASON side=jtl0 arm={arm} cand={cand} rd={rd:x} text={}",
                        e7::jtl0_label(&rendered)
                    );
                }
            }
        }
    }
    if pending > 0 {
        let t = Instant::now();
        mon.commit(loaded, &store, &mut rep);
        commit_ns.push(t.elapsed().as_nanos());
    }

    // ---- per-shape decision rows -------------------------------------------------------
    for (name, s) in &shapes {
        let n = s.costs.len().max(1) as f64;
        common::samples(&format!("e7j_{arm}_{}", name.replace(' ', "_")), &s.costs);
        common::kv(
            &format!("e7j_{}_{}", arm, name.replace(' ', "_")),
            &format!(
                "engine=jtl0 n={} median_ns={} decision_steps={:.2} rebuild_events={:.2} \
                 partition_rebuilds={:.2} dir_probes={:.2} dir_reposts={} fallback_scans={:.2} \
                 fallback_probes={:.2} fallback_answers={:.2} keys_over_cap={:.2} uncert_key_cap={:.2} \
                 replay_positions_examined={:.2} replay_own_events={:.2} fold_charges={:.2} \
                 directory_postings_used={:.2}",
                s.costs.len(),
                common::median(&s.costs),
                s.counters.decision_steps as f64 / n,
                s.counters.rebuild_events as f64 / n,
                s.counters.partition_rebuilds as f64 / n,
                s.counters.dir_probes as f64 / n,
                s.counters.dir_reposts,
                s.counters.fallback_scans as f64 / n,
                s.counters.fallback_probes as f64 / n,
                s.counters.fallback_answers as f64 / n,
                s.counters.keys_over_cap as f64 / n,
                s.counters.uncert_key_cap as f64 / n,
                s.counters.replay_positions_examined as f64 / n,
                s.counters.replay_own_events as f64 / n,
                s.counters.fold_charges as f64 / n,
                s.counters.directory_postings_used as f64 / n,
            ),
        );
    }

    // ---- ingest ------------------------------------------------------------------------
    common::samples(&format!("e7j_{arm}_ingest_append"), &append_ns);
    common::samples(&format!("e7j_{arm}_ingest_make_event"), &make_ns);
    common::samples(
        &format!("e7j_{arm}_candidate_make_event"),
        &candidate_make_ns,
    );
    common::samples(&format!("e7j_{arm}_ingest_commit_round"), &commit_ns);
    common::samples(&format!("e7j_{arm}_ingest_retention"), &retention_ns);
    let append_total: u128 = append_ns.iter().sum();
    let make_total: u128 = make_ns.iter().sum();
    let commit_total: u128 = commit_ns.iter().sum();
    let retention_total: u128 = retention_ns.iter().sum();
    let reposts = rep.key_state_dir_reposts;
    common::kv(
        "e7j_ingest",
        &format!(
            "engine=jtl0 arm={arm} events={events} rounds={rounds} cuts={cuts} append_ns_per_event={apc} commit_ns_per_event={cmc} retention_ns_per_event={rnc} ingest_ns_per_event={tot} ingest_including_construction_ns_per_event={with_make} key_state_dir_reposts={reposts} repost_postings_per_event={ppe:.3} repost_postings_per_cut={ppc}",
            rounds = commit_ns.len(),
            cuts = cuts,
            apc = append_total / events.max(1) as u128,
            cmc = commit_total / events.max(1) as u128,
            rnc = retention_total / events.max(1) as u128,
            tot = (append_total + commit_total + retention_total) / events.max(1) as u128,
            with_make = (make_total + append_total + commit_total + retention_total) / events.max(1) as u128,
            reposts = reposts,
            ppe = reposts as f64 / events.max(1) as f64,
            ppc = reposts / cuts.max(1) as u64,
        ),
    );

    // ---- bytes -------------------------------------------------------------------------
    common::kv(
        "e7j_bytes",
        &format!(
            "engine=jtl0 arm={arm} rss_kib={} state_bytes_predicted={} state_bytes_measured={} \
             state_bytes_held={} key_table_bytes={} key_state_bytes={} key_state_reserve_bytes={} \
             monitor_measured_state_bytes={} monitor_key_table_bytes={} keys_live={} \
             keys_over_cap={} distinct_keys={} store_len={} intern_entries={} intern_bytes={} \
             store_field_pool_bytes={} store_approx_bytes={}",
            common::rss_kib(),
            rep.state_bytes_predicted,
            rep.state_bytes_measured,
            rep.state_bytes_held,
            rep.key_table_bytes,
            rep.key_state_bytes,
            rep.key_state_reserve_bytes,
            mon.measured_state_bytes(),
            mon.key_table_bytes(),
            mon.keys_live(),
            mon.keys_over_cap(),
            rep.distinct_keys,
            store.entries().len(),
            rep.intern_entries,
            rep.intern_bytes,
            store.field_pool_bytes(),
            store.approx_bytes(),
        ),
    );
    // ---- published counters ------------------------------------------------------------
    // The point of these is the gap between what the engine **charges** and what the run
    // **holds/walks**, on the arms E7 already measures. Everything here is the engine's own
    // number, read out of the run report: no harness-side allocation accounting, no RSS.
    common::kv(
        "e7j_counters",
        &format!(
            "engine=jtl0 arm={arm} key_table_bytes={} key_table_bytes_peak={} max_key_table_bytes={} \
             key_table_bytes_over_ceiling={} slot_index_probes={} slot_index_probe_steps={} \
             slot_index_probe_len_max={} route_probes={} route_probe_steps={} route_probe_len_max={} \
             kind_name_lookups={} kind_name_probe_steps={} kind_name_probe_len_max={} \
             carrier_slots_reset={} carrier_slots_revalidated={} resident_carriers_kept={} \
             denial_payload_bytes={} denial_payload_bytes_max={} payload_oversize={} \
             store_content_bytes={} store_field_pool_bytes={} store_capacity_retained_bytes={} \
             store_time_index_bytes={} content_over_charged={:.2} capacity_over_content={:.2}",
            rep.key_table_bytes,
            rep.key_table_bytes_peak,
            rep.max_key_table_bytes,
            rep.key_table_bytes_over_ceiling,
            rep.slot_index_probes,
            rep.slot_index_probe_steps,
            rep.slot_index_probe_len_max,
            rep.route_probes,
            rep.route_probe_steps,
            rep.route_probe_len_max,
            rep.kind_name_lookups,
            rep.kind_name_probe_steps,
            rep.kind_name_probe_len_max,
            rep.carrier_slots_reset,
            rep.carrier_slots_revalidated,
            rep.resident_carriers_kept,
            rep.denial_payload_bytes,
            rep.denial_payload_bytes_max,
            rep.payload_oversize,
            rep.store_content_bytes,
            rep.store_field_pool_bytes,
            rep.store_capacity_retained_bytes,
            rep.store_time_index_bytes,
            rep.store_content_bytes as f64 / rep.store_field_pool_bytes.max(1) as f64,
            rep.store_capacity_retained_bytes as f64 / rep.store_content_bytes.max(1) as f64,
        ),
    );
    // The value-content charge: what the retained values hold, what the store
    // charges for them, and the ceiling the declared caps entitle it to hold. Published as its own
    // tag so these rows can never merge with the `e7j_counters` rows logged before the fix.
    // `content_over_charged <= 1.0` is the claim: a charge that is not below the bytes it prices.
    common::kv(
        "e7j_value_charge",
        &format!(
            "engine=jtl0 arm={arm} max_value_bytes(declared)={} store_value_bytes(content)={} \
             store_value_bytes_peak={} store_value_bytes_max={} store_value_refusals={} \
             store_charged_bytes(slots+content)={} store_charged_ceiling_bytes(caps_afford)={} \
             content_over_charged={:.3} charged_over_ceiling={:.4}",
            rep.max_value_bytes,
            rep.store_value_bytes,
            rep.store_value_bytes_peak,
            rep.store_value_bytes_max,
            rep.store_value_refusals,
            rep.store_charged_bytes,
            rep.store_charged_ceiling_bytes,
            rep.store_value_bytes as f64 / rep.store_charged_bytes.max(1) as f64,
            rep.store_charged_bytes as f64 / rep.store_charged_ceiling_bytes.max(1) as f64,
        ),
    );
    common::kv(
        "e7j_verdicts",
        &format!(
            "engine=jtl0 arm={arm} asks={asks} deny={denied} uncert={uncert} allow={}",
            asks - denied - uncert
        ),
    );
}
