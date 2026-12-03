// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G51 — the keyed decide must be flat in the resident key count.**
//!
//! The cost structure measured from the outside is
//! straight line, not a first touch: `OnCommit` decide costs
//! **2 050 / 8 080 / 35 790 / 164 530 ns per decision** at **1 025 / 4 097 / 16 385 / 65 648**
//! resident keys — a fit of `≈ 500 ns + 2.5 ns x keys_live`, against a flat external
//! **135-210 ns / decision**. The named components, each measured at 1 025 / 4 097 / 16 385 keys
//! (ns / call), every one of them on the decide path
//!
//! | term | 1 025 | 4 097 | 16 385 | shape |
//! |---|---|---|---|---|
//! | `PartitionTable::key_table_bytes` | 1 667 | 6 891 | 42 045 | walks `bound` + `routes` |
//! | `PartitionTable::coverage_levels` (memo miss) | 1 789 | 7 655 | 30 485 | walks `bound`, `coverage_of` per key |
//! | `PartitionTable::slot_of` | 745 | 3 070 | 12 293 | **linear scan of `bound`** |
//! | `PartitionTable::keys_live` | 171 | 795 | 3 202 | counts `bound` |
//!
//! `Monitor::publish_keys` publishes the levels on **every** decide and commit, and any mutation
//! (a bind, a fold, a probe) bumps the table's `mutation` stamp, so a decide that follows a commit
//! pays the walks again. A per-decision getter costing 42 us is a defect, and this gate is what
//! keeps it a defect: the ceiling is **400 ns / decision flat** with a slope arm (**worst rung
//! <= 2x best rung**).
//!
//! Two arms, because the defect is only visible when the table has just changed
//!
//! * **`decide_warm`** — a decision about a resident key with nothing mutated since the last
//!   publish. the earlier steady churn corpus reads 70-80 ns here; `slot_of` alone is 745 ns at
//!   1 025 keys, and the published levels are memo hits (17 ns), so this arm prices the probe
//!   the counters;
//! * **`decide_after_commit`** — one commit (which mutates: a probe, a fold, a route insert)
//!   followed by one decision about a resident key. This is the shape the Table C line is
//!   the memo is invalidated by the commit, so the earlier tree re-walks `bound` and `routes`
//!   inside the decision, at 2.5 ns x keys_live.
//!
//! **What this gate deliberately does not measure**: a `Lazy` first touch of a never-seen key, or
//! an `OnCommit` first touch that still owes the fold quota. Those pay the retained-store
//! probe (21-27 ns per probed entry, `rebuild_events = store_len`) — a cost of the algorithm, not
//! of the accounting, and changing it is **O5** (refuse `Lazy` for new-key streams)
//! or **O6** (meter the probe). Both stay open, and `g51` prints the counter that names them
//! (`partition_rebuilds`, `rebuild_events`, `full_builds`) rather than grading them.
//!
//! **The caps are declared, not discovered.** These shapes are admitted with
//! `max_route_copy_bytes` declared at the loader's own number
//! (`key_cap x (feed + key arity) x VALUE_BYTES`), which is what the earlier `admit::key_capacity`
//! publishes; at the 1 MiB default the load **refuses** (`RefusalKind::TooManyKeys`), and that
//! refusal is correct behaviour — it is asserted below and is *not* what this gate measures. The
//! gate measures an admitted shape.
//!
//! Where the numbers live (the G48 rule: no wall-clock ceiling outside `JTL0_NS_ARMS`-gated code)
//! the ceilings are graded by `tools/g51-run.sh`, pinned and load-gated. What plain `cargo test`
//! asserts is the load-independent half: the counters, the byte identities, the refusal at
//! default cap, and the verdict / witness invariance across
//! `KeyMaterialization::{Lazy,OnCommit} x BuildDirection::{SpanBounded,FullForward}`.

use jtl0::admit::{load, BuildDirection, Caps, KeyMaterialization, LoadedPolicy};
use jtl0::eval::{Monitor, Verdict};
use jtl0::parse::parse_policy;
use jtl0::partition::VALUE_BYTES;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Schema, TextIntern, Value};

#[path = "common/mod.rs"]
mod common;

const APPROVE: i64 = 0;
const REFUND: i64 = 1;
const REVOCATION: i64 = 9;
const WINDOW: usize = 8;
const RULE_ID: &str = "refund_needs_approval";
/// The refund-stream shape: 32 queries per stream.
const QUERIES: usize = 32;
/// The `Caps::default()` value the external frame inherited, whose 16 384-key consequence
/// closed. Kept here to assert that the *refusal* is what the default posture now does.
const ROUTE_COPY_DEFAULT: usize = 1_048_576;

/// The key-count sweep published, as the sweep this gate must flatten. The two big rungs run
/// only under the pinned runner (`JTL0_NS_ARMS=1`), so plain `cargo test` — and therefore
/// 19-arm fault sweep, which runs every test alone — never pays for a 65 k-key table.
const SWEEP_SMALL: [usize; 2] = [1_025, 4_097];
const SWEEP_NS: [usize; 4] = [1_025, 4_097, 16_385, 65_536];

fn emit() -> String {
    format!(
        "event approve(rid: int, action: int)\n\
         event refund(rid: int, action: int)\n\
         guard approved {{ action == {APPROVE} }}\n\
         guard no_revocation {{ !(action == {REVOCATION}) }}\n\
         require {RULE_ID} on refund partition by rid horizon {} no_revocation since[0..{WINDOW}] approved ;\n",
        WINDOW + 1
    )
}

/// `(history length, horizon, declared key cap)` for a cell with `keys` residents: the frame's
/// arithmetic (`frame_caps_eager`), plus room for a second batch of events on **resident** rids
/// (the mutating-decide arm), so the arm never has to create a key to mutate the table.
fn cell(keys: usize) -> (usize, usize, usize) {
    let length = keys - QUERIES - 1;
    let horizon = 2 * length + 4 * QUERIES + 64;
    let keys_cap = length + 3 * QUERIES + 16;
    (length, horizon, keys_cap)
}

fn caps_for(keys_cap: usize, horizon: usize, route_copy: usize, mode: KeyMaterialization) -> Caps {
    Caps {
        max_window: WINDOW,
        max_horizon: horizon,
        max_keys_per_rule: keys_cap,
        // : the per-table key-content ceiling, declared equal to what THIS
        // policy's own loader charges for the key table (`state::reserve_eager_key_table_bytes`,
        // the same function the `KeyTableCeilingIncoherent` refusal prints). Declaring it from the
        // loader's function rather than a typed byte count means the fixture can never drift from
        // the price its loader computes.
        max_key_table_bytes: jtl0::state::reserve_eager_key_table_bytes(keys_cap, 1),
        max_state_bytes_per_rule: 64_000_000,
        max_state_bytes_total: 128_000_000,
        max_route_copy_bytes: route_copy,
        key_materialization: mode,
        ..Caps::default()
    }
}

fn mk(schema: &Schema, kind: &str, rid: i64, action: i64) -> jtl0::value::Event {
    schema
        .build_event(kind, &[("rid", Value::Int(rid)), ("action", Value::Int(action))])
        // panic-ok: fixture — both kinds and both fields are declared by `emit()`.
        .expect("G51 fixture event")
}

/// A cell with the store built and the ingest pass already run, so a decision is a warm keyed
/// read of a resident key. `commit_one` appends and commits a single event whose rid is already
/// resident: the cheapest way to make the table mutate, which is what invalidates the published
/// levels and forces the earlier walk.
struct Cell {
    loaded: LoadedPolicy,
    schema: Schema,
    store: Store,
    mon: Monitor,
    rep: Report,
    load_rep: Report,
    length: usize,
    horizon: usize,
    keys_cap: usize,
    /// Events appended (the ingest pass appended `length`; `commit_one` adds one at a time).
    appended: usize,
    /// The swept resident-key cell this row belongs to (the row's label, not a measurement).
    cell_keys: usize,
}

impl Cell {
    fn new(mode: KeyMaterialization, keys: usize, declare_route_copy: bool) -> Cell {
        let (length, horizon, keys_cap) = cell(keys);
        let mut intern = TextIntern::new();
        let parsed = parse_policy(&emit(), &mut intern)
            // panic-ok: fixture
            .expect("G51 policy parses");
        let route_copy = if declare_route_copy { keys_cap * 2 * VALUE_BYTES } else { ROUTE_COPY_DEFAULT };
        let caps = caps_for(keys_cap, horizon, route_copy, mode);
        let out = load(&parsed.policy, &caps, horizon);
        assert!(
            out.accepted(),
            "G51 fixture: the load refused a declared shape (keys_cap={keys_cap}, route_copy={route_copy} B): {:?}",
            out.refusals.first().map(|r| format!("{r}"))
        );
        let schema = parsed.policy.schema.clone();
        let mut store = Store::with_reserve(horizon, horizon);
        for rid in 0..length as i64 {
            let e = mk(&schema, "approve", rid, APPROVE);
            store.append(&schema, &e).expect("G51 fixture append"); // panic-ok: fixture
        }
        let mut mon = Monitor::new(&out.loaded);
        let mut rep = Report::new();
        mon.commit(&out.loaded, &store, &mut rep);
        Cell {
            load_rep: out.report,
            loaded: out.loaded,
            schema,
            store,
            mon,
            rep,
            length,
            horizon,
            keys_cap,
            appended: length,
            cell_keys: keys,
        }
    }

    /// One decision about a **resident** rid (the answered-query shape: the key exists, its
    /// carrier was built by commits, and the answer comes from the carrier).
    /// Returns `(definite, uncertified)`: a resident key with its own approval in the span answers
    /// **Allow**, and that is the whole point of the arm — the answer comes from the carrier.
    fn decide(&mut self, q: &mut usize) -> (usize, usize) {
        let rid = (*q % self.length) as i64;
        *q += 1;
        let c = mk(&self.schema, "refund", rid, REFUND);
        match self.mon.decide(&self.loaded, &self.store, RULE_ID, &c, 4_096, &mut self.rep) {
            Verdict::Allow | Verdict::Deny(_) => (1, 0),
            Verdict::Uncertified(_) => (0, 1),
        }
    }

    /// Append one event for a resident rid and commit it. The table mutates: probe, fold, and
    /// published levels are re-derived by `Monitor::publish_keys` on the next decision.
    fn commit_one(&mut self) {
        let rid = (self.appended % self.length) as i64;
        let e = mk(&self.schema, "approve", rid, APPROVE);
        self.store.append(&self.schema, &e).expect("G51 fixture append"); // panic-ok: fixture
        self.appended += 1;
        self.mon.commit(&self.loaded, &self.store, &mut self.rep);
    }
}

/// The counters a flat decide must show, published for every cell.
fn publish(tag: &str, c: &Cell, ns: u128, definite: usize, unc: usize) {
    println!(
        "G51 tag={tag} cell={} keys={} declared_keys={} events={} appended={} ns_per_decision={} \
         definite={} uncertified={} keys_live={} keys_materialized_eagerly={} keys_over_cap={} \
         route_copy_refused={} key_table_bytes={} key_table_reserve={} route_copy_held={} \
         route_copy_measured={} partial_carrier_keys={} watermark_lag_max={} decision_steps={} \
         partition_rebuilds={} rebuild_events={} full_builds={} budget_exhausted={} horizon={} \
         key_table_walks={} copy_measured_walks={} carrier_walks={} carrier_slots_measured={} \
         level_publishes={} level_delta_publishes={} level_full_walks={} level_slots_walked={} \
         slot_index_bytes={} slot_index_probes={} slot_index_entries={} slot_scan_probes={} \
         slot_index_rebuilds={} slot_index_fallbacks={} slot_index_refusals={}",
        c.cell_keys,
        c.rep.keys_live,
        c.keys_cap,
        c.length,
        c.appended,
        ns,
        definite,
        unc,
        c.rep.keys_live,
        c.rep.keys_materialized_eagerly,
        c.rep.keys_over_cap,
        c.rep.route_copy_refused,
        c.rep.key_table_bytes,
        c.load_rep.key_table_reserve_bytes,
        c.rep.route_copy_bytes_held,
        c.rep.route_copy_bytes_measured,
        c.rep.partial_carrier_keys,
        c.rep.watermark_lag_max,
        c.rep.decision_steps,
        c.rep.partition_rebuilds,
        c.rep.rebuild_events,
        c.rep.full_builds,
        c.rep.budget_exhausted,
        c.horizon,
        // what each publish actually walked. This is the counter-side answer to "why does
        // post-commit decide cost more than a warm one" — a publish that walks the byte levels pays
        // O(declared key cap), and these four numbers say so without a stopwatch.
        c.rep.key_table_walks,
        c.rep.copy_measured_walks,
        c.rep.carrier_walks,
        c.rep.carrier_slots_measured,
        c.rep.level_publishes,
        c.rep.level_delta_publishes,
        c.rep.level_full_walks,
        c.rep.level_slots_walked,
        c.rep.slot_index_bytes,
        c.rep.slot_index_probes,
        c.rep.slot_index_entries,
        c.rep.slot_scan_probes,
        c.rep.slot_index_rebuilds,
        c.rep.slot_index_fallbacks,
        c.rep.slot_index_refusals,
    );
}

#[test]
fn g51_decide_is_flat_in_the_resident_key_count() {
    let ns = common::ns_arms_on();
    if ns {
        let l = common::publish_gate("g51_decide_flat");
        println!("G51 tag=publish_gate ok: numbers below are publishable | {}", l.stamp());
    } else {
        println!(
            "G51 tag=ns_arms_off ns printed for the record only; the ceilings live in \
             tools/g51-run.sh | {}",
            common::sample().stamp()
        );
    }
    let sweep: &[usize] = if ns { &SWEEP_NS } else { &SWEEP_SMALL };
    let mut breaches: Vec<String> = Vec::new();
    let mut medians: Vec<(usize, u128)> = Vec::new();
    for &keys in sweep {
        let mut c = Cell::new(KeyMaterialization::OnCommit, keys, true);
        publish("ingested", &c, 0, 0, 0);

        // ---- arm 1: a warm decision, nothing mutated ----
        let mut q = 0usize;
        let mut definite = 0usize;
        let mut unc = 0usize;
        let warm = common::arm(&format!("g51_decide_warm_k{keys}"), QUERIES, 10_000_000, || {
            for _ in 0..QUERIES {
                let (d, u) = c.decide(&mut q);
                definite += d;
                unc += u;
            }
        });
        publish("decide_warm", &c, warm.median_ns_per_op, definite, unc);
        if ns && warm.median_ns_per_op > 400 {
            breaches.push(format!(
                "decide_warm {} ns/decision at {keys} resident keys > 400 ns flat ceiling",
                warm.median_ns_per_op
            ));
        }
        medians.push((keys, warm.median_ns_per_op));

        // ---- arm 2: one commit (the table mutates), then one decision ----
        let mut definite2 = 0usize;
        let mut unc2 = 0usize;
        let after = common::arm(&format!("g51_decide_after_commit_k{keys}"), QUERIES, 10_000_000, || {
            for _ in 0..QUERIES {
                c.commit_one();
                let (d, u) = c.decide(&mut q);
                definite2 += d;
                unc2 += u;
            }
        });
        publish("decide_after_commit", &c, after.median_ns_per_op, definite2, unc2);
        if ns && after.median_ns_per_op > 400 {
            breaches.push(format!(
                "decide_after_commit {} ns/decision at {keys} resident keys > 400 ns flat ceiling",
                after.median_ns_per_op
            ));
        }

        // ---- load-independent invariants, asserted in every mode ----
        assert_eq!(
            definite + unc,
            3 * QUERIES,
            "G51 RED: {} decisions after the warm arm at {keys} keys, expected {} definite ones",
            definite + unc,
            3 * QUERIES
        );
        assert_eq!(unc, 0, "G51 RED: {unc} uncertified warm decisions at {keys} keys — an admitted shape must answer definitely");
        assert_eq!(unc2, 0, "G51 RED: {unc2} uncertified after-commit decisions at {keys} keys");
        assert_eq!(definite2, 3 * QUERIES, "G51 RED: {definite2} definite after-commit decisions at {keys} keys, expected {} definite ones", 3 * QUERIES);
        assert_eq!(c.rep.keys_over_cap, 0, "G51 RED: keys_over_cap != 0 for an admitted policy at {keys} keys");
        assert_eq!(c.rep.route_copy_refused, 0, "G51 RED: route_copy_refused != 0 at {keys} keys, so the declared cap did not hold the retained tuples");
        assert_eq!(
            c.rep.route_copy_bytes_held, c.rep.route_copy_bytes_measured,
            "G51 RED: the route-copy ledger disagrees with the bytes held at {keys} keys"
        );
        assert!(
            c.rep.key_table_bytes <= c.load_rep.key_table_reserve_bytes,
            "G51 RED: key table holds {} B over the declared ceiling {} B at {keys} keys",
            c.rep.key_table_bytes,
            c.load_rep.key_table_reserve_bytes
        );
        assert_eq!(c.rep.partial_carrier_keys, 0, "G51 RED: {} carriers answering from incomplete history at {keys} keys", c.rep.partial_carrier_keys);
        assert_eq!(c.rep.partition_rebuilds, 0, "G51 RED: {} carrier rebuilds at {keys} keys — the decide arms ask about resident keys only, so a rebuild means the coverage gate opened", c.rep.partition_rebuilds);
        assert_eq!(definite, 3 * QUERIES, "G51 RED: {definite} definite warm decisions at {keys} keys, expected {} definite ones", 3 * QUERIES);
    }
    if ns {
        // The slope arm: the worst rung may not cost more than 2x the best one.
        let lo = medians.iter().map(|(_, v)| *v).min().unwrap_or(0);
        let hi = medians.iter().map(|(_, v)| *v).max().unwrap_or(0);
        if hi > 2 * lo {
            breaches.push(format!("decide slope: {hi} ns/decision at the worst rung vs {lo} at the best (> 2x)"));
        }
    }
    if !breaches.is_empty() {
        panic!("G51 RED (pinned arm, also graded by tools/g51-run.sh): {}", breaches.join("; ")); // panic-ok: a graded ceiling breach
    }
}

/// The default posture's refusal is correct behaviour and stays asserted: this gate measures an
/// **admitted** shape, and the refusal is what protects a caller who did not declare the term.
#[test]
fn g51_the_default_route_copy_cap_still_refuses_the_big_shape_at_load() {
    let (length, horizon, keys_cap) = cell(65_536);
    let mut intern = TextIntern::new();
    let parsed = parse_policy(&emit(), &mut intern)
        // panic-ok: fixture
        .expect("G51 policy parses");
    let out = load(
        &parsed.policy,
        &caps_for(keys_cap, horizon, ROUTE_COPY_DEFAULT, KeyMaterialization::OnCommit),
        horizon,
    );
    assert_eq!(out.refusals.len(), 1, "G51 RED: expected exactly one load refusal at the default route-copy cap");
    let r = &out.refusals[0];
    assert_eq!(r.kind, jtl0::admit::RefusalKind::TooManyKeys, "G51 RED: the default-cap refusal changed class: {r}");
    assert!(r.cap.contains("MAX_ROUTE_COPY_BYTES"), "G51 RED: the refusal does not name the cap that binds: {r}");
    println!(
        "G51 tag=default_refusal declared_keys={} events={} cap={ROUTE_COPY_DEFAULT} B refusals=1 kind={:?}",
        keys_cap, length, r.kind
    );
}

/// Verdict class **and witness positions** must not move across
/// `KeyMaterialization::{Lazy,OnCommit} x BuildDirection::{SpanBounded,FullForward}`. The
/// changes touch routing, the key table and the published levels; none of them may reach an answer.
#[test]
fn g51_verdicts_and_witness_positions_are_invariant_across_posture_and_direction() {
    let mut digests: Vec<String> = Vec::new();
    for mode in [KeyMaterialization::Lazy, KeyMaterialization::OnCommit] {
        for dir in [BuildDirection::SpanBounded, BuildDirection::FullForward] {
            let (length, horizon, keys_cap) = cell(1_025);
            let mut intern = TextIntern::new();
            let parsed = parse_policy(&emit(), &mut intern)
                // panic-ok: fixture
                .expect("G51 policy parses");
            let mut caps = caps_for(keys_cap, horizon, keys_cap * 2 * VALUE_BYTES, mode);
            caps.build_direction = dir;
            let out = load(&parsed.policy, &caps, horizon);
            assert!(out.accepted(), "G51 RED: {mode:?} x {dir:?} refused: {:?}", out.refusals.first());
            let schema = parsed.policy.schema.clone();
            let mut store = Store::with_reserve(horizon, horizon);
            for rid in 0..length as i64 {
                let e = mk(&schema, "approve", rid, APPROVE);
                store.append(&schema, &e).expect("G51 fixture append"); // panic-ok: fixture
            }
            // A resident-key question, a second resident one, and a never-seen rid.
            let mut mon = Monitor::new(&out.loaded);
            let mut rep = Report::new();
            mon.commit(&out.loaded, &store, &mut rep);
            let mut lines: Vec<String> = Vec::new();
            for rid in [7i64, 0, length as i64 + 1] {
                let c = mk(&schema, "refund", rid, REFUND);
                let v = mon.decide(&out.loaded, &store, RULE_ID, &c, 4_096, &mut rep);
                lines.push(match &v {
                    Verdict::Allow => "allow".to_string(),
                    Verdict::Deny(d) => format!(
                        "deny[witness={}]",
                        d.witness
                            .positions
                            .iter()
                            .map(|p| p.to_string())
                            .collect::<Vec<String>>()
                            .join(",")
                    ),
                    Verdict::Uncertified(u) => format!("uncertified[{:?}]", u.why),
                });
            }
            println!(
                "G51 tag=invariance posture={} direction={} verdicts={} keys_live={} partial_carrier_keys={} key_table_bytes={}",
                if mode == KeyMaterialization::OnCommit { "OnCommit" } else { "Lazy" },
                if dir == BuildDirection::SpanBounded { "SpanBounded" } else { "FullForward" },
                lines.join("|"),
                rep.keys_live,
                rep.partial_carrier_keys,
                rep.key_table_bytes,
            );
            digests.push(lines.join("|"));
        }
    }
    let base = digests[0].clone();
    for (i, d) in digests.iter().enumerate().skip(1) {
        assert_eq!(d, &base, "G51 RED: verdict/witness divergence at combination {i}: {d} != {base}");
    }
}

/// the published levels are maintained, and the maintained count equals the walk.**
///
/// `Report::{partial_carrier_keys, watermark_lag_max, keys_live}` are now counters kept up to date
/// at bind / fold / replay / reset, not per-decision walks. A counter is only a measurement if
/// something checks it against the definition, so this arm recomputes both levels by walking every
/// live key (`Monitor::published_levels_walk`, the old `coverage_levels` walk) and asserts equality
/// after every phase — a clean ingest, warm decisions, decisions after mutations, and a drive that
/// forces the **fallback** (a `Lazy` first touch, i.e. a holed carrier whose coverage does not
/// follow the scan cursor, so the cheap delta path must refuse to serve it).
///
/// It also pins the byte triple: the level state is predicted at load from the declared
/// `max_keys_per_rule` (`partition::level_state_bytes`), published measured from live capacities,
/// and `predicted == measured == held` in raw bytes — and it shows the counters that make
/// cheap path visible (`level_delta_publishes > 0`, so the gate is not being satisfied by walks).
#[test]
fn g51_maintained_levels_equal_the_walk_and_are_predicted_in_bytes() {
    for keys in SWEEP_SMALL {
        let mut c = Cell::new(KeyMaterialization::OnCommit, keys, true);
        check_levels(&c, "ingested", keys);
        let mut q = 0usize;
        for _ in 0..QUERIES {
            c.decide(&mut q);
        }
        check_levels(&c, "warm_decides", keys);
        for _ in 0..QUERIES {
            c.commit_one();
            c.decide(&mut q);
        }
        check_levels(&c, "after_commit_decides", keys);

        // The byte triple: predicted from the declaration, measured from live capacities.
        let predicted: u64 = c
            .loaded
            .rules
            .iter()
            .filter_map(|r| r.partition.as_ref())
            .map(|p| jtl0::partition::level_state_bytes(p.key_cap) as u64)
            .sum();
        println!(
            "G51 tag=level_bytes keys={} predicted={} B measured={} B publishes={} delta={} walks={} slots_walked={} failing_peak={} dirty_peak={}",
            keys,
            predicted,
            c.rep.level_state_bytes,
            c.rep.level_publishes,
            c.rep.level_delta_publishes,
            c.rep.level_full_walks,
            c.rep.level_slots_walked,
            c.rep.level_failing_peak,
            c.rep.level_dirty_peak,
        );
        assert_eq!(
            predicted, c.rep.level_state_bytes,
            "G51 RED: level state holds {} B against the {} B the load predicted at key_cap={} (predicted == measured == held)",
            c.rep.level_state_bytes,
            predicted,
            c.keys_cap
        );
        assert!(
            c.rep.level_delta_publishes > 0,
            "G51 RED: no publish took the O(changed keys) path at {keys} keys — the maintained levels were never exercised, so the equality above is vacuous"
        );
        assert!(
            c.rep.level_publishes == c.rep.level_delta_publishes + c.rep.level_full_walks,
            "G51 RED: level publishes {} != delta {} + walks {}",
            c.rep.level_publishes,
            c.rep.level_delta_publishes,
            c.rep.level_full_walks
        );
    }

    // The fallback arm: a `Lazy` first touch leaves a carrier whose coverage does not follow
    // scan cursor (a *holed* slot). The cheap path must decline and walk, and the walk must still
    // agree with the published level.
    let (length, horizon, keys_cap) = cell(1_025);
    let mut intern = TextIntern::new();
    let parsed = parse_policy(&emit(), &mut intern)
        // panic-ok: fixture
        .expect("G51 policy parses");
    let caps = caps_for(keys_cap, horizon, keys_cap * 2 * VALUE_BYTES, KeyMaterialization::Lazy);
    let out = load(&parsed.policy, &caps, horizon);
    assert!(out.accepted(), "G51 RED: the Lazy fixture refused: {:?}", out.refusals.first());
    let schema = parsed.policy.schema.clone();
    let mut store = Store::with_reserve(horizon, horizon);
    for rid in 0..length as i64 {
        let e = mk(&schema, "approve", rid, APPROVE);
        store.append(&schema, &e).expect("G51 fixture append"); // panic-ok: fixture
    }
    let mut mon = Monitor::new(&out.loaded);
    let mut rep = Report::new();
    mon.commit(&out.loaded, &store, &mut rep);
    // Ask about keys the commit never saw: each first touch binds and replays, and while a carrier
    // is short the published level must count it.
    let mut walked = 0;
    for off in 0..8i64 {
        let c = mk(&schema, "refund", length as i64 + off, REFUND);
        mon.decide(&out.loaded, &store, RULE_ID, &c, 4_096, &mut rep);
        let (walk_partial, walk_lag) = mon.published_levels_walk();
        assert_eq!(
            walk_partial, rep.partial_carrier_keys,
            "G51 RED: published partial_carrier_keys = {} but the walk says {} at a Lazy first touch",
            rep.partial_carrier_keys,
            walk_partial
        );
        walked += 1;
        let _ = walk_lag;
    }
    println!(
        "G51 tag=level_fallback first_touches={} partial_carrier_keys={} watermark_lag_max={} publishes={} delta={} walks={} slots_walked={} rebuilds={}",
        walked,
        rep.partial_carrier_keys,
        rep.watermark_lag_max,
        rep.level_publishes,
        rep.level_delta_publishes,
        rep.level_full_walks,
        rep.level_slots_walked,
        rep.partition_rebuilds,
    );
    assert!(
        rep.partition_rebuilds > 0,
        "G51 RED: the Lazy first-touch arm did not rebuild any carrier, so the fallback path was not exercised"
    );
}

/// the byte levels are attributed to the publish that asked for them, and
/// commit-plus-decide pair may not walk them more than the binds it performed.**
///
///  left `decide_after_commit` at 4 145 / 17 267 / 79 042 / 368 306 ns against
/// `decide_warm`'s 574 / 1 886 / 8 609 / 37 517 — 7x at every rung — while the *coverage* levels
/// were already maintained (95 of 96 publishes took the delta path, and the one walk visited 992
/// slots, exactly the resident count). The counters below name what the extra cost actually was
/// the publish at the end of `Monitor::commit` re-walked the three **byte** levels
/// (`key_table_bytes` over `bound` + `routes`, `copy_bytes_measured` over the same two,
/// `carrier_bytes` — one carrier tree walk per slot, bound **or** free, i.e. O(declared
/// `max_keys_per_rule`)) because their memo was keyed on the table's `mutation` stamp, which
/// probe or a fold bumps. After the memos are keyed on `bytes_gen` / `shape_gen`, so a pair
/// that binds nothing walks nothing: `key_table_walks`, `copy_measured_walks` and `carrier_walks`
/// stay at the value the ingest left them, and `carrier_slots_measured` stops growing by
/// `key_cap` per commit.
#[test]
fn g51_a_commit_that_binds_nothing_walks_no_byte_level() {
    for keys in SWEEP_SMALL {
        let mut c = Cell::new(KeyMaterialization::OnCommit, keys, true);
        let after_ingest = (
            c.rep.key_table_walks,
            c.rep.copy_measured_walks,
            c.rep.carrier_walks,
            c.rep.carrier_slots_measured,
        );
        for _ in 0..QUERIES {
            c.commit_one();
            let mut q = 0usize;
            c.decide(&mut q);
        }
        let after_pairs = (
            c.rep.key_table_walks,
            c.rep.copy_measured_walks,
            c.rep.carrier_walks,
            c.rep.carrier_slots_measured,
        );
        println!(
            "G51 tag=byte_walks keys={} declared_keys={} after_ingest=({},{},{},{}) after_{}_commit_decide_pairs=({},{},{},{})",
            keys,
            c.keys_cap,
            after_ingest.0,
            after_ingest.1,
            after_ingest.2,
            after_ingest.3,
            QUERIES,
            after_pairs.0,
            after_pairs.1,
            after_pairs.2,
            after_pairs.3,
        );
        // The 96 events of this drive all feed **resident** keys, so not one key is bound: the byte
        // levels describe bytes the table still holds, and none of them moved. A walk here is
        // O(key_cap) publish defect, counted.
        assert_eq!(
            after_ingest, after_pairs,
            "G51 RED: {QUERIES} commit+decide pairs that bound no key re-walked the byte levels: ingest ({}) -> pairs ({}) at {keys} keys",
            format_args!("{}/{}/{}/{}", after_ingest.0, after_ingest.1, after_ingest.2, after_ingest.3),
            format_args!("{}/{}/{}/{}", after_pairs.0, after_pairs.1, after_pairs.2, after_pairs.3)
        );
        assert!(
            c.rep.carrier_slots_measured <= c.keys_cap as u64 * 4,
            "G51 RED: the carrier walk visited {} carriers over a drive with a declared key cap of {} — publishing state bytes is O(key_cap) per commit again",
            c.rep.carrier_slots_measured,
            c.keys_cap
        );
    }
}

///  (O2): the key-slot index answers exactly what the scan answers.**
///
/// `slot_of` is the first thing every keyed decide does, and until the change that it was a scan of `bound`
/// (**745 / 3 070 / 12 293 ns** per decide at 1 025 / 4 097 / 16 385 keys,
///
/// so this arm holds the two paths to the same answer: every resident key resolves to its own slot
/// both ways, every never-bound coordinate misses both ways, the entry level equals the maintained
/// live count, and the index's bytes are **predicted == measured == held** from the declared cap.
/// A mismatch here is not a perf story: a resident key answered as absent is re-bound on a fresh
/// carrier, which moves the verdict class and the witness positions.
#[test]
fn g51_the_key_slot_index_answers_what_the_scan_answers() {
    for keys in SWEEP_SMALL {
        let c = Cell::new(KeyMaterialization::OnCommit, keys, true);
        let table = match &c.mon.slots()[0].body {
            jtl0::eval::SlotBody::Keys(t) => t,
            _ => panic!("G51 RED: the partitioned rule's slot holds no key table"), // panic-ok: fixture shape
        };
        let (checked, mismatches) = c.mon.slot_lookup_differential();
        let predicted = jtl0::partition::slot_index_bytes(table.key_cap) as u64;
        let measured = table.slot_index_held_bytes() as u64;
        let mut absent_checked = 0u64;
        let mut absent_mismatches = 0u64;
        for off in 0..8i64 {
            let probe = [Value::Int(c.length as i64 + off)];
            let indexed = table.slot_of(&probe, &mut jtl0::report::ProbeTally::default());
            let scanned = table.slot_of_scan(&probe);
            absent_checked += 1;
            if indexed != scanned || indexed.is_some() {
                absent_mismatches += 1;
            }
        }
        println!(
            "G51 tag=slot_index keys={} declared_keys={} checked={} mismatches={} absent_checked={} absent_mismatches={} predicted={} B measured={} B published={} B entries={} keys_live={} probes={} scan_probes={} rebuilds={} fallbacks={} refusals={}",
            keys,
            c.keys_cap,
            checked,
            mismatches,
            absent_checked,
            absent_mismatches,
            predicted,
            measured,
            c.rep.slot_index_bytes,
            table.slot_index_entries(),
            c.rep.keys_live,
            c.rep.slot_index_probes,
            c.rep.slot_scan_probes,
            c.rep.slot_index_rebuilds,
            c.rep.slot_index_fallbacks,
            c.rep.slot_index_refusals,
        );
        assert_eq!(mismatches, 0, "G51 RED: the key-slot index and the audit scan disagree on {mismatches} of {checked} resident keys at {keys} keys");
        assert_eq!(checked, c.rep.keys_live, "G51 RED: the slot-index differential checked {checked} keys but {} are resident at {keys} keys", c.rep.keys_live);
        assert_eq!(absent_mismatches, 0, "G51 RED: {absent_mismatches} of {absent_checked} never-bound coordinates did not miss the same way both paths at {keys} keys");
        assert_eq!(predicted, measured, "G51 RED: the key-slot index holds {measured} B against the {predicted} B the load predicted at key_cap={}", table.key_cap);
        assert_eq!(predicted, c.rep.slot_index_bytes, "G51 RED: Report::slot_index_bytes = {} but the table holds {measured} B at {keys} keys", c.rep.slot_index_bytes);
        assert_eq!(table.slot_index_entries() as u64, c.rep.keys_live, "G51 RED: the key-slot index holds {} entries for {} resident keys at {keys} keys", table.slot_index_entries(), c.rep.keys_live);
        assert!(
            c.rep.slot_index_probes >= c.rep.keys_live,
            "G51 RED: the index served {} lookups while {} keys are resident — the fast path was never exercised, so the equality above is vacuous",
            c.rep.slot_index_probes,
            c.rep.keys_live
        );
        assert_eq!(c.rep.slot_index_fallbacks, 0, "G51 RED: {} key lookups fell back to the linear scan at {keys} keys (the bounded index should never need this)", c.rep.slot_index_fallbacks);
        assert_eq!(c.rep.slot_index_refusals, 0, "G51 RED: the key-slot index refused {} placements at {keys} keys — the 2x array did not hold the bound slots", c.rep.slot_index_refusals);
        assert_eq!(c.rep.slot_index_rebuilds, 0, "G51 RED: the key-slot index was rebuilt {} times on a drive with no reset at {keys} keys", c.rep.slot_index_rebuilds);
    }
}

/// The maintained-vs-walk equality check for one phase of the drive.
fn check_levels(c: &Cell, phase: &str, keys: usize) {
    let (wp, wl) = c.mon.published_levels_walk();
    // the **byte** levels get the same treatment as the coverage levels — the memoized read
    // against the unmemoized walk, and the tuple ledger against the bytes measured from live
    // capacities. A maintained number that drifts from the definition reddens this gate.
    let kt_published = c.mon.key_table_bytes();
    let kt_walked = c.mon.key_table_bytes_walk();
    let copy_held = c.rep.route_copy_bytes_held as usize;
    let copy_measured = c.mon.copy_bytes_measured_walk();
    let carriers_published = c.mon.measured_state_bytes();
    let carriers_walked = c.mon.measured_state_bytes_walk();
    let (slot_checked, slot_mismatches) = c.mon.slot_lookup_differential();
    let mut mismatches = 0usize;
    for (name, fast, walk) in [
        ("partial_carrier_keys", c.rep.partial_carrier_keys as i64, wp as i64),
        ("keys_live", c.rep.keys_live as i64, c.mon.keys_live_walk() as i64),
        ("key_table_bytes", kt_published as i64, kt_walked as i64),
        ("route_copy_bytes", copy_held as i64, copy_measured as i64),
        ("state_bytes", carriers_published as i64, carriers_walked as i64),
    ] {
        if fast != walk {
            mismatches += 1;
            panic!("G51 RED: {name} = {fast} but the walk says {walk} after {phase} at {keys} keys"); // panic-ok: an audit-twin divergence
        }
    }
    println!(
        "G51 tag=levels_audit phase={phase} keys={keys} published_partial={} walked_partial={} published_lag={} walked_lag={} keys_live={} keys_live_walk={} publishes={} delta={} walks={} key_table_bytes={} key_table_bytes_walk={} copy_held={} copy_measured_walk={} state_bytes={} state_bytes_walk={} audit_mismatches={} slot_checked={} slot_mismatches={} slot_probes={} slot_rebuilds={}",
        c.rep.partial_carrier_keys,
        wp,
        c.rep.watermark_lag_max,
        wl,
        c.rep.keys_live,
        c.mon.keys_live_walk(),
        c.rep.level_publishes,
        c.rep.level_delta_publishes,
        c.rep.level_full_walks,
        kt_published,
        kt_walked,
        copy_held,
        copy_measured,
        carriers_published,
        carriers_walked,
        mismatches,
        slot_checked,
        slot_mismatches,
        c.rep.slot_index_probes,
        c.rep.slot_index_rebuilds,
    );
    assert_eq!(
        slot_mismatches, 0,
        "G51 RED: the key-slot index disagrees with the audit scan on {slot_mismatches} of {slot_checked} lookups after {phase} at {keys} keys"
    );
    assert_eq!(
        c.rep.partial_carrier_keys, wp,
        "G51 RED: partial_carrier_keys = {} but the walk recomputes {} after {phase} at {keys} keys",
        c.rep.partial_carrier_keys,
        wp
    );
    assert_eq!(
        c.rep.keys_live as usize,
        c.mon.keys_live_walk(),
        "G51 RED: keys_live = {} but counting `bound` gives {} after {phase} at {keys} keys",
        c.rep.keys_live,
        c.mon.keys_live_walk()
    );
}
