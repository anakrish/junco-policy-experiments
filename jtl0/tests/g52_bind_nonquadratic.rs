// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G52 — the new-key ingest path must not be quadratic in the key count.**
//!
//! the earlier commit-side finding: in `OnCommit`
//! cost of **creating** a key dwarfs the cost of routing to a resident one, and it grows with
//! number of keys already resident
//!
//! | cell | 1 025 keys | 4 097 | 16 385 | 65 536 |
//! |---|---|---|---|---|
//! | eager commit, per **new**-key event (ns) | 1 865 | 6 944 | 32 985 | — |
//! | ingest over the whole stream (ns / event) | **1 987** | 7 862 | 34 365 | **139 691** |
//! | commit per event when the key is **already resident** (ns) | 6 | 7 | 7 | — |
//!
//! So 99.7 % of the eager ingest cost is *making keys*, and making them is quadratic: `bind_at`
//! probes existence with the linear `slot_of` scan, inserts into the **sorted** `routes` vector (
//! memmove over every existing route entry), and bumps `routes_gen`, which makes the next commit
//! lookup rebuild the whole flat route index (`ensure_route_index`: clear
//! `route_index_slots(key_cap)` slots and re-hash every route). At 65 536 new keys that is 9.17 s
//! of commit for 65 616 events, against 6-8 ns / event for the same walk with a resident key.
//!
//! This gate prices the two shapes side by side so the measurement cannot be vacuous
//!
//! * **new-key ingest** — a stream in which every event creates a key: ceiling
//!   **<= 60 ns / event** (red at 139 691 ns / event before the change);
//! * **steady routing** — the same table, every key already resident, a second batch of events for
//!   rids that exist: floor **>= 2 ns / event** (the arm must see real work) and the same
//!   **<= 60 ns / event** ceiling (a regression here is the same defect one level down).
//!
//! The steady arm is the control that proves the new-key number is a cost and not an artefact
//! it is the identical walk minus the bind, and it reads single-digit ns.
//!
//! The ceilings are graded by `tools/g52-run.sh` (pinned, load-gated, medians of >= 3 reps)
//! asserted here only under `JTL0_NS_ARMS=1`, which that runner sets (the G48 rule: no wall-clock
//! ceiling in plain `cargo test`). Plain `cargo test` keeps the load-independent half: what
//! commit **counted** — keys created, folds, refusals, and the byte identities.
//!
//! The declared caps are the frame's, with `max_route_copy_bytes` declared at the loader's own
//! retained number, so the shape is admitted (: at the 1 MiB default the load **refuses**,
//! `g51_decide_flat` keeps that refusal asserted — a refusal at a cap nobody declared is
//! design, a refusal at a cap the loader validated was the defect).

use jtl0::admit::{load, Caps, KeyMaterialization, LoadedPolicy};
use jtl0::eval::Monitor;
use jtl0::parse::parse_policy;
use jtl0::partition::VALUE_BYTES;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Schema, TextIntern, Value};

#[path = "common/mod.rs"]
mod common;

const APPROVE: i64 = 0;
const REVOCATION: i64 = 9;
const WINDOW: usize = 8;
const RULE_ID: &str = "refund_needs_approval";
const STREAM_KEYS: usize = 32;

/// The new-key ingest sweep. The 65 536 rung — the one measured at 139 691 ns / event — runs
/// only under the pinned runner, so a plain `cargo test` (and therefore the 19-arm fault sweep,
/// which runs every test **alone**) never pays for a 65 k-key table.
const SWEEP_SMALL: [usize; 2] = [1_025, 4_097];
const SWEEP_NS: [usize; 3] = [1_025, 16_385, 65_536];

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

fn mk(schema: &Schema, kind: &str, rid: i64, action: i64) -> jtl0::value::Event {
    schema
        .build_event(kind, &[("rid", Value::Int(rid)), ("action", Value::Int(action))])
        // panic-ok: fixture
        .expect("G52 fixture event")
}

struct Cell {
    loaded: LoadedPolicy,
    schema: Schema,
    store: Store,
    mon: Monitor,
    rep: Report,
    load_rep: Report,
    /// Events in the **first** batch: every one of these creates a key.
    events: usize,
    /// Events appended so far.
    appended: usize,
    horizon: usize,
    keys_cap: usize,
}

impl Cell {
    /// One cell of the sweep: `events` approvals for rids `0..events`, all fresh keys, and room
    /// for a second batch of the same rids (the steady-routing arm). Caps are declared at
    /// loader's own numbers, so the load admits the shape.
    fn new(events: usize) -> Cell {
        let horizon = 2 * events + 2 * STREAM_KEYS + 64;
        let keys_cap = events + 3 * STREAM_KEYS + 16;
        let mut intern = TextIntern::new();
        let parsed = parse_policy(&emit(), &mut intern)
            // panic-ok: fixture
            .expect("G52 policy parses");
        let caps = Caps {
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
            max_route_copy_bytes: keys_cap * 2 * VALUE_BYTES,
            key_materialization: KeyMaterialization::OnCommit,
            ..Caps::default()
        };
        let out = load(&parsed.policy, &caps, horizon);
        assert!(
            out.accepted(),
            "G52 fixture: load refused events={events} keys_cap={keys_cap}: {:?}",
            out.refusals.first().map(|r| format!("{r}"))
        );
        let schema = parsed.policy.schema.clone();
        let mut store = Store::with_reserve(horizon, 2 * events);
        for rid in 0..events as i64 {
            let e = mk(&schema, "approve", rid, APPROVE);
            store.append(&schema, &e).expect("G52 fixture append"); // panic-ok: fixture
        }
        let mon = Monitor::new(&out.loaded);
        Cell {
            load_rep: out.report,
            loaded: out.loaded,
            schema,
            store,
            mon,
            rep: Report::new(),
            events,
            appended: events,
            horizon,
            keys_cap,
        }
    }

    /// Append the steady batch: the **same** rids again, so every route lookup lands on a resident
    /// key and no key is created.
    fn append_steady_batch(&mut self) {
        for rid in 0..self.events as i64 {
            let e = mk(&self.schema, "approve", rid, APPROVE);
            self.store.append(&self.schema, &e).expect("G52 fixture append"); // panic-ok: fixture
        }
        self.appended += self.events;
    }

    /// One commit pass over whatever the store has gained since the last pass.
    fn commit(&mut self) {
        self.mon.commit(&self.loaded, &self.store, &mut self.rep);
    }
}

fn publish(tag: &str, c: &Cell, ns_per_event: u128) {
    println!(
        "G52 tag={tag} events={} appended={} keys_live={} keys_materialized_eagerly={} \
         key_commits={} route_probes={} keys_over_cap={} route_copy_refused={} \
         ingest_ns_per_event={} key_table_bytes={} key_table_reserve={} \
         route_copy_held={} route_copy_measured={} route_copy_peak={} \
         store_field_pool_bytes={} horizon={} declared_keys={}",
        c.events,
        c.appended,
        c.rep.keys_live,
        c.rep.keys_materialized_eagerly,
        c.rep.key_commits,
        c.rep.route_probes,
        c.rep.keys_over_cap,
        c.rep.route_copy_refused,
        ns_per_event,
        c.rep.key_table_bytes,
        c.load_rep.key_table_reserve_bytes,
        c.rep.route_copy_bytes_held,
        c.rep.route_copy_bytes_measured,
        c.rep.route_copy_peak,
        c.rep.store_field_pool_bytes,
        c.horizon,
        c.keys_cap,
    );
}

#[test]
fn g52_new_key_ingest_is_not_quadratic() {
    let ns = common::ns_arms_on();
    if ns {
        let l = common::publish_gate("g52_bind_nonquadratic");
        println!("G52 tag=publish_gate ok: numbers below are publishable | {}", l.stamp());
    } else {
        println!(
            "G52 tag=ns_arms_off ns printed for the record only; the ceilings live in \
             tools/g52-run.sh | {}",
            common::sample().stamp()
        );
    }
    let sweep: &[usize] = if ns { &SWEEP_NS } else { &SWEEP_SMALL };
    let mut breaches: Vec<String> = Vec::new();
    for &keys in sweep {
        // Three cells, so each of the three timed repetitions gets a fresh table: a commit pass
        // that had nothing left to walk would measure 0 ns and call that a pass.
        let mut cells: Vec<Cell> = (0..3).map(|_| Cell::new(keys)).collect();
        let mut i = 0usize;
        let new_keys = common::arm(&format!("g52_ingest_new_k{keys}"), keys, 5_000_000, || {
            cells[i].commit();
            i += 1;
        });
        for c in cells.iter_mut() {
            c.append_steady_batch();
        }
        let mut i = 0usize;
        let steady = common::arm(&format!("g52_ingest_steady_k{keys}"), keys, 5_000_000, || {
            cells[i].commit();
            i += 1;
        });
        let c = &cells[0];
        publish("ingest_new_keys", c, new_keys.median_ns_per_op);
        publish("ingest_steady_routing", c, steady.median_ns_per_op);

        // ---- load-independent arms (asserted in every mode) ----
        assert_eq!(
            c.rep.keys_materialized_eagerly as usize,
            c.events,
            "G52 RED: every event of the new-key pass must materialize its own key (one pass is counted per cell)"
        );
        assert_eq!(
            c.rep.key_commits as usize,
            2 * c.events,
            "G52 RED: key_commits != events committed (new-key pass + steady pass) at {} keys",
            c.events
        );
        assert_eq!(c.rep.keys_over_cap, 0, "G52 RED: keys_over_cap != 0 for an admitted policy");
        assert_eq!(c.rep.route_copy_refused, 0, "G52 RED: route_copy_refused != 0 at {} keys", c.events);
        assert_eq!(
            c.rep.route_copy_bytes_held, c.rep.route_copy_bytes_measured,
            "G52 RED: the tuple ledger disagrees with the bytes actually retained at {} keys",
            c.events
        );
        assert!(
            c.rep.key_table_bytes <= c.load_rep.key_table_reserve_bytes,
            "G52 RED: key table holds {} B over its declared ceiling {} B at {} keys",
            c.rep.key_table_bytes,
            c.load_rep.key_table_reserve_bytes,
            c.events
        );
        assert_eq!(
            c.rep.keys_live as usize,
            c.events,
            "G52 RED: {} residents for {} distinct rids at {} keys",
            c.rep.keys_live,
            c.events,
            c.events
        );

        if ns {
            if new_keys.median_ns_per_op > 60 {
                breaches.push(format!(
                    "new-key ingest {} ns/event at {keys} keys > 60 ns/event ceiling \
                     (the red baseline is 139 691 at 65 536 keys: bind + full route-index rebuild per bind)",
                    new_keys.median_ns_per_op
                ));
            }
            if steady.median_ns_per_op < 2 {
                breaches.push(format!(
                    "steady-routing control {} ns/event at {keys} keys, below the 2 ns floor — the \
                     arm measured no work, so the new-key number above it is not attributable",
                    steady.median_ns_per_op
                ));
            }
            if steady.median_ns_per_op > 60 {
                breaches.push(format!(
                    "steady routing regressed to {} ns/event at {keys} keys (the published figure: 6-8)",
                    steady.median_ns_per_op
                ));
            }
        }
    }
    if !breaches.is_empty() {
        panic!("G52 RED (pinned arm, also graded by tools/g52-run.sh): {}", breaches.join("; ")); // panic-ok: a graded ceiling breach
    }
}
