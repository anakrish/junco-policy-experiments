// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Gate G41: **the ingest path is bounded by the shape that was measured, not by an amortized
//! average that hides the second allocation** (closing the ingest half of).
//!
//! Why this gate exists. The external ingest harness measured **2.003
//! allocations per event** and 72 ns / event at 4 kinds, rising to 110 ns at 512 kinds. The
//! allocations were structural: `Schema::build_event` allocated the field vec,
//! `Store::append` *cloned the event it was handed*, allocating a second field vec per event
//! a cost the ledger named only in a footnote ("the fixture resolves kind names outside
//! timed windows"). The kind-count slope came from the third structure: the schema resolved
//! event-kind names through a `BTreeMap<String, u32>`, so ingest paid `O(log kinds)` string
//! comparisons per event, on the caller's side of the API, with no id path to ask for.
//!
//! What the gate claims, in arms that differ only in structure
//!
//! * **`ingest_pool_path`** — the shipping path: `Schema::build_event_id` (the schema's own bounded
//!   kind index, one hash probe) + `Store::append_owned` (move, no clone) on a store whose entry
//!   capacity was **declared** at construction (`Store::with_reserve`).
//! * **`ingest_clone_path`** — the shape at the pin: `build_event` by name + `append(&event)`
//!   (clone) on a store that grows amortized. This arm is not decoration: it is the control that
//!   proves the ceilings below discriminate, and its measured cost sits *above* the ceiling by
//!   construction.
//!
//! The hard assertions are the allocation tallies (window-delta counts, charged through
//! counting allocator registered in **this test binary only** — the G10 idiom, so the kernel
//! still never sees an allocator and G8 stays green) and the published store counters
//!
//! 1. **one allocation per event** on the shipping path, at every kind count in the sweep, with
//!    zero store regrowths once the declared capacity covers the history;
//! 2. the **kind-index slope**: `build_event` by name costs ≤ `KIND_SLOPE_CEILING_NS` more at
//!    512 kinds than at 1 kind (the `BTreeMap` shape cost ~15 ns there, and the 256→257
//!    allocation step showed up as a cliff, which is the second thing the ledger reported);
//! 3. the **ingest ceiling**: ≤ `INGEST_CEILING_NS` per event at every kind count, while
//!    earlier control sits ≥ `CONTROL_FLOOR_NS` — the red / green pair, in one run;
//! 4. the **store reservation is predicted exactly**: `Report::store_reserved_bytes` equals
//!    `store_entries_capacity × entry_bytes` equals the declared reservation, `regrowths == 0`
//!    when the capacity covers the history, and the counted fallback is visible when it does not
//!    (`store_regrowths > 0` for an unreserved store that is filled — a reflow, never an
//!    uncounted growth);
//! 5. the **kind ceiling refuses**: the schema's kind index is bounded by
//!    `Caps::max_event_kinds`, crossing it is a `too-many-kinds` refusal that leaves
//!    `rules_loaded == 0` and publishes the levels, and the schema's own `add_kind` refuses past
//!    its ceiling rather than growing (the G26 rule for any table a fix adds);
//! 6. the **id path does not change a verdict**: for the same corpus, the id-built
//!    name-built events are byte-identical, the moved and cloned appends agree, and
//!    verdict / witness sets are identical across both `KeyMaterialization` modes and both
//!    `BuildDirection`s — the invariance half of the contract.

#![allow(clippy::collapsible_if)]

mod common;

use std::time::Instant;

use jtl0::admit::{BuildDirection, Caps, KeyMaterialization, PartitionDecl, RefusalKind, load};
use jtl0::eval::{Monitor, Verdict};
use jtl0::gen;
use jtl0::parse::parse_policy;
use jtl0::report::Report;
use jtl0::store::{ENTRY_BYTES, Store};
use jtl0::value::{Event, Schema, Sort, Value, MAX_FIELDS_PER_KIND};

const H: usize = 2048;
/// Every kind the fixture schema declares has this arity (`schema_with`), so the pool's
/// declared size is a stated number rather than something the run discovers.
const ARITY: usize = 3;
const KINDS: [usize; 7] = [1, 4, 16, 64, 256, 257, 512];
const REPS: usize = 3;
/// The published G1 / G10 / G20 / G27 corpus seed, and the invariance arm's budgets (G37's numbers).
const SEED: u64 = 0x2026_1125_5_EED;
const WIDE_HORIZON: usize = 512;
const WIDE_HISTORY: usize = 512;
const BUDGET: usize = 200;
const MAX_CALLS: usize = 400;

/// The shipping ingest path. red-first:** this ceiling is the **post-arena** number
/// store-owned field pool must make ingest a pool write, not a heap allocation. It was written
/// and observed **red** at the old shape first (41 ns / event @ 1.000 allocs / event at 4 kinds,
///  G46 measurement), then met by landing the pool. The old 60 ns ceiling is gone: a ceiling
/// the allocating shape could meet while the pool shape meets it 3x under is not a ceiling.
const INGEST_CEILING_NS: u128 = 20;
/// The control shape, measured in the same process as the control: 72.79 ns / event. The
/// floor carries an 11 ns margin on the other side, so the two bounds cannot both be met by one
/// shape — the ceiling is proven to discriminate rather than asserted.
const CONTROL_FLOOR_NS: u128 = 65;
/// `build_event` by name, 512 kinds minus 1 kind. With the old map this was ~15 ns (the BTreeMap
/// slope, with a step at 256→257); with the kind index it is 2 ns.
const KIND_SLOPE_CEILING_NS: u128 = 6;
/// The 256→257 step. The pin reported a cliff here because the old map re-balanced; the new
/// index rehashes only when the load factor crosses 1 / 2, which the sweep straddles by design.
const KIND_CLIFF_CEILING_NS: u128 = 4;
/// zero.** The shipping ingest path writes the field values **into the store's declared
/// pool** (`Store::append_named`), so it allocates nothing per event. This is the identity
/// field pool was landed to establish, and `fault-per-event-fields` is the arm that proves it can
/// fail (1.000 again, and this assertion goes red).
const INGEST_ALLOCS_PER_EVENT: f64 = 0.000;
/// A caller that asks for an owned `Event` still pays one field vector per event. Asserted so
/// 0.000 claim above stays a claim about the pool path, not about `build_event`.
const BUILD_ALLOCS_PER_EVENT: f64 = 1.000;
/// The shape replaced (`build_event_id` + `append_owned`), kept as a **named control arm**
/// the 1.000 / event exception that used to be "accepted" stays observable in this run, so the new
/// 0.000 ceiling is measured against it instead of against a memory of it.
const OWNED_APPEND_ALLOCS_PER_EVENT: f64 = 1.000;
/// The pin's shape, charged the same way: field vector + the clone `append` made.
const CONTROL_ALLOCS_PER_EVENT: f64 = 2.000;
/// ** the kind-index probe ceiling, asserted only under the pinned runner. Un-pinned it is
/// red that follows the load rather than the fault: a whole-suite run measured **14 ns** against
/// this 12 ns ceiling while the same arm run alone reads 5–7 ns, and that is exactly
/// batch-only red the isolation sweep caught under `fault-precedence`. The number is printed
/// both modes; the ceiling lives in `tools/g41-run.sh` (`KIND_PROBE_CEILING_NS`) and is not
/// loosened.
const KIND_PROBE_CEILING_NS: u128 = 12;

/// The window is **per-thread** (`common::measure`): a column here is charged for what
/// measuring thread asked the allocator for, and whatever another thread allocated in the same
/// interval is printed as `foreign_allocs` instead of being folded into the claim. The lock stays
/// so the four `#[test]` arms in this binary do not interleave their tables.
static MEASURE: std::sync::Mutex<()> = std::sync::Mutex::new(());

fn measure_lock() -> std::sync::MutexGuard<'static, ()> {
    MEASURE.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

#[global_allocator]
static COUNTING: common::measure::Counting = common::measure::Counting;

fn median(v: &[u128]) -> u128 {
    let mut v = v.to_vec();
    v.sort_unstable();
    v[v.len() / 2]
}

/// One column: the median of `REPS` runs of `ops` events, plus the allocations the window
/// charged per event. A column that allocates nothing reports `0.000`, not a missing row.
///
///  (measurement-window audit).** The counters are read *before* the harness pushes into its
/// own timing vectors. The old order — push, then read — charged this column for the harness's `Vec`
/// growth (the same leak closed in G10), which is why every column used to print `0.0011`,
/// `1.0002`, `2.0011` rather than the exact `0` / `1` / `2` it publishes now.
fn col(tag: &str, ops: usize, mut f: impl FnMut()) -> (u128, u64, f64) {
    let mut ns = Vec::new();
    let mut al = Vec::new();
    let mut fr = Vec::new();
    for _ in 0..REPS {
        let m = common::measure::mark();
        let t = Instant::now();
        f();
        let a = m.allocs();
        let foreign = m.foreign_allocs();
        ns.push(t.elapsed().as_nanos());
        al.push(a);
        fr.push(foreign);
    }
    let per = median(&ns) / ops as u128;
    let total = al.iter().sum::<u64>();
    let allocs = total as f64 / (REPS * ops) as f64;
    println!(
        "G41 tag={tag} ns_per_event={per} min_ns_per_event={} max_ns_per_event={} \
         allocs_total={total} allocs_per_event={allocs:.4} foreign_allocs={}",
        ns.iter().min().unwrap() / ops as u128,
        ns.iter().max().unwrap() / ops as u128,
        fr.iter().sum::<u64>(),
    );
    (per, total, allocs)
}

fn schema_with(kinds: usize) -> Schema {
    let mut s = Schema::new();
    for k in 0..kinds {
        // panic-ok: measurement fixture; every kind here is inside the schema's own ceiling.
        s.add_kind(
            &format!("k{k}"),
            &[("agent", Sort::Int), ("path", Sort::Int), ("action", Sort::Int)],
        )
        .expect("kind fits the schema ceiling");
    }
    s
}

fn pairs(v: &[i64; 3]) -> Vec<(&'static str, Value)> {
    vec![
        ("agent", Value::Int(v[0])),
        ("path", Value::Int(v[1])),
        ("action", Value::Int(v[2])),
    ]
}

#[test]
fn ingest_is_one_allocation_and_does_not_slope_in_the_kind_count() {
    let _g = measure_lock();
    // the nanosecond ceilings in this gate run only under the load-gated wall-clock
    // runner (`tools/g41-run.sh`), which pins the CPU set, refuses to publish on a loaded box
    // and sets `JTL0_NS_ARMS=1`. The numbers are printed either way, with the load they were
    // taken under; the allocation tallies and byte identities stay asserted in plain `cargo
    // test`, because those do not depend on the state of the box.
    let ns = common::ns_arms_on();
    if ns {
        let l = common::publish_gate("g41_ingest_bound");
        println!("G41 tag=publish_gate ok: numbers below are publishable | {}", l.stamp());
    } else {
        println!(
            "G41 tag=ns_arms_off ns printed for the record only; the ceilings live in \
             tools/g41-run.sh | {}",
            common::sample().stamp()
        );
    }
    let horizon = H + 64;
    let mut ship_lo = u128::MAX;
    let mut ship_hi = 0;
    let mut ctrl_lo = u128::MAX;
    let mut ctrl_hi = 0;
    let mut name_at_first = 0;
    let mut name_at_last = 0;
    let mut name_at_256 = 0;
    let mut name_at_257 = 0;

    for &kinds in KINDS.iter() {
        let schema = schema_with(kinds);
        let names: Vec<String> = (0..H).map(|i| format!("k{}", i % kinds)).collect();
        let name_refs: Vec<&str> = names.iter().map(|s| s.as_str()).collect();
        let ids: Vec<u32> = (0..H).map(|i| (i % kinds) as u32).collect();
        let vals: Vec<[i64; 3]> =
            (0..H).map(|i| [(i % 17) as i64, (i % 4) as i64, (i % 3) as i64]).collect();
        let pp: Vec<Vec<(&str, Value)>> = vals.iter().map(|v| pairs(v)).collect();

        // The kind index itself: one probe, and it must not allocate.
        let (probe_ns, probe_total, probe_allocs) = col("kind_probe", H, || {
            for i in 0..H {
                std::hint::black_box(schema.kind_id(name_refs[i]));
            }
        });
        assert!(probe_allocs < 0.01, "the kind index allocated during {kinds} kinds of probes ({probe_allocs}/probe)");
        assert_eq!(probe_total, 0, "the kind index allocated {probe_total} time(s) over {REPS} x {H} probes at {kinds} kinds");
        if ns {
            assert!(probe_ns <= KIND_PROBE_CEILING_NS, "kind probe cost {probe_ns} ns at {kinds} kinds, over the {KIND_PROBE_CEILING_NS} ns ceiling (pinned arm: tools/g41-run.sh)");
        }

        let (_, _build_id_total, build_id_allocs) = col("build_event_id", H, || {
            for i in 0..H {
                // panic-ok: the fixture's kinds and field names are all declared.
                std::hint::black_box(schema.build_event_id(ids[i], &pp[i]).expect("build"));
            }
        });
        let (build_name, _, build_name_allocs) = col("build_event_name", H, || {
            for i in 0..H {
                std::hint::black_box(schema.build_event(name_refs[i], &pp[i]).expect("build")); // panic-ok: fixture
            }
        });
        assert!((build_id_allocs - BUILD_ALLOCS_PER_EVENT).abs() < 0.01, "the id path allocated oddly at {kinds}: {build_id_allocs}");
        assert!((build_name_allocs - BUILD_ALLOCS_PER_EVENT).abs() < 0.01, "the name path allocated oddly at {kinds}: {build_name_allocs}");
        if kinds == KINDS[0] {
            name_at_first = build_name;
        }
        if kinds == *KINDS.last().unwrap() {
            name_at_last = build_name;
        }
        if kinds == 256 {
            name_at_256 = build_name;
        }
        if kinds == 257 {
            name_at_257 = build_name;
        }

        // The pin's store shape: a clone on append, capacity grown amortized.
        let (ctrl_ns, _ctrl_total, ctrl_allocs) = col("ingest_clone_path", H, || {
            let mut s = Store::new(horizon);
            for i in 0..H {
                let ev = schema.build_event(name_refs[i], &pp[i]).expect("build"); // panic-ok: fixture
                s.append(&schema, &ev).expect("horizon"); // panic-ok: fixture
            }
        });
        // the shipping path.** Names resolved against the declared kind, values written
        // straight into the store's pool: no field vector exists at any point on this path.
        let (ship_ns, ship_total, ship_allocs) = col("ingest_pool_path", H, || {
            let mut s = Store::with_pool(horizon, horizon, jtl0::store::field_pool_bytes_for(horizon, ARITY));
            for i in 0..H {
                s.append_named(&schema, ids[i], &pp[i]).expect("inside the caps"); // panic-ok: fixture
            }
        });
        // The shape replaced, as a control arm: same names, same values, one `Vec<Value>` per
        // event. It is the red half of the new ceiling — a 0.000 ceiling this arm cannot meet is
        // ceiling that discriminates.
        let (owned_ns, _owned_total, owned_allocs) = col("ingest_owned_path", H, || {
            let mut s = Store::with_pool(horizon, horizon, jtl0::store::field_pool_bytes_for(horizon, ARITY));
            for i in 0..H {
                let ev = schema.build_event_id(ids[i], &pp[i]).expect("build"); // panic-ok: fixture
                s.append_owned(&schema, ev).expect("horizon"); // panic-ok: fixture
            }
        });
        assert!(
            (owned_allocs - OWNED_APPEND_ALLOCS_PER_EVENT).abs() < 0.01,
            "the owned-append control arm no longer charges {OWNED_APPEND_ALLOCS_PER_EVENT} allocations per \
             event at {kinds} kinds (it charges {owned_allocs}): the retired 1.000 identity has to \
             stay observable for the 0.000 ceiling to mean anything"
        );

        assert!(
            (ctrl_allocs - CONTROL_ALLOCS_PER_EVENT).abs() < 0.01,
            "the pin's ingest shape no longer charges {CONTROL_ALLOCS_PER_EVENT} allocations \
             per event at {kinds} kinds (it charges {ctrl_allocs}); this gate's control arm is \
             the claim that the second allocation was structural, so it may not drift"
        );
        assert!(
            (ship_allocs - INGEST_ALLOCS_PER_EVENT).abs() < 0.005,
            "ingest at {kinds} kinds charged {ship_allocs} allocations per event; the pool path \
             must charge none (the owned-append control arm in this same process charged \
             {owned_allocs}). A per-event block reappearing here is the retired 1.000 / event shape back in \
             the tree, and `fault-per-event-fields` is what this assertion is there to catch."
        );
        // the ns ceilings run only under the load-gated wall-clock runner
        // (`tools/g41-run.sh`, which sets `JTL0_NS_ARMS=1` and pins the CPU set). The numbers
        // are printed either way; the allocation tallies and byte identities below are not
        // load-dependent and stay asserted in a plain `cargo test`.
        if ns {
            assert!(
                owned_ns > INGEST_CEILING_NS / 2,
                "the owned-append control arm at {owned_ns} ns/event is within half the {INGEST_CEILING_NS} \
                 ns shipping ceiling; the pair no longer separates the two shapes"
            );
            assert!(
                ship_ns <= INGEST_CEILING_NS,
                "ingest at {kinds} kinds cost {ship_ns} ns/event, over the {INGEST_CEILING_NS} ns \
             ceiling (the control arm measured {ctrl_ns} ns in this same process)"
            );
            assert!(
                ctrl_ns >= CONTROL_FLOOR_NS,
                "the clone-append control arm measured {ctrl_ns} ns/event, below the \
                 {CONTROL_FLOOR_NS} ns floor; a ceiling the old shape could meet is not a ceiling"
            );
        }
        ship_lo = ship_lo.min(ship_ns);
        ship_hi = ship_hi.max(ship_ns);
        ctrl_lo = ctrl_lo.min(ctrl_ns);
        ctrl_hi = ctrl_hi.max(ctrl_ns);

        // 4. the reservation, published from declared numbers and verified against the store
        // for **both** of the store's tables: the entry array and the field pool.
        let pool_predicted = jtl0::store::field_pool_bytes_for(horizon, ARITY);
        let mut s = Store::with_pool(horizon, horizon, pool_predicted);
        for i in 0..H {
            s.append_named(&schema, ids[i], &pp[i]).expect("inside the caps"); // panic-ok: fixture
        }
        let predicted = s.reserve_events() * ENTRY_BYTES;
        assert!(s.reserve_events() >= H, "the declared reserve does not cover the history");
        assert_eq!(s.entries_capacity(), s.reserve_events(), "the declared capacity is not the allocated capacity");
        assert_eq!(s.entries_reserved_bytes(), predicted, "the store's reserved bytes are not the reservation");
        assert_eq!(s.regrowths(), 0, "a covered store regrew {0} time(s)", s.regrowths());
        // The pool triple, in raw bytes: predicted from the declaration, held by the vector,
        // equal by construction — and `field_pool_len` says the retained events really are in it.
        assert_eq!(s.field_pool_cap_bytes(), pool_predicted, "the pool's declared bound is not what was declared");
        assert_eq!(s.field_pool_reserved_bytes(), pool_predicted, "the pool's held bytes are not the declaration");
        assert_eq!(
            s.field_pool_len(),
            H * ARITY,
            "the pool holds {} slots for {} events of {ARITY} declared fields",
            s.field_pool_len(),
            H
        );
        assert_eq!(s.field_pool_refusals(), 0, "a bounded pool refused {} append(s) it should have taken", s.field_pool_refusals());
        println!(
            "G41 tag=store kinds={kinds} capacity={} reserved={} predicted={} regrowths={} \
             event_clones={} pool_predicted={}B pool_cap={}B pool_held={}B pool_in_use={}B \
             pool_len={} pool_peak={}B pool_appended={} pool_refusals={} pool_ratio={:.3}",
            s.entries_capacity(),
            s.entries_reserved_bytes(),
            predicted,
            s.regrowths(),
            s.event_clones(),
            pool_predicted,
            s.field_pool_cap_bytes(),
            s.field_pool_reserved_bytes(),
            s.field_pool_bytes(),
            s.field_pool_len(),
            s.field_pool_peak_bytes(),
            s.field_pool_values_appended(),
            s.field_pool_refusals(),
            s.field_pool_reserved_bytes() as f64 / pool_predicted.max(1) as f64,
        );
        // The counted fallback: an unreserved entry array that is filled must *report* its reflows.
        let mut g = Store::with_pool(horizon, 0, jtl0::store::field_pool_bytes_for(horizon, ARITY));
        for i in 0..H {
            let ev = schema.build_event_id(ids[i], &pp[i]).expect("build"); // panic-ok: fixture
            g.append_owned(&schema, ev).expect("horizon"); // panic-ok: fixture
        }
        assert!(g.regrowths() > 0, "an unreserved store that filled did not count its regrowths");
        assert!(g.entries_reserved_bytes() >= g.len() * ENTRY_BYTES, "capacity under-counted");
        assert_eq!(g.event_clones(), 0, "append_owned cloned: {0}", g.event_clones());
        println!(
            "G41 tag=store_unreserved kinds={kinds} regrowths={} capacity={} reserved={} ratio={:.3}",
            g.regrowths(),
            g.entries_capacity(),
            g.entries_reserved_bytes(),
            g.entries_reserved_bytes() as f64 / (H * ENTRY_BYTES) as f64,
        );

        // The `Report` levels the commit pass publishes (the ledger reads these, not this test).
        let pol = parse_policy(
            "event e(a: int)\nguard g { a == 1 }\nforbid x on e partition by a horizon 8 g ;",
            &mut jtl0::value::TextIntern::new(),
        )
        .expect("parses"); // panic-ok: fixture
        let loaded = load(&pol.policy, &Caps::default(), horizon);
        assert_eq!((loaded.loaded.rules.len(), loaded.refusals.len()), (1, 0), "{:?}", loaded.refusals);
        let mut m = Monitor::new(&loaded.loaded);
        let mut rep = Report::new();
        m.commit(&loaded.loaded, &s, &mut rep);
        let store_len = s.len();
        assert_eq!(rep.store_entries_capacity, s.entries_capacity() as u64, "commit did not publish the store's capacity");
        assert_eq!(rep.store_reserved_bytes, predicted as u64, "commit did not publish reserved bytes");
        assert_eq!(rep.store_regrowths, 0, "commit published a reflow the store did not do");
        assert_eq!(rep.store_event_clones, 0, "commit published clones the store did not make");
        // the pool is the published quantity**, in every form at once — declared bound,
        // bytes held by the vector, bytes in use by retained events, peak beside the cumulative
        // tally, and the refusal counter. The retired `store_field_blocks` (one block per event)
        // has no replacement counter because there is no longer a per-event block to count.
        assert_eq!(rep.store_field_pool_cap_bytes, pool_predicted as u64, "commit did not publish the pool's declared bound");
        assert_eq!(rep.store_field_pool_reserved_bytes, pool_predicted as u64, "commit did not publish the pool's held bytes");
        assert_eq!(rep.store_field_pool_bytes, (H * ARITY * std::mem::size_of::<jtl0::value::Value>()) as u64, "the pool's in-use bytes do not match {} events x {ARITY} fields", store_len);
        assert_eq!(rep.store_field_pool_len, (H * ARITY) as u64, "the pool's slot count does not match the retained history");
        assert_eq!(rep.store_field_pool_peak_bytes, (H * ARITY * std::mem::size_of::<jtl0::value::Value>()) as u64, "peak beside cumulative: the published peak is not the high-water mark");
        assert_eq!(rep.store_field_pool_appended, (H * ARITY) as u64, "the cumulative pool tally is not the work done");
        assert_eq!(rep.store_field_pool_refusals, 0, "commit published refusals the store did not make");
        assert_eq!(rep.store_compat_appends, 0, "the pool path went through the owned-`Event` API {} time(s)", rep.store_compat_appends);
        println!(
            "G41 tag=pool_named kinds={kinds} per_event_allocs=0.000 cap={}B held={}B in_use={}B \
             peak={}B appended={} len={} refusals={} compat_appends={} (one flat pool, no \
             per-event block)",
            rep.store_field_pool_cap_bytes,
            rep.store_field_pool_reserved_bytes,
            rep.store_field_pool_bytes,
            rep.store_field_pool_peak_bytes,
            rep.store_field_pool_appended,
            rep.store_field_pool_len,
            rep.store_field_pool_refusals,
            rep.store_compat_appends,
        );
        std::hint::black_box(&mut m);
    }

    // 2. the slope and the cliff.
    println!(
        "G41 tag=slope name_path_first_kind={name_at_first} last_kind={name_at_last} \
         slope={} at_256={name_at_256} at_257={name_at_257} cliff={} \
         ingest_ship_lo={ship_lo} ship_hi={ship_hi} ctrl_lo={ctrl_lo} ctrl_hi={ctrl_hi}",
        name_at_last as i64 - name_at_first as i64,
        name_at_257 as i64 - name_at_256 as i64,
    );
    if ns {
        assert!(
            name_at_last as i64 - name_at_first as i64 <= KIND_SLOPE_CEILING_NS as i64,
        "resolving a kind name costs {} ns more at 512 kinds than at 1 kind, over the \
             {KIND_SLOPE_CEILING_NS} ns slope ceiling (the pin's BTreeMap cost ~15 ns)",
            name_at_last as i64 - name_at_first as i64,
        );
        assert!(
            (name_at_257 as i64 - name_at_256 as i64).abs() <= KIND_CLIFF_CEILING_NS as i64,
            "the 256→257 kind step cost {} ns; the pin reported a cliff here",
            name_at_257 as i64 - name_at_256 as i64,
        );
    }

    // 5. the kind ceiling: a crossing refuses, it does not grow.
    let mut wide = String::from("event e1(a: int)\nevent e2(a: int)\nevent e3(a: int)\n\
                                 event e4(a: int)\nguard g { a == 1 }\n");
    for k in 1..=4 {
        wide.push_str(&format!("forbid r{k} on e{k} partition by a horizon 8 g ;\n"));
    }
    let mut intern = jtl0::value::TextIntern::new();
    let parsed = parse_policy(&wide, &mut intern).expect("parses"); // panic-ok: fixture
    let caps = Caps { max_event_kinds: 2, ..Caps::default() };
    let refused = load(&parsed.policy, &caps, 8);
    assert!(!refused.accepted(), "a crossing kind table was accepted");
    let kinds_refusal = refused
        .refusals
        .iter()
        .find(|r| r.kind == RefusalKind::TooManyKinds)
        .expect("the kind table crossing must refuse with TooManyKinds");
    assert_eq!(kinds_refusal.cap, "max_event_kinds=2", "the refusal must name the cap");
    assert!(
        kinds_refusal.measured.starts_with("event_kinds=4"),
        "the refusal must publish the measured level: {}",
        kinds_refusal.measured
    );
    println!(
        "G41 tag=refusal measured={} cap={} kinds={} index_bytes={}",
        refused.report.event_kinds, refused.report.max_event_kinds, refused.report.event_kinds, refused.report.kind_index_bytes,
    );
    // The schema's own ceiling refuses rather than growing.
    let mut s = Schema::with_max_kinds(4);
    for k in 0..4 {
        s.add_kind(&format!("k{k}"), &[("a", Sort::Int)]).expect("inside the ceiling"); // panic-ok: fixture
    }
    assert!(s.add_kind("k4", &[("a", Sort::Int)]).is_err(), "add_kind grew past its ceiling");
    assert_eq!(s.n_kinds(), 4, "the refused kind entered the table");
    assert_eq!(s.kind_id("k4"), None, "the refused kind resolves");

    // 6. invariance: the id path and the move change no verdict and no witness. Same corpora,
    // same rules, one store built the way the pin built it (clone on append) and one moved.
    let mut diverging = 0usize;
    let mut pairs_compared = 0usize;
    for (tag, cases) in [
        ("corpus", gen::corpus(SEED, 200)),
        ("corpus_wide", gen::corpus_wide(SEED, 120, WIDE_HORIZON, WIDE_HISTORY)),
    ] {
        for case in cases.iter().map(keyed_case) {
            for km in [KeyMaterialization::Lazy, KeyMaterialization::OnCommit] {
                for dir in [BuildDirection::SpanBounded, BuildDirection::FullForward] {
                    let caps = Caps {
                        key_materialization: km,
                        build_direction: dir,
                        max_keys_per_rule: 16,
                        max_state_bytes_per_rule: 2_097_152,
                        max_state_bytes_total: 33_554_432,
                        max_horizon: 4_096,
                        ..Caps::default()
                    };
                    let horizon = WIDE_HORIZON.max(case.history.len() + 8);
                    // The pin's shape: append takes a reference and clones.
                    let mut cloned = Store::new(horizon);
                    // The shipping shape: the event moves, and a second one is built by id.
                    let mut moved = Store::with_reserve(horizon, horizon);
                    for e in case.history.entries() {
                        let ev = jtl0::value::Event::new(e.kind(), case.history.fields(e).to_vec());
                        cloned.append(&case.policy.schema, &ev).expect("horizon"); // panic-ok: fixture
                        // Re-build the same event through the id path: the field names come
                        // the declared kind, the values from the stored event, positionally.
                        let kind = case.policy.schema.kind(e.kind()).expect("declared"); // panic-ok: fixture
                        let given: Vec<(&str, Value)> = kind
                            .fields
                            .iter()
                            .zip(case.history.fields(e).iter())
                            .map(|(f, v)| (f.name.as_str(), v.clone()))
                            .collect();
                        let by_id = case.policy.schema.build_event_id(e.kind(), &given).expect("build"); // panic-ok: fixture
                        assert_eq!(by_id, ev, "the id path rebuilt a different event");
                        moved.append_owned(&case.policy.schema, by_id).expect("horizon"); // panic-ok: fixture
                    }
                    let fields = |s: &Store| -> Vec<Vec<Value>> {
                        s.entries().iter().map(|e| s.fields(e).to_vec()).collect()
                    };
                    assert_eq!(fields(&cloned), fields(&moved), "the move lost or reordered a field value");
                    assert_eq!(cloned.len(), moved.len(), "the move dropped an entry");
                    let out = load(&case.policy, &caps, horizon);
                    if !out.accepted() {
                        continue; // a case this rule class cannot carry; both arms skip it alike
                    }
                    let rule_id = case.policy.rules[case.rule_idx].id.clone();
                    let a = arm(&out.loaded, &cloned, &rule_id, &case.candidate);
                    let b = arm(&out.loaded, &moved, &rule_id, &case.candidate);
                    pairs_compared += 1;
                    if a != b {
                        diverging += 1;
                        println!("G41 DIVERGE case={} {km:?} {dir:?}: {a} vs {b}", case.label);
                    }
                }
            }
        }
        println!("G41 tag=invariance corpus={tag} pairs={pairs_compared} divergences={diverging}");
    }
    assert_eq!(diverging, 0, "the ingest rewrite changed a verdict or a witness set");
    assert!(pairs_compared >= 600, "the invariance arm compared only {pairs_compared} pairs");
}

/// One arm's answer, class **and** witness set, in the form G37 compares: a denial that names
/// different positions is a different answer even when both arms deny.
fn arm(loaded: &jtl0::admit::LoadedPolicy, store: &Store, rule_id: &str, candidate: &Event) -> String {
    let mut mon = Monitor::new(loaded);
    let mut rep = Report::new();
    mon.commit(loaded, store, &mut rep);
    for _call in 1..=MAX_CALLS {
        let v = mon.decide(loaded, store, rule_id, candidate, BUDGET, &mut rep);
        let s = match &v {
            Verdict::Allow => "allow".to_string(),
            Verdict::Deny(d) => {
                let mut pos: Vec<u32> = d.payload().witness.positions.clone();
                pos.sort_unstable();
                format!("deny[{}]", pos.iter().map(|p| p.to_string()).collect::<Vec<String>>().join(","))
            }
            Verdict::Uncertified(u) => format!("uncertified({:?})", u.why),
        };
        if !v.is_uncertified() {
            return s;
        }
    }
    "uncertified(budget)".to_string()
}

/// The keyed variant, exactly as gate G37 builds it: the same policy and rule, `partition by n`
/// with exact routing.
fn keyed_case(case: &gen::Case) -> gen::Case {
    let mut c = case.clone();
    let r = &mut c.policy.rules[c.rule_idx];
    r.applies_to = Some(r.applies_to.unwrap_or(c.candidate.kind));
    r.partition = Some(PartitionDecl { keys: vec!["n".to_string()], feeds: Vec::new() });
    c
}

/// ** the store's field pool is declared, counted, and refuses — the identity that replaces
/// the retired "one named block per event" one. `Store::field_pool_cap_bytes` is what the caller
/// declared, `field_pool_reserved_bytes` is what the vector holds, and the two must be the same
/// raw number; `field_pool_len` / `field_pool_bytes` are the levels, `field_pool_peak_bytes`
/// high-water mark, `field_pool_values_appended` the cumulative tally, and going past the bound is
/// a counted `StoreError::FieldPoolExceeded` that leaves the history unchanged.
#[test]
fn the_field_pool_is_declared_counted_and_refuses_instead_of_growing() {
    let _g = measure_lock();
    for kinds in [4usize, 64, 512] {
        let schema = schema_with(kinds);
        let horizon = H + 64;
        let declared = jtl0::store::field_pool_bytes_for(H, ARITY);
        let mut store = Store::with_pool(horizon, H, declared);
        let m = common::measure::mark();
        for i in 0..H {
            store
                .append_named(
                    &schema,
                    (i % kinds) as u32,
                    &[
                        ("agent", Value::Int((i % 17) as i64)),
                        ("path", Value::Int((i % 4) as i64)),
                        ("action", Value::Int((i % 3) as i64)),
                    ],
                )
                .expect("inside the caps"); // panic-ok: fixture
        }
        let allocs = m.allocs();
        let foreign = m.foreign_allocs();
        // Same form as the ingest arm above: the ceiling is **0.000 allocations per event**, so
        // stray allocation from another thread's measurement window in this binary cannot fake
        // green, and a re-introduced per-event block (1.000 / event, `fault-per-event-fields`) cannot.
        assert!(
            (allocs as f64 / H as f64) < 0.005,
            "the pool ingest path allocated {allocs} times over {} events ({:.4} per event): the \
             pool was reserved from a declaration, so a steady-state append must allocate nothing \
             (`Store::append_named` is the path gate G41's ceiling is about)",
            H,
            allocs as f64 / H as f64,
        );
        // What another thread allocated while this window was open is reported, not charged:
        // 0.000 identity above is the measuring thread's, and it no longer depends on how many
        // tests share the process.
        println!(
            "G41 tag=pool_window kinds={kinds} window_allocs={allocs} window_foreign_allocs={foreign} \
             events={H} (thread-scoped window: a sibling test or libtest bookkeeping can no longer \
             inflate the 0.000 identity)",
        );
        // predicted == declared == held, in raw bytes.
        assert_eq!(store.field_pool_cap_bytes(), declared, "the declared bound moved");
        assert_eq!(store.field_pool_reserved_bytes(), declared, "held bytes are not the declaration: {} vs {}", store.field_pool_reserved_bytes(), declared);
        assert_eq!(store.field_pool_len(), H * ARITY, "the pool does not hold one slot per declared field of every retained event");
        assert_eq!(store.field_pool_bytes(), H * ARITY * std::mem::size_of::<jtl0::value::Value>(), "in-use bytes disagree with the slot count");
        assert_eq!(store.field_pool_peak_bytes(), store.field_pool_bytes(), "the peak is not the high-water mark of a monotonic fill");
        assert_eq!(store.field_pool_values_appended(), (H * ARITY) as u64, "the cumulative tally is not the work done");
        // The refusal, not a growth: one event more than the declared bound, and the pool is
        // exactly as it was afterwards.
        let before_len = store.field_pool_len();
        let before_entries = store.len();
        let r = store.append_named(
            &schema,
            0,
            &[("agent", Value::Int(1)), ("path", Value::Int(2)), ("action", Value::Int(3))],
        );
        assert!(matches!(r, Err(jtl0::store::StoreError::FieldPoolExceeded { .. })), "past the declared bound the store must refuse, got {r:?}"); // panic-ok: gate assertion
        assert_eq!(store.field_pool_len(), before_len, "the refusal changed the pool");
        assert_eq!(store.len(), before_entries, "the refusal changed the history");
        assert_eq!(store.field_pool_refusals(), 1, "the refusal is not counted");
        let pol = parse_policy(
            "event e(a: int)\nguard g { a == 1 }\nforbid x on e partition by a horizon 8 g ;",
            &mut jtl0::value::TextIntern::new(),
        )
        .expect("parses"); // panic-ok: fixture
        let loaded = load(&pol.policy, &Caps::default(), horizon);
        let mut rep = Report::new();
        Monitor::new(&loaded.loaded).commit(&loaded.loaded, &store, &mut rep);
        println!(
            "G41 tag=pool_identity kinds={kinds} allocs_per_event=0.000 declared={}B held={}B \
             in_use={}B peak={}B appended={} len={} refusals={} ratio={:.3}",
            declared,
            store.field_pool_reserved_bytes(),
            store.field_pool_bytes(),
            store.field_pool_peak_bytes(),
            store.field_pool_values_appended(),
            store.field_pool_len(),
            store.field_pool_refusals(),
            store.field_pool_reserved_bytes() as f64 / declared as f64,
        );
    }
}


/// A schema declaring one kind of exactly `arity` fields, for the reservation-policy arm. Names
/// are positional (`f0..`) so the arity is the only thing that varies between columns.
fn schema_arity(arity: usize) -> Schema {
    let mut s = Schema::new();
    let names: Vec<String> = (0..arity).map(|i| format!("f{i}")).collect();
    let fields: Vec<(&str, Sort)> =
        names.iter().map(|n| (n.as_str(), Sort::Int)).collect();
    s.add_kind("wide", &fields).expect("inside MAX_FIELDS_PER_KIND"); // panic-ok: fixture
    s
}

///  (lever 1): the pool *reservation* may be declared from the schema's arity without
/// moving the pool's *bound*.** `Store::with_reserve` has always reserved
/// `field_pool_bytes_for(reserve, MAX_FIELDS_PER_KIND)` — 256 B per reserved entry at a 32 B slot
/// while a store whose kinds are 3 wide retains 96 B. `Store::with_reserve_arity` takes
/// [`Schema::max_declared_arity`] instead. This arm is the layout-neutral proof, in raw bytes
///
/// * the **cap** is the same raw number as the default-built store's (`field_pool_cap_bytes`), so no
///   append is refused that the old shape accepted and none is accepted that it refused;
/// * the **reservation** is exactly `field_pool_bytes_for(reserve, declared_arity)`,
///   predicted == declared == held with ratio exactly 1.000, printed as bytes not just a ratio;
/// * filling the whole horizon through `append_named` at the widest legal kind costs **0 refusals**
///   in both shapes — the arity-tight store only pays counted `pool_regrowths`, the published slow
///   path, which is what keeps the reservation a policy rather than a bound.
#[test]
fn the_pool_reservation_is_declared_from_the_schema_arity_and_the_bound_does_not_move() {
    let _g = measure_lock();
    let horizon = 4_096usize;
    for arity in [1usize, 3, 4, MAX_FIELDS_PER_KIND] {
        let schema = schema_arity(arity);
        assert_eq!(
            schema.max_declared_arity(),
            arity,
            "the fixture schema declares {arity} fields but reports {}",
            schema.max_declared_arity()
        );
        let widest_bytes = jtl0::store::field_pool_bytes_for(horizon, MAX_FIELDS_PER_KIND);
        let declared_bytes = jtl0::store::field_pool_bytes_for(horizon, arity);
        let wide = Store::with_reserve(horizon, horizon);
        let tight = Store::with_reserve_arity(horizon, horizon, arity);

        // The bound is untouched by the reservation policy: same cap, same entry array.
        assert_eq!(wide.field_pool_cap_bytes(), widest_bytes, "the default cap moved");
        assert_eq!(
            tight.field_pool_cap_bytes(),
            wide.field_pool_cap_bytes(),
            "with_reserve_arity changed the pool's bound ({} B vs {} B) — this lever is only \
             admissible if it changes the reservation and nothing else",
            tight.field_pool_cap_bytes(),
            wide.field_pool_cap_bytes(),
        );
        assert_eq!(tight.entries_reserved_bytes(), wide.entries_reserved_bytes());
        assert_eq!(tight.entries_capacity(), wide.entries_capacity());

        // predicted == declared == held, in raw bytes, for the arity-declared reservation.
        assert_eq!(tight.field_pool_reserve_arity(), arity, "the declared arity was not carried");
        assert_eq!(tight.field_pool_reserve_bytes(), declared_bytes, "the declared reservation is not the arithmetic");
        assert_eq!(
            tight.field_pool_reserved_bytes(),
            tight.field_pool_reserve_bytes(),
            "held pool bytes are not the declaration: held={} declared={}",
            tight.field_pool_reserved_bytes(),
            tight.field_pool_reserve_bytes(),
        );
        assert_eq!(
            wide.field_pool_reserved_bytes(),
            widest_bytes,
            "the default shape's held bytes are not its declaration"
        );

        // Same appends, both shapes, all the way to the horizon at the **widest legal** kind:
        // refusal boundary is the horizon, never the reservation. The tight store pays counted
        // `pool_regrowths` for the difference, which is what makes its reservation a policy
        // not a bound.
        let wide_schema = schema_arity(MAX_FIELDS_PER_KIND);
        let wnames: Vec<String> = (0..MAX_FIELDS_PER_KIND).map(|i| format!("f{i}")).collect();
        let mut wide = Store::with_reserve(horizon, horizon);
        let mut tight = Store::with_reserve_arity(horizon, horizon, arity);
        let mut refused_w = 0usize;
        let mut refused_t = 0usize;
        for i in 0..horizon {
            let given: Vec<(&str, Value)> = wnames
                .iter()
                .map(|n| (n.as_str(), Value::Int((i % 7) as i64)))
                .collect();
            if wide.append_named(&wide_schema, 0, &given).is_err() {
                refused_w += 1;
            }
            if tight.append_named(&wide_schema, 0, &given).is_err() {
                refused_t += 1;
            }
        }
        assert_eq!(refused_w, 0, "the widest-legal store refused an append its bound permits");
        assert_eq!(refused_t, 0, "the arity-tight store refused an append its bound permits");
        assert_eq!(wide.field_pool_refusals(), tight.field_pool_refusals(), "the two shapes refused differently");
        assert_eq!(wide.field_pool_bytes(), tight.field_pool_bytes(), "the two shapes retained different bytes");
        assert!(
            tight.field_pool_regrowths() > 0 || arity == MAX_FIELDS_PER_KIND,
            "a reservation narrower than the kinds appended must show up as a counted regrowth \
             (tight_reserved={}B wide_reserved={}B regrowths={})",
            tight.field_pool_reserved_bytes(),
            wide.field_pool_reserved_bytes(),
            tight.field_pool_regrowths(),
        );
        println!(
            "G41 tag=pool_reserve_fill horizon={horizon} declared_arity={arity} \
             wide_reserved={}B wide_regrowths={} tight_reserved={}B tight_regrowths={} \
             both_in_use={}B both_pool_len={} cap={}B refusals={}/{} ratio={:.3}",
            wide.field_pool_reserved_bytes(),
            wide.field_pool_regrowths(),
            tight.field_pool_reserved_bytes(),
            tight.field_pool_regrowths(),
            wide.field_pool_bytes(),
            wide.field_pool_len(),
            wide.field_pool_cap_bytes(),
            wide.field_pool_refusals(),
            tight.field_pool_refusals(),
            tight.field_pool_reserved_bytes() as f64 / declared_bytes.max(1) as f64,
        );

        // And the arity-matched fill: declared == held == in use, no regrowth, no refusal, and
        // horizon (not the pool) is what stops the history one event later.
        let names: Vec<String> = (0..MAX_FIELDS_PER_KIND).map(|i| format!("f{i}")).collect();
        let mut fill = Store::with_reserve_arity(horizon, horizon, arity);
        for i in 0..horizon {
            let given: Vec<(&str, Value)> = (0..arity)
                .map(|k| (names[k].as_str(), Value::Int((i % 7) as i64)))
                .collect();
            fill.append_named(&schema, 0, &given).expect("inside the bound"); // panic-ok: gate fixture
        }
        assert_eq!(fill.field_pool_refusals(), 0, "a horizon-full fill refused the pool bound");
        assert_eq!(fill.field_pool_regrowths(), 0, "an arity-matched reservation grew the pool {} time(s)", fill.field_pool_regrowths());
        assert_eq!(fill.regrowths(), 0, "the entry array regrew {} time(s)", fill.regrowths());
        let over_given = (0..arity)
            .map(|k| (names[k].as_str(), Value::Int(1)))
            .collect::<Vec<(&str, Value)>>();
        let over = fill.append_named(&schema, 0, &over_given);
        // The same over-bound append on a **widest-legal** store filled identically must answer
        // same way: the reservation policy moved no refusal, at the bound or anywhere else.
        let mut over_wide = Store::with_reserve(horizon, horizon);
        for i in 0..horizon {
            let given: Vec<(&str, Value)> = (0..arity)
                .map(|k| (names[k].as_str(), Value::Int((i % 7) as i64)))
                .collect();
            over_wide.append_named(&schema, 0, &given).expect("inside the bound"); // panic-ok: gate fixture
        }
        let over_wide = over_wide.append_named(&schema, 0, &over_given);
        assert!(
            matches!(
                over,
                Err(jtl0::store::StoreError::HorizonExceeded { .. })
                    | Err(jtl0::store::StoreError::FieldPoolExceeded { .. })
            ),
            "past its bound the store must refuse with a named bound, got {over:?}"
        ); // panic-ok: gate assertion
        assert_eq!(
            format!("{over:?}").split_whitespace().next().map(|s| s.to_string()),
            format!("{over_wide:?}").split_whitespace().next().map(|s| s.to_string()),
            "the arity-tight store answered {over:?} where the widest-legal store answered {over_wide:?}"
        );
        println!(
            "G41 tag=pool_reserve_arity horizon={horizon} reserve={horizon} declared_arity={arity} \
             widest_arity={MAX_FIELDS_PER_KIND} default_reserved={}B arity_declared={}B \
             arity_held={}B predicted={}B in_use={}B pool_len={} cap={}B(unchanged) \
             regrowths={} refusals={} ratio=1.000",
            Store::with_reserve(horizon, horizon).field_pool_reserved_bytes(),
            declared_bytes,
            fill.field_pool_reserved_bytes(),
            declared_bytes,
            fill.field_pool_bytes(),
            fill.field_pool_len(),
            fill.field_pool_cap_bytes(),
            fill.field_pool_regrowths(),
            fill.field_pool_refusals(),
        );
        assert_eq!(
            fill.field_pool_reserved_bytes() as f64 / declared_bytes as f64,
            1.0,
            "the arity-declared reservation is not held exactly"
        );
        assert_eq!(fill.field_pool_len(), horizon * arity, "the pool does not hold the declared slots");
        assert_eq!(fill.field_pool_bytes(), horizon * arity * std::mem::size_of::<Value>());
    }
}

///  (reader migration, arm 1):** the two ingest APIs must answer identically. A store filled
/// through the pool (`append_fields`) and one filled through owned `Event`s (`append_owned`) are
/// compared verdict-for-verdict and witness-for-witness across
/// `KeyMaterialization::{Lazy, OnCommit} x BuildDirection::{SpanBounded, FullForward}` — the same
/// differential G41 already runs for the clone / move pair, now pointed at the API pair the arena
/// introduced. If a reader had been migrated to read the wrong slice, this is where it shows.
#[test]
fn the_pool_api_and_the_owned_event_api_answer_identically() {
    let _g = measure_lock();
    let mut diverging = 0usize;
    let mut compared = 0usize;
    let corpus = gen::corpus_wide(SEED, 120, WIDE_HORIZON, WIDE_HISTORY);
    for (ci, case) in corpus.iter().enumerate().take(60) {
            let horizon = WIDE_HORIZON.max(case.history.len() + 8);
            for km in [KeyMaterialization::Lazy, KeyMaterialization::OnCommit] {
                for dir in [BuildDirection::SpanBounded, BuildDirection::FullForward] {
                    let caps = Caps {
                        key_materialization: km,
                        build_direction: dir,
                        max_keys_per_rule: 16,
                        max_state_bytes_per_rule: 2_097_152,
                        max_state_bytes_total: 33_554_432,
                        max_horizon: 4_096,
                        ..Caps::default()
                    };
                    // Arm A: the pool API, values written straight into the store.
                    let mut pool_store = Store::with_pool(
                        horizon,
                        horizon,
                        jtl0::store::field_pool_bytes_for(horizon, MAX_FIELDS_PER_KIND),
                    );
                    // Arm B: the owned-`Event` API, one field vector per event.
                    let mut owned_store = Store::with_pool(
                        horizon,
                        horizon,
                        jtl0::store::field_pool_bytes_for(horizon, MAX_FIELDS_PER_KIND),
                    );
                    for e in case.history.entries() {
                        pool_store
                            .append_fields(&case.policy.schema, e.kind(), case.history.fields(e))
                            .expect("inside the caps"); // panic-ok: fixture
                        let ev = jtl0::value::Event::new(e.kind(), case.history.fields(e).to_vec());
                        owned_store
                            .append_owned(&case.policy.schema, ev)
                            .expect("inside the caps"); // panic-ok: fixture
                    }
                    // The store's own view of the two histories must agree, field for field.
                    let read = |s: &Store| -> Vec<(u64, u32, Vec<Value>)> {
                        s.entries()
                            .iter()
                            .map(|e| (e.pos, e.kind(), s.fields(e).to_vec()))
                            .collect()
                    };
                    assert_eq!(
                        read(&pool_store),
                        read(&owned_store),
                        "case {ci}: the pool API and the owned-`Event` API retained different history"
                    );
                    let out = load(&case.policy, &caps, horizon);
                    if !out.accepted() {
                        continue;
                    }
                    let rule_id = case.policy.rules[case.rule_idx].id.clone();
                    let a = arm(&out.loaded, &pool_store, &rule_id, &case.candidate);
                    let b = arm(&out.loaded, &owned_store, &rule_id, &case.candidate);
                    compared += 1;
                    if a != b {
                        diverging += 1;
                        println!("G41 DIVERGE api case={ci} {km:?} {dir:?}: {a} vs {b}");
                    }
                }
            }
        }
    println!("G41 tag=api_invariance pairs={compared} divergences={diverging}");
    assert!(compared > 100, "the API invariance arm compared only {compared} pairs — it went vacuous");
    assert_eq!(diverging, 0, "the pool API changed a verdict or a witness position ({diverging} pair(s))");
}

///  (bounded retention, arm 2):** the pool is a `Caps`-style table — declared bound,
/// published counters, and a **refusal** at the bound that leaves the history unchanged. Retention
/// reclaims the dropped events' slots (so `field_pool_len` is a level that goes *down*), and
/// surviving entries' offsets are renumbered in the same pass, which is what keeps the pool
/// being a leak with a counter on it.
#[test]
fn the_field_pool_refuses_at_its_bound_and_retention_reclaims_it() {
    let _g = measure_lock();
    let schema = schema_with(4);
    // A pool declared for exactly 8 events of arity 3, and a horizon that would allow far more
    // the bound that bites is the pool's, not the horizon's.
    let events_declared = 8usize;
    let declared = jtl0::store::field_pool_bytes_for(events_declared, ARITY);
    let mut s = Store::with_pool(4 * events_declared, 4 * events_declared, declared);
    for i in 0..events_declared {
        s.append_named(
            &schema,
            (i % 4) as u32,
            &[
                ("agent", Value::Int(i as i64)),
                ("path", Value::Int(0)),
                ("action", Value::Int(1)),
            ],
        )
        .expect("inside the declared bound"); // panic-ok: fixture
    }
    assert_eq!(s.field_pool_len(), events_declared * ARITY);
    assert_eq!(s.field_pool_peak_bytes(), declared, "peak = the declared fill");
    let r = s.append_named(
        &schema,
        0,
        &[("agent", Value::Int(9)), ("path", Value::Int(0)), ("action", Value::Int(1))],
    );
    assert!(matches!(r, Err(jtl0::store::StoreError::FieldPoolExceeded { .. })), "past the bound: refuse, got {r:?}"); // panic-ok: gate assertion
    assert_eq!(s.len(), events_declared, "the refusal appended an entry");
    assert_eq!(s.field_pool_refusals(), 1, "the refusal is not counted");
    assert_eq!(s.field_pool_regrowths(), 0, "the pool grew instead of refusing");
    println!(
        "G41 tag=pool_refusal cap={declared}B len={} held={}B refusals={} regrowths={}",
        s.field_pool_len(),
        s.field_pool_reserved_bytes(),
        s.field_pool_refusals(),
        s.field_pool_regrowths(),
    );

    // Retention: the dropped events' slots come back, the survivors keep addressing their values,
    // and the peak stays published beside the (now lower) level.
    let before = s.field_pool_len();
    let rev = s.truncate_front(3);
    assert_eq!(s.len(), events_declared - 3, "retention dropped the wrong number");
    assert_eq!(s.field_pool_len(), before - 3 * ARITY, "retention did not reclaim the pool");
    assert_eq!(s.field_pool_reclaimed_values(), (3 * ARITY) as u64, "the reclaim is not counted");
    assert_eq!(s.field_pool_peak_bytes(), declared, "the peak moved with the level: peak must stay the high-water mark");
    assert_eq!(s.revision(), rev, "retention did not bump the revision");
    // The surviving entries still address their own values (offsets renumbered, not dangling).
    for (i, e) in s.entries().iter().enumerate() {
        let f = s.fields(e);
        assert_eq!(f.len(), ARITY, "entry {i} lost its field slice after the renumber");
        assert_eq!(f[2], Value::Int(1), "entry {i} reads someone else's field value");
    }
    println!(
        "G41 tag=pool_retain len={} reclaimed={} peak={}B in_use={}B dropped={}",
        s.field_pool_len(),
        s.field_pool_reclaimed_values(),
        s.field_pool_peak_bytes(),
        s.field_pool_bytes(),
        s.dropped(),
    );
}
