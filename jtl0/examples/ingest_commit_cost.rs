// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Measurement arm — the ingest path and the eager commit pass.
//!
//! Contained, repeated, and published by `tools/ingest-commit-cost-run.sh`. This is the in-tree twin of
//! the external ingest and binding-churn harnesses, so a number quoted by gate G41 or G42
//! can be traced to a command that ran
//! on this tree rather than to a transcript.
//!
//! Two halves
//!
//! 1. **ingest anatomy**, the kind sweep {1,4,16,64,256,257,512} at fixed field arity, split into
//!    the named costs the target asks for: `kind_lookup` (`Schema::kind_id`, one probe),
//!    `build_event_id` (id path, one pass over the field pairs), `build_event` (name path =
//!    lookup + the same pass), `append_owned` (move), `append` (the earlier clone path),
//!    `ingest_id_path` (id path + move, on a store whose capacity is declared) and `ingest_name_path`
//!    (name path + clone, on a store that grows amortized). Allocations are counted by
//!    `#[global_allocator]` registered **in this binary only** (the same trick as gate G10:
//!    kernel itself never sees an allocator, so G8 stays green).
//! 2. **the eager commit decomposition**, on the binding_churn rule (`require … since[0.W]
//!    same_read`, `partition by principal, resource`), in three arms that differ only in what
//!    commit pass has to do
//!    * `commit_lazy` — the routing floor: kind-plan probe, feed tuple, route-index lookup. No
//!      key is resident in `Lazy` mode, so nothing binds and nothing folds;
//!    * `commit_eager_since` — the shipping eager pass on the same policy: probe + lookup +
//!      bind (once per key) + fold + **two** guard evaluations per event;
//!    * `commit_eager_past` — the same store and key space under a `past[lo..hi]` rule, which
//!      evaluates **one** guard per event: the difference prices the guard half of the fold.
//!    Their differences are the published decomposition; the counters beside them
//!    (`route_probes`, `key_commits`, `guard_evals`, `commit_steps`,
//!    `keys_materialized_eagerly`) prove each arm did the work it claims.
//!
//! Verdicts are never the subject of this example; the invariance claims live in the gates
//! (G27 / G34 / G39 / G41). Numbers printed here are cost, and every one of them is a median over
//! `REPS` repetitions with the min.max spread.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::time::Instant;

use jtl0::admit::{load, BuildDirection, Caps, KeyMaterialization};
use jtl0::eval::Monitor;
use jtl0::parse::parse_policy;
use jtl0::report::Report;
use jtl0::store::{Store, DEFAULT_STORE_RESERVE_EVENTS, ENTRY_BYTES};
use jtl0::value::{Schema, Sort, Value};

const REPS: usize = 5;
const H: usize = 4096;
const KINDS: [usize; 7] = [1, 4, 16, 64, 256, 257, 512];

// ---- counting allocator (harness-side; see the G10 note in tests / g10_alloc_accounting.rs) ----

struct Counting;
static ALLOCS: AtomicU64 = AtomicU64::new(0);
static BYTES: AtomicU64 = AtomicU64::new(0);

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCS.fetch_add(1, Relaxed);
        BYTES.fetch_add(layout.size() as u64, Relaxed);
        System.alloc(layout)
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        System.dealloc(ptr, layout)
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // Charged as G10 charges it: one allocation of the new size plus one free. It must go
        // through `System.realloc` — a hand-rolled free-then-alloc tramples the heap.
        ALLOCS.fetch_add(1, Relaxed);
        BYTES.fetch_add(new_size as u64, Relaxed);
        System.realloc(ptr, layout, new_size)
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

fn median(v: &[u128]) -> u128 {
    let mut v = v.to_vec();
    v.sort_unstable();
    v[v.len() / 2]
}

/// One column: run `f` REPS times, print ns / op (median + spread) and allocations per op.
fn col(tag: &str, ops: usize, mut f: impl FnMut()) {
    let mut ns = Vec::new();
    let mut al = Vec::new();
    let mut by = Vec::new();
    for _ in 0..REPS {
        let a0 = ALLOCS.load(Relaxed);
        let b0 = BYTES.load(Relaxed);
        let t = Instant::now();
        f();
        ns.push(t.elapsed().as_nanos());
        al.push(ALLOCS.load(Relaxed) - a0);
        by.push(BYTES.load(Relaxed) - b0);
    }
    let lo = *ns.iter().min().unwrap();
    let hi = *ns.iter().max().unwrap();
    println!(
        "COST tag={tag} ops={ops} ns_per_op={} min_ns_per_op={} max_ns_per_op={} \
         allocs_per_op={:.3} bytes_per_op={:.1}",
        median(&ns) / ops as u128,
        lo / ops as u128,
        hi / ops as u128,
        al.iter().sum::<u64>() as f64 / (REPS * ops) as f64,
        by.iter().sum::<u64>() as f64 / (REPS * ops) as f64,
    );
}

fn schema_with_kinds(kinds: usize) -> Schema {
    let mut s = Schema::new();
    for k in 0..kinds {
        s.add_kind(
            &format!("k{k}"),
            &[("agent", Sort::Int), ("path", Sort::Int), ("action", Sort::Int)],
        )
        .expect("kind fits the declared cap"); // panic-ok: measurement fixture, kinds <= 512 < cap
    }
    s
}

fn ingest_part_1() {
    println!("COST part=ingest history={H} reps={REPS} fields=3");
    for &kinds in KINDS.iter() {
        let schema = schema_with_kinds(kinds);
        // The names are resolved outside the timed loop **only** for the id-path arm; the name
        // path pays its lookup inside the window, which is the whole question.
        let names: Vec<String> = (0..H).map(|i| format!("k{}", i % kinds)).collect();
        let name_refs: Vec<&str> = names.iter().map(|s| s.as_str()).collect();
        let ids: Vec<u32> = (0..H).map(|i| (i % kinds) as u32).collect();
        let vals: Vec<[i64; 3]> = (0..H).map(|i| [(i % 17) as i64, (i % 4) as i64, (i % 3) as i64]).collect();
        let pairs: Vec<Vec<(&str, Value)>> = vals
            .iter()
            .map(|v| {
                vec![
                    ("agent", Value::Int(v[0])),
                    ("path", Value::Int(v[1])),
                    ("action", Value::Int(v[2])),
                ]
            })
            .collect();
        let horizon = H + 64;

        col("kind_lookup", H, || {
            for i in 0..H {
                std::hint::black_box(schema.kind_id(name_refs[i]));
            }
        });
        col("build_event_id", H, || {
            for i in 0..H {
                std::hint::black_box(schema.build_event_id(ids[i], &pairs[i]).expect("build")); // panic-ok: fixture
            }
        });
        col("build_event_name", H, || {
            for i in 0..H {
                std::hint::black_box(schema.build_event(name_refs[i], &pairs[i]).expect("build")); // panic-ok: fixture
            }
        });
        let built: Vec<jtl0::value::Event> = (0..H)
            .map(|i| schema.build_event_id(ids[i], &pairs[i]).expect("build")) // panic-ok: fixture
            .collect();
        // `append` on pre-built events: the earlier store-side cost (clone + push).
        col("append_clone_path", H, || {
            let mut s = Store::new(horizon);
            for ev in &built {
                s.append(&schema, ev).expect("horizon"); // panic-ok: fixture
            }
        });
        col("ingest_id_path", H, || {
            let mut s = Store::with_reserve(horizon, horizon);
            for i in 0..H {
                let ev = schema.build_event_id(ids[i], &pairs[i]).expect("build"); // panic-ok: fixture
                s.append_owned(&schema, ev).expect("horizon"); // panic-ok: fixture
            }
        });
        col("ingest_name_path", H, || {
            let mut s = Store::new(horizon);
            for i in 0..H {
                let ev = schema.build_event(name_refs[i], &pairs[i]).expect("build"); // panic-ok: fixture
                s.append(&schema, &ev).expect("horizon"); // panic-ok: fixture
            }
        });
        // `build_event_id + append_owned` is the shipping ingest path; the store-side cost is
        // then `ingest_id_path - build_event_id`, which is a derivation the gate publishes rather
        // than a column that quietly re-runs the build.

        // The store's own footprint, published from declared numbers (G41's ratio arm).
        let mut s = Store::with_reserve(horizon, DEFAULT_STORE_RESERVE_EVENTS);
        let predicted = s.reserve_events().min(horizon) * ENTRY_BYTES;
        for i in 0..H.min(s.reserve_events()) {
            let ev = schema.build_event_id(ids[i], &pairs[i]).expect("build"); // panic-ok: fixture
            s.append_owned(&schema, ev).expect("horizon"); // panic-ok: fixture
        }
        let mut rep = Report::new();
        println!(
            "COST tag=store_reserve kinds={kinds} reserve_events={} predicted_bytes={predicted} \
             capacity={} held_bytes={} fields_bytes={} regrowths={} ratio={:.3}",
            s.reserve_events(),
            s.entries_capacity(),
            s.entries_reserved_bytes(),
            s.field_pool_reserved_bytes(),
            s.regrowths(),
            s.entries_reserved_bytes() as f64 / predicted.max(1) as f64,
        );
        rep.store_reserved_bytes = s.entries_reserved_bytes() as u64;
        std::hint::black_box(&rep);
    }
}

// ---- part 2: the eager commit decomposition, on the binding_churn rule ----

const CHURN: &str = "\
event read(principal: int, resource: int, action: int)
event edit(principal: int, resource: int, action: int)
event release(principal: int, resource: int, action: int)
guard not_edit { !(principal == key.principal && resource == key.resource && action == 1) }
guard same_read { principal == key.principal && resource == key.resource && action == 0 }
";

fn churn_policy(len: usize) -> String {
    let mut s = String::from(CHURN);
    s.push_str(&format!(
        "require release_needs_read on release partition by principal, resource horizon {} \
         not_edit since[0..{len}] same_read ;\n",
        len + 64
    ));
    s
}

fn ingest_part_2() {
    const LEN: usize = 65_537;
    const WIDTH: usize = 17;
    println!("COST part=commit len={LEN} keys={WIDTH} reps={REPS} rule=binding_churn(since[0..{LEN}], exact routing)");
    let src = churn_policy(LEN);
    let mut intern = jtl0::value::TextIntern::new();
    let parsed = parse_policy(&src, &mut intern).expect("parses"); // panic-ok: fixture
    let caps = Caps {
        max_window: LEN,
        max_horizon: LEN + 64,
        max_keys_per_rule: WIDTH,
        max_state_bytes_per_rule: 4_000_000,
        max_state_bytes_total: 32_000_000,
        ..Caps::default()
    };
    let lazy = load(&parsed.policy, &caps, LEN + 64);
    assert_eq!((lazy.loaded.rules.len(), lazy.refusals.len()), (1, 0), "{:?}", lazy.refusals);
    let eager_caps = Caps { key_materialization: KeyMaterialization::OnCommit, ..caps };
    let eager = load(&parsed.policy, &eager_caps, LEN + 64);
    assert_eq!((eager.loaded.rules.len(), eager.refusals.len()), (1, 0), "{:?}", eager.refusals);
    // The route-miss arm: the same policy at `max_keys_per_rule = 1`, so every event after
    // first key **misses** the route index and takes the commit-time binding path (hash, probe,
    // cap refusal, sticky `over_cap`). Its difference from the routing floor is the published
    // per-event cost of a route miss — the arm that prices the key hash / intern path, which
    // 17-key run cannot show because it only ever binds 17 times.
    let atcap_caps = Caps { max_keys_per_rule: 1, ..eager_caps };
    let atcap = load(&parsed.policy, &atcap_caps, LEN + 64);
    assert_eq!((atcap.loaded.rules.len(), atcap.refusals.len()), (1, 0), "{:?}", atcap.refusals);
    // The one-guard control: same store, same key space, a `past` carrier whose fold evaluates
    // a single guard per event.
    let src_past = {
        let mut t = String::from(CHURN);
        t.push_str(&format!(
            "require release_needs_read on release partition by principal, resource horizon {} \
             past[8..{LEN}] same_read ;\n",
            LEN + 64
        ));
        t
    };
    let mut intern_p = jtl0::value::TextIntern::new();
    let parsed_p = parse_policy(&src_past, &mut intern_p).expect("past policy parses"); // panic-ok: fixture
    let eager_past = load(&parsed_p.policy, &eager_caps, LEN + 64);
    assert_eq!((eager_past.loaded.rules.len(), eager_past.refusals.len()), (1, 0), "{:?}", eager_past.refusals);
    println!(
        "COST tag=commit_load state_predicted={} state_measured={} key_table_reserve={} \
         event_kinds={} kind_index_bytes={} max_event_kinds={}",
        eager.report.state_bytes_predicted,
        eager.report.state_bytes_measured,
        eager.report.key_table_reserve_bytes,
        eager.report.event_kinds,
        eager.report.kind_index_bytes,
        eager.report.max_event_kinds,
    );

    // The store: `LEN` round-robin reads of resource 0, principal i % WIDTH — the
    // binding-churn shape.
    let schema = &parsed.policy.schema;
    let mut ns_full: Vec<u128> = Vec::new();
    let mut ns_lazy: Vec<u128> = Vec::new();
    let mut ns_past: Vec<u128> = Vec::new();
    let mut ns_miss: Vec<u128> = Vec::new();
    let mut atoms_past_last: u64 = 0;
    let mut rep_eager = Report::new();
    let mut rep_lazy = Report::new();
    let mut rep_atcap = Report::new();
    for rep_i in 0..REPS {
        let mut store = Store::with_reserve(LEN + 64, LEN + 64);
        for i in 0..LEN {
            let kind = if i % 7 == 3 { "edit" } else { "read" };
            let ev = schema
                .build_event(
                    kind,
                    &[
                        ("principal", Value::Int((i % WIDTH) as i64)),
                        ("resource", Value::Int(0)),
                        ("action", Value::Int(if kind == "edit" { 1 } else { 0 })),
                    ],
                )
                .expect("build"); // panic-ok: fixture
            store.append_owned(schema, ev).expect("horizon"); // panic-ok: fixture
        }
        // lazy: route probe only
        let mut m = Monitor::new(&lazy.loaded);
        let t = Instant::now();
        m.commit(&lazy.loaded, &store, &mut rep_lazy);
        ns_lazy.push(t.elapsed().as_nanos());
        // eager: full pass, then a resumed pass over the same (already covered) store
        let mut m2 = Monitor::new(&eager.loaded);
        let t = Instant::now();
        m2.commit(&eager.loaded, &store, &mut rep_eager);
        ns_full.push(t.elapsed().as_nanos());
        let mut m3 = Monitor::new(&eager_past.loaded);
        let mut rep_p = Report::new();
        atoms_past_last = 0;
        let t = Instant::now();
        m3.commit(&eager_past.loaded, &store, &mut rep_p);
        ns_past.push(t.elapsed().as_nanos());
        atoms_past_last = rep_p.guard_atoms_evaluated;
        // route-miss: the same store, one key slot, so every event misses the index
        let mut m4 = Monitor::new(&atcap.loaded);
        let t = Instant::now();
        m4.commit(&atcap.loaded, &store, &mut rep_atcap);
        ns_miss.push(t.elapsed().as_nanos());
        if rep_i == 0 {
            println!(
                "COST tag=commit_counters_atcap events={} route_probes={} route_index_probes={} \
                 route_index_fallbacks={} route_index_bytes={} feed_text_probes={} \
                 keys_materialized_eagerly={} keys_eagerly_refused={}",
                store.len(),
                rep_atcap.route_probes,
                rep_atcap.route_index_probes,
                rep_atcap.route_index_fallbacks,
                rep_atcap.route_index_bytes,
                rep_atcap.feed_text_probes,
                rep_atcap.keys_materialized_eagerly,
                rep_atcap.keys_eagerly_refused,
            );
        }
        if rep_i == 0 {
            println!(
                "COST tag=commit_counters_past events={} route_probes={} key_commits={} \
                 guard_evals={} guard_atoms_evaluated={} commit_steps={} keys_materialized_eagerly={} \
                 guard_program_bytes={}/{} (cap {})",
                store.len(),
                rep_p.route_probes,
                rep_p.key_commits,
                rep_p.guard_evals,
                rep_p.guard_atoms_evaluated,
                rep_p.commit_steps,
                rep_p.keys_materialized_eagerly,
                eager_past.report.guard_program_bytes_held,
                eager_past.report.guard_program_reserve_bytes,
                eager_past.report.max_guard_program_bytes,
            );
        }
        if rep_i == 0 {
            println!(
                "COST tag=commit_counters_full events={} route_probes={} key_commits={} \
                 guard_evals={} commit_steps={} commit_store_scans={} keys_materialized_eagerly={} \
                 keys_live={} state_held={} route_index_probes={} route_index_fallbacks={} \
                 route_index_bytes={} feed_text_probes={} guard_atoms_evaluated={} \
                 guard_program_bytes={}/{} (cap {})",
                store.len(),
                rep_eager.route_probes,
                rep_eager.key_commits,
                rep_eager.guard_evals,
                rep_eager.commit_steps,
                rep_eager.commit_store_scans,
                rep_eager.keys_materialized_eagerly,
                rep_eager.keys_live,
                rep_eager.state_bytes_held,
                rep_eager.route_index_probes,
                rep_eager.route_index_fallbacks,
                rep_eager.route_index_bytes,
                rep_eager.feed_text_probes,
                rep_eager.guard_atoms_evaluated,
                eager.report.guard_program_bytes_held,
                eager.report.guard_program_reserve_bytes,
                eager.report.max_guard_program_bytes,
            );
        }
    }
    let per = |v: &[u128]| (median(v) / LEN as u128, *v.iter().min().unwrap() / LEN as u128, *v.iter().max().unwrap() / LEN as u128);
    for (tag, v) in [
        ("commit_lazy_probe_only", &ns_lazy),
        ("commit_eager_route_miss_at_cap", &ns_miss),
        ("commit_eager_past_one_guard", &ns_past),
        ("commit_eager_full", &ns_full),
    ] {
        let (m, lo, hi) = per(v);
        println!("COST tag={tag} ns_per_event={m} min_ns_per_event={lo} max_ns_per_event={hi}");
    }
    let (l, _, _) = per(&ns_lazy);
    let (f, _, _) = per(&ns_full);
    let (pp, _, _) = per(&ns_past);
    let (mc, _, _) = per(&ns_miss);
    // The decomposition, in the terms the arms can actually separate. The routing floor (`l`) is
    // the lazy pass: kind-plan probe, in-place feed-tuple hash, flat route-pool probe, coverage
    // credit (`note_probe`) — no fold, no key. A route **miss** (`mc - l`) adds the binding path
    // the tuple, the intern attempt, the cap refusal. One guard versus two prices a guard (`f -
    // pp`), and what is left of the one-guard arm after routing and one guard is the carrier
    // fold itself (`fold_carrier_ns`).
    // the guard term is a **program**, so it is priced per atom as well as per
    // evaluation. `guard_atoms_evaluated` counts the atoms the flat programs actually read, so
    // `guard_share_ns / atoms_per_event` is the price of one load-decided comparison
    // number a guard-cost regression has to break.
    let af = rep_eager.guard_atoms_evaluated / (REPS as u64 * LEN as u64);
    let ap = atoms_past_last / LEN as u64;
    let guard_ns = f.saturating_sub(pp);
    let per_atom = if af > ap { guard_ns / (af - ap) as u128 } else { 0 };
    println!(
        "COST tag=commit_split route_lookup_and_credit_ns={l} route_miss_intern_ns={} \
         one_guard_full_ns={pp} guard_share_ns={} fold_carrier_ns={} bind_fold_guards_ns={} full_ns={f}",
        mc - l,
        guard_ns,
        pp.saturating_sub(l).saturating_sub(guard_ns),
        f - l,
    );
    println!(
        "COST tag=guard_program guard_evals_per_event_full={} guard_atoms_per_event_full={af} \
         guard_atoms_per_event_one_guard={ap} ns_per_guard_atom={per_atom} \
         program_bytes_held={} program_bytes_predicted={} cap={}",
        rep_eager.guard_evals / (REPS as u64 * LEN as u64),
        eager.report.guard_program_bytes_held,
        eager.report.guard_program_reserve_bytes,
        eager.report.max_guard_program_bytes,
    );
    let _ = BuildDirection::SpanBounded;
}

fn main() {
    println!("COST pin=working-tree ingest-and-commit cost, reps={REPS}");
    ingest_part_1();
    ingest_part_2();
}
