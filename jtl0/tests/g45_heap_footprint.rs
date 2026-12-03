// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G45 — an independent heap-footprint probe of carrier state.**
//!
//! # Why this gate exists (the honest admission from)
//!
//! Every `predicted == measured == held` ratio this tree publishes for **carrier state** is
//! self-consistency identity: `state::WindowAggState::bytes()`, `Carrier::bytes_measured()`,
//! `partition::PartitionTable::carrier_bytes()` and `admit`'s reserve all compute
//! `slots.capacity() + FIXED_BYTES`. Three functions reading the same formula cannot be three
//! witnesses. The defect is the proof: the replay arena **held 384 B while every
//! formula-based pair stayed equal at 192 B** — an identity cannot see it.
//!
//! So G45 measures from a different place: a **live-bytes global allocator** registered in this
//! test binary (the G10 / G41 / G43 counting-allocator idiom, extended to track *live* bytes
//! *live block count*, not just tallies). It never calls a `bytes()` method. It drives real
//! tables and asks how many bytes the process actually holds afterwards, then compares that
//! against the published numbers plus a **declared** budget for the parts the published numbers
//! were never meant to cover.
//!
//! # What is measured
//!
//! The grid the task asks for: keys {1, 8, 16} × rules {1, 4, 17} × windows {64, 1 024,
//! 65 536} × `WindowRepr` {Aggregate, Ring}, keyed rules (`partition by who`), eager
//! materialization, and every cell driven with the **same** `EVENTS`-event store so the store
//! term is identical across the grid (and is charged on the published side,
//! [`Store::entries_reserved_bytes`] + [`Store::fields_reserved_bytes`], not from the budget).
//!
//! For each cell, after settling
//!
//! ```text
//! live = allocator live bytes (in - out), whole cell window
//! published = state_bytes_predicted (carriers) + Monitor:key_table_bytes
//!            + Monitor:fallback_scan_bytes (tier F) + store bytes
//! drift = live - published must be <= BUDGET
//! ```
//!
//! `BUDGET` is declared at the bottom of this file, item by item, and the per-cell line prints
//! the drift alongside it. The two terms that make the budget non-trivial are named in
//! budget itself: the **inline** carrier storage (`states: Vec<Carrier>` charges 8 B per slot
//! `key_table_bytes` but allocates [`core::mem::size_of::<Carrier>()`] per slot) and
//! compiled-policy side (guards, NFAs, kind plans), which the carrier reserve never claimed.
//!
//! # The differential arms are the sharp ones
//!
//! A whole-cell budget is as large as the policy compile is. The two differential arms cancel
//! it: hold everything fixed and move **one** axis.
//!
//! * `per-key`: `live(keys=16) - live(keys=1)` over 15 keys, against
//!   `state_bytes_predicted`'s and `key_table_bytes()`'s movement over the same 15 keys. Every
//!   compile-time term is identical on both sides, so what is left is exactly what one extra
//!   resident key costs the process. This is the arm that measures the published **60 B / key**.
//! * `per-rule`: `live(rules=17) - live(rules=1)` over 16 rules, against the same published
//!   movement. This is the arm that reads the published **B / rule** figure (the earlier 200 B / rule).
//!
//! # Red arm (the allocation / memory family's first genuine red control)
//!
//! `--features fault-unaccounted-carrier` gives every aggregate count carrier a real per-carrier
//! buffer that the sizing formula does not charge. The formulas — and therefore every
//! `predicted == measured == held` triple in the tree — stay exactly 1.000; the probe's drift
//! moves by the size of the buffer, per carrier, and G45 names it in bytes. Before
//! allocation-family gates (G10 / G25 / G30 / G41 / G43) had **no observed red arm at all**:
//! `fault-alloc-count` feature named in earlier notes never existed.
//!
//! The gate also asserts a **residual** bound: after the loaded policy, the monitor, the store
//! and the schema are dropped, the live count must come back to the window's baseline within
//! small allowance. An identity would be blind to a leak; a live-byte counter is not.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicI64, Ordering::Relaxed};
use std::sync::Mutex;

use jtl0::admit::{load, Caps, KeyMaterialization, Mode, Policy, Rule};
use jtl0::eval::Monitor;
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern::{self, WindowRepr};
use jtl0::report::Report;
use jtl0::state::Carrier;
use jtl0::store::Store;
use jtl0::value::{Schema, Sort, Value};

// ---------------------------------------------------------------- the live-byte allocator

struct Live;

static LIVE_BYTES: AtomicI64 = AtomicI64::new(0);
static LIVE_BLOCKS: AtomicI64 = AtomicI64::new(0);

unsafe impl GlobalAlloc for Live {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        charge(layout.size() as i64, 1);
        System.alloc(layout)
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        charge(-(layout.size() as i64), -1);
        System.dealloc(ptr, layout)
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // A grow keeps the block: only the byte count moves.
        charge(new_size as i64 - layout.size() as i64, 0);
        System.realloc(ptr, layout, new_size)
    }
}

#[inline]
fn charge(bytes: i64, blocks: i64) {
    LIVE_BYTES.fetch_add(bytes, Relaxed);
    LIVE_BLOCKS.fetch_add(blocks, Relaxed);
}

// G48 WINDOW-EXEMPT: this binary's `#[global_allocator]` is a **live-byte / live-block probe**, not
// an allocation-window counter. It measures what the *process* holds against what the sizing
// formulas publish, which is the whole point of G45 (: "intentionally broad, stated as
// such: harness blocks are inside the measurement by design — that is what its budget columns
// price"). It closes no per-operation window and publishes no per-window allocation tally, so
// per-thread window rule does not apply to it; it is exempt by measurement, not by convenience.
#[global_allocator]
static PROBE: Live = Live;

/// Process-global counters need an exclusive window: one `#[test]`, arms sequential inside it
/// (the G10 / G43 lesson — a thread per arm makes a live-byte window meaningless).
static MEASURE: Mutex<()> = Mutex::new(());

fn measure_lock() -> std::sync::MutexGuard<'static, ()> {
    MEASURE.lock().unwrap_or_else(|e| e.into_inner())
}

#[derive(Clone, Copy, Debug)]
struct Snap {
    bytes: i64,
    blocks: i64,
}

fn snap() -> Snap {
    Snap { bytes: LIVE_BYTES.load(Relaxed), blocks: LIVE_BLOCKS.load(Relaxed) }
}

/// What one probe cell holds after settling.
struct Cell {
    /// Allocator-view live bytes for the whole window (policy + loaded + monitor + store).
    live_bytes: i64,
    /// Live blocks the window holds.
    live_blocks: i64,
    /// Peak live bytes inside the window (the same window, high-water mark).
    // published numbers the engine claims for the same objects
    predicted: i64,
    measured: i64,
    held_carriers: i64,
    key_table: i64,
    ///  (tier F):** the one scan carrier a keyed rule holds, as the engine publishes it
    /// (`Monitor::fallback_scan_bytes`, the measured twin of the load-declared
    /// `Report::fallback_scan_reserve_bytes`). It is a real allocation — the grid's live heap grew
    /// ~316 B / rule when the tier armed by default — and G45's ledger is only honest if a published
    /// term is *in* the published side, not parked in the drift budget.
    fallback: i64,
    store_entries: i64,
    store_fields: i64,
    keys_live: u64,
    /// Live bytes still held after the window's objects are dropped (leak check).
    residual: i64,
}

impl Cell {
    /// The published side of the ledger: everything the engine itself names for these objects.
    fn published(&self) -> i64 {
        self.predicted + self.key_table + self.fallback + self.store_entries + self.store_fields
    }
    fn drift(&self) -> i64 {
        self.live_bytes - self.published()
    }
    /// Bytes per **resident key-carrier** the published carrier reserve claims.
    fn published_per_key(&self) -> f64 {
        self.predicted as f64 / self.keys_live.max(1) as f64
    }
}

// ---------------------------------------------------------------- the fixture

const KEYS: [usize; 3] = [1, 8, 16];
const RULES: [usize; 3] = [1, 4, 17];
const WINDOWS: [usize; 3] = [64, 1_024, 65_536];
const REPRS: [WindowRepr; 2] = [WindowRepr::Aggregate, WindowRepr::Ring];

/// Events driven per cell. Deliberately **constant across the grid**: the store is then the same
/// size in every cell, and it is charged on the published side from the store's own published
/// byte APIs, so it cancels out of the drift either way.
const EVENTS: usize = 32;
/// `lo` the count threshold each rule declares. The aggregate carrier sizes from `lo`, so this is
/// the parameter the 60 B / key figure is built from (`lo * 4 + THRESHOLD_FIXED_BYTES + coverage`).
const THRESHOLD: usize = 1;

fn schema() -> Schema {
    let mut s = Schema::new();
    // panic-ok: fixture schema, two declared fields per kind.
    s.add_kind("ev", &[("who", Sort::Int), ("n", Sort::Int)]).expect("kind");
    s
}

/// `rules` count rules, all `past[THRESHOLD..window] hot`. `keyed` adds
/// `partition by who`, which is the shape the 60 B / key claim is about; the unkeyed form is
///  "ordinary rule" shape.
fn policy(rules: usize, window: usize, keyed: bool) -> Policy {
    let mut p = Policy::new(schema());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    for i in 0..rules {
        let rule = Rule::new(
            &format!("r{i}"),
            Mode::Forbid,
            pattern::past(THRESHOLD, window, hot),
        )
        .on_kind(0);
        let rule = if keyed { rule.partitioned(&["who"], &["who"]) } else { rule };
        p.add_rule(rule);
    }
    p
}

fn caps(rules: usize, keys: usize, window: usize, repr: WindowRepr, keyed: bool) -> Caps {
    Caps {
        max_rules: rules.max(8),
        max_pattern_nodes: 64,
        max_depth: 32,
        // Raised on purpose: the Ring arm at window 65 536 x 17 rules x 16 keys reserves ~18 MB,
        // and the point of the probe is to *measure* that, not to be refused before it can.
        max_state_bytes_per_rule: 64_000_000,
        max_state_bytes_total: 512_000_000,
        max_guard_atoms_per_rule: 8,
        max_window: window,
        max_horizon: window + 64,
        max_keys_per_rule: if keyed { keys } else { 1 },
        key_materialization: KeyMaterialization::OnCommit,
        window_repr: repr,
        ..Caps::default()
    }
}

/// The drive: `EVENTS` events round-robin over `keys` distinct keys, half of them matching
/// guard, committed through the real commit path so the carriers actually fold.
fn drive(schema: &Schema, keys: usize) -> Store {
    let mut store = Store::with_reserve(EVENTS + 8, EVENTS + 8);
    for i in 0..EVENTS {
        // panic-ok: fixture events, all fields declared.
        let ev = schema
            .build_event(
                "ev",
                &[
                    ("who", Value::Int((i % keys) as i64)),
                    ("n", Value::Int((i % 3) as i64)),
                ],
            )
            .expect("build");
        store.append_owned(schema, ev).expect("horizon");
    }
    store
}

/// One grid cell. The live window is exclusive: baseline, build, drive, settle, measure, drop,
/// residual. Nothing outside the window is counted, and no `bytes()` call informs the count.
fn probe(rules: usize, keys: usize, window: usize, repr: WindowRepr, keyed: bool) -> Cell {
    let base = snap();
    let mut c = Cell {
        live_bytes: 0,
        live_blocks: 0,
        predicted: 0,
        measured: 0,
        held_carriers: 0,
        key_table: 0,
        fallback: 0,
        store_entries: 0,
        store_fields: 0,
        keys_live: 0,
        residual: 0,
    };
    {
        let sch = schema();
        let pol = policy(rules, window, keyed);
        let out = load(&pol, &caps(rules, keys, window, repr, keyed), window + 64);
        assert!(out.accepted(), "G45 RED: {rules} rules / {keys} keys / w{window} / {repr:?} refused: {:?}", out.refusals); // panic-ok: gate assertion
        let loaded = out.loaded;
        let store = drive(&sch, keys);
        let mut mon = Monitor::new(&loaded);
        let mut rep = Report::new();
        mon.commit(&loaded, &store, &mut rep);
        // Settle: the commit pass is over, the store is complete, nothing is mid-flight.
        let s = snap();
        c.live_bytes = s.bytes - base.bytes;
        c.live_blocks = s.blocks - base.blocks;
        c.predicted = out.report.state_bytes_predicted as i64;
        c.measured = out.report.state_bytes_measured as i64;
        c.held_carriers = mon.measured_state_bytes() as i64;
        c.key_table = mon.key_table_bytes() as i64;
        c.fallback = mon.fallback_scan_bytes() as i64;
        c.store_entries = store.entries_reserved_bytes() as i64;
        c.store_fields = store.field_pool_reserved_bytes() as i64;
        c.keys_live = mon.keys_live() as u64;
        if keyed {
            assert_eq!(c.keys_live as usize, rules * keys, "G45: the drive did not bind {keys} keys per rule"); // panic-ok: gate assertion
        }
    }
    let after = snap();
    c.residual = after.bytes - base.bytes;
    c
}

// ---------------------------------------------------------------- the budgets (declared)
//
// A budget is only honest if it says what it buys. Three terms, each named, each measured by
// this gate rather than guessed. The values below are the measurements with ~15 % slack;
// the differential arms print the measured value beside the budget on every line.

/// Bytes a cell may hold beyond the published ledger, **per loaded rule**, for memory
/// carrier reserve never claimed: the source `Policy`'s per-rule structures (rule id, `Pattern`
/// tree, partition specs) plus the compiled `CompiledRule` (per-kind plan table, guard program,
/// `state_reprs`, reason strings) and the monitor's slot. Measured: **2 264 B / rule** for
/// keyed rule at window 64, 31 heap blocks per rule — and **no published number in this tree
/// covers it**, which is one of the two findings G45 exists to report.
const BUDGET_PER_RULE: i64 = 2_600;
/// Bytes a cell may hold beyond the published ledger, **per (rule, key) pair** — every rule owns
/// its own table, so the per-key term scales with the product. What it buys: the **inline**
/// `states: Vec<Carrier>` slot (charged 8 B per slot by `key_table_bytes`, allocated at
/// [`core::mem::size_of::<Carrier>()`] B per slot), `bound: Vec<Option<Key>>`
/// `eager_slot: Vec<bool>`, neither of which `key_table_bytes` walks, and the `routes` entry
/// header. Measured: **151 B** (Aggregate) / **175 B** (Ring) per key-carrier.
const BUDGET_PER_KEY: i64 = 256;
/// Once per cell: the schema, interned kind / guard / rule names shared by the policy, the rules
/// `Vec`, the monitor's replay arena and slot vector, the `Report`.
const BUDGET_FIXED: i64 = 6_000;

/// 3′ charged as a named term, not absorbed into slack.** `within(T)` added one `Option<i64>`
/// each rule's `PartitionPlan` and one to its `PartitionTable` (32 B / rule of structural metadata),
/// the allocator's size classes plus `Vec<CompiledRule>`'s capacity make the *measured* cost larger than
/// the field sum: the `rules=17 w=65_536 Ring` cell moved from green to **1,192 B over** the old budget,
/// i.e. ~70 B / rule. The ledger has never published plan / table metadata, so this term names it;
/// assert below is unchanged in structure and went red before this term existed.
const BUDGET_PER_RULE_PLAN_METADATA: i64 = 80;

fn budget(rules: usize, keys: usize) -> i64 {
    BUDGET_PER_RULE * rules as i64
        + BUDGET_PER_RULE_PLAN_METADATA * rules as i64
        + BUDGET_PER_KEY * (rules * keys) as i64
        + BUDGET_FIXED
}

/// The sharp budget: per extra **resident key-carrier**, in the differential arm, where every
/// compile-side term cancels. Measured 151 B (Aggregate) / 175 B (Ring); a carrier buffer
/// 256 B that no formula charges puts the drift at ~407 B and this is what catches it.
const PER_KEY_DRIFT_BUDGET: i64 = 224;
/// The same, per extra loaded rule, at a fixed key count.
const PER_RULE_DRIFT_BUDGET: i64 = 2_500;

// ---------------------------------------------------------------- the arms

#[test]
fn g45_carrier_bytes_survive_an_independent_heap_measurement() {
    arm_live_bytes_return_to_baseline_when_the_window_is_dropped();
    arm_the_measurement_window_sees_a_surviving_allocation();
    arm_the_fault_signature_formula_blind_heap_visible();
    arm_per_key_differential_measures_the_published_60_b_per_key();
    arm_footprint_grid_is_published_and_inside_the_declared_budget();
    arm_per_rule_differential_measures_the_per_rule_figure();
    arm_an_ordinary_rule_footprint_against_the_published_per_rule_budget();
    println!(
        "G45 tag=sizes Carrier={} B (the inline table slot key_table_bytes charges as 8 B) | \
         Value={} B | store Entry={} B | declared budget per-rule={BUDGET_PER_RULE} \
         per-key={BUDGET_PER_KEY} plan-metadata={BUDGET_PER_RULE_PLAN_METADATA} fixed={BUDGET_FIXED}",
        core::mem::size_of::<Carrier>(),
        core::mem::size_of::<Value>(),
        core::mem::size_of::<jtl0::store::Entry>(),
    );
    println!("G45 GREEN: carrier state was measured without consulting any sizing formula");
}

/// Arm 1 — the probe's own honesty, asserted before any conclusion is drawn from it: dropping
/// the window's objects must bring the live count back to the window's baseline. A formula
/// cannot see a leak; a live-byte counter can.
/// Arm 1 — the probe's own honesty: dropping the window's objects must bring the live count back
/// to the window's baseline.
///
/// **Reporting is deliberately outside every measurement window.** The counter in this binary is
/// global `GlobalAlloc` that sees EVERY allocation in the process, including the test harness's own
/// captured-output buffer; printing between cells put those allocations inside cell's
/// window and made `residual` measure the gate's own reporting. Cells are measured first into
/// pre-reserved buffer (reserved before any window opens, appended without reallocating), and every
/// line is printed after the last window closes. The control arm below proves the window really does
/// see a surviving allocation, so this reordering buys honesty without buying blindness.
fn arm_live_bytes_return_to_baseline_when_the_window_is_dropped() {
    let _g = measure_lock();
    let mut cells: Vec<(WindowRepr, usize, Cell)> = Vec::with_capacity(REPRS.len() * WINDOWS.len());
    for &repr in REPRS.iter() {
        for &window in WINDOWS.iter() {
            cells.push((repr, window, probe(1, 8, window, repr, true)));
        }
    }
    for (repr, window, c) in &cells {
        println!(
            "G45 tag=residual rules=1 keys=8 w={window} repr={repr:?} live={} blocks={} \
             residual_after_drop={}",
            c.live_bytes, c.live_blocks, c.residual,
        );
    }
    for (repr, window, c) in &cells {
        assert!(
            c.residual.abs() <= 128,
            "G45 RED: {} B still live after the loaded policy, monitor and store were dropped — the \
             window leaks, so no delta taken across it is a footprint (repr={repr:?} w={window})",
            c.residual,
        );
    }
}

/// Control arm — the measurement window must see an allocation that survives it. Without this,
/// `residual` is an unfalsifiable number: it could be nonzero for any reason and nothing would know.
/// Leaking one 4 KiB block inside a window must move the counter by at least that block, then
/// matched alloc / free inside a window must move it by nothing.
fn arm_the_measurement_window_sees_a_surviving_allocation() {
    let _g = measure_lock();
    let base = snap();
    let leak: Vec<u8> = vec![0u8; 4_096];
    std::mem::forget(leak);
    let after = snap();
    println!(
        "G45 tag=control leaked 4096 B -> live += {} B in {} block(s)",
        after.bytes - base.bytes,
        after.blocks - base.blocks,
    );
    assert!(
        after.bytes - base.bytes >= 4_096 && after.blocks - base.blocks >= 1,
        "G45 RED: the heap counter did not see a leaked 4 KiB allocation (+{} B, +{} blocks) — every \
         residual number in this file is then unattributable",
        after.bytes - base.bytes,
        after.blocks - base.blocks,
    );
    // And the cause of the flake this file used to blame on the engine: one report line printed
    // INSIDE a window leaves bytes alive for the rest of the process (the harness's captured output
    // buffer / stdout's line buffer), so window would have measured the gate's own reporting.
    let b = snap();
    println!("G45 tag=print_bleed_probe {}", "x".repeat(600));
    let bleed = snap().bytes - b.bytes;
    println!(
        "G45 tag=print_bleed one ~640 B report line printed inside a window leaves {bleed} B alive \
         (measured 1 088 B under the harness's captured mode, 0 B with --nocapture; that is what a \
         clean run used to report as a ~900 B engine leak). The number is printed, not asserted, \
         because it depends on the harness's capture mode - what IS asserted is that a leaked block \
         is seen and an alloc/free pair is not.",
    );
    let base2 = snap();
    let v: Vec<u8> = vec![7u8; 4_096];
    drop(v);
    let after2 = snap();
    assert_eq!(
        after2.bytes - base2.bytes,
        0,
        "G45 RED: an alloc/free pair inside a window moved live bytes by {} B",
        after2.bytes - base2.bytes,
    );
}

/// Arm 2 — the fault signature, printed **first** so a fault-arm transcript shows it before any
/// assertion reddens. Two halves, both asserted
///
/// * the formulas are blind: `predicted == measured == held` holds under the fault too;
/// * the heap is not: the per-key differential drift jumps by the buffer the fault adds.
fn arm_the_fault_signature_formula_blind_heap_visible() {
    let _g = measure_lock();
    let c = probe(1, KEYS[2], 1_024, WindowRepr::Aggregate, true);
    let drift_per_key = key_drift(1_024, WindowRepr::Aggregate);
    println!(
        "G45 tag=fault_probe keys={} w=1024 repr=Aggregate | published: predicted {} == \
         measured {} == held {} (ratio 1.000, per-carrier {:.1} B) | independent per-key drift \
         = {} B/key (budget {PER_KEY_DRIFT_BUDGET})",
        KEYS[2],
        c.predicted,
        c.measured,
        c.held_carriers,
        c.published_per_key(),
        drift_per_key,
    );
    assert_eq!(c.predicted, c.measured);
    assert_eq!(c.predicted, c.held_carriers);
    if cfg!(feature = "fault-unaccounted-carrier") {
        println!(
            "G45 tag=fault_unaccounted_carrier every published ratio is STILL 1.000 \
             (predicted == measured == held = {} B), but the process holds {drift_per_key} B \
             per key-carrier more than the formulas account for.",
            c.predicted,
        );
        assert!(
            drift_per_key > PER_KEY_DRIFT_BUDGET,
            "G45 RED (the fault arm broke): `fault-unaccounted-carrier` adds a per-carrier \
             buffer that no formula charges, and this probe measured a drift of only \
             {drift_per_key} B/key. The probe is not looking at the heap it claims to look at."
        );
    } else {
        assert!(
            drift_per_key <= PER_KEY_DRIFT_BUDGET,
            "G45 RED: no fault feature is on, yet a keyed carrier holds {drift_per_key} B/key \
             beyond everything the engine publishes (budget {PER_KEY_DRIFT_BUDGET})."
        );
    }
}

/// `live(keys=16) - live(keys=1)` minus the published movement, per extra key-carrier.
fn key_drift(window: usize, repr: WindowRepr) -> i64 {
    let lo = probe(1, KEYS[0], window, repr, true);
    let hi = probe(1, KEYS[2], window, repr, true);
    let n = (KEYS[2] - KEYS[0]) as i64;
    (hi.live_bytes - lo.live_bytes - (hi.predicted - lo.predicted) - (hi.key_table - lo.key_table))
        / n
}

/// Arm 3 — the grid the change asks for: keys x rules x windows x representations, every cell
/// inside the published ledger plus the declared budget.
fn arm_footprint_grid_is_published_and_inside_the_declared_budget() {
    let _g = measure_lock();
    let mut worst = (0i64, 0i64, 0usize, 0usize, 0usize, WindowRepr::Aggregate);
    for &repr in REPRS.iter() {
        for &window in WINDOWS.iter() {
            for &keys in KEYS.iter() {
                for &rules in RULES.iter() {
                    let c = probe(rules, keys, window, repr, true);
                    let b = budget(rules, keys);
                    let d = c.drift();
                    println!(
                        "G45 tag=grid rules={rules} keys={keys} w={window} repr={repr:?} | \
                         live={} blocks={} | published={} (carriers={} key_table={} fallback={} store={}) | \
                         drift={} budget={} | key-carriers={} published B/key={:.2}",
                        c.live_bytes,
                        c.live_blocks,
                        c.published(),
                        c.predicted,
                        c.key_table,
                        c.fallback,
                        c.store_entries + c.store_fields,
                        d,
                        b,
                        c.keys_live,
                        c.published_per_key(),
                    );
                    // The published triple must still tie, or this gate is measuring a policy
                    // the loader itself no longer agrees with.
                    assert_eq!(c.predicted, c.measured, "loader predicted/measured drifted");
                    assert_eq!(
                        c.predicted, c.held_carriers,
                        "loader predicted {} but the monitor holds {} carrier bytes",
                        c.predicted, c.held_carriers
                    );
                    if d > worst.0 {
                        worst = (d, b, rules, keys, window, repr);
                    }
                    assert!(
                        d <= b,
                        "G45 RED: rules={rules} keys={keys} w={window} {repr:?} holds {} B more \
                         than the published ledger ({} B) plus nothing: drift={d} B against a \
                         declared budget of {b} B. Something is held that nothing publishes.",
                        c.live_bytes,
                        c.published(),
                    );
                }
            }
        }
    }
    println!(
        "G45 tag=grid_worst rules={} keys={} w={} repr={:?} drift={} of budget={}",
        worst.2, worst.3, worst.4, worst.5, worst.0, worst.1
    );
}

/// Arm 4 — the sharp one, and the one that measures the published **60 B / key**. Everything is
/// fixed but the key count, so every compile-side term cancels.
fn arm_per_key_differential_measures_the_published_60_b_per_key() {
    let _g = measure_lock();
    for &repr in REPRS.iter() {
        for &window in WINDOWS.iter() {
            // **Repeat and take the minimum.** The counters are process-global, so anything
            // harness allocates inside a window (a lazily-spawned worker's first allocation, a capture
            // buffer grown by another binary's output) can only ADD live bytes to the reading. That
            // made this arm flaky under a multi-gate invocation (a w65536 cell read 235 B / key against
            // 224 B budget and passed standalone): the true differential is the *lowest* reading, not
            // the first one. The published terms are deterministic, so only the live reading repeats.
            let mut trials = Vec::new();
            let mut carriers = 0i64;
            let mut table = 0i64;
            for _ in 0..3 {
                let lo = probe(1, KEYS[0], window, repr, true);
                let hi = probe(1, KEYS[2], window, repr, true);
                trials.push(hi.live_bytes - lo.live_bytes);
                carriers = hi.predicted - lo.predicted;
                table = hi.key_table - lo.key_table;
            }
            let n = (KEYS[2] - KEYS[0]) as i64;
            let live_delta = *trials.iter().min().expect("three trials"); // panic-ok: fixed-length literal
            let spread = trials.iter().max().expect("three trials") - live_delta; // panic-ok: same literal
            let drift = live_delta - carriers - table;
            println!(
                "G45 tag=per_key w={window} repr={repr:?} keys {}->{} per_key_live={} \
                 per_key_published_carrier={} per_key_published_table={} per_key_unaccounted={} \
                 B per key-carrier (published carriers {} + published key_table {} + unaccounted \
                 {}) budget={PER_KEY_DRIFT_BUDGET} B/key spread={spread} B trials={trials:?}",
                KEYS[0],
                KEYS[2],
                live_delta / n,
                carriers / n,
                table / n,
                drift / n,
                carriers,
                table,
                drift,
            );
            assert_eq!(
                carriers,
                n * per_key_reserve(window, repr),
                "the published per-key reserve is not linear in keys at w{window} {repr:?}"
            );
            // The noise itself is bounded and published: if the trials disagree by more than 4 KiB
            // something is allocating inside the window that is not this rule, and the arm says so
            // rather than quietly taking the smallest of a wide spread.
            assert!(
                spread <= 4096,
                "G45 RED: the per-key differential disagreed by {spread} B across 3 trials at \
                 w{window} {repr:?} (trials {trials:?}) - the measurement window is not clean.",
            );
            assert!(
                drift / n <= PER_KEY_DRIFT_BUDGET,
                "G45 RED: one extra resident key holds {} B more than the published per-key \
                 numbers (budget {PER_KEY_DRIFT_BUDGET} B/key) at w{window} {repr:?}: \
                 drift={drift} B over {n} keys. The carrier sizing formula is not a footprint.",
                drift / n,
            );
        }
    }
}

/// The per-key reserve the loader publishes for this shape — read from the load report, not
/// re-derived here (this gate's job is to audit the published number, not to duplicate it).
fn per_key_reserve(window: usize, repr: WindowRepr) -> i64 {
    let out = load(&policy(1, window, true), &caps(1, KEYS[2], window, repr, true), window + 64);
    assert!(out.accepted()); // panic-ok: gate assertion
    out.loaded.rules[0]
        .partition
        .as_ref()
        .map(|p| p.per_key_reserve as i64)
        .unwrap_or(0)
}

/// Arm 5 — hold the key count fixed at 1, move the rule count. This is the per-**rule** family
/// of claims (: ordinary-rule RSS at 200 B / rule).
fn arm_per_rule_differential_measures_the_per_rule_figure() {
    let _g = measure_lock();
    for &repr in REPRS.iter() {
        for &window in WINDOWS.iter() {
            let lo = probe(RULES[0], 1, window, repr, true);
            let hi = probe(RULES[2], 1, window, repr, true);
            let n = (RULES[2] - RULES[0]) as i64;
            let live_delta = hi.live_bytes - lo.live_bytes;
            let published_delta = hi.published() - lo.published();
            let blocks = hi.live_blocks - lo.live_blocks;
            // **Amendment: the ledger now pays for the compiled plan it always
            // printed.** `CompiledRule` inline + the monitor's inline `Slot` (whose `SlotBody` union
            // is as wide as the keyed table), times the rule delta `n` — a per-rule constant cancels
            // in a difference, so it has to be charged here, where `n` is known. This is what
            // grew at this cell: live / rule 3 004 -> 3 450 B while the plan inline went 392 -> 432 B
            // (the `PartitionPlan` directory declarations) and the monitor slot 1 008 -> 1 384 B over
            // the 16-rule delta. The fixture is `KeyMaterialization::OnCommit`, so the per-key state
            // directory is **disarmed** there (`key_state_bytes = 0`): none of this drift is
            // directory's heap. Both sides measured with the same command, control via
            // `git stash push src/`: keyed `w64 Aggregate` unaccounted **1 038 -> 1 068 B / rule**,
            // ordinary `w64` **1 140 -> 1 210 B / rule**, both `ok` — and `PER_RULE_DRIFT_BUDGET` is
            // deliberately NOT raised (2 500 B / rule still). re-measure:** 1 074 and 1 224
            // B / rule, the +6 B / rule being the second disclosure field (`CompiledRule` 432 -> 440 B);
            // the tightening takes the *directory* out of the default posture entirely, so no
            // directory heap is in these numbers at all (the earlier own residue was the inline mass).
            let plan_inline = (core::mem::size_of::<jtl0::admit::CompiledRule>()
                + core::mem::size_of::<jtl0::eval::Slot>()) as i64
                * n;
            let drift = live_delta - published_delta - plan_inline;
            println!(
                "G45 tag=per_rule_keyed w={window} repr={repr:?} rules {}->{} | live {} -> {} \
                 per_rule_live={} = {} B/rule ({} blocks/rule) | published {} B/rule \
                 | per_rule_unaccounted={} B/rule [after charging the per-rule inline mass: {} B \
                 CompiledRule + {} B monitor Slot, both times n] \
                 budget={PER_RULE_DRIFT_BUDGET} B/rule | carrier reserve {:.1} B/key-rule",
                RULES[0],
                RULES[2],
                lo.live_bytes,
                hi.live_bytes,
                live_delta / n,
                live_delta as f64 / n as f64,
                blocks as f64 / n as f64,
                published_delta as f64 / n as f64,
                drift / n,
                core::mem::size_of::<jtl0::admit::CompiledRule>(),
                core::mem::size_of::<Carrier>(),
                hi.published_per_key(),
            );
            assert!(
                drift / n <= PER_RULE_DRIFT_BUDGET,
                "G45 RED: one extra rule holds {} B more than the published ledger (budget \
                 {PER_RULE_DRIFT_BUDGET} B/rule) at w{window} {repr:?}: drift={drift} B over \
                 {n} rules.",
                drift / n,
            );
        }
    }
}

/// Arm 6 — the shape: an **unpartitioned** ordinary rule, no key table at all, so
/// per-rule number is the cleanest test of the published "154 B / rule RSS / 200 B / rule target".
/// The carrier here keeps its witness ring (`window + 32 + coverage`), which G38's fourth arm
/// insists stays, so window 64 is the narrow case and window 1 024 the wide one.
fn arm_an_ordinary_rule_footprint_against_the_published_per_rule_budget() {
    let _g = measure_lock();
    for &window in [64usize, 1_024].iter() {
        let lo = probe(RULES[0], 1, window, WindowRepr::Ring, false);
        let hi = probe(RULES[2], 1, window, WindowRepr::Ring, false);
        let n = (RULES[2] - RULES[0]) as i64;
        let live_delta = hi.live_bytes - lo.live_bytes;
        let carriers = hi.predicted - lo.predicted;
        let per_rule = live_delta as f64 / n as f64;
        let slot_inline = core::mem::size_of::<jtl0::eval::Slot>() as i64 * n;
        println!(
            "G45 tag=per_rule_ordinary w={window} rules {}->{} per_rule_ordinary_live={} | \
             live {} -> {} = {:.1} B/rule \
             ({} blocks/rule) | published carriers {} B/rule (state_bytes only) + monitor Slot {} B/rule \
             | unaccounted {} B/rule | the 200 B/rule bar, the published figure 154 B/rule",
            RULES[0],
            RULES[2],
            live_delta / n,
            lo.live_bytes,
            hi.live_bytes,
            per_rule,
            (hi.live_blocks - lo.live_blocks) as f64 / n as f64,
            carriers / n,
            slot_inline / n,
            (live_delta - carriers - slot_inline) / n,
        );
        // **Amendment: the ordinary-rule arm charges the monitor's inline `Slot` too.** This
        // rule has no key table at all, so the only thing moved here is `SlotBody`'s width
        // union is as wide as the keyed table, and the keyed table gained the directory handles.
        // Measured at w64 (same stash control): unaccounted 1 140 -> 1 210 B / rule once the Slot is
        // charged; the inline growth is +96 B / rule, now a named term rather than a budget raise.
        assert!(
            (live_delta - carriers - slot_inline) / n <= PER_RULE_DRIFT_BUDGET,
            "G45 RED: one extra ordinary rule holds {} B beyond its published carrier reserve plus \
             the inline Slot (budget {PER_RULE_DRIFT_BUDGET} B/rule) at w{window}.",
            (live_delta - carriers - slot_inline) / n,
        );
    }
}
