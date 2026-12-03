// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G46 — the ingest field-arena decision, priced (residual).**
//!
//! # What is being decided
//!
//! the earlier ingest bar is **≤ 40 ns / event at 4 kinds** (≤ 30 ns at 512; ).
//! The shipping path measures **45–46 ns / event at 4 kinds** (54 ns median over the whole kind
//! sweep — G41). The residual has been named since the change as **one allocation per event**
//! `Vec<Value>` field vector `Schema::build_event_id` makes — plus the store's type-check-and-push.
//!
//!  was tasked to decide that residual **with numbers**: prototype a store-owned field arena
//! (field values appended into a `Caps`-bounded flat pool sized from declared kind arity × store
//! capacity, no per-event `Vec`), measure both shapes, then either land it or keep the accepted
//! exception with the alternative's cost published. This gate is that measurement, kept in
//! tree so the decision stays re-gradable instead of being folklore.
//!
//! # What the prototype is, and why it lives here rather than in `src/`
//!
//! `FieldArena` below is the shape the task named: one flat `Vec<Value>` pool reserved
//! `capacity_entries × max_arity`, a `u32` (offset, len) per entry, a **declared** byte cap,
//! published counter, and a **refusal** when a push would exceed the cap (`ARENA FULL`, never
//! grow). It is a *prototype*: `src::store::Entry` embeds an `Event`, and every reader in
//! kernel — `eval`'s commit and decide paths, `partition`'s routing, `guard`, `oracle`, `render`
//! reads `entry.event.fields`. Landing the arena means replacing that reader set with
//! `(slot, offset, len)` indexing, which is why its cost has to be measured on the **read** side
//! as well as the write side before the decision is made (arm 3).
//!
//! # Arms
//!
//! 1. **the pool is accounted like every other bounded table here**: `predicted == held` on bytes
//!    derived from declared numbers, a cap, a counter, and a refusal instead of growth;
//! 2. **the write side**: ingest cost and allocations, arena vs shipping, in the same process with
//!    the same fixture (the G41 idiom — a counting allocator, `H` events, medians over reps);
//! 3. **the read side**: what the same store costs a reader (the commit-shape walk that touches
//!    every retained event's fields), arena vs shipping. An ingest win that moves cost onto every
//!    read is not a win, and the change gets to see that in the same transcript.
//!
//! The ns assertions run only under `JTL0_NS_ARMS=1`, which `tools/g46-run.sh` sets after it has
//! passed the publish gate and pinned the CPU set (the rule: no nanosecond is asserted from an
//! unpinned box; the byte and allocation tallies are asserted always).

use std::sync::Mutex;

use jtl0::store::Store;
use jtl0::value::{Schema, Sort, Value};

mod common;

const H: usize = 2_048; // the same fixture size G41's ingest arm uses
const KINDS: usize = 4;
const ARITY: usize = 3;
/// The ingest bar this decision is graded against.
const INGEST_BAR_NS: u128 = 40;
/// The reader-side tolerance: an arena may not make the read path more than this much slower per
/// event, otherwise its write win is paid back on every decide and commit.
const READ_TOLERANCE_NS: u128 = 5;

/// The shared counting allocator: process-wide tallies plus a **per-thread** tally, so
/// column here measures the measuring thread and prints what other threads charged to the same
/// interval separately.
#[global_allocator]
static COUNTING: common::measure::Counting = common::measure::Counting;

static MEASURE: Mutex<()> = Mutex::new(());

fn measure_lock() -> std::sync::MutexGuard<'static, ()> {
    MEASURE.lock().unwrap_or_else(|e| e.into_inner())
}

// ---------------------------------------------------------------- the prototype

/// Why an arena append did not happen. The pool is unchanged in every case (the same
/// "a limit error leaves the history unchanged" rule `store::StoreError` follows).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ArenaError {
    /// The push would take the pool past its **declared** byte cap: a refusal, never a growth.
    Full { held_bytes: usize, cap_bytes: usize, need: usize },
    /// The kind is not declared, or its arity does not match the values given. Same typing rule
    /// as `Store::append_owned`, mirrored here so the two ingest paths do the same work.
    Malformed(u32),
}

/// The store-owned field arena the change asked for: field values of every retained event
/// appended into one flat, load-sized pool, so a committed event costs **zero** heap blocks of its
/// own. The cap is `declared_arity x capacity x size_of::<Value>()` — the same "the bound exists
/// before the work does" rule as the replay arena (G32) and the store reservation (G41).
struct FieldArena {
    pool: Vec<Value>,
    /// One (offset, len) per retained entry, `u32` because the cap bounds the pool.
    slots: Vec<(u32, u32)>,
    cap_bytes: usize,
    /// Counted, published: appends refused because of the cap.
    refusals: u64,
}

impl FieldArena {
    /// Sized from declared numbers only: how many entries the store can hold, and the widest kind
    /// arity the schema declares.
    fn new(capacity_entries: usize, max_arity: usize, cap_bytes: usize) -> Self {
        Self {
            pool: Vec::with_capacity(capacity_entries * max_arity),
            slots: Vec::with_capacity(capacity_entries),
            cap_bytes,
            refusals: 0,
        }
    }

    /// Predicted from the declaration (what `Caps` would have to say).
    fn predicted_bytes(capacity_entries: usize, max_arity: usize) -> usize {
        capacity_entries * max_arity * core::mem::size_of::<Value>()
            + capacity_entries * core::mem::size_of::<(u32, u32)>()
    }

    /// In use right now. The cap is checked against this, the way `admit` checks a reserve against
    /// what a build would need; `held_bytes` (measured from capacities) is the accounting identity.
    fn used_bytes(&self) -> usize {
        self.pool.len() * core::mem::size_of::<Value>()
            + self.slots.len() * core::mem::size_of::<(u32, u32)>()
    }

    /// Held, measured from live capacities.
    fn held_bytes(&self) -> usize {
        self.pool.capacity() * core::mem::size_of::<Value>()
            + self.slots.capacity() * core::mem::size_of::<(u32, u32)>()
    }

    /// The commit path, arena-shaped: check the kind and arity, refuse at the cap, then append
    /// field values into the pool. No per-event `Vec` exists anywhere in this function.
    fn append(&mut self, schema: &Schema, kind: u32, fields: &[Value]) -> Result<u32, ArenaError> {
        let declared = match schema.kind(kind) {
            Some(k) => k.fields.len(),
            None => {
                self.refusals += 1;
                return Err(ArenaError::Malformed(kind));
            }
        };
        if declared != fields.len() {
            self.refusals += 1;
            return Err(ArenaError::Malformed(kind));
        }
        // The cap covers the whole table the arena owns: the pool **and** its slot index.
        let need = fields.len() * core::mem::size_of::<Value>() + core::mem::size_of::<(u32, u32)>();
        let held = self.used_bytes();
        if held + need > self.cap_bytes {
            self.refusals += 1;
            return Err(ArenaError::Full { held_bytes: held, cap_bytes: self.cap_bytes, need });
        }
        let off = self.pool.len() as u32;
        self.pool.extend_from_slice(fields);
        self.slots.push((off, fields.len() as u32));
        Ok(off)
    }

    /// The same ingest path with the **field-name resolution held constant**
    /// `Schema::build_event_id` spends a bounded stack array and one `field_index` lookup per
    /// given name before it pushes anything, and that work is part of the 45-46 ns G41 publishes.
    /// A decision about the *pool* must be graded against a path that still does it, or the arena
    /// takes credit for a change of caller API that has nothing to do with the pool.
    fn append_named(
        &mut self,
        schema: &Schema,
        kind: u32,
        given: &[(&str, Value)],
    ) -> Result<u32, ArenaError> {
        let k = match schema.kind(kind) {
            Some(k) => k,
            None => {
                self.refusals += 1;
                return Err(ArenaError::Malformed(kind));
            }
        };
        let arity = k.fields.len();
        let mut picked: [Option<&Value>; jtl0::value::MAX_FIELDS_PER_KIND] =
            [None; jtl0::value::MAX_FIELDS_PER_KIND];
        for (n, v) in given {
            match k.field_index(n) {
                Some(i) => picked[i] = Some(v),
                None => {
                    self.refusals += 1;
                    return Err(ArenaError::Malformed(kind));
                }
            }
        }
        let need = arity * core::mem::size_of::<Value>() + core::mem::size_of::<(u32, u32)>();
        let used = self.used_bytes();
        if used + need > self.cap_bytes {
            self.refusals += 1;
            return Err(ArenaError::Full { held_bytes: used, cap_bytes: self.cap_bytes, need });
        }
        let off = self.pool.len() as u32;
        for p in picked.iter().take(arity) {
            match p {
                Some(v) => self.pool.push((*v).clone()),
                None => {
                    self.refusals += 1;
                    return Err(ArenaError::Malformed(kind));
                }
            }
        }
        self.slots.push((off, arity as u32));
        Ok(off)
    }

    /// The reader side: what `entry.event.fields` becomes. Bounds-checked indexing, plus the slot
    /// indirection — which is exactly the cost the write-side win has to pay for.
    #[inline]
    fn fields(&self, entry: usize) -> Option<&[Value]> {
        let (off, len) = *self.slots.get(entry)?;
        self.pool.get(off as usize..(off + len) as usize)
    }

    fn len(&self) -> usize {
        self.slots.len()
    }

    /// Measurement only: empty the table **keeping its reserved capacity**, so a repetition set
    /// measures the steady path with the same declared reservation.
    fn clear(&mut self) {
        self.pool.clear();
        self.slots.clear();
    }
}

// ---------------------------------------------------------------- the fixture (G41's)

fn schema_with(kinds: usize) -> Schema {
    let mut s = Schema::new();
    for k in 0..kinds {
        // panic-ok: measurement fixture; every kind is inside the schema's own ceiling.
        s.add_kind(
            &format!("k{k}"),
            &[("agent", Sort::Int), ("path", Sort::Int), ("action", Sort::Int)],
        )
        .expect("kind fits the schema ceiling");
    }
    s
}

fn cols(v: &[i64; 3]) -> [Value; ARITY] {
    [Value::Int(v[0]), Value::Int(v[1]), Value::Int(v[2])]
}

fn median(v: &[u128]) -> u128 {
    let mut v = v.to_vec();
    v.sort_unstable();
    v[v.len() / 2]
}

/// One column: median ns over `REPS` runs of `H` events, plus allocations per event. Same shape as
/// `tests/g41_ingest_bound.rs::col`, so the two transcripts can be read side by side.
fn col(tag: &str, reps: usize, mut f: impl FnMut()) -> (u128, u128, f64) {
    let mut ns = Vec::new();
    let mut al = Vec::new();
    let mut by = Vec::new();
    let mut fr = Vec::new();
    for _ in 0..reps {
        let m = common::measure::mark();
        let t = std::time::Instant::now();
        f();
        // read the tallies **before** the harness pushes into its own vectors, so
        // column is not charged for `Vec` growth in the harness (the finding, here too).
        let a = m.allocs();
        let b = m.bytes();
        let fo = m.foreign_allocs();
        ns.push(t.elapsed().as_nanos());
        al.push(a);
        by.push(b);
        fr.push(fo);
    }
    let per = median(&ns) / H as u128;
    let allocs = al.iter().sum::<u64>() as f64 / (reps * H) as f64;
    let bytes = by.iter().sum::<u64>() as f64 / (reps * H) as f64;
    println!(
        "G46 tag={tag} ns_per_event={per} min_ns_per_event={} max_ns_per_event={} \
         allocs_total={} allocs_per_event={allocs:.4} bytes_per_event={bytes:.1} \
         foreign_allocs={}",
        ns.iter().min().unwrap() / H as u128,
        ns.iter().max().unwrap() / H as u128,
        al.iter().sum::<u64>(),
        fr.iter().sum::<u64>(),
    );
    (per, ns.iter().min().unwrap() / H as u128, allocs)
}

/// As [`col`], with the table's construction (its two reserved `Vec`s) **outside** the counted
/// window, so `allocs_per_event` measures the steady path rather than the setup. Both engines
/// the comparison use this form: shipping charges 1.000, the arena charges 0.000.
fn col_after_setup<T>(
    tag: &str,
    reps: usize,
    table: &mut T,
    setup: impl Fn(&mut T),
    mut f: impl FnMut(&mut T),
) -> (u128, u128, f64) {
    let mut ns = Vec::new();
    let mut al = Vec::new();
    let mut fr = Vec::new();
    for _ in 0..reps {
        setup(table);
        let m = common::measure::mark();
        let t = std::time::Instant::now();
        f(table);
        // tallies read before the harness's own `Vec` pushes (see `col`).
        let a = m.allocs();
        let fo = m.foreign_allocs();
        ns.push(t.elapsed().as_nanos());
        al.push(a);
        fr.push(fo);
    }
    let per = median(&ns) / H as u128;
    let total = al.iter().sum::<u64>();
    let allocs = total as f64 / (reps * H) as f64;
    println!(
        "G46 tag={tag} ns_per_event={per} min_ns_per_event={} max_ns_per_event={} \
         allocs_total={total} allocs_per_event={allocs:.4} (setup excluded) foreign_allocs={}",
        ns.iter().min().unwrap() / H as u128,
        ns.iter().max().unwrap() / H as u128,
        fr.iter().sum::<u64>(),
    );
    (per, ns.iter().min().unwrap() / H as u128, allocs)
}

#[test]
fn g46_prices_the_ingest_field_arena_against_the_shipping_path() {
    arm_the_pool_is_predicted_held_capped_and_refusing();
    arm_the_write_side_ingest_arena_vs_shipping();
    arm_the_read_side_pays_for_the_indirection();
    println!("G46 DONE");
}

/// Arm 1 — the prototype is held to the same three-part shape every bounded table here is held
/// a declared cap, a published counter, and a refusal that is not a growth. `predicted == held`
/// must hold on bytes derived from declaration, not from what a run happened to need.
fn arm_the_pool_is_predicted_held_capped_and_refusing() {
    let _g = measure_lock();
    let schema = schema_with(KINDS);
    let capacity = 16usize;
    let cap_bytes = FieldArena::predicted_bytes(capacity, ARITY);
    let mut arena = FieldArena::new(capacity, ARITY, cap_bytes);
    assert_eq!(
        FieldArena::predicted_bytes(capacity, ARITY),
        cap_bytes,
        "the arena's cap must be the declared byte total (capacity x arity x Value + slot index)"
    );
    let one = cols(&[1, 2, 3]);
    for i in 0..capacity {
        // panic-ok: gate assertion path
        arena.append(&schema, (i % KINDS) as u32, &one).expect("inside the cap");
    }
    let held = arena.held_bytes();
    println!(
        "G46 tag=pool_accounting capacity={capacity} arity={ARITY} predicted={}-slot \
         held={held} held_beyond_pool={} entries={} refusals={}",
        FieldArena::predicted_bytes(capacity, ARITY),
        held - capacity * core::mem::size_of::<(u32, u32)>(),
        arena.len(),
        arena.refusals,
    );
    assert_eq!(
        FieldArena::predicted_bytes(capacity, ARITY),
        held,
        "the arena's predicted bytes ({}) and held bytes ({held}) disagree: the pool grew past \
         its declaration, which is the G26/G32 defect class",
        FieldArena::predicted_bytes(capacity, ARITY),
    );
    // The cap is a refusal, and the pool is unchanged by the refusal.
    let before_len = arena.len();
    let before_bytes = arena.used_bytes();
    let r = arena.append(&schema, 0, &one);
    assert!(
        matches!(r, Err(ArenaError::Full { .. })),
        "a push past the declared cap must refuse, got {r:?}"
    );
    assert_eq!(arena.len(), before_len, "the refusal changed the pool");
    assert_eq!(arena.used_bytes(), before_bytes, "the refusal changed the pool");
    assert_eq!(arena.refusals, 1, "the refusal is not counted");
    // A mis-typed event is refused the same way the store refuses it.
    assert!(matches!(arena.append(&schema, 99, &one), Err(ArenaError::Malformed(99))));
    assert!(matches!(arena.append(&schema, 0, &one[..2]), Err(ArenaError::Malformed(0))));
    println!(
        "G46 tag=pool_refusal cap_bytes={cap_bytes} refusals={} pool_len={} held={}",
        arena.refusals,
        arena.pool.len(),
        arena.held_bytes(),
    );
}

/// Arm 2 — the write side, on G41's fixture: the shipping path (`build_event_id` +
/// `Store::append_owned`) against the arena path, same kinds, same values, same process.
fn arm_the_write_side_ingest_arena_vs_shipping() {
    let _g = measure_lock();
    let ns_arms = common::ns_arms_on();
    if ns_arms {
        let l = common::publish_gate("g46_ingest_arena");
        println!("G46 tag=publish_gate ok | {}", l.stamp());
    } else {
        println!("G46 tag=ns_arms_off ns printed for the record; ceilings live in tools/g46-run.sh | {}", common::sample().stamp());
    }
    let reps = 3;
    let horizon = H + 64;
    let schema = schema_with(KINDS);
    let ids: Vec<u32> = (0..H).map(|i| (i % KINDS) as u32).collect();
    let vals: Vec<[i64; 3]> = (0..H).map(|i| [(i % 17) as i64, (i % 4) as i64, (i % 3) as i64]).collect();
    let arrays: Vec<[Value; ARITY]> = vals.iter().map(|v| cols(v)).collect();
    let pairs: Vec<Vec<(&str, Value)>> = vals
        .iter()
        .map(|v| vec![("agent", Value::Int(v[0])), ("path", Value::Int(v[1])), ("action", Value::Int(v[2]))])
        .collect();

    // The shipping path, as G41 measures it (setup inside the window: this is the line that has
    // agree with G41's `ingest_m20` column).
    let (ship_all_ns, _, _) = col("ingest_shipping_g41_form", reps, || {
        let mut s = Store::with_reserve(horizon, horizon);
        for i in 0..H {
            let ev = schema.build_event_id(ids[i], &pairs[i]).expect("build"); // panic-ok: fixture
            s.append_owned(&schema, ev).expect("horizon"); // panic-ok: fixture
        }
    });
    // The shipping path with the store's two reserved `Vec`s excluded, so the arena comparison is
    // per-event against per-event.
    let mut ship_store = Store::with_reserve(horizon, horizon);
    let (ship_ns, ship_min, ship_allocs) =
        col_after_setup("ingest_shipping", reps, &mut ship_store, |s| { s.truncate_to(0); }, |s| {
            for i in 0..H {
                let ev = schema.build_event_id(ids[i], &pairs[i]).expect("build"); // panic-ok: fixture
                s.append_owned(&schema, ev).expect("horizon"); // panic-ok: fixture
            }
        });
    // The arena, **named**: the same field-name resolution as the shipping path, only
    // destination of the values changes. This is the arm the decision is graded on.
    let mut named_arena = FieldArena::new(horizon, ARITY, FieldArena::predicted_bytes(horizon, ARITY));
    let (named_ns, named_min, named_allocs) =
        col_after_setup("ingest_arena_named", reps, &mut named_arena, |a| a.clear(), |a| {
            for i in 0..H {
                // panic-ok: fixture, the cap is declared above the fixture size
                a.append_named(&schema, ids[i], &pairs[i]).expect("inside the cap");
            }
        });
    // The arena, **positional**: what it costs if the caller hands the store values already
    // declared order — the upper bound on the win, which also needs an ingest API change.
    let mut pos_arena = FieldArena::new(horizon, ARITY, FieldArena::predicted_bytes(horizon, ARITY));
    let (arena_ns, arena_min, arena_allocs) =
        col_after_setup("ingest_arena_positional", reps, &mut pos_arena, |a| a.clear(), |a| {
            for i in 0..H {
                // panic-ok: fixture, the cap is declared above the fixture size
                a.append(&schema, ids[i], &arrays[i]).expect("inside the cap");
            }
        });
    println!(
        "G46 tag=ingest_decision kinds={KINDS} H={H} ship_g41_form_ns={ship_all_ns} \
         ship_ns={ship_ns} arena_named_ns={named_ns} \
         arena_positional_ns={arena_ns} saved_named_ns={} saved_positional_ns={} \
         ship_allocs={ship_allocs:.4} named_allocs={named_allocs:.4} arena_allocs={arena_allocs:.4} \
         bar={INGEST_BAR_NS}",
        ship_ns.saturating_sub(named_ns),
        ship_ns.saturating_sub(arena_ns),
    );
    // The allocation shape is asserted in every mode: the exception the change is about is
    // exactly one block per event, and the arena's claim is zero.
    assert!((ship_allocs - 1.0).abs() < 0.01, "the shipping ingest path charged {ship_allocs} allocs/event; G41's published figure is 1.000");
    assert!(arena_allocs < 0.001, "the arena path charged {arena_allocs} allocs/event; a pool reserved from declared numbers must charge none");
    assert!(named_allocs < 0.001, "the named arena path charged {named_allocs} allocs/event; a pool reserved from declared numbers must charge none");
    if ns_arms {
        // What the decision is graded on, in one line, under the publish gate.
        println!(
            "G46 tag=bar_check arena_named_ns={named_ns} (min {named_min}) vs the published bar \
             {INGEST_BAR_NS} | ship_ns={ship_ns} (min {ship_min}) | positional {arena_ns} \
             (min {arena_min})"
        );
    }
}

/// Arm 3 — the read side. Every reader in the kernel walks retained events (`eval`'s commit
/// cold-replay paths touch `entry.event.fields` per event per rule it routes), so the arena's
/// write win is only real if the read side does not pay more than `READ_TOLERANCE_NS` back.
fn arm_the_read_side_pays_for_the_indirection() {
    let _g = measure_lock();
    let ns_arms = common::ns_arms_on();
    let reps = 3;
    let horizon = H + 64;
    let schema = schema_with(KINDS);
    let ids: Vec<u32> = (0..H).map(|i| (i % KINDS) as u32).collect();
    let arrays: Vec<[Value; ARITY]> = (0..H)
        .map(|i| cols(&[(i % 17) as i64, (i % 4) as i64, (i % 3) as i64]))
        .collect();

    let mut store = Store::with_reserve(horizon, horizon);
    let mut arena = FieldArena::new(horizon, ARITY, FieldArena::predicted_bytes(horizon, ARITY));
    for i in 0..H {
        let ev = jtl0::value::Event::new(ids[i], arrays[i].to_vec());
        store.append_owned(&schema, ev).expect("horizon"); // panic-ok: fixture
        arena.append(&schema, ids[i], &arrays[i]).expect("cap"); // panic-ok: fixture
    }

    // A commit-shaped read: touch every retained event's declared fields, in order, and consume
    // the values so the walk cannot be optimized away.
    let (ship_read, ship_min, _) = col("read_shipping", reps, || {
        let mut acc = 0i64;
        for e in store.entries() {
            for f in store.fields(e) {
                if let Value::Int(v) = f {
                    acc = acc.wrapping_add(*v);
                }
            }
        }
        std::hint::black_box(acc);
    });
    let (arena_read, arena_min, _) = col("read_field_arena", reps, || {
        let mut acc = 0i64;
        for i in 0..store.len() {
            if let Some(fs) = arena.fields(i) {
                for f in fs {
                    if let Value::Int(v) = f {
                        acc = acc.wrapping_add(*v);
                    }
                }
            }
        }
        std::hint::black_box(acc);
    });
    let delta = arena_read.abs_diff(ship_read);
    println!(
        "G46 tag=read_decision ship_ns={ship_read} (min {ship_min}) arena_ns={arena_read} \
         (min {arena_min}) read_delta_ns={delta} tolerance={READ_TOLERANCE_NS}"
    );
    if ns_arms {
        assert!(
            delta <= READ_TOLERANCE_NS,
            "the arena's flat pool costs {delta} ns/event more to read than the shipping shape \
             ({arena_read} vs {ship_read}); the write-side win is being paid back on the read \
             path, which every decide and commit walks"
        );
    }
}
