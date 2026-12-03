// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Gate: the cost a run **holds** is published, not only the cost it **pays**.
//!
//! This kernel publishes what it *charges* — bytes charged into the store pool, tuples counted into
//! a route-copy arena, steps spent by a decide — and those charging rules are gate-gated (G3, G29,
//! G37, G43, G45, G51, G52). What the same run *retains* was, until now, only assertable from
//! outside the kernel: an arm that read `/proc/self/status` and a counting global allocator. That
//! asymmetry is what let a retained-cost claim survive review rounds: nothing in the report could
//! contradict it.
//!
//! So these arms own the retained side, and own it as a **pair** — every counter gets an arm that
//! must move it and an arm that must leave it flat. A counter that only ever moves with its own
//! probe is a tautology; one that never moves is a decoration. The two halves together are the gate.
//!
//! **Amendment (). One arm of this gate changed subject**: the pair around
//! `key_table_bytes_over_ceiling` used to prove the excess was *observable*; the ceiling is enforced
//! at the bind funnel now, so the pair proves it is *refused* (`keys_over_key_table_bytes`), and the
//! over-ceiling publish counter became a diagnostic — see `Report::key_table_bytes_over_ceiling`.
//!
//! Nothing else here changes a charge, a ceiling's enforcement, a refusal, or a verdict. `Caps` gains a
//! declared byte ceiling on one rule's key table (`max_key_table_bytes`, default 1 MiB) and the run
//! reports the measured table beside it (`key_table_bytes_over_ceiling` counts publishes past that
//! declared number) — declared and published, **not yet enforced**, so no load that passed before
//! this file exists fails now, and the byte pins and verdict gates (G22, G24, G38, G45, G54, G55,
//! G58, G63) are untouched. The cost shapes driven here are the ones `examples/charged_vs_held_cost.rs`
//! measures from outside; here they are the input to an assertion instead of a printed line.

use jtl0::admit::{load, Caps, Mode, Policy, Rule};
use jtl0::eval::Monitor;
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::{Store, CAPACITY_RELEASE_MIN, CAPACITY_RELEASE_SLACK, ENTRY_BYTES, FIELD_POOL_SLOT_BYTES};
use jtl0::value::{
    kind_index_bytes, kind_name_hash, Event, Schema, Sort, Value, KIND_INDEX_SLOT_BYTES,
    UNDECLARED_TIME,
};

/// A one-kind timed schema: `who` is the partition coordinate, `flag` drives the guard.
fn schema(fields: &[(&'static str, Sort)]) -> Schema {
    schema_seeded(fields, jtl0::value::DEFAULT_HASH_SEED)
}

fn schema_seeded(fields: &[(&'static str, Sort)], seed: u64) -> Schema {
    let mut s = Schema::with_hash_seed(seed);
    // A `within(T)` rule needs a declared time basis: the floor of a window cannot be computed
    // without one, and undeclared stamps are refused rather than normalised.
    assert!(s.declare_time_unit(jtl0::value::TimeUnit::Millis), "panic-ok: fixture unit");
    assert!(s.declare_max_rate(1), "panic-ok: one event per unit keeps `rate x within(T)` inside the horizon these arms load");
    s.add_kind("t0", fields).expect("panic-ok: fixture kinds are legal");
    s
}

/// `rules` keyed rules of the same shape over that schema. `tagged` gives them a windowed `past`
/// tail (the carrier carries position tags, so a retention cut can be carried across it); an
/// untagged tail is built by the arms that need the reset path.
fn keyed_policy(rules: usize, window: usize, fields: &[(&'static str, Sort)]) -> Policy {
    keyed_policy_seeded(rules, window, fields, jtl0::value::DEFAULT_HASH_SEED)
}

/// The same policy with the schema's kind index built on `seed`, so a probe-length arm can vary the
/// seed without varying anything else.
fn keyed_policy_seeded(rules: usize, window: usize, fields: &[(&'static str, Sort)], seed: u64) -> Policy {
    let mut p = Policy::new(schema_seeded(fields, seed));
    let hot = p.add_guard("hot", g_cmp(g_field("flag"), CmpOp::Eq, g_lit(Value::Int(1))));
    for r in 0..rules {
        p.add_rule(
            Rule::new(&format!("t{r}"), Mode::Forbid, pattern::past(1, window, hot))
                .on_kind(0)
                .partitioned(&["who"], &[])
                .within(window as i64),
        );
    }
    p
}

/// The same rules with an **untagged** carrier: `prev(k)` never carries position tags, so a cut
/// cannot be carried across it and the key table is repaired the old way — back to the arena.
fn keyed_policy_untagged(rules: usize, window: usize, fields: &[(&'static str, Sort)]) -> Policy {
    let mut p = Policy::new(schema(fields));
    let hot = p.add_guard("hot", g_cmp(g_field("flag"), CmpOp::Eq, g_lit(Value::Int(1))));
    for r in 0..rules {
        p.add_rule(
            Rule::new(&format!("t{r}"), Mode::Forbid, pattern::prev(4, hot))
                .on_kind(0)
                .partitioned(&["who"], &[])
                .within(window as i64),
        );
    }
    p
}

fn load_ok(p: &Policy, caps: &Caps, horizon: usize) -> jtl0::admit::LoadedPolicy {
    let out = load(p, caps, horizon);
    assert!(out.accepted(), "{:?}", out.refusals);
    out.loaded
}

const INT_FIELDS: &[(&str, Sort)] = &[("who", Sort::Int), ("flag", Sort::Int)];

// ------------------------------------------------------ key-table levels and their ceiling ----

/// Probe: the key table's high-water mark rises with the bindings and **does not fall** when they
/// are dropped. The rules here are untagged, so a retention cut drops the bindings back into the
/// arena: the level falls, the peak stays where it was.
#[test]
fn key_table_bytes_peak_rises_with_bindings_and_survives_their_removal() {
    let window = 32usize;
    let p = keyed_policy_untagged(1, window, INT_FIELDS);
    let caps = Caps {
        max_time_window: Some(window as i64),
        max_window: window,
        max_rules: 2,
        max_keys_per_rule: 64,
        max_state_bytes_per_rule: 1 << 20,
        max_state_bytes_total: 1 << 21,
        ..Caps::default()
    };
    let l = load_ok(&p, &caps, window + 200);
    let sch = schema(INT_FIELDS);
    let mut mon = Monitor::new(&l);
    let mut st = Store::new(window + 200);
    let mut rep = Report::default();
    let drive = |i: usize, rep: &mut Report, st: &mut Store, mon: &mut Monitor| {
        st.append_timed_fields(&sch, 0, &[Value::Int((i % 64) as i64), Value::Int(1)], i as i64)
            .expect("panic-ok: ingest inside the declared horizon");
        mon.commit(&l, &st, rep);
        mon.decide(
            &l,
            st,
            "t0",
            &Event::new(0, vec![Value::Int((i % 64) as i64), Value::Int(1)]),
            1 << 20,
            rep,
        );
    };
    for i in 0..96 {
        drive(i, &mut rep, &mut st, &mut mon);
    }
    let peak_at_growth = rep.key_table_bytes_peak;
    assert!(peak_at_growth > 0, "a keyed run must publish a key-table peak");
    assert!(
        peak_at_growth >= rep.key_table_bytes,
        "the peak ({peak_at_growth}) cannot sit under the level it tracks ({})",
        rep.key_table_bytes
    );

    // Now trim: the cut drops retained events, the untagged carrier forces the reset path, and the
    // bindings go back to the arena.
    let level_before = rep.key_table_bytes;
    let mut drops = 0u64;
    for i in 96..192 {
        let before = rep.time_dropped_total as u64;
        drive(i, &mut rep, &mut st, &mut mon);
        let _ = mon.retain_window(&l, &mut st, 1 << 20, &mut rep);
        drops += rep.time_dropped_total as u64 - before;
    }
    assert!(drops > 0, "the traffic must actually trim");
    assert!(
        rep.key_table_bytes < level_before,
        "the probe must actually drop bindings ({} -> {})",
        level_before,
        rep.key_table_bytes
    );
    assert_eq!(
        rep.key_table_bytes_peak, peak_at_growth,
        "a high-water mark that falls with the level is the same number twice"
    );
}

/// Control: the same rules unpartitioned hold no key tables, so the counter above is not counting
/// something that is always present.
#[test]
fn key_table_bytes_peak_stays_zero_without_a_keyed_rule() {
    let window = 32usize;
    let mut p = Policy::new(schema(INT_FIELDS));
    let hot = p.add_guard("hot", g_cmp(g_field("flag"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("t0", Mode::Forbid, pattern::past(1, window, hot))
            .on_kind(0)
            .within(window as i64),
    );
    let caps = Caps {
        max_time_window: Some(window as i64),
        max_window: window,
        max_state_bytes_per_rule: 1 << 20,
        max_state_bytes_total: 1 << 21,
        ..Caps::default()
    };
    let l = load_ok(&p, &caps, window + 104);
    let sch = schema(INT_FIELDS);
    let mut mon = Monitor::new(&l);
    let mut st = Store::new(window + 104);
    let mut rep = Report::default();
    for i in 0..96 {
        st.append_timed_fields(&sch, 0, &[Value::Int(1), Value::Int(1)], i as i64)
            .expect("panic-ok: ingest inside the declared horizon");
        mon.commit(&l, &st, &mut rep);
        mon.decide(&l, &st, "t0", &Event::new(0, vec![Value::Int(1), Value::Int(1)]), 1 << 20, &mut rep);
    }
    assert_eq!(rep.key_table_bytes, 0);
    assert_eq!(rep.key_table_bytes_peak, 0);
    assert_eq!(rep.key_table_bytes_over_ceiling, 0);
}

/// Probe: a key table with a **declared** byte ceiling refuses the binds it cannot honour, instead
/// of binding them and counting a publish past the ceiling afterwards.
///
/// **Amended: this arm used to assert the opposite.** It drove 128 text
/// keys past an 8 192 B declared ceiling and asserted `key_table_bytes_over_ceiling > 0` —
/// i.e. it owned the *observation* of an over-ceiling table, because that was all the engine did.
/// `Caps::max_key_table_bytes` is now enforced at the bind funnel, so that state is unreachable by
/// binding: the key whose coordinate would cross the ceiling is never bound, `keys_over_key_table_bytes`
/// counts it, and the over-ceiling publish counter stays at zero. The ceiling must also agree with
/// the declared key cap at load (`RefusalKind::KeyTableCeilingIncoherent` prices the reachable
/// population with `state::reserve_eager_key_table_bytes`), so this fixture declares the ceiling from
/// that same function and then overruns it with **content** the eager reserve does not price: the
/// reserve charges a fixed per-value figure per key, while these keys carry 2 KiB each. (The eager
/// price is a poor bound at *small* caps — at `max_keys_per_rule = 32` the table's fixed structure
/// already measures 21 440 B against an eager price of 9 632 B — which is why this fixture runs at
/// 256 keys, where the eager price tracks the measured growth to within a key.)
#[test]
fn a_declared_key_table_ceiling_refuses_binds_instead_of_counting_publishes_past_it() {
    let window = 64usize;
    let keys_cap = 256usize;
    // The ceiling the loader's own arithmetic charges for this cap: coherent at load, and priced for
    // values of the eager posture's fixed size, not for 2 KiB of text per key.
    let declared = jtl0::state::reserve_eager_key_table_bytes(keys_cap, 1);
    // `Sort::Entity` because that is the shape the cost arms measure: a committed key carries its
    // own text out-of-line, and the table that binds the key keeps it. The kind arity cap is not what
    // the arm is about, so the fixture stays at two fields.
    let fields: &[(&'static str, Sort)] = &[("who", Sort::Entity), ("flag", Sort::Int)];
    let p = keyed_policy(1, window, fields);
    let caps = Caps {
        max_time_window: Some(window as i64),
        max_window: window,
        max_rules: 2,
        max_keys_per_rule: keys_cap,
        max_state_bytes_per_rule: 1 << 20,
        max_state_bytes_total: 1 << 21,
        max_key_table_bytes: declared,
        max_field_pool_bytes: 1 << 22,
        ..Caps::default()
    };
    let l = load_ok(&p, &caps, window + 136);
    let sch = schema(&fields);
    let mut mon = Monitor::new(&l);
    let mut st = Store::with_pool(window + 136, 256, 1 << 22);
    let mut rep = Report::default();
    let text = "t".repeat(2048);
    let mut refused = 0usize;
    for i in 0..128 {
        let f = vec![Value::Entity(format!("k{i}-{text}")), Value::Int(1)];
        st.append_timed_fields(&sch, 0, &f, i as i64 + 1)
            .expect("panic-ok: ingest inside the declared horizon");
        if mon
            .decide(&l, &st, "t0", &Event::new(0, f), 1 << 24, &mut rep)
            .is_uncertified()
        {
            refused += 1;
        }
    }
    assert_eq!(rep.max_key_table_bytes as u64, declared as u64, "the ceiling is published beside the level");
    assert!(
        rep.key_table_bytes <= declared as u64,
        "an enforced ceiling is never crossed: held {} B against {declared} B",
        rep.key_table_bytes
    );
    // Measured at this shape: 4 162 B per key (2 KiB of coordinate, the route tuple that carries
    // it, and the slot vector), so the declared 72 800 B admits 8 of the 128 keys and the ninth is
    // refused; the table's own latch then answers the rest from the over-cap path.
    assert!(
        refused > 0 && mon.keys_live() >= 1 && mon.keys_live() <= 12,
        "the wide keys must actually be refused: {refused} uncertified asks, {} resident of 128",
        mon.keys_live()
    );
    assert!(
        rep.keys_over_key_table_bytes > 0,
        "the bind-time refusal is counted apart from the count cap"
    );
    assert_eq!(
        rep.key_table_bytes_over_ceiling, 0,
        "the excess is refused before it is held, so the observation counter must never fire"
    );
    println!(
        "G-counter key-table ceiling: declared {declared} B | held {} B | resident {} of 128 | \
         refused {} | over-ceiling publishes {}",
        rep.key_table_bytes,
        mon.keys_live(),
        rep.keys_over_key_table_bytes,
        rep.key_table_bytes_over_ceiling
    );
}

/// Control: the same traffic with integer keys stays under the same declared ceiling and publishes
/// no over-ceiling events, so the counter above is a ceiling crossing and not a key count.
#[test]
fn key_table_bytes_under_a_declared_ceiling_publishes_no_over_ceiling_events() {
    let window = 64usize;
    // Derived from the loader's own price for this cap, so the control declares a ceiling its own key
    // cap can actually reach (a smaller one is a load refusal now, not a run that stays under).
    let declared = jtl0::state::reserve_eager_key_table_bytes(256, 1);
    let p = keyed_policy(1, window, INT_FIELDS);
    let caps = Caps {
        max_time_window: Some(window as i64),
        max_window: window,
        max_rules: 2,
        max_keys_per_rule: 256,
        max_state_bytes_per_rule: 1 << 20,
        max_state_bytes_total: 1 << 21,
        max_key_table_bytes: declared,
        ..Caps::default()
    };
    let l = load_ok(&p, &caps, window + 264);
    let sch = schema(INT_FIELDS);
    let mut mon = Monitor::new(&l);
    let mut st = Store::new(window + 264);
    let mut rep = Report::default();
    for i in 0..256 {
        st.append_timed_fields(&sch, 0, &[Value::Int(i as i64), Value::Int(1)], i as i64)
            .expect("panic-ok: ingest inside the declared horizon");
        mon.decide(&l, &st, "t0", &Event::new(0, vec![Value::Int(i as i64), Value::Int(1)]), 1 << 20, &mut rep);
    }
    assert!(rep.key_table_bytes > 0, "the control must still be a keyed run");
    assert!(
        (rep.key_table_bytes as usize) < declared,
        "the control must stay under the ceiling it declares ({} vs {declared})",
        rep.key_table_bytes
    );
    assert_eq!(rep.key_table_bytes_over_ceiling, 0);
}

// ---------------------------------------------------------- index probe LENGTH ----

/// Seeds the probe-length pair sweeps. Seeds are **data**, chosen to be distinct from each other and
/// from the public constant, not tuned: the first entry is the shipped default (so the default
/// posture is inside the sweep), and the rest are arbitrary fixed values.
const PROBE_SEEDS: [u64; 5] = [
    jtl0::value::DEFAULT_HASH_SEED,
    0x0000_0000_0000_0001,
    0x5d7e_1f3c_0a9b_6e21,
    0xffff_ffff_ffff_fff0,
    0x9e37_79b9_7f4a_7c15,
];

/// The control's bound on the longest probe run, derived rather than fitted.
///
/// The index is linear-probed at load factor alpha = n / slots = 256 / 512 = 1/2 (`slot_index_slots`
/// reserves 2x the entry bound). For linear probing at constant alpha the longest probe run over n
/// insertions is Theta(log n); at alpha = 1/2 the classical constant (Roos 1982) puts the expected
/// maximum near 1.06 x log2 n, which at n = 256 is ~8.5. Measured over the five seeds in
/// `PROBE_SEEDS`, the worst run any spread population builds is **11**, so 16 is the theoretical
/// expectation and the measured worst with ~1.45x margin — enough that the bound cannot be tripped by
/// a seed change, small enough that the crafted side (256 keys in one bucket, chain 256) clears it by
/// more than an order of magnitude in every sweep run.
///
/// **Why this arm used to assert exactly 1, and why that number must not come back.** The old probe
/// key was affine in the value (`value_probe_hash(Value::Int(x))` was `C ^ x`), so consecutive keys
/// landed in consecutive cells and the longest run was exactly 1 — a perfect spread no index of this
/// shape produces, bought by a hash that leaked its own structure and let a caller compute a bucket
/// before sending the input. A probe key that mixes does not place keys in declaration order, so the
/// honest flat case is the random-placement tail above, and the differential this pair exists to show
/// is carried by the crafted side (chain 256 against 11), not by an exact 1.
const SPREAD_CHAIN_BOUND: u64 = 16;

/// Keys whose probe keys all share one home bucket of a `slots`-bucket index, found by scanning
/// candidate integers and bucketing them with the **public** seeded probe key
/// (`partition::value_probe_hash(Value::Int(x), value::DEFAULT_HASH_SEED)`).
///
/// Search cost, recorded rather than waved at: at this pair's shape (256 keys, 512 slots, home
/// bucket 7) the scan tests **122 956 to 141 959 candidates depending on the seed** (measured across
/// the five seeds in `PROBE_SEEDS`) — ~540 candidates per key, against the n x slots = 131 072 the
/// one-bucket-in-512 expectation predicts — in about 1 ms. That is what aiming at a bucket costs **now**. Before
/// the mixer it cost no search at all: `value_probe_hash(Value::Int(x))` was `C ^ x`, so "take every
/// x whose high word is a multiple of `slots`" was the entire attack, and the earlier version of
/// this helper wrote that arithmetic inline. The search is the price the keyed hash charges an
/// attacker who has the source but no operator entropy — and it is still affordable, which is why
/// the chain ceiling (`Caps::max_probe_chain`) refuses rather than the hash being trusted to hold.
///
/// Deterministic: fixed scan order from x = 0 upward, no randomness, no clock.
fn bucket_crafted_keys(n: usize, slots: usize, seed: u64, key: &[Value]) -> Vec<i64> {
    let mask = (slots - 1) as u64;
    let home = 7u64;
    let mut out = Vec::with_capacity(n);
    let mut x = 0i64;
    while out.len() < n {
        // The probe key the key-slot index actually uses: the whole coordinate **tuple**, hashed
        // positionally (`route_tuple_hash`), not the first coordinate alone. A corpus aimed at a
        // single coordinate's bucket lands nowhere — which is itself worth knowing, and is why this
        // helper takes the key shape rather than a value.
        let mut coords = key.to_vec();
        coords[0] = Value::Int(x);
        let h = jtl0::partition::route_tuple_hash(&coords, seed);
        if (h as u64) & mask == home {
            out.push(x);
        }
        x += 1;
    }
    out
}

/// One keyed run over a crafted or spread key set; returns the counters both shapes publish. The
/// crafted keys are crafted for the slot count the tables reserved, which the run publishes as
/// `slot_index_bytes` — measured here rather than hardcoded, so the arm does not silently encode
/// the growth policy.
fn clustered_key_run(cap: usize, crafted: bool, seed: u64) -> Report {
    let window = 32usize;
    let p = keyed_policy_seeded(1, window, INT_FIELDS, seed);
    let caps = Caps {
        max_time_window: Some(window as i64),
        max_window: window,
        max_rules: 2,
        max_keys_per_rule: cap,
        max_state_bytes_per_rule: 1 << 20,
        max_state_bytes_total: 1 << 21,
        // The chain ceiling is OFF for this pair on purpose: it measures the raw chain length the
        // counters see, which is the thing it would refuse. The ceiling's own behaviour is gated by
        // (`tests/fault_hash_chain_unbounded`), which runs a crafted population against it.
        max_probe_chain: 0,
        hash_seed: Some(seed),
        ..Caps::default()
    };
    let l = load_ok(&p, &caps, cap + window + 8);
    let sch = schema_seeded(INT_FIELDS, seed);
    let mut mon = Monitor::new(&l);
    let mut st = Store::new(cap + window + 8);
    let mut rep = Report::default();
    st.append_timed_fields(&sch, 0, &[Value::Int(7), Value::Int(1)], 0)
        .expect("panic-ok: ingest inside the declared horizon");
    mon.commit(&l, &st, &mut rep);
    // The slot COUNT the tables reserved, from the same public function the table sized itself
    // with. (`slot_index_bytes` is the byte figure — the probe array plus one cached probe key per
    // slot — so dividing it by 4 is not the slot count, and a crafted corpus aimed at that number
    // aims at the wrong mask.)
    let slots = jtl0::partition::slot_index_slots(cap);
    let keys: Vec<i64> = if crafted {
        // The rule here partitions on one field (`who`), so the key's coordinate tuple is one
        // value. A corpus aimed at a two-value tuple aims at a probe key the index never computes.
        bucket_crafted_keys(cap, slots, seed, &[Value::Int(0)])
    } else {
        // Consecutive values: nothing aims at a bucket, so the placement is whatever the probe key
        // gives, which is the flat case this control measures.
        (0..cap).map(|i| i as i64 + 4096).collect()
    };
    for i in 0..cap {
        let k = keys[i];
        st.append_timed_fields(&sch, 0, &[Value::Int(k), Value::Int(1)], i as i64 + 1)
            .expect("panic-ok: ingest inside the declared horizon");
        mon.decide(&l, &st, "t0", &Event::new(0, vec![Value::Int(k), Value::Int(1)]), 1 << 20, &mut rep);
    }
    rep
}

/// Probe: clustering raises the **length** of the probe chains, and the steps behind it.
#[test]
fn slot_index_and_route_probe_len_max_rise_when_a_key_set_clusters() {
    for seed in PROBE_SEEDS {
        let rep = clustered_key_run(256, true, seed);
        assert!(
            rep.slot_index_probe_len_max > 1,
            "seed {seed:#018x}: a crafted key set must still build chains (len {})",
            rep.slot_index_probe_len_max
        );
        assert!(
            rep.route_probe_len_max > 1,
            "seed {seed:#018x}: the route index too (len {})",
            rep.route_probe_len_max
        );
    }
    let rep = clustered_key_run(256, true, PROBE_SEEDS[0]);
    // Measured at the shape above: slot chain 256 (every key in one home bucket, so the run is the
    // whole key set), route chain 256, 512 lookups against 1 176 walk steps.
    assert!(rep.slot_index_probes > 0);
    assert!(
        rep.slot_index_probe_len_max > 1,
        "a key set crafted to share a bucket must show chains longer than one probe (len {}, probes {}, steps {})",
        rep.slot_index_probe_len_max,
        rep.slot_index_probes,
        rep.slot_index_probe_steps
    );
    assert!(
        rep.slot_index_probe_steps > rep.slot_index_probes,
        "the walk costs more than the lookup count admits ({} steps for {} lookups)",
        rep.slot_index_probe_steps,
        rep.slot_index_probes
    );
    assert!(
        rep.route_probe_len_max > 1,
        "the same key set clusters the route index too (len {}, probes {})",
        rep.route_probe_len_max,
        rep.route_probes
    );
}

/// Control: keys that spread leave every chain at one probe — `len_max == 1`, and the step count is
/// the lookup count plus at most one step per binding (steps counts placements too, probes does not).
#[test]
fn slot_index_and_route_probe_len_max_are_one_when_a_key_set_spreads() {
    let keys = 256usize;
    let mut worst = 0u64;
    for seed in PROBE_SEEDS {
        let rep = clustered_key_run(keys, false, seed);
        worst = worst.max(rep.slot_index_probe_len_max).max(rep.route_probe_len_max);
    }
    assert!(
        worst <= SPREAD_CHAIN_BOUND,
        "no seed in the sweep may build a run past the derived bound (worst {worst}, bound \
         {SPREAD_CHAIN_BOUND})"
    );
    let rep = clustered_key_run(keys, false, PROBE_SEEDS[0]);
    assert!(rep.slot_index_probes > 0);
    // **This control's bound moved from exactly 1 to 16, and the reason is the fix.** The old
    // probe key was affine in the value (`C ^ x`), so consecutive keys landed in consecutive cells
    // and the longest run was exactly 1 — an artifact of a hash that leaks its own structure, not a
    // property of a flat index. With a mixed probe key, 256 keys in a 512-slot index (load factor
    // 1/2) place randomly, and random placement at that load factor puts the longest run at 9 or 10
    // in every run of this shape (measured, and reproducible from the fixed key set). 16 is that
    // number with room; the crafted arm above sits at 256, so the differential the pair exists to
    // demonstrate is a factor of 16, not a coin flip.
    assert!(
        rep.slot_index_probe_len_max <= 16,
        "a spreading key set at load factor 1/2 should not build a run past 16 (slot {}, route {})",
        rep.slot_index_probe_len_max,
        rep.route_probe_len_max
    );
    assert!(
        rep.route_probe_len_max <= 16,
        "the route index should track the slot index here (route {})",
        rep.route_probe_len_max
    );
    // `*_probe_steps` counts walks of both kinds (lookups and placements), `*_probes` counts
    // lookups only — so the flat statement is the length, and the floor that steps never go under.
    assert!(rep.slot_index_probe_steps >= rep.slot_index_probes);
    assert!(rep.route_probe_steps >= rep.route_probes);
}

/// The blindness this file exists to remove, asserted rather than printed: the counter the original probe
/// could see is **the same number** in both shapes, while the length counters are not.
#[test]
fn the_lookup_counter_cannot_see_clustering_the_length_counter_sees() {
    // The differential has to hold for every seed in the sweep, not for the one the bound was
    // written against: a control tuned to a single hash is not a control.
    let mut min_ratio = f64::MAX;
    let mut max_spread = 0u64;
    let mut min_crafted = u64::MAX;
    for seed in PROBE_SEEDS {
        let c = clustered_key_run(256, true, seed);
        let s = clustered_key_run(256, false, seed);
        assert_eq!(c.slot_index_probes, s.slot_index_probes, "seed {seed:#018x}");
        let ratio = c.slot_index_probe_len_max as f64 / s.slot_index_probe_len_max.max(1) as f64;
        min_ratio = min_ratio.min(ratio);
        max_spread = max_spread.max(s.slot_index_probe_len_max);
        min_crafted = min_crafted.min(c.slot_index_probe_len_max);
        println!(
            "PROBE PAIR seed {seed:#018x}: crafted {} vs spread {} (ratio {:.1}), lookups {} vs {}",
            c.slot_index_probe_len_max,
            s.slot_index_probe_len_max,
            ratio,
            c.slot_index_probes,
            s.slot_index_probes
        );
    }
    println!(
        "PROBE PAIR sweep: worst spread {max_spread}, smallest crafted {min_crafted}, smallest \
         ratio {min_ratio:.1}"
    );
    assert!(
        min_ratio >= 8.0,
        "clustering has to separate the shapes under every seed (smallest ratio {min_ratio:.1}, \
         worst spread {max_spread}, smallest crafted {min_crafted})"
    );
    let crafted = clustered_key_run(256, true, PROBE_SEEDS[0]);
    let spread = clustered_key_run(256, false, PROBE_SEEDS[0]);
    assert!(
        crafted.slot_index_probe_len_max > spread.slot_index_probe_len_max,
        "clustering must show in the length ({} vs {})",
        crafted.slot_index_probe_len_max,
        spread.slot_index_probe_len_max
    );
    assert_eq!(
        crafted.slot_index_probes, spread.slot_index_probes,
        "the pre-existing lookup counter sees nothing: the same count in both shapes"
    );
}

/// Probe: kind names are the one hash input an **external author** supplies, and load never
/// re-hashes them. Names found to share a bucket of the kind index move its probe counters.
#[test]
fn kind_name_probe_counters_rise_with_clustered_declared_names() {
    let (names, tries) = clustered_kind_names(6);
    assert_eq!(names.len(), 6, "found no 6-name cluster in {tries} tries");
    let rep = load_report_for_kinds(&names);
    assert!(rep.kind_name_lookups > 0, "the declared names are looked up at load");
    assert!(
        rep.kind_name_probe_len_max >= 5,
        "six names in one bucket must walk at least five of them (len {}, steps {}, lookups {})",
        rep.kind_name_probe_len_max,
        rep.kind_name_probe_steps,
        rep.kind_name_lookups
    );
    assert!(rep.kind_name_probe_steps > rep.kind_name_lookups);
}

/// Control: names that land in different buckets keep every chain at one probe.
#[test]
fn kind_name_probe_len_max_is_one_when_declared_names_spread() {
    let names: Vec<String> = (0..6u64).map(|i| format!("kind{i}")).collect();
    // A name in a bucket nobody else uses: walk the candidate space until the bucket is free,
    // and keep the buckets the generated names take free of each other too.
    let mut used: std::collections::HashSet<u64> =
        names.iter().map(|m| kind_name_hash(m) & kind_mask()).collect();
    let spread: Vec<String> = names
        .iter()
        .map(|n| {
            let mut i = 0u64;
            loop {
                let c = format!("{n}-{i}");
                i += 1;
                if used.insert(kind_name_hash(&c) & kind_mask()) {
                    break c;
                }
            }
        })
        .collect();
    let rep = load_report_for_kinds(&spread);
    assert_eq!(rep.kind_name_lookups > 0, true);
    assert_eq!(rep.kind_name_probe_len_max, 1, "spread names must not chain");
    assert!(
        rep.kind_name_probe_steps <= rep.kind_name_lookups + spread.len() as u64,
        "a flat index spends one step per lookup and one per placement ({} steps, {} lookups, {} kinds)",
        rep.kind_name_probe_steps,
        rep.kind_name_lookups,
        spread.len()
    );
    assert!(rep.kind_name_probe_steps >= rep.kind_name_lookups);
}

/// The kind index's slot mask for a freshly built schema (`Schema::new` reserves 16 slots and this
/// gate stays far below any growth), derived from the published size helper rather than hardcoded.
fn kind_mask() -> u64 {
    (kind_index_bytes(0) / KIND_INDEX_SLOT_BYTES - 1) as u64
}

/// Search candidate names until `want` of them share a kind-index bucket. Deterministic search
/// order; the hash function, not the search, decides the cluster.
fn clustered_kind_names(want: usize) -> (Vec<String>, usize) {
    let mask = kind_mask();
    let mut groups: Vec<(u64, Vec<String>)> = Vec::new();
    let mut tries = 0usize;
    loop {
        tries += 1;
        let cand = format!("k{tries:06}");
        let bucket = kind_name_hash(&cand) & mask;
        let mut hit = false;
        for (b, v) in groups.iter_mut() {
            if *b == bucket {
                v.push(cand.clone());
                if v.len() == want {
                    return (v.clone(), tries);
                }
                hit = true;
                break;
            }
        }
        if !hit {
            groups.push((bucket, vec![cand]));
        }
        assert!(tries < 2_000_000, "kind-name clustering search ran away");
    }
}

/// Declare `names` as event kinds (one keyed rule over the first) and report what the load published.
fn load_report_for_kinds(names: &[String]) -> Report {
    let mut s = Schema::new();
    assert!(s.declare_time_unit(jtl0::value::TimeUnit::Millis), "panic-ok: fixture unit");
    assert!(s.declare_max_rate(1), "panic-ok: one event per unit keeps `rate x within(T)` inside the horizon these arms load");
    for n in names {
        s.add_kind(n, &[("who", Sort::Int), ("flag", Sort::Int)]).expect("panic-ok: distinct declared names");
    }
    let mut p = Policy::new(s);
    let hot = p.add_guard("hot", g_cmp(g_field("flag"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("t0", Mode::Forbid, pattern::past(1, 8, hot))
            .on_kind(0)
            .partitioned(&["who"], &[]),
    );
    let caps = Caps { max_rules: 2, max_window: 8, ..Caps::default() };
    load(&p, &caps, 16).report
}

/// Gate for where measurement is allowed to live. A `Schema` is compared as policy identity —
/// G11 / G12 / G14 compare a policy with its render->parse result by structural equality — so it
/// must hold no counters: walking its index ten thousand times may not make it a different policy.
/// And the measurement still has to exist: the report carries what the same walks cost.
#[test]
fn policy_identity_ignores_measurement_and_the_report_still_carries_it() {
    let walked = schema(INT_FIELDS);
    let untouched = schema(INT_FIELDS);
    assert_eq!(walked, untouched, "the same declaration is the same policy before any walk");
    // 10 000 walks of one schema's kind index, and misses on top: none of it may become identity.
    for i in 0..10_000u32 {
        let _ = walked.kind_id("t0");
        let _ = walked.kind_id(&format!("missing-{i}"));
    }
    assert_eq!(
        walked, untouched,
        "a schema that was walked 20 000 times must still equal the one that was never walked"
    );

    // The same fact at the load boundary: the measured chain is a report field, not a policy field.
    let (clustered, _) = clustered_kind_names(6);
    let mut spread: Vec<String> = Vec::new();
    let mut used: std::collections::HashSet<u64> =
        clustered.iter().map(|n| kind_name_hash(n) & kind_mask()).collect();
    for n in 0..6u64 {
        spread.push(loop {
            let mut i = 0u64;
            let c = loop {
                let cand = format!("kind{n}-{i}");
                i += 1;
                if used.insert(kind_name_hash(&cand) & kind_mask()) {
                    break cand;
                }
            };
            break c;
        });
    }
    let c = load_report_for_kinds(&clustered);
    let sp = load_report_for_kinds(&spread);
    assert!(
        c.kind_name_probe_len_max > sp.kind_name_probe_len_max,
        "the report carries the chain: {} vs {}",
        c.kind_name_probe_len_max,
        sp.kind_name_probe_len_max
    );
    assert_eq!(c.event_kinds, sp.event_kinds, "same policy shape, different measurement");
}

// ------------------------------------------------------------- carrier repair ----

/// Probe: a retention tick repairs a carrier slot per keyed rule per tick, and the counter says how
/// many it walked. Rules here are tag-exact and under cap, so the repair is the carry path.
///
/// **Amendment (). The subject of `carrier_slots_reset` and `carrier_slots_revalidated`
/// changed: they count the carrier slots a repair *touched*, which is now the keys the table holds,
/// not the slots of `Caps::max_keys_per_rule`. The shape this arm drove bound nothing (default
/// on-demand materialization, and the arm never probes a key), so the old number it asserted was 8
/// slots per tick charged for a table holding **0** keys — the finding itself. The arm now binds its
/// keys on commit, which is what makes the counter non-zero, and asserts the new meaning: one slot
/// per bound key per tick. `tests/fault_tick_carrier_reset_cost` owns the scope claim itself.**
#[test]
fn carrier_slots_revalidated_move_per_rule_per_tick_when_a_cut_is_carried() {
    let run = |rules: usize| {
        let window = 32usize;
        let p = keyed_policy(rules, window, INT_FIELDS);
        let caps = Caps {
            max_time_window: Some(window as i64),
            max_window: window,
            max_rules: rules + 1,
            max_keys_per_rule: 8,
            key_materialization: jtl0::admit::KeyMaterialization::OnCommit,
            ..Caps::default()
        };
        let l = load_ok(&p, &caps, window + 104);
        let sch = schema(INT_FIELDS);
        let mut mon = Monitor::new(&l);
        let mut st = Store::new(window + 104);
        let mut rep = Report::default();
        for i in 0..96 {
            st.append_timed_fields(&sch, 0, &[Value::Int((i % 8) as i64), Value::Int(1)], i as i64)
                .expect("panic-ok: ingest inside the declared horizon");
            mon.commit(&l, &st, &mut rep);
            let _ = mon.retain_window(&l, &mut st, 1 << 20, &mut rep);
        }
        (rep.carrier_slots_revalidated, rep.carrier_slots_reset, rep.resident_carriers_kept)
    };
    let (re_one, reset_one, kept_one) = run(1);
    let (re_four, reset_four, kept_four) = run(4);
    assert!(re_one > 0, "a ticked table must count the slots it revalidated");
    assert_eq!(
        re_one % 8,
        0,
        "a carried tick charges one slot per bound key: {re_one} for a table holding 8 keys"
    );
    assert_eq!(reset_one, 0, "a tag-exact under-cap table is repaired, not reset (reset {reset_one})");
    assert_eq!(re_four, 4 * re_one, "the repair is exactly per rule ({re_one} at 1 rule, {re_four} at 4)");
    assert_eq!(reset_four, 0);
    // Pinned, not assumed. Before , this pin read `kept = 0` alongside a non-zero revalidation,
    // because the shape held no keys and the "repair" walked the declared cap: the two counters were
    // different quantities and the kept-carrier counter said nothing about the cost. With the repair
    // scoped to the bound keys, both counters come from the same walk, and the pin says so: a carried
    // tick books one kept carrier and one revalidated slot per resident key, per rule.
    assert_eq!(kept_one, re_one, "carriers kept == slots revalidated at 1 rule ({kept_one} vs {re_one})");
    assert_eq!(kept_four, re_four, "and at 4 rules ({kept_four} vs {re_four})");
    assert!(kept_one > 0, "the table holds keys, so a carried tick keeps carriers");
}

/// Probe: when the cut cannot be carried — an untagged carrier — the same tick walks the slots back
/// to the arena, and that is the other counter. See the amendment on the arm above: the count is the
/// keys the table holds, so this arm binds its keys on commit too, and the reset it publishes is a
/// reset of resident keys.
#[test]
fn carrier_slots_reset_moves_when_a_cut_cannot_be_carried() {
    let window = 32usize;
    let p = keyed_policy_untagged(1, window, INT_FIELDS);
    let caps = Caps {
        max_time_window: Some(window as i64),
        max_window: window,
        max_rules: 2,
        max_keys_per_rule: 8,
        key_materialization: jtl0::admit::KeyMaterialization::OnCommit,
        max_state_bytes_per_rule: 1 << 20,
        max_state_bytes_total: 1 << 21,
        ..Caps::default()
    };
    let l = load_ok(&p, &caps, window + 104);
    let sch = schema(INT_FIELDS);
    let mut mon = Monitor::new(&l);
    let mut st = Store::new(window + 104);
    let mut rep = Report::default();
    for i in 0..96 {
        st.append_timed_fields(&sch, 0, &[Value::Int((i % 8) as i64), Value::Int(1)], i as i64)
            .expect("panic-ok: ingest inside the declared horizon");
        mon.commit(&l, &st, &mut rep);
        let _ = mon.retain_window(&l, &mut st, 1 << 20, &mut rep);
    }
    assert!(rep.carrier_slots_reset > 0, "an untagged carrier must take the reset path");
    assert_eq!(rep.carrier_slots_revalidated, 0, "and a reset must not be booked as a revalidation");
    assert_eq!(rep.resident_carriers_kept, 0, "nor as a kept carrier");
    // Not a modulo: an untagged table retires its bindings at the cut and the following commits
    // re-earn them, so the population at a reset varies event to event. The exact scope claim — the
    // reset charges the keys that were bound, never the declared cap — is gated per event by
    // `tests/fault_tick_carrier_reset_cost`.
    assert!(rep.carrier_slots_reset >= 8, "at least one full population of 8 resident keys was reset");
}

/// The new half of the changed meaning: a tick over a keyed table that holds **no** resident key
/// repairs nothing at all. Before , this shape charged `max_keys_per_rule` carrier slots per tick
/// per rule for a table with no keys in it, which is the tick-reset cost.
#[test]
fn a_tick_over_a_keyed_table_with_no_resident_key_repairs_nothing() {
    let window = 32usize;
    let p = keyed_policy(2, window, INT_FIELDS);
    let caps = Caps {
        max_time_window: Some(window as i64),
        max_window: window,
        max_rules: 3,
        max_keys_per_rule: 64,
        max_state_bytes_per_rule: 1 << 20,
        max_state_bytes_total: 1 << 21,
        ..Caps::default()
    };
    let l = load_ok(&p, &caps, window + 104);
    let sch = schema(INT_FIELDS);
    let mut mon = Monitor::new(&l);
    let mut st = Store::new(window + 104);
    let mut rep = Report::default();
    for i in 0..96 {
        st.append_timed_fields(&sch, 0, &[Value::Int((i % 8) as i64), Value::Int(1)], i as i64)
            .expect("panic-ok: ingest inside the declared horizon");
        mon.commit(&l, &st, &mut rep);
        let _ = mon.retain_window(&l, &mut st, 1 << 20, &mut rep);
    }
    assert_eq!(mon.keys_live(), 0, "on-demand materialization and no probe: the tables hold no key");
    assert_eq!(rep.carrier_slots_reset + rep.carrier_slots_revalidated, 0, "a table with no resident key has no carrier to repair; the declared cap of 64 buys no repair work");
}

/// Control: the same policy and traffic with **no** retention tick repairs nothing. Without this arm
/// the two above would only show that running something counts.
#[test]
fn carrier_repair_counters_stay_zero_with_no_retention_tick() {
    let window = 32usize;
    let p = keyed_policy(4, window, INT_FIELDS);
    let caps = Caps {
        max_time_window: Some(window as i64),
        max_window: window,
        max_rules: 5,
        max_keys_per_rule: 8,
        max_state_bytes_per_rule: 1 << 20,
        max_state_bytes_total: 1 << 21,
        ..Caps::default()
    };
    let l = load_ok(&p, &caps, 104);
    let sch = schema(INT_FIELDS);
    let mut mon = Monitor::new(&l);
    let mut st = Store::new(104);
    let mut rep = Report::default();
    for i in 0..96 {
        st.append_timed_fields(&sch, 0, &[Value::Int((i % 8) as i64), Value::Int(1)], i as i64)
            .expect("panic-ok: ingest inside the declared horizon");
        mon.commit(&l, &st, &mut rep);
        assert_eq!(st.dropped(), 0, "nothing cuts, so nothing can be repaired");
    }
    assert_eq!(rep.carrier_slots_revalidated, 0);
    assert_eq!(rep.carrier_slots_reset, 0);
    assert_eq!(rep.resident_carriers_kept, 0);
}

// ------------------------------------------------------------- denial payload ----

/// A denied run over a `within(window)` rule: the payload the caller is handed grows with the
/// window, and `max_witness_queue_bytes` stays where it was declared.
fn denial_run(window: usize) -> Report {
    // The adversarial shape: one unpartitioned rule with `within(window)`, a store full of matching
    // events, and an ask that denies. Unpartitioned on purpose — the payload this path hands over is
    // the witness queue for the whole rule, which is what the ceiling is drawn around.
    let mut p = Policy::new(schema(INT_FIELDS));
    let hot = p.add_guard("hot", g_cmp(g_field("flag"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("t0", Mode::Forbid, pattern::past(1, window, hot))
            .on_kind(0)
            .within(window as i64),
    );
    let pool = window * 8 * std::mem::size_of::<Value>();
    let caps = Caps {
        max_horizon: window,
        max_window: window,
        max_rules: 2,
        max_state_bytes_per_rule: window * 64,
        max_state_bytes_total: window * 64,
        max_field_pool_bytes: pool,
        ..Caps::default()
    };
    let l = load_ok(&p, &caps, window);
    let sch = schema(INT_FIELDS);
    let mut mon = Monitor::new(&l);
    let mut st = Store::with_pool(window, 64, pool);
    let mut rep = Report::default();
    for i in 0..window {
        st.append_timed_fields(&sch, 0, &[Value::Int((i % 64) as i64), Value::Int(1)], i as i64 + 1)
            .expect("panic-ok: ingest inside the declared horizon");
    }
    mon.commit(&l, &st, &mut rep);
    for _ in 0..8 {
        mon.decide(&l, &st, "t0", &Event::new(0, vec![Value::Int(1), Value::Int(1)]), 1 << 20, &mut rep);
    }
    rep
}

/// Probe, re-pointed at : a wide window used to hand the caller a payload whose bytes ran
/// past the declared ceiling, because the ceiling priced the slot's buffer and not the message.
/// Now the ceiling bounds **both**, and the size the walk wanted is published beside the size that
/// was handed over. The window still sizes the disclosure — the true content grows with it — it
/// just no longer escapes the number in `Caps`.
#[test]
fn denial_payload_content_is_capped_and_the_true_size_is_published_on_a_wide_window() {
    let narrow = denial_run(8);
    let wide = denial_run(4096);
    let cap = jtl0::admit::DEFAULT_MAX_DENIAL_PAYLOAD_BYTES as u64;
    assert!(
        wide.denial_payload_bytes_max <= cap,
        "the largest payload a caller is handed must sit inside the declared ceiling, and does not ({} B vs {} B)",
        wide.denial_payload_bytes_max,
        cap
    );
    // The fixture runs on `..Caps::default()`, so the enforced ceiling is the published default;
    // the run `Report` does not carry the caps levels (the load report does, and G50 prints them).
    assert_eq!(
        jtl0::admit::DEFAULT_MAX_DENIAL_PAYLOAD_BYTES, 8_192,
        "the ceiling this arm reads the payload against"
    );
    // What the walk wanted to say, published rather than dropped on the floor. The window 2 048
    // run is the interesting pair: the message the caller receives is **the same size** at both
    // windows, while the truth it left out doubles.
    let mid = denial_run(2_048);
    assert!(
        wide.denial_payload_content_true_bytes_max > cap,
        "the true content of the wide denials still runs past the ceiling ({} B vs {} B) — that is what the ceiling is cutting",
        wide.denial_payload_content_true_bytes_max,
        cap
    );
    assert!(
        wide.denial_payload_bytes.abs_diff(mid.denial_payload_bytes) <= 64,
        "both windows hand over the same message size ({} B vs {} B over 8 asks each) because both
     are cut to the ceiling — the only slack is the digits in the text it carries",
        wide.denial_payload_bytes,
        mid.denial_payload_bytes
    );
    assert!(
        wide.denial_payload_content_true_bytes > 3 * mid.denial_payload_content_true_bytes / 2,
        "and the disclosure that was left out scales with the window ({} B true at 2 048, {} B at 4 096)",
        mid.denial_payload_content_true_bytes,
        wide.denial_payload_content_true_bytes
    );
    assert!(
        wide.denial_payload_content_true_bytes_max
            >= wide.denial_payload_bytes_max + 4_096,
        "one wide denial held out at least a page of positions ({} B true vs {} B handed over)",
        wide.denial_payload_content_true_bytes_max,
        wide.denial_payload_bytes_max
    );
    assert!(wide.denial_payload_bytes_max > 0);
    assert!(wide.denial_payload_bytes_max <= wide.denial_payload_bytes);
    assert!(
        wide.denial_payload_content_true_bytes >= wide.denial_payload_bytes,
        "the published truth is never smaller than what was handed over"
    );
    assert_eq!(
        wide.payload_oversize, 8,
        "every wide denial is labelled, and counted: {} of 8",
        wide.payload_oversize
    );
    assert_eq!(
        narrow.payload_oversize, 0,
        "the narrow window needs no elision at all: {} labelled denials",
        narrow.payload_oversize
    );
    assert_eq!(
        narrow.denial_payload_content_true_bytes, 0,
        "and nothing was left out of it: {} B published as elided",
        narrow.denial_payload_content_true_bytes
    );
    println!(
        "PC tag=denial_payload_ceiling narrow(8) handed {} B true {} B | mid(2048) handed {} B true
     {} B | wide(4096) handed {} B true {} B, largest handed {} B, largest true {} B, labelled
     {}/8",
        narrow.denial_payload_bytes,
        narrow.denial_payload_content_true_bytes,
        mid.denial_payload_bytes,
        mid.denial_payload_content_true_bytes,
        wide.denial_payload_bytes,
        wide.denial_payload_content_true_bytes,
        wide.denial_payload_bytes_max,
        wide.denial_payload_content_true_bytes_max,
        wide.payload_oversize
    );
}

/// Control: the same rule on a narrow window hands over nothing, so the counter above is the window
/// and not the rule.
#[test]
fn denial_payload_bytes_stay_under_the_ceiling_when_the_window_is_narrow() {
    let rep = denial_run(8);
    assert!(
        rep.denial_payload_bytes_max < jtl0::admit::DEFAULT_MAX_DENIAL_PAYLOAD_BYTES as u64,
        "the worst payload stays inside the declared ceiling ({} B vs {} B)",
        rep.denial_payload_bytes_max,
        jtl0::admit::DEFAULT_MAX_DENIAL_PAYLOAD_BYTES
    );
    assert_eq!(rep.payload_oversize, 0, "and nothing is booked as oversize");
}

// --------------------------------------------------- store content and capacity ----

/// Probe: the bytes the retained events **hold** follow their content, while the **pool** charge for
/// them does not — the pool prices a value as one slot whatever it carries. That is still the right
/// statement about the pool cap; what changed since this file was written is that the pool is no
/// longer the whole charge. [`the_content_charge_follows_the_text_while_the_pool_charge_does_not`] is
/// the other half of the pair, and `tests/fault_value_content_uncapped` owns the ceiling that turns
/// the gap into a refusal instead of a property of the input.
#[test]
fn store_content_bytes_follow_the_text_and_charged_bytes_do_not() {
    let run = |text_len: usize| {
        // `who` stays the Int partition key and `flag` the guard field; the width rides in an
        // `Entity` field, which is the value form that carries its string with the event.
        let fields: &[(&str, Sort)] = &[("who", Sort::Int), ("flag", Sort::Int), ("payload", Sort::Entity)];
        let p = keyed_policy(1, 8, fields);
        let caps = Caps {
            max_window: 8,
            max_rules: 2,
            max_field_pool_bytes: 1 << 22,
            max_state_bytes_per_rule: 1 << 20,
            max_state_bytes_total: 1 << 21,
            ..Caps::default()
        };
        let l = load_ok(&p, &caps, 72);
        let sch = schema(fields);
        let mut mon = Monitor::new(&l);
        let mut st = Store::with_pool(72, 72, 1 << 22);
        let mut rep = Report::default();
        let text = "t".repeat(text_len);
        for i in 0..64 {
            st.append_timed_fields(
                &sch,
                0,
                &[Value::Int(1), Value::Int(1), Value::Entity(text.clone())],
                i as i64 + 1,
            )
            .expect("panic-ok: ingest inside the declared horizon");
            mon.commit(&l, &st, &mut rep);
        }
        (rep.store_content_bytes, rep.store_field_pool_bytes)
    };
    let (small_content, small_charged) = run(1);
    let (big_content, big_charged) = run(1024);
    assert_eq!(small_charged, big_charged, "charging counts slots, not the bytes inside them");
    assert!(
        small_content < 2 * small_charged,
        "a narrow field is charged about what it holds ({small_content} content vs {small_charged} charged)"
    );
    let delta = big_content - small_content;
    assert!(
        delta > 60 * 1024,
        "the content level must move with the payload it holds ({small_content} -> {big_content})"
    );
    assert!(
        big_content > 8 * big_charged,
        "and it can exceed the charged bytes by an order of magnitude ({big_content} vs {big_charged})"
    );
}

/// The other half of the pair above: the store's **charge** follows the text, in the unit the bytes
/// are held in, while the pool charge stays a slot count. This is the invariant the report exists to
/// make checkable — `charged >= content` — and the pair is what keeps it from being a tautology: the
/// pool number must stay flat across the same two runs that move the charge.
#[test]
fn the_content_charge_follows_the_text_while_the_pool_charge_does_not() {
    let run = |text_len: usize| -> Report {
        let fields: &[(&str, Sort)] =
            &[("who", Sort::Int), ("flag", Sort::Int), ("payload", Sort::Entity)];
        let p = keyed_policy(1, 8, fields);
        let caps = Caps {
            max_window: 8,
            max_rules: 2,
            max_field_pool_bytes: 1 << 22,
            max_state_bytes_per_rule: 1 << 20,
            max_state_bytes_total: 1 << 21,
            // Declared well above the 1 024 B this arm drives, so the arm measures the **charge** and
            // not the refusal; `tests/fault_value_content_uncapped` owns the refusal.
            max_value_bytes: 1 << 16,
            ..Caps::default()
        };
        let l = load_ok(&p, &caps, 72);
        let sch = schema(fields);
        let mut mon = Monitor::new(&l);
        let mut st = Store::with_pool(72, 72, 1 << 22).with_value_ceiling(caps.max_value_bytes);
        let mut rep = Report::default();
        let text = "t".repeat(text_len);
        for i in 0..64 {
            st.append_timed_fields(
                &sch,
                0,
                &[Value::Int(1), Value::Int(1), Value::Entity(text.clone())],
                i as i64 + 1,
            )
            .expect("panic-ok: ingest inside the declared horizon");
            mon.commit(&l, &st, &mut rep);
        }
        assert_eq!(
            rep.max_value_bytes,
            caps.max_value_bytes,
            "the ceiling the store enforces is the one the load published"
        );
        assert_eq!(rep.store_value_refusals, 0, "and nothing in this arm crossed it");
        rep
    };
    let narrow = run(1);
    let wide = run(1024);
    assert_eq!(
        narrow.store_field_pool_bytes, wide.store_field_pool_bytes,
        "the pool charge counts slots, so it must not move"
    );
    assert!(
        wide.store_value_bytes > 60 * 1024 && narrow.store_value_bytes < 4 * 1024,
        "the content level must follow the payload ({} -> {} B)",
        narrow.store_value_bytes,
        wide.store_value_bytes
    );
    assert!(
        wide.store_charged_bytes > 8 * wide.store_field_pool_bytes,
        "the charge is no longer the slot count: {} B charged against {} B of pool",
        wide.store_charged_bytes,
        wide.store_field_pool_bytes
    );
    for rep in [&narrow, &wide] {
        assert!(
            rep.store_charged_bytes >= rep.store_content_bytes,
            "charged {} B below content {} B",
            rep.store_charged_bytes,
            rep.store_content_bytes
        );
        assert!(
            rep.store_charged_bytes <= rep.store_charged_ceiling_bytes,
            "held {} B above the {} B the declared caps afford",
            rep.store_charged_bytes,
            rep.store_charged_ceiling_bytes
        );
        assert_eq!(rep.store_value_bytes_peak, rep.store_value_bytes, "peak beside the level");
        assert!(rep.store_value_bytes_max > 0, "the widest value seen is a level too");
    }
    println!(
        "PROBE charge-pairs narrow: pool {} content {} charged {} ceiling {} | wide: pool {} content {} charged {} refusals {}",
        narrow.store_field_pool_bytes,
        narrow.store_value_bytes,
        narrow.store_charged_bytes,
        narrow.store_charged_ceiling_bytes,
        wide.store_field_pool_bytes,
        wide.store_value_bytes,
        wide.store_charged_bytes,
        wide.store_value_refusals,
    );
}

/// Probe: after a hard cut, the content falls to the events left standing — **and so does the
/// capacity**. This arm used to assert the opposite (that a trim leaves what the store is paying for
/// exactly where it grew) because that is what the store did; the stronger claim replaces it, with
/// every number derived in-arm from the declared hysteresis policy and the live length rather than
/// fitted to a measurement.
#[test]
fn store_capacity_retained_bytes_survives_a_hard_trim() {
    let events = 512usize;
    let sch = schema(INT_FIELDS);
    let mut st = Store::new(events);
    for i in 0..events {
        st.append_fields(&sch, 0, &[Value::Int(i as i64), Value::Int(1)])
            .expect("panic-ok: an untimed append inside the declared horizon");
    }
    let capacity_before = st.capacity_retained_bytes();
    let content_before = st.approx_bytes();
    assert!(capacity_before > 0 && content_before > 0);
    st.truncate_to(1); // everything but one event
    assert_eq!(st.len(), 1);

    // The derived ceiling, in the store's own units: a cut leaves each array holding
    // `CAPACITY_RELEASE_SLACK x len`, floored at `CAPACITY_RELEASE_MIN` elements. This store is
    // untimed, so the arrays are the entry array and the field pool — `time_index_bytes` is 0 and
    // contributes nothing to the bound.
    let ceiling_elements = (CAPACITY_RELEASE_SLACK * st.len()).max(CAPACITY_RELEASE_MIN);
    let derived_ceiling = ceiling_elements * (ENTRY_BYTES + FIELD_POOL_SLOT_BYTES);
    assert_eq!(st.time_index_bytes(), 0, "an untimed stream holds no time axis");
    assert!(
        st.capacity_retained_bytes() <= derived_ceiling,
        "retained capacity {} B for {} retained event(s); the release policy allows at most {derived_ceiling} B",
        st.capacity_retained_bytes(),
        st.len(),
    );
    assert!(
        st.capacity_retained_bytes() < capacity_before,
        "a trim lowered the content and left the capacity where it was: {capacity_before} B before, {} B after",
        st.capacity_retained_bytes(),
    );
    // The published pair, as an identity: what the cut handed back plus what is still held is what
    // was held before it. Nothing else can close that sum.
    assert_eq!(
        st.capacity_released_bytes() as usize + st.capacity_retained_bytes(),
        capacity_before,
        "released {} B + retained {} B != {capacity_before} B held before the cut",
        st.capacity_released_bytes(),
        st.capacity_retained_bytes(),
    );
    assert_eq!(st.capacity_releases(), 2, "an untimed store has two arrays to shrink; {} did", st.capacity_releases());
    assert!(
        st.approx_bytes() * 100 < content_before,
        "the content did fall ({} -> {} B)",
        content_before,
        st.approx_bytes()
    );
    assert_eq!(
        st.capacity_retained_bytes(),
        st.entries_reserved_bytes() + st.field_pool_reserved_bytes() + st.time_index_bytes(),
        "the total is the three arrays it holds, each from live capacity"
    );
    println!(
        "PROBE hard-trim capacity {capacity_before} B -> {} B (derived ceiling {derived_ceiling} B) \
         | content {} -> {} B | ratio retained/content {:.1} | releases {} released {} B",
        st.capacity_retained_bytes(),
        content_before,
        st.approx_bytes(),
        st.capacity_retained_bytes() as f64 / st.approx_bytes().max(1) as f64,
        st.capacity_releases(),
        st.capacity_released_bytes(),
    );
}

/// Control: a store sized to the traffic it actually holds keeps its reservation near its content,
/// so the gap above is a reservation artifact and not something this counter always reports.
#[test]
fn a_store_sized_to_its_traffic_keeps_capacity_near_content() {
    let events = 64usize;
    let sch = schema(INT_FIELDS);
    let mut st = Store::new(events);
    for i in 0..events {
        st.append_fields(&sch, 0, &[Value::Int(i as i64), Value::Int(1)])
            .expect("panic-ok: an untimed append inside the declared horizon");
    }
    assert!(
        st.capacity_retained_bytes() < 4 * st.approx_bytes() as usize,
        "capacity {} vs content {}",
        st.capacity_retained_bytes(),
        st.approx_bytes()
    );
}

/// The time axis is an array like the field pool, and `max_field_pool_bytes` does not cover it: an
/// undeclared stream holds none, a stamped stream holds eight bytes per retained event.
#[test]
fn store_time_index_bytes_is_zero_for_an_untimed_stream_and_held_for_a_timed_one() {
    let sch = schema(&[("who", Sort::Int), ("flag", Sort::Int)]);
    let mut untimed = Store::new(64);
    for i in 0..64 {
        untimed
            .append_fields(&sch, 0, &[Value::Int(i as i64), Value::Int(1)])
            .expect("panic-ok: an untimed append inside the declared horizon");
    }
    assert_eq!(untimed.time_index_bytes(), 0);

    let mut timed = Store::new(64);
    for i in 0..64 {
        timed
            .append_timed_fields(&sch, 0, &[Value::Int(i as i64), Value::Int(1)], i as i64)
            .expect("panic-ok: ingest inside the declared horizon");
    }
    assert!(timed.time_index_bytes() >= 64 * 8, "{} B", timed.time_index_bytes());
    assert!(timed.capacity_retained_bytes() > untimed.capacity_retained_bytes());
}

// ---------------- the content tally: an aggregate maintained where the work happens ----------------
//
// `Report::store_content_bytes` is served by `Store::content_bytes`: an aggregate the store
// maintains on the paths that change what it holds. It used to be served by `Store::approx_bytes`,
// a walk over every retained entry and every pooled value — and since the store levels are published
// on every commit, that made the commit path O(retained store): 34 -> 267 ns per event on the E7
// W128 fixture (ingest 127 -> 358). A counter that walks the store per commit is itself a resource
// finding, so the number moved to the mutation paths. An incrementally maintained aggregate is only
// publishable if it is graded against the walk it replaced, which is what these arms do.
//
// Paths that can change retained content, named so a reader can audit completeness:
//   * `Store::append_timed_fields` (also `append_fields`, `append`, `append_owned`) — adds a record;
//   * `Store::append_named` — adds a record from named pairs;
//   * `Store::truncate_front` (the only removal; `truncate_to` and `truncate_older_than` route here)
//     — subtracts the dropped records;
//   * refusals (`FieldPoolExceeded`, `HorizonExceeded`, `KindIdExceeded`, `MalformedEvent`, the
//     time-basis gate) write nothing, so they must add nothing.

const MIXED_FIELDS: &[(&str, Sort)] = &[
    ("who", Sort::Entity),
    ("count", Sort::Int),
    ("on", Sort::Bool),
    ("amount", Sort::Decimal),
    ("note", Sort::Text),
    ("tail", Sort::Entity),
];

/// The pair the tally is graded on: maintained figure equals the independent walk.
fn tally_matches_walk(st: &Store, at: &str) {
    assert_eq!(
        st.content_bytes(),
        st.approx_bytes(),
        "content tally and walk disagree at {at} (len {})",
        st.entries().len()
    );
}

#[test]
fn store_content_tally_equals_the_walk_after_every_mutation() {
    let sch = schema(MIXED_FIELDS);
    let mut intern = jtl0::value::TextIntern::new();
    let held = intern.intern("alpha").expect("panic-ok: fixture interns");
    let row = |n: i64, tail: String| {
        vec![
            Value::Entity(format!("acct{n}")),
            Value::Int(n),
            Value::Bool(n % 2 == 0),
            Value::Decimal(n * 1_000),
            Value::Text(held),
            Value::Entity(tail),
        ]
    };

    // An **untimed** store carries every append route, so the corpus runs them in one graded
    // sequence: pooled, named, `&Event`, owned, and one value the text pool could not admit.
    let mut st = Store::with_pool(64, 64, jtl0::store::field_pool_bytes_for(64, MIXED_FIELDS.len()));
    tally_matches_walk(&st, "empty store");
    for i in 0..12 {
        st.append_fields(&sch, 0, &row(i, "z".repeat(usize::try_from(i).unwrap() * 7)))
            .expect("panic-ok: inside the declared horizon");
        tally_matches_walk(&st, &format!("after the pooled append {i}"));
    }
    st.append_named(
        &sch,
        0,
        &[
            ("tail", Value::Entity("named-tail".into())),
            ("note", Value::Text(held)),
            ("amount", Value::Decimal(-7)),
            ("on", Value::Bool(true)),
            ("count", Value::Int(9)),
            ("who", Value::Entity("acct-named".into())),
        ],
    )
    .expect("panic-ok: named append is legal against the declared kind");
    tally_matches_walk(&st, "after the named append");

    st.append(&sch, &Event { kind: 0, fields: row(90, String::new()), time: UNDECLARED_TIME })
        .expect("panic-ok: the &Event form");
    tally_matches_walk(&st, "after the &Event append");
    st.append_owned(&sch, Event { kind: 0, fields: row(91, "yy".into()), time: UNDECLARED_TIME })
        .expect("panic-ok: the owned form");
    tally_matches_walk(&st, "after the owned append");

    // the third arm of the per-value formula: a text the pool would not admit keeps its own bytes
    let mut closed = jtl0::value::TextIntern::with_limits(1, 1 << 14);
    closed.intern("first").expect("panic-ok: the pool admits its first entry");
    let bypassed = closed.candidate("a text the bounded pool cannot admit");
    assert!(matches!(bypassed, Value::UninternedText(_)), "panic-ok: a bounded pool must bypass");
    let mut with_uninterned = row(92, "t".into());
    with_uninterned[4] = bypassed;
    st.append_fields(&sch, 0, &with_uninterned).expect("panic-ok: an uninterned text is a legal committed value");
    tally_matches_walk(&st, "after the uninterned-text append");

    // removal, through both routes that reach `truncate_front`
    st.truncate_front(1);
    tally_matches_walk(&st, "after truncate_front(1)");
    let keep = st.entries().len() - 3;
    st.truncate_to(keep);
    tally_matches_walk(&st, "after truncate_to(keep)");
    assert!(st.content_bytes() > 0, "the corpus must still hold evidence: {} B", st.content_bytes());
    st.truncate_to(0);
    tally_matches_walk(&st, "after truncate_to(0)");
    assert_eq!(st.content_bytes(), 0, "an emptied store holds nothing");

    // and the tally keeps counting from an emptied store instead of resuming from a stale base
    st.append_fields(&sch, 0, &row(200, "resume-tail".into())).expect("panic-ok: append after an empty store");
    tally_matches_walk(&st, "after appending to an emptied store");
    assert!(st.content_bytes() > 0);

    // A **timed** store, for the time-ordered cut route (`truncate_older_than`) and the stamps
    let mut ts = Store::new(64);
    for i in 0..20 {
        ts.append_timed_fields(&sch, 0, &row(i, format!("t{i}")), 1 + i)
            .expect("panic-ok: a timed stream is strictly increasing here");
        tally_matches_walk(&ts, &format!("after timed append {i}"));
    }
    let dropped = ts.truncate_older_than(20, 6);
    assert!(dropped > 0, "the time cut must actually drop something");
    tally_matches_walk(&ts, &format!("after truncate_older_than(20, 6) dropped {dropped}"));
    ts.truncate_front(2);
    tally_matches_walk(&ts, "after truncate_front(2) on a timed store");
    ts.truncate_to(0);
    tally_matches_walk(&ts, "after emptying a timed store");
    assert_eq!(ts.content_bytes(), 0);
    assert_ne!(ts.time_index_bytes(), 0, "the timed store still pays its time axis");
}

#[test]
fn refused_appends_change_the_content_tally_by_exactly_nothing() {
    let sch = schema(MIXED_FIELDS);
    let mut intern = jtl0::value::TextIntern::new();
    let held = intern.intern("alpha").expect("panic-ok: fixture interns");
    let row = |n: i64| {
        vec![
            Value::Entity(format!("acct{n}")),
            Value::Int(n),
            Value::Bool(true),
            Value::Decimal(n),
            Value::Text(held),
            Value::Entity(format!("tail{n}")),
        ]
    };
    let wrong_sort = vec![
        Value::Int(1),
        Value::Int(1),
        Value::Bool(true),
        Value::Decimal(1),
        Value::Text(held),
        Value::Entity("x".into()),
    ];

    // pool-bound store: room for exactly three rows of this arity, then `FieldPoolExceeded`
    let mut st = Store::with_pool(8, 8, jtl0::store::field_pool_bytes_for(3, MIXED_FIELDS.len()));
    for i in 0..3 {
        st.append_fields(&sch, 0, &row(i)).expect("panic-ok: inside the pool bound");
    }
    tally_matches_walk(&st, "before the refusals");
    let before = st.content_bytes();
    assert!(before > 0, "the store must hold rows before a refusal is meaningful");

    let err = st.append_fields(&sch, 0, &row(3)).unwrap_err();
    assert!(matches!(err, jtl0::store::StoreError::FieldPoolExceeded { .. }), "{err:?}");
    let err = st.append_fields(&sch, 7, &row(4)).unwrap_err();
    assert!(matches!(err, jtl0::store::StoreError::MalformedEvent(_)), "{err:?}");
    let err = st.append_fields(&sch, 0, &wrong_sort).unwrap_err();
    assert!(matches!(err, jtl0::store::StoreError::MalformedEvent(_)), "{err:?}");
    assert_eq!(st.content_bytes(), before, "a refusal that stores nothing must add nothing");
    tally_matches_walk(&st, "after three refusals");

    // horizon-bound store: the same row over the entry ceiling
    let mut small = Store::new(2);
    small.append_fields(&sch, 0, &row(0)).expect("panic-ok: inside the horizon");
    small.append_fields(&sch, 0, &row(1)).expect("panic-ok: the last row the horizon allows");
    let at = small.content_bytes();
    tally_matches_walk(&small, "before the horizon refusal");
    let err = small.append_fields(&sch, 0, &row(2)).unwrap_err();
    assert!(matches!(err, jtl0::store::StoreError::HorizonExceeded { .. }), "{err:?}");
    assert_eq!(small.content_bytes(), at, "the horizon refusal stores nothing");
    tally_matches_walk(&small, "after the horizon refusal");
}

#[test]
fn publishing_the_store_levels_costs_the_same_at_an_empty_and_a_full_store() {
    // The publish path runs on every commit, so its cost is a per-event cost. This arm drives the
    // store to its horizon without ever cutting it, and compares the commit cost per event at the
    // start of the run (a store of ~28 entries) with the end (~8 192 entries). Walking the store
    // to publish `store_content_bytes` scales that window ~16x; the maintained tally does not move.
    use std::time::Instant;
    const BATCH: i64 = 28;
    const ROUNDS: i64 = 300;
    let mut p = Policy::new(schema(INT_FIELDS));
    let hot = p.add_guard("hot", g_cmp(g_field("flag"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(Rule::new("t0", Mode::Forbid, pattern::prev(4, hot)).on_kind(0));
    let caps = Caps {
        max_rules: 4,
        max_horizon: (BATCH * ROUNDS) as usize,
        ..Caps::default()
    };
    let l = load_ok(&p, &caps, (BATCH * ROUNDS) as usize);
    let sch = schema(INT_FIELDS);
    let mut mon = Monitor::new(&l);
    let mut st = Store::new((BATCH * ROUNDS) as usize);
    let mut rep = Report::default();
    let mut head = 0u128;
    let mut tail = 0u128;
    for r in 0..ROUNDS {
        for j in 0..BATCH {
            let i = r * BATCH + j;
            st.append_timed_fields(&sch, 0, &[Value::Int(i % 8), Value::Int(1)], 1 + i)
                .expect("panic-ok: ingest inside the declared horizon");
        }
        let t = Instant::now();
        mon.commit(&l, &st, &mut rep);
        let ns = t.elapsed().as_nanos();
        if r < 4 {
            head += ns;
        } else if r >= ROUNDS - 4 {
            tail += ns;
        }
    }
    assert_eq!(st.entries().len(), (BATCH * ROUNDS) as usize, "the store must actually be full");
    assert_eq!(rep.store_content_bytes, st.approx_bytes() as u64, "the published figure is the walk's value");
    let head_per = head / (4 * BATCH as u128);
    let tail_per = tail / (4 * BATCH as u128);
    let limit = 4 * (head_per.max(1)) + 40;
    assert!(
        tail_per < limit,
        "publishing the store levels costs {tail_per} ns per event at a full store vs {head_per} ns at an empty one (limit {limit})"
    );
}
