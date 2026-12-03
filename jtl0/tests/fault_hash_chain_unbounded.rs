// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Gate: the probe keys of the open-addressed indexes are **keyed**, the chain they build is a
//! published **level**, and a chain past `Caps::max_probe_chain` is **refused at the bind funnel**
//! instead of paid for by every later lookup.
//!
//! **The defect this owns.** Three indexes — the key-slot index, the flat route index, and the
//! schema's kind-name index — are open-addressed with linear probing, and all three hashed their
//! input with an unkeyed, public FNV-1a. Two consequences, both reachable from input the threat
//! model already lists as hostile (policy text and the event stream):
//!
//! * the hash was **computable** by anyone with the source, so a caller who can choose key
//!   coordinates or kind names can choose which bucket they land in, and therefore choose the length
//!   of the probe chain every later lookup in that bucket pays. Measured in
//!   `tests/published_cost_counters.rs`, 256 keys aimed at one bucket of a 1 024-slot index build a
//!   chain of **256** against **10** for the same number of unaimed keys — a 25x cost the lookup
//!   *count* could not see;
//! * the chain itself was **not a bounded quantity**. `Caps::max_keys_per_rule` bounds the entries,
//!   `slot_index_slots` bounds the array, and nothing bounded the run of occupied cells in between.
//!   `Report::{slot_index_probe_len_max, route_probe_len_max}` counted the longest chain a **walk**
//!   happened to take; there was no number for the chain that *exists*.
//!
//! Three claims, each with arms that can fail:
//!
//! 1. **the seed is one number per policy, published, with its status disclosed.**
//!    `Caps::hash_seed` (default `None` = `value::DEFAULT_HASH_SEED`, a public constant) keys every
//!    probe key in the run — the three table indexes and the schema's kind-name index.
//!    `Report::{hash_seed, hash_seed_is_default}` publish which seed is live and whether it is the
//!    public one. **At the default the keyed hashing is not protection** — the seed is in the source,
//!    and the disclosure says so in the same line as the remedy (`Caps::hash_seed`); what carries the
//!    load at the default is claim 3. A schema built with a different seed than the load declares is
//!    refused (`RefusalKind::SchemaSeedMismatch`), because a half-keyed policy publishes one seed
//!    while two indexes use two.
//! 2. **the seed is not identity.** A schema with a different seed is the same policy
//!    (`Schema::PartialEq` compares declared content), and no verdict changes across a seed.
//! 3. **the chain is a level and a ceiling.** `Report::probe_chain_max` /
//!    `kind_probe_chain_max` are maintained where an insert already walks (never reconstructed by a
//!    later walk), and `Caps::max_probe_chain` refuses a bind that would extend a chain past the
//!    declared number — through the same sticky over-cap refusal the key-count and key-content
//!    ceilings give, so no allow<->deny flip is reachable across it.
//!
//! Three mutation controls:
//!
//! * `fault-unkeyed-probe-hash` — every hash site uses the public default seed whatever
//!   `Caps::hash_seed` declared. Red on the arm that measures a corpus crafted at the public seed
//!   under supplied entropy: the corpus lands, because the published seed is a lie.
//! * `fault-probe-chain-unmaintained` — inserts stop folding their probe length into the level. Red
//!   on the differential arm that compares the published level with an independent walk, and on the
//!   crafted arm, whose level stays flat while the chains grow.
//! * `fault-probe-chain-unbound` — the ceiling stops being enforced at bind. Red on the refusal arm.
//!
//! Collision-search cost, recorded: the crafted corpus is generated in-gate by scanning candidate
//! integers and keeping those whose seeded **tuple** probe key lands in one home bucket
//! (`bucket_crafted_keys`). At 512 keys over a 1 024-slot index the scan tests **~530 000
//! candidates** (~1 030 candidates per key) and runs in **~10 ms**. Before the mixer it cost no
//! search at all — the probe key was affine in the value, so "stride the high word by the slot
//! count" was the whole attack, and that is what the earlier `published_cost_counters` fixture did
//! inline. The search is the price the keyed hash charges an attacker who has the source and no
//! operator entropy. It is still affordable, which is exactly why claim 3 refuses rather than the
//! hash being trusted to hold.
//!
//! Run: `cargo test --release --test fault_hash_chain_unbounded`
//! Red demos: `cargo test --release --features fault-unkeyed-probe-hash --test fault_hash_chain_unbounded`,
//! `... --features fault-probe-chain-unmaintained ...`, `... --features fault-probe-chain-unbound ...`.

use jtl0::admit::{load, Caps, LoadedPolicy, Mode, Policy, RefusalKind, Rule};
use jtl0::eval::{Monitor, UncertifiedWhy, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::partition::{route_tuple_hash, slot_index_slots};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::state::reserve_eager_key_table_bytes;
use jtl0::store::Store;
use jtl0::value::{kind_name_hash_with, DEFAULT_HASH_SEED, Event, Schema, Sort, Value};

/// Keys per run, and the chain ceiling the tight arms declare. 512 keys over the 1 024-slot index
/// `slot_index_slots(512)` reserves is load factor 1/2; 8 is a ceiling that a **spread** population
/// never reaches (measured longest run 10 — see the flat arm's note) and a **crafted** one reaches
/// on its first ten keys.
const KEYS: usize = 512;
const CHAIN_TIGHT: usize = 8;

/// A seed that is not the public constant. Any value works; this one is fixed so the arm is
/// reproducible, and nothing about it is secret — the point is only that it differs.
const OTHER_SEED: u64 = 0x5d7e_1f3c_0a9b_6e21;

fn schema(seed: u64) -> Schema {
    let mut s = Schema::with_hash_seed(seed);
    s.add_kind("ev", &[("k", Sort::Int), ("flag", Sort::Int)])
        .expect("panic-ok: fixture kinds are legal");
    s
}

fn policy(window: usize) -> Policy {
    let mut p = Policy::new(schema(DEFAULT_HASH_SEED));
    let hot = p.add_guard("hot", g_cmp(g_field("flag"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("hot_key", Mode::Forbid, pattern::past(1, window, hot))
            .on_kind(0)
            .partitioned(&["k"], &[]),
    );
    p
}

/// A policy whose schema carries `seed`, so `Caps::hash_seed` and the schema agree (the alternative
/// is the `SchemaSeedMismatch` refusal, which has its own arm).
fn policy_seeded(window: usize, seed: u64) -> Policy {
    let mut p = Policy::new(schema(seed));
    let hot = p.add_guard("hot", g_cmp(g_field("flag"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("hot_key", Mode::Forbid, pattern::past(1, window, hot))
            .on_kind(0)
            .partitioned(&["k"], &[]),
    );
    p
}

/// The posture: one keyed rule, both answer tiers disarmed (so an unbindable key reaches the over-cap
/// refusal), and the key-table ceiling sized from the loader's own eager arithmetic so the
/// coherence check at load has nothing to refuse.
fn caps(window: usize, key_cap: usize, chain: usize, seed: Option<u64>) -> Caps {
    Caps {
        max_window: window,
        max_rules: 1,
        max_keys_per_rule: key_cap,
        max_key_table_bytes: reserve_eager_key_table_bytes(key_cap, 2),
        max_key_state_bytes_per_rule: 0,
        max_fallback_scan_bytes_per_rule: 0,
        max_state_bytes_per_rule: 1 << 20,
        max_state_bytes_total: 1 << 22,
        max_probe_chain: chain,
        hash_seed: seed,
        ..Caps::default()
    }
}

fn ev(k: i64) -> Event {
    Event::new(0, vec![Value::Int(k), Value::Int(1)])
}

/// Keys aimed at one home bucket of a `slot_index_slots(key_cap)`-slot index, found by scanning
/// candidate integers and keeping those whose **tuple** probe key — the key the key-slot index
/// actually hashes, `route_tuple_hash([k, 1], seed)` — lands in bucket 7.
///
/// Cost, measured at this gate's shape (512 keys, 1 024 slots): **~530 000 candidate integers, ~10
/// ms** — about 1 030 candidates per key, which is the bucket count. Deterministic: fixed scan order
/// from 0 upward, no randomness and no clock, so the corpus is committed data in the only sense that
/// matters here — it is generated identically on every machine.
fn bucket_crafted_keys(n: usize, key_cap: usize, seed: u64) -> Vec<i64> {
    let mask = (slot_index_slots(key_cap) - 1) as u64;
    let home = 7u64;
    let mut out = Vec::with_capacity(n);
    let mut x = 0i64;
    while out.len() < n {
        // The rule here is `partitioned(&["k"], &[])`, so the key's coordinate tuple is
        // **one** value: the probe key the index hashes is `route_tuple_hash([k])`. A corpus aimed
        // at `[k, 1]` aims at a different key entirely and lands nowhere.
        let coords = [Value::Int(x)];
        if (route_tuple_hash(&coords, seed) as u64) & mask == home {
            out.push(x);
        }
        x += 1;
    }
    out
}

/// Keys that aim at nothing: consecutive values, so the placement is whatever the probe key gives.
fn spread_keys(n: usize) -> Vec<i64> {
    (0..n).map(|i| i as i64 + 4096).collect()
}

struct Run {
    rep: Report,
    keys_live: usize,
    /// One label per decide, in key order: the verdict plus, for an uncertainty, its `why`. This is
    /// the shape the "no flip across the ceiling" arms compare.
    verdicts: Vec<String>,
    /// The same answers rendered in full, so an arm can check what the refusal **says** — the count
    /// label alone cannot show that the reader is told which ceiling bound.
    rendered: Vec<String>,
    decide_ns: u128,
}

/// Feed `keys` as events, commit, then decide once per key. `seed` goes to both the schema and the
/// `Caps`, so the policy is one-seed by construction; `chain` is `Caps::max_probe_chain`.
fn run(window: usize, seed: u64, chain: usize, keys: &[i64]) -> Run {
    let caps = caps(window, KEYS, chain, Some(seed));
    let out = load(&policy_seeded(window, seed), &caps, KEYS + window + 8);
    assert!(out.accepted(), "panic-ok: gate fixture loads: {:?}", out.refusals);
    let l: LoadedPolicy = out.loaded;
    let sch = schema(seed);
    let mut st = Store::new(KEYS + window + 8);
    let mut mon = Monitor::new(&l);
    let mut rep = Report::new();
    for (i, k) in keys.iter().enumerate() {
        st.append(&sch, &ev(*k)).expect("panic-ok: fixture append");
        if i % 8 == 7 {
            mon.commit(&l, &st, &mut rep);
        }
    }
    mon.commit(&l, &st, &mut rep);
    let t0 = std::time::Instant::now();
    let mut verdicts = Vec::with_capacity(keys.len());
    let mut rendered = Vec::with_capacity(keys.len());
    for round in 0..8 {
        for k in keys {
            let v = mon.decide(&l, &st, "hot_key", &ev(*k), (KEYS + round), &mut rep);
            rendered.push(format!("{v}"));
            verdicts.push(match v {
                Verdict::Allow => "allow".to_string(),
                Verdict::Deny(_) => "deny".to_string(),
                Verdict::Uncertified(u) => format!("uncert:{:?}", u.why),
            });
        }
    }
    let decide_ns = t0.elapsed().as_nanos();
    Run {
        rep,
        keys_live: mon.keys_live(),
        verdicts,
        rendered,
        decide_ns,
    }
}

// ------------------------------------------------------- 1. the seed, published ----

/// At the shipped default the load says out loud that the hashing is keyed with the **public**
/// constant, and names the remedy in the same breath. Without this the operator reads
/// "hash_seed=…" and believes they are keyed against a collision search they are not.
#[test]
fn the_default_seed_is_published_and_says_it_is_the_public_one() {
    let window = 8usize;
    let out = load(&policy(window), &caps(window, 16, Caps::default().max_probe_chain, None), 64);
    assert!(out.accepted(), "panic-ok: gate fixture loads: {:?}", out.refusals);
    let rep = &out.report;
    assert_eq!(rep.hash_seed, DEFAULT_HASH_SEED);
    assert_eq!(rep.hash_seed_is_default, 1, "the default seed must be disclosed as default");
    assert!(rep.max_probe_chain > 0, "the shipped posture declares a chain ceiling");
    let shown = format!("{rep}");
    assert!(
        shown.contains("default/public seed: 1"),
        "the run report's own line must disclose the default: {shown}"
    );
    assert!(
        shown.contains("Caps::max_probe_chain"),
        "the same line names the ceiling that carries the load at the default"
    );
    println!(
        "hash-chain disclosure default: seed {:#018x} is_default {} ceiling {} B-line ok",
        rep.hash_seed, rep.hash_seed_is_default, rep.max_probe_chain
    );
}

/// With entropy supplied, the disclosure flips to 0 and the probe keys actually move — in both
/// families the gate owns: the key/route tuple probe key and the kind-name probe key. The remedy is
/// only real if the hash changes, so this arm is what stops the disclosure from being decoration.
#[test]
fn a_supplied_seed_is_published_and_moves_every_probe_key() {
    let window = 8usize;
    let out = load(&policy_seeded(window, OTHER_SEED), &caps(window, 16, 0, Some(OTHER_SEED)), 64);
    assert!(out.accepted(), "panic-ok: gate fixture loads: {:?}", out.refusals);
    let rep = &out.report;
    assert_eq!(rep.hash_seed, OTHER_SEED);
    assert_eq!(rep.hash_seed_is_default, 0, "supplied entropy must stop saying 'default'");
    let coords = [Value::Int(42)];
    assert_ne!(
        route_tuple_hash(&coords, OTHER_SEED),
        route_tuple_hash(&coords, DEFAULT_HASH_SEED),
        "the seed must move the tuple probe key"
    );
    assert_ne!(
        kind_name_hash_with("ev", OTHER_SEED),
        kind_name_hash_with("ev", DEFAULT_HASH_SEED),
        "the seed must move the kind-name probe key too"
    );
    println!(
        "hash-chain disclosure seeded: seed {:#018x} is_default {}",
        rep.hash_seed, rep.hash_seed_is_default
    );
}

/// A half-keyed policy is a refusal, not a surprise. The kind index is built at `add_kind` time,
/// before any `Caps` exist; loading a schema built on the public constant under a policy that
/// declares entropy would publish one seed while two indexes hashed two ways.
#[test]
fn a_schema_built_on_a_different_seed_is_refused_at_load() {
    let window = 8usize;
    let out = load(&policy(window), &caps(window, 16, 0, Some(OTHER_SEED)), 64);
    assert!(!out.accepted(), "a half-keyed policy must not load");
    let kind = out
        .refusals
        .iter()
        .any(|r| r.kind == RefusalKind::SchemaSeedMismatch);
    assert!(kind, "refusals: {:?}", out.refusals);
    let r = out
        .refusals
        .iter()
        .find(|r| r.kind == RefusalKind::SchemaSeedMismatch)
        .expect("panic-ok: the arm just asserted the refusal exists");
    assert!(
        r.note.contains("Caps::max_probe_chain"),
        "the refusal must name what does carry the load at the default: {}",
        r.note
    );
    assert!(
        r.candidate_rewrites
            .iter()
            .any(|c| c.contains(&format!("Schema::with_hash_seed({:#018x})", OTHER_SEED))),
        "the refusal must carry the fix with the number: {:?}",
        r.candidate_rewrites
    );
}

// ---------------------------------------------------------- 2. seed is not identity ----

/// Two schemas that differ only in seed are the **same policy**: G11 / G12 / G14 compare a policy
/// with its render->parse result by structural equality, and an operator's entropy choice must not
/// read as a policy change. Their indexes still probe differently — equality is declared content, not
/// cell placement.
#[test]
fn a_different_seed_is_the_same_policy_and_still_probes_differently() {
    let mut a = Schema::new();
    let mut b = Schema::with_hash_seed(OTHER_SEED);
    let names: Vec<String> = (0..64).map(|i| format!("kind_{i}")).collect();
    for n in &names {
        a.add_kind(n, &[("k", Sort::Int)]).expect("panic-ok: fixture kinds");
        b.add_kind(n, &[("k", Sort::Int)]).expect("panic-ok: fixture kinds");
    }
    assert_eq!(a, b, "a seed is not policy identity");
    assert_ne!(a.hash_seed(), b.hash_seed());
    assert!(a.hash_seed_is_default() && !b.hash_seed_is_default());
    // Same declared content, different probe histories: the step totals over the same 64 lookups.
    let mut ta = jtl0::report::ProbeTally::default();
    let mut tb = jtl0::report::ProbeTally::default();
    a.measure_name_probes(&mut ta);
    b.measure_name_probes(&mut tb);
    assert_eq!(ta.kind_name_lookups, tb.kind_name_lookups);
    assert_ne!(
        ta.kind_name_probe_steps, tb.kind_name_probe_steps,
        "the seed must change where the names land ({} steps vs {})",
        ta.kind_name_probe_steps, tb.kind_name_probe_steps
    );
    println!(
        "hash-chain identity: equal schemas; kind steps {} (default seed) vs {} ({}), kind chain max {} vs {}",
        ta.kind_name_probe_steps,
        tb.kind_name_probe_steps,
        "supplied seed",
        a.kind_probe_chain_max(),
        b.kind_probe_chain_max()
    );
}

/// No verdict may depend on the probe key. The same 512-key workload under the public seed and under
/// entropy must answer identically, key by key.
#[test]
fn the_seed_changes_no_verdict() {
    let window = 8usize;
    let keys = spread_keys(KEYS);
    let a = run(window, DEFAULT_HASH_SEED, 0, &keys);
    let b = run(window, OTHER_SEED, 0, &keys);
    assert_eq!(a.verdicts, b.verdicts, "a probe key selected a cell, not an answer");
    assert_eq!(a.keys_live, b.keys_live);
    assert_eq!(a.rep.keys_live, b.rep.keys_live);
    println!(
        "hash-chain verdict invariance: {} decides identical, keys_live {} / {}",
        a.verdicts.len(),
        a.keys_live,
        b.keys_live
    );
}

// ---------------------------------------- 3a. the chain level: flat, and moving ----

/// The level is a level: under a population that aims at nothing, the longest chain in the index is
/// the random-placement tail at load factor 1/2 (measured **10** at 512 keys in a 1 024-slot index —
/// the exact-1 bound the affine hash used to give was an artifact of a hash that leaked its own
/// structure), and under a population aimed at one bucket it is essentially the whole key set.
#[test]
fn the_chain_level_is_flat_under_spread_and_moves_under_crafted() {
    let window = 8usize;
    let spread = run(window, DEFAULT_HASH_SEED, 0, &spread_keys(KEYS));
    let crafted = run(
        window,
        DEFAULT_HASH_SEED,
        0,
        &bucket_crafted_keys(KEYS, KEYS, DEFAULT_HASH_SEED),
    );
    let (s, c) = (spread.rep.probe_chain_max, crafted.rep.probe_chain_max);
    assert!(s > 0, "a populated index always has a chain to report");
    assert!(
        s <= 16,
        "an unaimed population at load factor 1/2 should not build a run past 16 (got {s})"
    );
    assert!(
        c >= KEYS as u64 / 2,
        "keys aimed at one bucket must build a run of essentially the whole set (chain {c}, keys {KEYS})"
    );
    assert!(
        c >= 8 * s,
        "the level has to separate the two shapes, not sit between them (crafted {c} vs spread {s})"
    );
    println!(
        "hash-chain chain level: spread {s} | crafted {c} | ratio {} | lookups {} vs {}",
        c / s.max(1),
        spread.rep.slot_index_probes,
        crafted.rep.slot_index_probes
    );
}

/// The published level against an independent walk. The test rebuilds the index itself — same slot
/// count from `slot_index_slots`, same probe keys from the public hash, its own linear-probe
/// insertion — and compares the longest chain it computes against the level the table maintained.
/// This is the arm `fault-probe-chain-unmaintained` goes red on: a level that stops being written
/// agrees with nothing.
#[test]
fn the_maintained_chain_level_matches_an_independent_walk() {
    let window = 8usize;
    let keys = bucket_crafted_keys(KEYS, KEYS, DEFAULT_HASH_SEED);
    let out = run(window, DEFAULT_HASH_SEED, 0, &keys);
    let slots = slot_index_slots(KEYS);
    let mask = slots - 1;
    let mut array = vec![false; slots];
    let mut walk_max = 0usize;
    let mut steps: u64 = 0;
    for k in &keys {
        let coords = [Value::Int(*k)];
        let h = route_tuple_hash(&coords, DEFAULT_HASH_SEED) as usize;
        let mut at = 0usize;
        while array[(h + at) & mask] {
            at += 1;
        }
        array[(h + at) & mask] = true;
        walk_max = walk_max.max(at + 1);
        steps += (at + 1) as u64;
    }
    assert_eq!(
        out.rep.probe_chain_max,
        walk_max as u64,
        "the maintained level and the independent walk disagree (level {}, walk {}, walk steps {})",
        out.rep.probe_chain_max,
        walk_max,
        steps
    );
    assert!(
        out.rep.slot_index_probe_len_max >= 1,
        "the walk-based tally is still published beside the level"
    );
    println!(
        "hash-chain differential: level {} == walk {} (walk steps {}, slots {})",
        out.rep.probe_chain_max, walk_max, steps, slots
    );
}

// ------------------------------------------ 3b. the ceiling: refuse, do not degrade ----

/// `Caps::max_probe_chain` bites at the bind funnel: a crafted population under a tight ceiling stops
/// extending the chain, the binds past it are counted apart, and the keys that were declined stay
/// declined (sticky, like every other key ceiling).
#[test]
fn the_chain_ceiling_refuses_binds_instead_of_growing_the_chain() {
    let window = 8usize;
    let keys = bucket_crafted_keys(KEYS, KEYS, DEFAULT_HASH_SEED);
    let open = run(window, DEFAULT_HASH_SEED, 0, &keys);
    let tight = run(window, DEFAULT_HASH_SEED, CHAIN_TIGHT, &keys);
    assert!(
        open.rep.probe_chain_max as usize > CHAIN_TIGHT,
        "panic-ok: the control run must exceed the ceiling the other arm declares ({} )",
        open.rep.probe_chain_max
    );
    assert!(
        tight.rep.probe_chain_max as usize <= CHAIN_TIGHT,
        "a bounded index does not build a run past its ceiling (level {}, ceiling {CHAIN_TIGHT})",
        tight.rep.probe_chain_max
    );
    assert!(
        tight.rep.keys_over_probe_chain > 0,
        "the declines must be counted, not absorbed into the count cap"
    );
    assert!(
        (tight.rep.keys_over_probe_chain as usize) < KEYS,
        "the first keys still bind: {} refused of {KEYS}",
        tight.rep.keys_over_probe_chain
    );
    assert!(
        tight.keys_live < open.keys_live,
        "fewer keys are resident under the ceiling ({} vs {})",
        tight.keys_live,
        open.keys_live
    );
    // What the refusal says. At the shipped default seed this ceiling is the mitigation carrying the
    // load, so the answer a caller gets has to name it — with its count, the chain it held, and the
    // entropy remedy — instead of leaving "the key table is at its cap" as the whole story.
    let said = tight
        .rendered
        .iter()
        .find(|t| t.contains("MAX_PROBE_CHAIN"))
        .cloned()
        .unwrap_or_default();
    assert!(
        said.contains("MAX_PROBE_CHAIN = 8 steps")
            && said.contains("Caps::hash_seed")
            && said.contains("longest run this table's indexes hold is 8 probes"),
        "the refusal must name the ceiling, its count, the chain it held and the remedy: {said}"
    );
    assert!(
        open.rendered.iter().all(|t| !t.contains("MAX_PROBE_CHAIN")),
        "an unbounded table must not claim a ceiling it never enforced"
    );
    println!(
        "hash-chain ceiling: chain {} -> {} | refused binds {} | keys_live {} -> {}",
        open.rep.probe_chain_max,
        tight.rep.probe_chain_max,
        tight.rep.keys_over_probe_chain,
        open.keys_live,
        tight.keys_live
    );
}

/// The refusal route matters: a chain ceiling that changed `deny` to `uncert` or back would be a
/// second, undocumented verdict channel. Across the same crafted population at an open and a tight
/// ceiling, every label that was `allow` or `deny` stays, and what is added is only the over-cap
/// uncertainty the key-count ceiling already gives.
#[test]
fn the_chain_ceiling_adds_no_allow_deny_flip() {
    let window = 8usize;
    let keys = bucket_crafted_keys(KEYS, KEYS, DEFAULT_HASH_SEED);
    let open = run(window, DEFAULT_HASH_SEED, 0, &keys);
    let tight = run(window, DEFAULT_HASH_SEED, CHAIN_TIGHT, &keys);
    let mut flips = 0usize;
    let mut added = 0usize;
    for (o, t) in open.verdicts.iter().zip(tight.verdicts.iter()) {
        if o != t {
            if o.starts_with("uncert") || t.starts_with("uncert") {
                added += 1;
            } else {
                flips += 1;
            }
        }
    }
    assert_eq!(flips, 0, "no allow<->deny flip may cross the chain ceiling");
    assert!(added > 0, "the ceiling changed something: {added} answers moved to the refusal");
    let why = tight
        .verdicts
        .iter()
        .filter(|v| v.starts_with("uncert"))
        .count();
    assert!(why > 0);
    assert!(tight
        .verdicts
        .iter()
        .any(|v| v == &format!("uncert:{:?}", UncertifiedWhy::KeyCapExceeded)));
    println!("hash-chain no-flip: flips 0, definite->refused {added}, uncert labels {why}");
}

/// The graded arm, both halves. **With entropy supplied**, a corpus crafted against the public
/// constant is inert: the chains it builds are the same shape as unaimed keys (within 2x in probes)
/// and the decide cost stays within 2x. **The same corpus at the same supplied seed under
/// `fault-unkeyed-probe-hash` is not** — the kernel hashed with the public constant while the report
/// published the supplied seed, so the corpus lands: the probe ratio goes to the crafted figure
/// (25x+) and the cost with it. That factor is the whole price of the mutation control, and it is
/// what this arm is built to be able to see.
#[test]
fn crafted_at_the_public_seed_does_not_land_when_entropy_is_supplied() {
    let window = 8usize;
    let crafted_at_public = bucket_crafted_keys(KEYS, KEYS, DEFAULT_HASH_SEED);
    let spread = run(window, OTHER_SEED, 0, &spread_keys(KEYS));
    let keyed = run(window, OTHER_SEED, 0, &crafted_at_public);
    let probe_ratio = keyed.rep.probe_chain_max as f64 / spread.rep.probe_chain_max.max(1) as f64;
    let ns_ratio = keyed.decide_ns as f64 / spread.decide_ns.max(1) as f64;
    println!(
        "hash-chain keyed: chain crafted {} vs spread {} (ratio {:.2}) | decide {} ns vs {} ns (ratio {:.2})",
        keyed.rep.probe_chain_max,
        spread.rep.probe_chain_max,
        probe_ratio,
        keyed.decide_ns,
        spread.decide_ns,
        ns_ratio
    );
    assert!(
        probe_ratio <= 2.0,
        "with the seed supplied, a corpus crafted at the public constant must stay within 2x of \
         unaimed keys in probes (crafted {} vs spread {})",
        keyed.rep.probe_chain_max,
        spread.rep.probe_chain_max
    );
    assert!(
        ns_ratio <= 2.0,
        "and within 2x in decide cost ({} ns vs {} ns)",
        keyed.decide_ns,
        spread.decide_ns
    );
    // And the same corpus at the seed it was crafted for is still a weapon — otherwise this arm is
    // measuring a corpus that was never crafted.
    let armed = run(window, DEFAULT_HASH_SEED, 0, &crafted_at_public);
    assert!(
        armed.rep.probe_chain_max as f64 >= 8.0 * spread.rep.probe_chain_max.max(1) as f64,
        "the corpus must still land at the public seed ({} vs {})",
        armed.rep.probe_chain_max,
        spread.rep.probe_chain_max
    );
}
