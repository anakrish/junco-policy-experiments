// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Gate: **a retention tick repairs the keys it holds, not the key cap it declared.**
//!
//! `Caps::max_keys_per_rule` sizes every per-slot array of a keyed rule's table: the carrier slots,
//! the key-slot index, the free list, the `eager_slot` flags, the `bind_scan` credits, the level
//! memos. Until now both carrier-repair paths walked **all** of them on **every** retention tick, per
//! keyed rule — rebuilding a pristine carrier for every slot that held no key, clearing the key-slot
//! index whole and rebuilding it, reallocating the free list, and sweeping the flags and memos — which
//! is why a tick cost a function of the declared cap rather than of the resident population:
//!
//! ```text
//! tickcost 1 1024 2048 0 4096      1 rule, 4 096-slot table, 1 live key
//!   carrier_slots_revalidated = 2 813 per event          keys_live = 1
//! tickcost 128 1024 2048 0 512    128 rules, 512-slot tables, 32 live keys
//!   carrier_slots_revalidated = 65 472 per event         keys_live = 32   (ratio 2 046)
//!   us_per_event = 232 with the tick, 8.9 without it
//! ```
//!
//! The repair is now scoped to the **bound keys** — the live list, which G51 already gates against an
//! independent walk. This file owns three claims about that scoping, and each one is a pair: a number
//! that must move with the bound keys, and the same number that must refuse to move with the declared
//! cap.
//!
//! * **Counted scope.** Per retention tick, the slots a rule repairs equal the keys the independent
//!   walk says that rule holds (`mon.keys_live_walk()`), and never exceed them. Same-shape drives at
//!   `max_keys_per_rule` 4 / 8 / 512 produce *identical* repair counts for 4 resident keys.
//!   `fault-reset-walks-the-cap` restores the whole-cap walk and reddens both halves.
//! * **The free list is still the complement of the bound slots.** The reset no longer rebuilds that
//!   list, it pushes the slots it retires back onto it, so the maintained list gets an audit twin
//!   ([`jtl0::partition::PartitionTable::free_list_differential`] via
//!   `Monitor::free_list_differential`) and this gate runs it after every event.
//! * **The key-slot index loses exactly the entries a reset retires.** The reset no longer clears the
//!   index whole; it removes one entry per bound key through the same backward-shift removal a rebind
//!   uses. `fault-reset-skips-index-removal` keeps the lazy scope and drops that one update path —
//!   G51's lookup differential, plus this file's population check (every key the harness fed is still
//!   resident after a tick), goes red under it.
//!
//! Nothing here changes a verdict, a charge, a refusal, or a ceiling. The byte pins (G24, G38, G45,
//! G54, G55) and the laws (G28, G29, G33, G34) are untouched: the two counters these arms read
//! (`carrier_slots_reset`, `carrier_slots_revalidated`) change *meaning* — slots repaired, which is
//! now the bound keys, instead of slots of the declared cap — and the arms of
//! `tests/published_cost_counters` that read them are re-pointed at the new meaning rather than
//! re-baselined to a bigger number.

use jtl0::admit::{load, Caps, LoadedPolicy, Mode, Policy, Rule};
use jtl0::eval::Monitor;
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::state::reserve_eager_key_table_bytes;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, Value};

const FIELDS: &[(&str, Sort)] = &[("who", Sort::Int), ("flag", Sort::Int)];
const EVENTS: usize = 96;

fn schema() -> Schema {
    let mut s = Schema::with_hash_seed(jtl0::value::DEFAULT_HASH_SEED);
    assert!(s.declare_time_unit(jtl0::value::TimeUnit::Millis), "panic-ok: fixture unit");
    assert!(s.declare_max_rate(1), "panic-ok: one event per unit keeps `rate x within(T)` inside the horizon these arms load");
    s.add_kind("t0", FIELDS).expect("panic-ok: fixture kinds are legal");
    s
}

/// `rules` tag-exact windowed rules (`past(1, W)` with `within(W)`): the carrier carries position
/// tags, so a retention cut is carried across it and the repair is the revalidation path.
fn tagged_policy(rules: usize, window: usize) -> Policy {
    let mut p = Policy::new(schema());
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

/// The same rules with an **untagged** carrier (`prev(4)`): the cut cannot be carried, so the repair
/// is the reset path — the one that used to rebuild a carrier per declared slot.
fn untagged_policy(rules: usize, window: usize) -> Policy {
    let mut p = Policy::new(schema());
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

fn load_ok(p: &Policy, caps: &Caps, horizon: usize) -> LoadedPolicy {
    let out = load(p, caps, horizon);
    assert!(out.accepted(), "{:?}", out.refusals);
    out.loaded
}

/// What one drive published, in repair units.
#[derive(Debug, Clone, Copy)]
struct Outcome {
    reset: u64,
    revalidated: u64,
    /// Events in which a repair fired, not tables x events: the counters are summed over tables.
    repairs: u64,
    live_keys: usize,
    index_checked: u64,
}

/// Drive `rules` keyed rules over `keys` distinct keys with a table of `key_cap` slots, ticking (or
/// not) after every commit, and check the repair invariants **event by event** rather than at the end.
///
/// The invariants are stated against an *independent* count of the resident population
/// (`Monitor::keys_live_walk`, which walks `bound` slot by slot), not against the table's own live
/// list, so a repair that skips a bound key and a repair that sweeps unbound slots are both caught.
fn drive(policy: &Policy, rules: usize, window: usize, keys: usize, key_cap: usize, tick: bool, keep_resident: bool) -> Outcome {
    let horizon = window + EVENTS + 8;
    let caps = Caps {
        max_time_window: Some(window as i64),
        max_window: window,
        max_rules: rules + 1,
        max_keys_per_rule: key_cap,
        max_state_bytes_per_rule: 1 << 22,
        max_state_bytes_total: 1 << 24,
        max_key_table_bytes: reserve_eager_key_table_bytes(key_cap, 1),
        key_materialization: jtl0::admit::KeyMaterialization::OnCommit,
        ..Caps::default()
    };
    let l = load_ok(policy, &caps, horizon);
    let sch = schema();
    let mut mon = Monitor::new(&l);
    let mut st = Store::new(horizon);
    let mut rep = Report::default();
    let mut out = Outcome {
        reset: 0,
        revalidated: 0,
        repairs: 0,
        live_keys: 0,
        index_checked: 0,
    };

    for i in 0..EVENTS {
        let who = (i % keys) as i64;
        st.append_timed_fields(&sch, 0, &[Value::Int(who), Value::Int(1)], i as i64)
            .expect("panic-ok: ingest inside the declared horizon");
        let r0 = rep.carrier_slots_reset;
        let v0 = rep.carrier_slots_revalidated;
        mon.commit(&l, &st, &mut rep);
        assert_eq!(
            rep.carrier_slots_reset - r0,
            0,
            "a commit repaired {} carrier slots at event {i}; the repair belongs to the tick",
            rep.carrier_slots_reset - r0
        );

        // Independent view of the resident population, taken before the tick runs.
        let walked = mon.keys_live_walk();
        let r1 = rep.carrier_slots_reset;
        let v1 = rep.carrier_slots_revalidated;
        if tick {
            let _ = mon.retain_window(&l, &mut st, 1 << 20, &mut rep);
        }
        let dz = rep.carrier_slots_reset - r1;
        let dv = rep.carrier_slots_revalidated - v1;
        if dz + dv > 0 {
            out.repairs += 1;
        }
        // The scope claim, per event: `walked` already sums every keyed table, so a repair may touch
        // at most that many slots, and when it fires it touches exactly that many. The whole-cap walk
        // charged `key_cap * rules` instead, which is the number this arm refuses to see.
        assert!(
            dz as usize <= walked && dv as usize <= walked,
            "event {i}: a repair touched {dz} reset + {dv} revalidated slots for {walked} bound keys over {rules} rules (cap {key_cap} each)"
        );
        if dz > 0 {
            assert_eq!(
                dz as usize,
                walked,
                "event {i}: the reset repaired {dz} carrier slots; the walk says {walked} keys are bound across {rules} rules (declared cap {key_cap} each)"
            );
            assert_eq!(dv, 0, "event {i}: a reset and a revalidation both fired; a table takes one path");
        }
        if dv > 0 {
            assert_eq!(
                dv as usize,
                walked,
                "event {i}: the carry revalidated {dv} carrier slots; the walk says {walked} keys are bound across {rules} rules (declared cap {key_cap} each)"
            );
            assert_eq!(dz, 0, "event {i}: a reset and a revalidation both fired; a table takes one path");
        }

        // The free list is maintained by push-back now, so it gets checked against the definition
        // after every event, not just at the end of the drive. The population here is the one the tick
        // left behind, not the one it started from.
        let bound_after = mon.keys_live_walk();
        let (held, stale, missing) = mon.free_list_differential();
        assert_eq!(
            (stale, missing),
            (0, 0),
            "event {i}: the free list names {stale} bound slots and misses {missing} free ones (cap {key_cap}, {rules} rules)"
        );
        assert_eq!(
            held as usize,
            key_cap * rules - bound_after,
            "event {i}: the free list holds {held} slots; the complement of {bound_after} bound keys over {rules} tables of {key_cap} slots is {}",
            key_cap * rules - bound_after
        );

        // And the index: every resident key resolves to its own slot, and the entry count equals the
        // bound population. Under `fault-reset-skips-index-removal` the entries outlive the reset.
        let (checked, mismatches) = mon.slot_lookup_differential();
        out.index_checked += checked;
        let _ = rules;
        assert_eq!(mismatches, 0, "event {i}: {mismatches} key-slot index divergences over {checked} resident keys (cap {key_cap}, {rules} rules)");

        // Population, from the harness's own knowledge of the traffic: under cap, every key this
        // drive feeds is resident, tick after tick. A reset that retires an index entry it should
        // remove makes the next bind of that key resolve to a retired slot, and the population falls.
        // Over cap the population is bounded by the cap instead, and which keys hold the slots is the
        // binding policy's business, so the arm settles for the bound.
        if i >= window + keys && keep_resident {
            if keys <= key_cap {
                assert_eq!(
                    walked,
                    keys * rules,
                    "event {i}: {walked} resident keys; this drive fed {keys} keys x {rules} rules and never crossed the cap of {key_cap}"
                );
            } else {
                assert!(
                    walked <= key_cap * rules,
                    "event {i}: an over-cap drive holds {walked} keys; the cap of {key_cap} x {rules} rules holds the cap's slots"
                );
            }
        }
        out.live_keys = walked;

        mon.decide(
            &l,
            &st,
            "t0",
            &Event::new(0, vec![Value::Int(who), Value::Int(1)]),
            1 << 20,
            &mut rep,
        );
    }
    out.reset = rep.carrier_slots_reset;
    out.revalidated = rep.carrier_slots_revalidated;
    if keys <= key_cap {
        assert_eq!(rep.keys_over_cap, 0, "a drive fed {keys} keys under a cap of {key_cap} must not latch over-cap");
    } else {
        // ** Restated after the eager-refusal latch fix, and the restatement is that fix's fingerprint.** This used to assert
        // `keys_over_cap == 1`. That number was not "the latch fired once": it was "exactly one bind
        // attempt was counted as over-cap", and on an eager drive it was wrong by construction, because
        // `bind_eager`'s at-cap refusal refused keys without counting them at all (it also left the
        // table un-latched, which is what `tests/fault_eager_refusal_latches_carry` now pins). Now every
        // over-cap bind attempt counts, eager or lazy, so the honest statement of THIS arm's claim — the
        // table latches and keeps the latch — is a lower bound plus the under-cap arm's exact zero.
        assert!(
            rep.keys_over_cap >= 1,
            "a drive fed {keys} keys over a cap of {key_cap} must latch it, and keep the latch"
        );
    }
    out
}

/// Probe: the **reset** path repairs one carrier per bound key, and the count refuses to move with
/// the declared key cap. Same policy, same traffic, `max_keys_per_rule` 4 / 8 / 512.
#[test]
fn a_reset_repairs_the_bound_keys_and_not_the_declared_cap() {
    let window = 32usize;
    let keys = 4usize;
    let mut runs = Vec::new();
    for cap in [4usize, 8, 512] {
        let o = drive(&untagged_policy(1, window), 1, window, keys, cap, true, false);
        eprintln!(
            "tick-carrier tag=tick_reset_scope rules=1 keys={keys} cap={cap} repair_events={} reset_slots={} revalidated_slots={} resident={} index_checks={}",
            o.repairs, o.reset, o.revalidated, o.live_keys, o.index_checked
        );
        assert!(o.repairs > 0, "cap {cap}: the drive must repair, or the arm proves nothing");
        assert!(o.reset > 0, "cap {cap}: an untagged carrier takes the reset path");
        assert_eq!(o.revalidated, 0, "cap {cap}: a reset is not booked as a revalidation");
        assert!(o.index_checked > 0, "cap {cap}: the index differential must have looked at keys");
        runs.push((cap, o.reset, o.repairs));
    }
    let (_, base, _) = runs[0];
    for (cap, reset, ticks) in runs.iter().skip(1) {
        assert_eq!(
            *reset, base,
            "the reset repaired {reset} slots at cap {cap} and {base} at cap 4, for the same 4 bound keys: the count is proportional to the declared cap (`fault-reset-walks-the-cap` restores this)"
        );
        assert_eq!(*ticks, runs[0].2, "cap {cap}: the same shape must repair the same number of times");
    }
    // The ceiling on the count: no repair event may charge more than the population, which the
    // per-event asserts above check exactly. (The untagged shape oscillates — a cut retires the
    // bindings and the following commits re-earn them — so the total is not `keys x repair events`;
    // the arms that must catch a key lost by a stale index entry are the lookup differential and its
    // entry-count check, both run above.)
    assert!(
        base <= 4 * runs[0].2 as u64,
        "the reset charged {base} slots over {} repair events for 4 fed keys; some repair event charged more than the population",
        runs[0].2
    );
}

/// Probe: the **carry** path revalidates one slot per bound key, and that count refuses to move with
/// the declared key cap either. Same policy, same traffic, `max_keys_per_rule` 4 / 8 / 512.
#[test]
fn a_carried_tick_revalidates_the_bound_keys_and_not_the_declared_cap() {
    let window = 32usize;
    let keys = 4usize;
    let mut base: Option<(usize, u64, u64)> = None;
    for cap in [4usize, 8, 512] {
        let o = drive(&tagged_policy(1, window), 1, window, keys, cap, true, true);
        eprintln!(
            "tick-carrier tag=tick_carry_scope rules=1 keys={keys} cap={cap} repair_events={} reset_slots={} revalidated_slots={} resident={} index_checks={}",
            o.repairs, o.reset, o.revalidated, o.live_keys, o.index_checked
        );
        assert!(o.repairs > 0, "cap {cap}: the drive must repair, or the arm proves nothing");
        assert_eq!(o.reset, 0, "cap {cap}: a tag-exact under-cap table is carried, not reset");
        assert!(o.revalidated > 0, "cap {cap}: a carried tick still counts what it revalidated");
        assert_eq!(o.revalidated, keys as u64 * o.repairs, "cap {cap}: one slot per bound key per repair event");
        match base {
            None => base = Some((cap, o.revalidated, o.repairs)),
            Some((bcap, brevalidated, bticks)) => assert_eq!(
                (o.revalidated, o.repairs),
                (brevalidated, bticks),
                "a carried tick revalidated {} slots at cap {cap} and {brevalidated} at cap {bcap}, for the same 4 bound keys (`fault-reset-walks-the-cap` restores this)",
                o.revalidated
            ),
        }
    }
}

/// Probe: the repair count is **per rule** and per bound key, and never per slot of a rule's table.
/// Doubling the rules doubles the count; quadrupling the declared cap does not move it.
#[test]
fn the_repair_count_is_per_rule_and_per_key_never_per_slot_of_the_cap() {
    let window = 32usize;
    let keys = 4usize;
    let one = drive(&tagged_policy(1, window), 1, window, keys, 64, true, true);
    let four = drive(&tagged_policy(4, window), 4, window, keys, 64, true, true);
    let wide = drive(&tagged_policy(1, window), 1, window, keys, 256, true, true);
    eprintln!(
        "tick-carrier tag=tick_scope_scaling one_rule_revalidated={} four_rules_revalidated={} wide_cap_revalidated={} repair_events_one={} repair_events_four={}",
        one.revalidated, four.revalidated, wide.revalidated, one.repairs, four.repairs
    );
    assert_eq!(four.revalidated, 4 * one.revalidated, "the repair is exactly per rule");
    assert_eq!(four.repairs, one.repairs, "every rule of the same shape repairs on the same events, so the 4x gap is rules and not a wider walk");
    assert_eq!(wide.revalidated, one.revalidated, "a 4x wider declared cap buys 4x more repair work (`fault-reset-walks-the-cap` restores this)");
}

/// Control: the same shapes with **no** retention tick repair nothing, so the counts above are the
/// tick's and not the drive's.
#[test]
fn no_tick_repairs_nothing_in_the_same_shape() {
    let window = 32usize;
    let keys = 4usize;
    let tagged = drive(&tagged_policy(2, window), 2, window, keys, 512, false, true);
    let untagged = drive(&untagged_policy(2, window), 2, window, keys, 512, false, false);
    eprintln!(
        "tick-carrier tag=tick_control tagged_reset={} tagged_revalidated={} untagged_reset={} untagged_revalidated={}",
        tagged.reset, tagged.revalidated, untagged.reset, untagged.revalidated
    );
    assert_eq!(tagged.reset + tagged.revalidated, 0, "no cut, no repair");
    assert_eq!(untagged.reset + untagged.revalidated, 0, "no cut, no repair");
    assert!(tagged.live_keys > 0 && untagged.live_keys > 0, "both drives still hold keys, so the arms above are not vacuous through the population");
}

/// Probe: a drive that goes **over** its cap keeps the same invariants. The over-cap latch is the
/// shape the finding's hazard lives in — bindings that stay bound while the route stops being placed
/// — and the repair still counts only the bound keys, with the free list and the index still exact.
#[test]
fn an_over_cap_drive_still_repairs_only_the_bound_keys() {
    let window = 32usize;
    let keys = 12usize;
    let cap = 4usize;
    let o = drive(&untagged_policy(1, window), 1, window, keys, cap, true, false);
    eprintln!(
        "tick-carrier tag=tick_over_cap keys={keys} cap={cap} repair_events={} reset_slots={} resident={} index_checks={}",
        o.repairs, o.reset, o.live_keys, o.index_checked
    );
    assert!(o.reset > 0, "an over-cap untagged table still ticks");
    assert!(o.index_checked > 0);
}
