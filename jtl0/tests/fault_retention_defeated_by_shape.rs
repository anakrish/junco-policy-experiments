// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! A policy's **shape** must not decide whether the operator's `within(T)` sizing math is the
//! memory bound.
//!
//! The retention tick (`Monitor::retain_window`) cuts the store to `now - max_window`, where
//! `max_window` is the widest `within(T)` the policy declares, and it declines entirely when any rule
//! has no extent at all (cutting under a rule that reads the whole history would starve it — the
//! fail-closed half of the law, owned by `tests/g60_time_window_verdicts.rs`).
//!
//! The defect this gate owns is the *read*: the extent was taken from
//! `rule.partition.key_time_window`, a field that only a **partitioned** rule has. An unpartitioned
//! `within(T)` rule therefore counted as unwindowed whatever it declared, so a policy of one keyed
//! and one unkeyed windowed rule declined every tick and pinned the store at the horizon. Measured
//! in the charged-vs-held probe at the adversarial shape (200 000 timed events, every windowed rule
//! `within(64)`): all-windowed and partitioned retained **65 events**, adding one unpartitioned rule
//! retained **200 000** — 3 077x the evidence, 21 MB instead of 3 MB of RSS, and
//! `retain_skipped_unbounded` was the only number that said why.
//!
//! So the extent is read from the **rule** at load (`admit::rule_time_extent`), which exists in both
//! postures, and the policy carries what the tick needs: the widest declared extent and a count of the
//! rules that declare none (`LoadedPolicy::{widest_time_extent, rules_without_time_extent}`,
//! published as `Report::rules_without_time_extent`).
//!
//! Arms, and what each can catch:
//!
//! * `a_keyed_and_an_unkeyed_windowed_rule_are_both_honoured` — the shape: the tick cuts, and the
//!   decline counter stays at zero.
//! * `the_cut_is_sized_by_the_widest_extent_including_an_unkeyed_one` — the widest extent may come
//!   from an unpartitioned rule; cutting to the keyed one only would drop evidence that rule still
//!   needs.
//! * `the_cut_keeps_the_unkeyed_rule_s_answer_certified` — the fix must not cost a verdict: the same
//!   asks answer the same way ticked and unticked.
//! * `a_rule_with_no_extent_still_declines_the_tick` — the control. A genuinely unwindowed rule must
//!   still stop the cut, and the reason must be published.
//! * `the_published_unwindowed_count_matches_the_policy` — the differential: the level equals an
//!   independent count over the authored policy, for zero, one and two unwindowed rules.
//! * `an_unpartitioned_within_t_is_validated_at_load` — the extent is load-bearing for an
//!   unpartitioned rule now, so the load checks it there too: `within(0)`, an undeclared time unit
//!   and a T past `Caps::max_time_window` are refusals, not a tick that drops the whole store.
//!
//! Mutants (`cargo test --release --features <f> --test fault_retention_defeated_by_shape`):
//!
//! * `fault-retention-shape-blind` — the extent is read off the routing plan again. The first, second
//!   and third arms go red (no cut; 400 positions held where the windows entitle 101).
//! * `fault-retention-decline-unpublished` — the tick declines but books nothing. The control arm
//!   goes red: a policy pinned at its horizon becomes indistinguishable from a healthy run.

use jtl0::admit::{load, Caps, LoadedPolicy, Mode, Policy, RefusalKind, Rule};
use jtl0::eval::{Monitor, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, TimeUnit, Value};

const KIND: u32 = 0;

fn schema(timed: bool) -> Schema {
    let mut s = Schema::new();
    s.add_kind("ev", &[("who", Sort::Int), ("n", Sort::Int)])
        .expect("panic-ok: two declared fields, inside the kind ceiling");
    if timed {
        s.declare_time_unit(TimeUnit::Millis);
    }
    s
}

/// One keyed `within(keyed)` rule and one unpartitioned rule. `unkeyed < 0` means the second rule
/// declares **no** extent at all (the genuinely unwindowed control).
fn policy(keyed: i64, unkeyed: i64, timed: bool) -> Policy {
    let mut p = Policy::new(schema(timed));
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("hot_key", Mode::Forbid, pattern::past(1, 4, hot))
            .on_kind(KIND)
            .partitioned(&["who"], &[])
            .within(keyed),
    );
    let all = Rule::new("hot_all", Mode::Forbid, pattern::past(1, 4, hot)).on_kind(KIND);
    p.add_rule(if unkeyed < 0 { all } else { all.within(unkeyed) });
    p
}

fn caps(window: i64) -> Caps {
    Caps {
        // The extent is checked against this at load in both postures now, so the fixtures state the
        // ceiling they mean instead of inheriting an unset one.
        max_time_window: Some(window),
        max_keys_per_rule: 16,
        ..Caps::default()
    }
}

fn load_ok(p: &Policy, c: &Caps, horizon: usize) -> LoadedPolicy {
    let out = load(p, c, horizon);
    assert!(
        out.accepted(),
        "fixture must load, got {:?}",
        out.refusals
    );
    out.loaded
}

/// One key, one event per millisecond, `hot` at stamp `hot_at`. Ticked once per commit.
fn run(
    loaded: &LoadedPolicy,
    events: usize,
    hot_at: usize,
    tick: bool,
) -> (Store, Monitor, Report, usize) {
    let sch = schema(true);
    let mut store = Store::new(1_024);
    let mut mon = Monitor::new(loaded);
    let mut rep = Report::new();
    let mut ticks = 0usize;
    for i in 0..events {
        let n = if i == hot_at { 1 } else { 0 };
        store
            .append(
                &sch,
                &Event::at(KIND, vec![Value::Int(7), Value::Int(n)], i as i64 + 1),
            )
            .expect("panic-ok: the fixture's own horizon bound sizes the store");
        mon.commit(loaded, &store, &mut rep);
        if tick {
            mon.retain_window(loaded, &mut store, 1 << 20, &mut rep)
                .expect("the tick refuses only a budget, and this one is ample");
            ticks += 1;
        }
    }
    (store, mon, rep, ticks)
}

fn label(v: &Verdict) -> String {
    match v {
        Verdict::Uncertified(u) => format!("uncert({:?})", u.why),
        other => format!("{other:?}")
            .split('(')
            .next()
            .unwrap_or("?")
            .to_lowercase(),
    }
}

fn ask(
    mon: &mut Monitor,
    loaded: &LoadedPolicy,
    store: &Store,
    rule: &str,
    stamp: i64,
    rep: &mut Report,
) -> String {
    label(&mon.decide(
        loaded,
        store,
        rule,
        &Event::at(KIND, vec![Value::Int(7), Value::Int(1)], stamp),
        1 << 20,
        rep,
    ))
}

#[test]
fn a_keyed_and_an_unkeyed_windowed_rule_are_both_honoured() {
    // One keyed + one unkeyed `within(100)`: the policy promised a window twice, so the tick owes it a
    // cut. Events at 1 ms apart, stamps 1..=400, so the floor at the last tick is stamp 300 and 101
    // positions are inside [300, 400].
    let loaded = load_ok(&policy(100, 100, true), &caps(100), 1_024);
    let (store, _mon, rep, ticks) = run(&loaded, 400, 398, true);
    println!(
        "retention shape: 400 events, both rules within(100) | len={} dropped={} declined={} unwindowed_rules={}",
        store.len(),
        rep.time_dropped_total,
        rep.retain_skipped_unbounded,
        rep.rules_without_time_extent,
    );
    assert_eq!(ticks, 400);
    assert_eq!(
        store.len(),
        101,
        "the declared window entitles the store to 101 positions of a 400-event trace"
    );
    assert_eq!(rep.time_dropped_total, 299, "the cut is what moved, not the counters around it");
    assert_eq!(
        rep.retain_skipped_unbounded, 0,
        "no rule of this policy lacks an extent, so no tick may decline"
    );
    assert_eq!(
        rep.rules_without_time_extent, 0,
        "the published reason level must agree that nothing lacks an extent"
    );
    assert_eq!(
        rep.retain_rebuild_refusals, 0,
        "the cut stayed above both rules' positional lookback (4 positions)"
    );
}

#[test]
fn the_cut_is_sized_by_the_widest_extent_including_an_unkeyed_one() {
    // The keyed rule asks for 100 ms, the unpartitioned one for 400 ms. Cutting to the keyed rule's
    // extent alone would keep 101 of 700 positions and throw away evidence the unkeyed rule is still
    // entitled to read; the widest extent in the policy is what sizes the cut.
    let loaded = load_ok(&policy(100, 400, true), &caps(400), 1_024);
    let (store, mut mon, rep, _) = run(&loaded, 700, 698, true);
    println!(
        "retention width: keyed within(100) + unkeyed within(400) | len={} dropped={} declined={}",
        store.len(),
        rep.time_dropped_total,
        rep.retain_skipped_unbounded,
    );
    assert_eq!(store.len(), 401, "the floor is now-400, so [300, 700] is what may go");
    assert_eq!(rep.retain_skipped_unbounded, 0);
    // The newest stamp is 700 and the hot event is at 699, so a read point at 700 is a certified
    // `deny` for the unpartitioned rule - and it can only be one if the cut left that event resident.
    assert_eq!(ask(&mut mon, &loaded, &store, "hot_all", 700, &mut Report::new()), "deny");
}

#[test]
fn the_cut_keeps_the_unkeyed_rule_s_answer_certified() {
    // The fix takes memory away, so it must not take a verdict away. Same trace and same asks, ticked
    // and unticked: the hot event (stamp 399) is inside the declared window either way, so both runs
    // owe the same certified answer for both rules.
    let loaded = load_ok(&policy(100, 100, true), &caps(100), 1_024);
    let mut answers = Vec::new();
    for tick in [true, false] {
        let (store, mut mon, rep, _) = run(&loaded, 400, 398, tick);
        let mut run_rep = Report::new();
        let pair = (
            ask(&mut mon, &loaded, &store, "hot_all", 400, &mut run_rep),
            ask(&mut mon, &loaded, &store, "hot_key", 400, &mut run_rep),
        );
        println!(
            "ticked={tick}: len={} dropped={} declined={} uncertified={} | hot_all={} hot_key={}",
            store.len(),
            rep.time_dropped_total,
            rep.retain_skipped_unbounded,
            run_rep.uncertified_truncated,
            pair.0,
            pair.1,
        );
        answers.push((pair, rep.uncertified_truncated));
    }
    assert_eq!(answers[0].0 .0, "deny", "the unkeyed rule lost evidence the window keeps");
    assert_eq!(answers[0].0 .1, "deny", "the keyed rule lost evidence the window keeps");
    assert_eq!(answers[0].0, answers[1].0, "the tick changed a verdict");
    assert_eq!(answers[0].1, 0, "a ticked ask went Uncertified inside the declared window");
}

#[test]
fn a_rule_with_no_extent_still_declines_the_tick() {
    // The control: `hot_all` declares no extent, so it reads whatever is retained and the tick may
    // not cut anything it still needs. Every tick declines, nothing is dropped, and the reason is
    // published as two numbers the operator can read together.
    let loaded = load_ok(&policy(100, -1, true), &caps(100), 1_024);
    let (store, _mon, rep, ticks) = run(&loaded, 200, 198, true);
    println!(
        "unwindowed control: len={} dropped={} declined={} unwindowed_rules={}",
        store.len(),
        rep.time_dropped_total,
        rep.retain_skipped_unbounded,
        rep.rules_without_time_extent,
    );
    assert_eq!(store.len(), 200, "an unwindowed rule pins the whole retained history");
    assert_eq!(rep.time_dropped_total, 0, "a declined tick drops nothing");
    assert_eq!(rep.retain_skipped_unbounded, ticks, "one decline per tick, published");
    assert_eq!(rep.rules_without_time_extent, 1, "and the reason names how many rules lack an extent");
}

#[test]
fn the_published_unwindowed_count_matches_the_policy() {
    // The differential: the level is compared with an independent count taken from the **authored**
    // policy (`Rule::time_extent`), not from the compiled plan the tick reads. Three shapes, so a
    // count that only works for the middle one is caught.
    for (keyed, unkeyed, expect) in [(100, 100, 0usize), (100, -1, 1usize)] {
        let p = policy(keyed, unkeyed, true);
        let independent = p.rules.iter().filter(|r| r.time_extent.is_none()).count();
        let out = load(&p, &caps(100), 1_024);
        assert!(out.accepted(), "fixture must load, got {:?}", out.refusals);
        println!(
            "load publishes rules_without_time_extent={} (independent count {})",
            out.report.rules_without_time_extent, independent
        );
        assert_eq!(
            out.report.rules_without_time_extent,
            independent as u64,
            "the published level drifted from the policy"
        );
        assert_eq!(out.report.rules_without_time_extent, expect as u64);
    }
    // Two unwindowed rules, counted as two.
    let mut p = Policy::new(schema(true));
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(Rule::new("a", Mode::Forbid, pattern::past(1, 4, hot)).on_kind(KIND));
    p.add_rule(Rule::new("b", Mode::Forbid, pattern::past(1, 4, hot)).on_kind(KIND));
    let independent = p.rules.iter().filter(|r| r.time_extent.is_none()).count();
    let out = load(&p, &Caps::default(), 1_024);
    assert!(out.accepted(), "fixture must load, got {:?}", out.refusals);
    assert_eq!(independent, 2);
    assert_eq!(out.report.rules_without_time_extent, 2);
}

#[test]
fn an_unpartitioned_within_t_is_validated_at_load() {
    // The extent now drives the cut for an unpartitioned rule too, so the load must check it there:
    // `within(0)` would ask the tick to drop everything older than `now`, and `within(T)` with no
    // declared unit or past `Caps::max_time_window` is the same broken promise the keyed posture
    // already refuses.
    let mut p = Policy::new(schema(true));
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("zero", Mode::Forbid, pattern::past(1, 4, hot))
            .on_kind(KIND)
            .within(0),
    );
    let out = load(&p, &caps(100), 1_024);
    let r = out
        .refusals
        .iter()
        .find(|r| r.rule_id == "zero")
        .unwrap_or_else(|| panic!("within(0) on an unpartitioned rule was not refused: {:?}", out.refusals));
    assert_eq!(r.kind, RefusalKind::WindowParams, "{:?}", r.kind);
    assert!(
        out.loaded.rules.iter().all(|r| r.id != "zero"),
        "the refused rule was loaded anyway"
    );

    // No declared time unit: the floor is uncomputable, and falling back to positions would evaluate
    // a different rule than the one the host wrote.
    let mut p = Policy::new(schema(false));
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("no_basis", Mode::Forbid, pattern::past(1, 4, hot))
            .on_kind(KIND)
            .within(100),
    );
    let out = load(&p, &Caps::default(), 1_024);
    let r = out
        .refusals
        .iter()
        .find(|r| r.rule_id == "no_basis")
        .unwrap_or_else(|| panic!("within(T) on an untimed schema was not refused: {:?}", out.refusals));
    assert_eq!(r.kind, RefusalKind::TimeBasisRequired, "{:?}", r.kind);

    // Wider than the declared ceiling: the same retention promise the keyed posture prices.
    let mut p = Policy::new(schema(true));
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("too_wide", Mode::Forbid, pattern::past(1, 4, hot))
            .on_kind(KIND)
            .within(500),
    );
    let out = load(&p, &caps(100), 1_024);
    let r = out
        .refusals
        .iter()
        .find(|r| r.rule_id == "too_wide")
        .unwrap_or_else(|| panic!("within(500) past max_time_window=100 was not refused: {:?}", out.refusals));
    assert_eq!(r.kind, RefusalKind::TimeWindowTooWide, "{:?}", r.kind);
    println!("load validates an unpartitioned within(T): WindowParams / TimeBasisRequired / TimeWindowTooWide");
}
