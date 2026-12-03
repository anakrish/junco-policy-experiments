// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

// E7 (junco side) — the same trace, the same candidate grid, junco's own constructs.
//
// Both adapters use integer (who, where, n) values. An own event matches BOTH key
// coordinates; a different resource neither supplies a match nor ages this key's matches.
// Tail: All · Test(own AND n=1) · UNION(k=0..3) N* (O N*)^k, with N = not own.
//
// A128/A512 rebuild a caller-managed fixed-position window each round. This changes
// history identity and is not Junco's memory-driven retention strategy. B keeps the
// complete stream. StoreLimits are optional, explicit, and included in row labels.
//
// Optional third argument `<budgets>` is a colon-separated list of `mlimit=<bytes>` /
// `rlimit=<units>`, appended to every tag as `arm::mlimit_<b>_rlimit_<u>` so a budgeted row
// can never be merged with the un-budgeted one.
//
//   junco_e7 [trace_dir] [arm] [budgets]    defaults: results/e7-trace, A128, ""
#[path = "../common.rs"]
mod common;
#[path = "../e7_common.rs"]
mod e7;

use history_semantics::{PolicyDecision, TracePolicy, TraceRule};
use history_store::{History, Store, StoreLimits};
use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, Record, RegexExpr, Rule, RuleMode, TestExpr, Value,
};
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::sync::Arc;
use std::time::Instant;

/// The three fields this workload uses. `Store::new` takes the MAX number of distinct field
/// names, shared by rules and records; naming it keeps a capacity refusal from looking like a
// result.
const FIELD_CAPACITY: usize = 3;
const PRINCIPAL: &str = "who";
const RESOURCE: &str = "where";
const ACTION: &str = "n";

fn mk(who: i64, where_: i64, n: i64) -> Record {
    Record::new([
        (PRINCIPAL, Value::int(who)),
        (RESOURCE, Value::int(where_)),
        (ACTION, Value::int(n)),
    ])
}

fn own_p() -> TestExpr {
    TestExpr::and([
        TestExpr::atom(
            Comparison::Eq,
            AtomPattern::new(PRINCIPAL, Pattern::variable("p")),
        ),
        TestExpr::atom(
            Comparison::Eq,
            AtomPattern::new(RESOURCE, Pattern::variable("r")),
        ),
    ])
}

fn not_own_p() -> TestExpr {
    TestExpr::or([
        TestExpr::atom(
            Comparison::Neq,
            AtomPattern::new(PRINCIPAL, Pattern::variable("p")),
        ),
        TestExpr::atom(
            Comparison::Neq,
            AtomPattern::new(RESOURCE, Pattern::variable("r")),
        ),
    ])
}

fn own_match_p() -> TestExpr {
    TestExpr::and(vec![
        own_p(),
        TestExpr::atom(
            Comparison::Eq,
            AtomPattern::new(ACTION, Pattern::constant(Value::int(1))),
        ),
    ])
}

/// `N* (O N*)^k` — words containing at most `k` own events.
fn at_most_own(k: usize) -> RegexExpr {
    let mut parts = vec![RegexExpr::star(RegexExpr::test(not_own_p()))];
    for _ in 0..k {
        parts.push(RegexExpr::test(own_p()));
        parts.push(RegexExpr::star(RegexExpr::test(not_own_p())));
    }
    RegexExpr::concat(parts)
}

fn tail() -> RegexExpr {
    RegexExpr::concat(vec![
        RegexExpr::all(),
        RegexExpr::test(own_match_p()),
        RegexExpr::union((0usize..=3).map(at_most_own)),
    ])
}

fn rule() -> Rule {
    Rule::new(
        RuleMode::Forbid,
        Head::new([
            (PRINCIPAL, Pattern::variable("p")),
            (ACTION, Pattern::variable("a")),
            (RESOURCE, Pattern::variable("r")),
        ]),
        tail(),
    )
}

fn trace_rule() -> TraceRule {
    TraceRule::new(rule(), |e: &Record| {
        (
            format!(
                "junco rule=hot_key key=({},r{})",
                field(e, PRINCIPAL),
                field(e, RESOURCE)
            ),
            Vec::new(),
        )
    })
}

/// A record field as text, without `Value`'s `Debug` quoting, for the diagnostic label.
fn field(r: &Record, name: &str) -> String {
    match r.get(name) {
        Some(Value::Str(s)) => s.clone(),
        Some(Value::Int(i)) => i.to_string(),
        None => "<absent>".to_string(),
    }
}

/// Structural size of the rendered rule. Harness-side arithmetic, NOT engine-reported.
fn nodes(r: &RegexExpr) -> usize {
    1 + match r {
        RegexExpr::Union(v) | RegexExpr::Concat(v) | RegexExpr::Intersect(v) => {
            v.iter().map(nodes).sum::<usize>()
        }
        RegexExpr::Star(b) | RegexExpr::Not(b) => nodes(b),
        RegexExpr::Test(t) => test_nodes(t),
        _ => 0,
    }
}

fn test_nodes(t: &TestExpr) -> usize {
    1 + match t {
        TestExpr::And(v) | TestExpr::Or(v) => v.iter().map(test_nodes).sum::<usize>(),
        _ => 0,
    }
}

fn fnv(text: &str) -> u32 {
    let mut h: u32 = 2_166_136_261;
    for b in text.bytes() {
        h ^= b as u32;
        h = h.wrapping_mul(16_777_619);
    }
    h
}

#[derive(Default)]
struct Shape {
    decisions: u64,
    denied: u64,
    errors: u64,
    costs: Vec<u128>,
}

struct Tally {
    asks: u64,
    denied: u64,
    errors: u64,
}

/// `mlimit=<bytes>:rlimit=<units>` (either half optional, order-free).
fn parse_budgets(spec: &str) -> StoreLimits {
    let mut limits = StoreLimits {
        mlimit: None,
        rlimit: None,
    };
    for part in spec.split(':').filter(|p| !p.is_empty()) {
        let (k, v) = part.split_once('=').unwrap_or_else(|| {
            panic!("bad budget spec `{part}` (expected mlimit=<bytes> or rlimit=<units>)")
        });
        match k {
            "mlimit" => limits.mlimit = Some(v.parse::<usize>().expect("mlimit bytes")),
            "rlimit" => limits.rlimit = Some(v.parse::<u64>().expect("rlimit units")),
            other => panic!("unknown budget `{other}` (mlimit | rlimit)"),
        }
    }
    limits
}

fn budget_tag(spec: &str) -> String {
    if spec.is_empty() {
        String::new()
    } else {
        format!("::{}", spec.replace('=', "_").replace(':', "_"))
    }
}

fn main() {
    common::self_limits();
    let mut args = std::env::args().skip(1);
    let dir = args
        .next()
        .unwrap_or_else(|| "results/e7-trace".to_string());
    let arm = args.next().unwrap_or_else(|| "A128".to_string());
    let budget_spec = args.next().unwrap_or_default();
    let window: Option<usize> = match arm.as_str() {
        "A128" => Some(128),
        "A512" => Some(512),
        "B" => None,
        other => panic!("unknown arm `{other}` (A128 | A512 | B)"),
    };
    // A budgeted row is a different row: its tags carry the budget so no table can merge it
    // with the un-budgeted run of the same posture.
    let label = format!("{arm}{}", budget_tag(&budget_spec));
    let limits = parse_budgets(&budget_spec);

    let t = tail();
    common::kv(
        "e7_config",
        &format!(
            "engine=junco arm={label} rule_nodes={} head=({PRINCIPAL}=?p,{ACTION}=?a,{RESOURCE}=?r) \
             mode=Forbid tail=All.TEST(own AND pred).UNION(k=0..3).N*(O*N*)^k \
             field_capacity={FIELD_CAPACITY} window_enforcement={}",
            nodes(&t),
            match window {
                Some(w) => format!("caller ring of last {w} events + History::from_events per round"),
                None => "none: the whole stream is retained".to_string(),
            },
        ),
    );
    // The budget configuration this process ran under, published before any number.
    common::kv(
        "e7_budgets",
        &format!(
            "engine=junco arm={label} requested {{ mlimit={} rlimit={} }} \
             store_reported {{ mlimit={} rlimit={} }} \
             semantics=mlimit:store-wide accounted bytes shared by interned graph + retained \
             history (graph half = mlimit/2); rlimit:regex constructors per rule at compile AND \
             concrete node visits per rule per event at match; source=history_store::StoreLimits \
             (junco 06a887e, 9fe1eb3)",
            limits.mlimit.map_or("none".to_string(), |v| v.to_string()),
            limits.rlimit.map_or("none".to_string(), |v| v.to_string()),
            limits.mlimit.map_or("none".to_string(), |v| v.to_string()),
            limits.rlimit.map_or("none".to_string(), |v| v.to_string()),
        ),
    );

    let store = Arc::new(
        Store::with_limits(FIELD_CAPACITY, limits).expect("store construction must not fail"),
    );
    let mut history = History::new(Arc::clone(&store)).expect("history");
    let mut policy = match TracePolicy::new(Arc::clone(&store), vec![trace_rule()]) {
        Ok(p) => p,
        Err(e) => {
            println!("REFUSE side=junco arm={label} site=TracePolicy::new error={e:?}");
            println!("FATAL side=junco arm={label} compile refused — no numbers follow");
            std::process::exit(5);
        }
    };

    let ops = e7::load_trace(&format!("{dir}/trace.jsonl"));
    let grid: HashMap<String, e7::Cand> = e7::load_grid(&format!("{dir}/candidates.json"))
        .into_iter()
        .map(|c| (c.id.clone(), c))
        .collect();

    let mut ring: VecDeque<Record> = VecDeque::new();
    let mut shapes: BTreeMap<String, Shape> = BTreeMap::new();
    let mut seen: HashSet<(i64, i64)> = HashSet::new();
    let mut registry: HashSet<(String, u32)> = HashSet::new();
    let mut refusal_registry: HashSet<String> = HashSet::new();

    let mut make_ns: Vec<u128> = Vec::new();
    let mut candidate_make_ns: Vec<u128> = Vec::new();
    let mut push_ns: Vec<u128> = Vec::new();
    let mut refresh_ns: Vec<u128> = Vec::new();
    let mut events = 0usize;
    let mut cuts = 0usize;
    let mut last_round = usize::MAX;
    let mut pending = 0usize;
    let mut tally = Tally {
        asks: 0,
        denied: 0,
        errors: 0,
    };

    for op in &ops {
        match op {
            e7::Op::Ev(e) => {
                // Named records own their field names even when all values are integers.
                let t = Instant::now();
                let ev = mk(e.who, e.where_, e.n);
                // Keeping the ring means a second owned copy of the record; charged to the same
                // caller-side bucket as construction, never to `push`.
                let ring_copy = window.map(|_| ev.clone());
                make_ns.push(t.elapsed().as_nanos());
                let t = Instant::now();
                if let Err(err) = history.push(ev) {
                    println!("REFUSE side=junco arm={label} site=History::push event={e:?} error={err:?}");
                    println!("FATAL side=junco arm={label} ingest refused at event {events} — no numbers follow");
                    std::process::exit(4);
                }
                push_ns.push(t.elapsed().as_nanos());
                if let Some(rc) = ring_copy {
                    ring.push_back(rc);
                    if ring.len() > window.unwrap() {
                        ring.pop_front();
                    }
                }
                events += 1;
                pending += 1;
            }
            e7::Op::Cut { .. } => {
                cuts += 1;
                // Explicit fixed-position front cuts are caller-managed in this adapter.
                // Memory-driven retention is a different Junco configuration, not timed here.
            }
            e7::Op::Ask {
                cand,
                round,
                sample,
            } => {
                if *round != last_round {
                    if window.is_some() && pending > 0 {
                        let t = Instant::now();
                        let fresh = match History::from_events(
                            Arc::clone(&store),
                            ring.iter().cloned(),
                        ) {
                            Ok(h) => h,
                            Err(err) => {
                                println!(
                                    "REFUSE side=junco arm={label} site=History::from_events \
                                     ring_len={} error={err:?}",
                                    ring.len()
                                );
                                println!(
                                    "FATAL side=junco arm={label} window refresh refused — no numbers follow"
                                );
                                std::process::exit(4);
                            }
                        };
                        history = fresh;
                        refresh_ns.push(t.elapsed().as_nanos());
                        pending = 0;
                    }
                    last_round = *round;
                }
                let c = grid.get(cand).expect("candidate in grid");
                let key_tuple = (c.who, c.where_);
                let key = format!(
                    "{}_{}",
                    c.shape,
                    if seen.contains(&key_tuple) {
                        "warm"
                    } else {
                        "cold"
                    }
                );
                let sh = shapes.entry(key).or_default();
                let t = Instant::now();
                let cand_ev = mk(c.who, c.where_, c.n);
                candidate_make_ns.push(t.elapsed().as_nanos());
                let t = Instant::now();
                let d = policy.decide(&history, &cand_ev);
                sh.costs.push(t.elapsed().as_nanos());
                sh.decisions += 1;
                tally.asks += 1;
                seen.insert(key_tuple);
                let (label_v, rendered) = match d {
                    Ok(PolicyDecision::Grant) => ("allow", "grant".to_string()),
                    Ok(PolicyDecision::Deny {
                        failed_precondition,
                        allowed_fixes,
                    }) => {
                        sh.denied += 1;
                        tally.denied += 1;
                        (
                            "deny",
                            format!(
                                "deny({failed_precondition}|fixes={})",
                                allowed_fixes.join(",")
                            ),
                        )
                    }
                    Err(e) => {
                        sh.errors += 1;
                        tally.errors += 1;
                        let text = format!("engine_error({e:?})");
                        // Every engine-side refusal/degradation, verbatim, once per distinct
                        // text. A `Limit(...)` here is the new work/memory budget saying no.
                        if refusal_registry.insert(text.clone()) {
                            println!("REFUSE side=junco arm={label} site=TracePolicy::decide error={text}");
                        }
                        ("error", text)
                    }
                };
                let rd = fnv(&rendered);
                println!(
                    "VERD side=junco arm={label} round={round} cand={cand} v={label_v} rd={rd:x} sample={sample} hist_len={}",
                    history.len()
                );
                if !registry.contains(&(cand.clone(), rd)) {
                    registry.insert((cand.clone(), rd));
                    println!("REASON side=junco arm={label} cand={cand} rd={rd:x} text={rendered}");
                }
            }
        }
    }

    for (name, s) in &shapes {
        common::samples(&format!("e7u_{label}_{name}"), &s.costs);
        common::kv(
            &format!("e7u_{label}_{name}"),
            &format!(
                "engine=junco n={} median_ns={} deny={} errors={} engine_counters=not-reachable-via-TracePolicy \
                 (junco 06a887e still keeps WorkCounters {{ events, derivative_misses, event_classes, \
                 successor_hits, successor_misses, guard_hits }} behind cfg(any(test, feature = \
                 \"test-util\")) on CompiledRule/RuleRuntime; the public entry point measured here is \
                 TracePolicy::decide, which exposes no counter accessors. The junco side of E7 is wall \
                 clock only; the only public work surface at this pin is the rlimit budget itself \
                 (LimitError::ResourceLimitExceeded {{ used, limit }} reports used == limit, never the \
                 real count), so work per decision is bounded by refusal sweeps, not counted.)",
                s.decisions,
                common::median(&s.costs),
                s.denied,
                s.errors,
            ),
        );
    }

    common::samples(&format!("e7u_{label}_ingest_make_record"), &make_ns);
    common::samples(
        &format!("e7u_{label}_candidate_make_record"),
        &candidate_make_ns,
    );
    common::samples(&format!("e7u_{label}_ingest_push"), &push_ns);
    if !refresh_ns.is_empty() {
        common::samples(&format!("e7u_{label}_ingest_window_refresh"), &refresh_ns);
    }
    let make_total: u128 = make_ns.iter().sum();
    let push_total: u128 = push_ns.iter().sum();
    let refresh_total: u128 = refresh_ns.iter().sum();
    common::kv(
        "e7u_ingest",
        &format!(
            "engine=junco arm={label} events={events} cuts={cuts} refreshes={} \
             make_records_built={} make_record_ns_per_record={} push_ns_per_event={} window_refresh_ns_per_event={} \
             ingest_ns_per_event_engine_owned={} ingest_ns_per_event_including_record_construction={} \
             per_key_state_reposts=none(junco keeps no per-key state directory) \
             retention_op={} history_len={}",
            refresh_ns.len(),
            make_ns.len(),
            // Event construction includes the ring copy, but never candidate construction.
            make_total / make_ns.len().max(1) as u128,
            push_total / events.max(1) as u128,
            refresh_total / events.max(1) as u128,
            (push_total + refresh_total) / events.max(1) as u128,
            (push_total + refresh_total + make_total) / events.max(1) as u128,
            match window {
                Some(w) => format!("History::from_events(last {w}) once per round"),
                None => "none(adapter retains the complete stream)".to_string(),
            },
            history.len(),
        ),
    );

    common::kv(
        "e7u_verdicts",
        &format!(
            "engine=junco arm={label} asks={} deny={} error={} allow={}",
            tally.asks,
            tally.denied,
            tally.errors,
            tally.asks - tally.denied - tally.errors
        ),
    );
    common::kv(
        "e7u_bytes",
        &format!(
            "engine=junco arm={label} rss_kib={rss} history_len={hlen} events_ingested={events} \
             engine_reported_history_bytes={hb} engine_reported_graph_bytes={gb} store_limits={{ mlimit={mlimit} rlimit={rlimit} }} \
             (NEW at 06a887e: history_bytes/graph_bytes are public on Store, so junco's bytes are no \
             longer RSS-only; `683cfeb` published no equivalent counter)",
            rss = common::rss_kib(),
            hlen = history.len(),
            hb = store.history_bytes(),
            gb = store.graph_bytes(),
            mlimit = store.limits().mlimit.map_or("none".to_string(), |v| v.to_string()),
            rlimit = store.limits().rlimit.map_or("none".to_string(), |v| v.to_string()),
        ),
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn newest_four_own_events_use_both_key_coordinates() {
        let cases = [
            (vec![(100, 1, 1)], false),
            (vec![(101, 0, 1)], false),
            (vec![(100, 0, 1)], true),
            (
                vec![(100, 0, 1), (100, 0, 0), (100, 0, 0), (100, 0, 0)],
                true,
            ),
            (
                vec![
                    (100, 0, 1),
                    (100, 0, 0),
                    (100, 0, 0),
                    (100, 0, 0),
                    (100, 0, 0),
                ],
                false,
            ),
            (
                vec![
                    (100, 0, 1),
                    (100, 1, 0),
                    (100, 1, 0),
                    (100, 1, 0),
                    (100, 1, 0),
                ],
                true,
            ),
        ];
        for (events, denied) in cases {
            let store = Arc::new(Store::new(FIELD_CAPACITY).expect("store"));
            let mut history = History::new(Arc::clone(&store)).expect("history");
            let mut policy = TracePolicy::new(store, vec![trace_rule()]).expect("rule");
            for (who, where_, n) in &events {
                history.push(mk(*who, *where_, *n)).expect("event");
            }
            let decision = policy.decide(&history, &mk(100, 0, 0)).expect("decision");
            assert_eq!(
                matches!(decision, PolicyDecision::Deny { .. }),
                denied,
                "{events:?}"
            );
        }
    }
}
