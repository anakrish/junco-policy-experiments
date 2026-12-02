use history_semantics::{PolicyDecision, TracePolicy, TraceRule};
use history_store::{History, Store, StoreLimits};
use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, Record, RegexExpr, Rule, RuleMode, TestExpr, Value,
};
use junco_policy::{
    fields::{ACTION, PRINCIPAL, RESOURCE},
    Action, RulePolicy, RuleSet,
};
use std::{sync::Arc, time::Instant};

fn test(value: i64) -> RegexExpr {
    RegexExpr::test(TestExpr::atom(
        Comparison::Eq,
        AtomPattern::new(RESOURCE, Pattern::constant(value)),
    ))
}

fn rule(tail: RegexExpr) -> Rule {
    Rule::new(
        RuleMode::Forbid,
        Head::new([
            (PRINCIPAL, Pattern::variable("p")),
            (ACTION, Pattern::constant(Action::Edit)),
            (RESOURCE, Pattern::variable("r")),
        ]),
        tail,
    )
}

fn diagnostic(_: &Record) -> (String, Vec<String>) {
    ("hit".into(), Vec::new())
}

fn union(width: usize) -> Rule {
    rule(RegexExpr::concat([
        RegexExpr::all(),
        RegexExpr::star(RegexExpr::union((0..width).map(|i| test(i as i64)))),
        RegexExpr::all(),
    ]))
}

fn candidate(action: Action, resource: i64) -> Record {
    Record::new([
        (PRINCIPAL, Value::Int(0)),
        (ACTION, action.into()),
        (RESOURCE, Value::Int(resource)),
    ])
}

fn deep(kind: &str, depth: usize, limit: Option<u64>, clone_source: bool) {
    let store = Arc::new(
        Store::with_limits(
            3,
            StoreLimits {
                rlimit: limit,
                mlimit: None,
            },
        )
        .unwrap(),
    );
    let mut tail = test(0);
    for _ in 0..depth {
        tail = match kind {
            "not" => RegexExpr::complement(tail),
            "star" => RegexExpr::star(tail),
            "union" => RegexExpr::union([tail]),
            "concat" => RegexExpr::concat([tail]),
            "intersect" => RegexExpr::intersect([tail]),
            _ => panic!("unknown shape"),
        };
    }
    let source = rule(tail);
    let source = if clone_source {
        eprintln!("stage source clone BEFORE compiler entry");
        let copied = source.clone();
        source.dispose();
        copied
    } else {
        source
    };
    eprintln!("stage compile kind={kind} depth={depth} rlimit={limit:?}");
    let start = Instant::now();
    let built = TracePolicy::new(store, [TraceRule::new(source, diagnostic)]);
    println!(
        "kind={kind} depth={depth} rlimit={limit:?} compile_ms={:.3} result={}",
        start.elapsed().as_secs_f64() * 1e3,
        match &built {
            Ok(_) => "ACCEPTED".to_owned(),
            Err(error) => format!("{error:?}"),
        },
    );
    drop(built);
    eprintln!("stage done");
}

fn timings(width: usize, len: usize) {
    let store = Arc::new(Store::new(3).unwrap());
    let mut history = History::new(store.clone()).unwrap();
    for i in 0..len {
        history
            .push(candidate(Action::Read, (i % width) as i64))
            .unwrap();
    }
    let event = candidate(Action::Edit, 0);
    let source = union(width);
    let baseline_charge = store.graph_bytes();
    let start = Instant::now();
    let mut policy = TracePolicy::new(store.clone(), [TraceRule::new(source, diagnostic)]).unwrap();
    let compile = start.elapsed();
    let charge = store.graph_bytes() - baseline_charge;
    let start = Instant::now();
    assert!(matches!(
        policy.decide(&history, &event).unwrap(),
        PolicyDecision::Deny { .. }
    ));
    let first = start.elapsed();
    let start = Instant::now();
    for _ in 0..1000 {
        assert!(matches!(
            policy.decide(&history, &event).unwrap(),
            PolicyDecision::Deny { .. }
        ));
    }
    let warm_ns = start.elapsed().as_nanos() as f64 / 1000.0;
    let wrapper =
        RulePolicy::new().rule(RuleSet::new(vec![TraceRule::new(union(width), diagnostic)]));
    let start = Instant::now();
    let denial = wrapper.decide(&history, &event);
    let wrapper_time = start.elapsed();
    assert_eq!(
        denial.expect("wrapper should deny").failed_precondition,
        "hit",
    );
    println!(
        "width={width} len={len} compile_us={:.1} first_decide_us={:.1} warm_ns={warm_ns:.1} actual_wrapper_us={:.1} graph_charge={charge}",
        compile.as_secs_f64() * 1e6,
        first.as_secs_f64() * 1e6,
        wrapper_time.as_secs_f64() * 1e6,
    );
}

fn complement(width: usize, limit: Option<u64>) {
    let store = Arc::new(
        Store::with_limits(
            3,
            StoreLimits {
                rlimit: limit,
                mlimit: None,
            },
        )
        .unwrap(),
    );
    let source = rule(RegexExpr::concat([
        RegexExpr::all(),
        RegexExpr::intersect((0..width).map(|i| RegexExpr::complement(test(i as i64)))),
        RegexExpr::all(),
    ]));
    let start = Instant::now();
    match TracePolicy::new(store.clone(), [TraceRule::new(source, diagnostic)]) {
        Ok(mut policy) => {
            let compile = start.elapsed();
            let mut history = History::new(store).unwrap();
            history.push(candidate(Action::Read, 0)).unwrap();
            println!(
                "intersect-not width={width} rlimit={limit:?} compile_ms={:.2} decide={:?}",
                compile.as_secs_f64() * 1e3,
                policy.decide(&history, &candidate(Action::Edit, 0)),
            );
        }
        Err(error) => println!(
            "intersect-not width={width} rlimit={limit:?} compile_ms={:.2} REJECTED={error:?}",
            start.elapsed().as_secs_f64() * 1e3,
        ),
    }
}

fn payload(bytes: usize) {
    let store = Arc::new(Store::new(4).unwrap());
    let history = History::new(store.clone()).unwrap();
    let mut policy = TracePolicy::new(store, [TraceRule::new(rule(test(0)), diagnostic)]).unwrap();
    let event = Record::new([
        (PRINCIPAL, Value::Int(0)),
        (ACTION, Action::Edit.into()),
        (RESOURCE, Value::Int(0)),
        ("unused", Value::Str("z".repeat(bytes))),
    ]);
    assert_eq!(policy.decide(&history, &event), Ok(PolicyDecision::Grant));
    let start = Instant::now();
    for _ in 0..1000 {
        assert_eq!(policy.decide(&history, &event), Ok(PolicyDecision::Grant));
    }
    println!(
        "prebuilt_candidate unused_bytes={bytes} engine_only_ns={:.1}",
        start.elapsed().as_nanos() as f64 / 1000.0,
    );
}

fn shared_domain() {
    let store = Arc::new(Store::new(1).unwrap());
    let mut history = History::new(store.clone()).unwrap();
    let mut first_error = None;
    for i in 0..300 {
        let event = Record::new([("value", Value::Str(format!("{i}-{}", "x".repeat(4096))))]);
        if let Err(error) = history.push(event) {
            first_error = Some((i, error));
            break;
        }
    }
    println!("original store first_error={first_error:?}");
    drop(history);
    drop(store);
    let fresh = Arc::new(Store::new(1).unwrap());
    let mut history = History::new(fresh).unwrap();
    println!(
        "fresh same-arity store new_value={:?}",
        history.push(Record::new([("value", Value::Str("y".repeat(4096)))])),
    );
    println!(
        "fresh same-arity store existing_value={:?}",
        history.push(Record::new([(
            "value",
            Value::Str(format!("0-{}", "x".repeat(4096))),
        )])),
    );
}

fn missing_fields() {
    let store = Arc::new(Store::new(3).unwrap());
    let history = History::new(store.clone()).unwrap();
    let source = Rule::new(
        RuleMode::Forbid,
        Head::new([
            (ACTION, Pattern::constant(Action::Edit)),
            (RESOURCE, Pattern::constant(0)),
        ]),
        RegexExpr::all(),
    );
    let mut trace = TracePolicy::new(store, [TraceRule::new(source.clone(), diagnostic)]).unwrap();
    let wrapper = RulePolicy::new().rule(RuleSet::new(vec![TraceRule::new(source, diagnostic)]));
    for (name, resource) in [
        ("matching", Some(Value::Int(0))),
        ("different_same_type", Some(Value::Int(1))),
        ("absent", None),
        ("wrong_type", Some(Value::Str("wrong".into()))),
    ] {
        let mut fields = vec![(ACTION, Action::Edit.into())];
        if let Some(value) = resource {
            fields.push((RESOURCE, value));
        }
        let event = Record::new(fields);
        println!(
            "{name}: trace={:?} wrapper={:?}",
            trace.decide(&history, &event),
            wrapper.decide(&history, &event),
        );
    }
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("deep") | Some("clone") => deep(
            &args[2],
            args[3].parse().unwrap(),
            args.get(4).map(|s| s.parse().unwrap()),
            args[1] == "clone",
        ),
        Some("timings") => {
            for len in [4000, 20000] {
                for width in [64, 256, 768] {
                    timings(width, len);
                }
            }
        }
        Some("limits") => {
            for width in [8, 44, 48] {
                for limit in [None, Some(128), Some(1024), Some(10000)] {
                    complement(width, limit);
                }
            }
        }
        Some("payload") => {
            for bytes in [1024, 65536] {
                payload(bytes);
            }
        }
        Some("sharing") => shared_domain(),
        Some("presence") => missing_fields(),
        _ => panic!("expected deep, clone, timings, limits, payload, sharing, or presence"),
    }
}
