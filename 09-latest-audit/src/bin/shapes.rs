//! Next round of junco hogs on the TracePolicy path:
//!   deep  <kind> <depth> [fan]   compile an owned deep rule without cloning it
//!   rss   <kind> <k> <rules>     worst RSS per rule across rule shapes
//!   grow  <k> <len> <rounds>     memory retained by *using* a policy (cold scans)
//!   diag  <rules> <bytes>        diagnostic rendering cost when many rules fire
use history_semantics::{PolicyDecision, TracePolicy, TraceRule};
use history_store::{History, Store};
use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, Record, RegexExpr, Rule, RuleMode, TestExpr, Value,
};
use junco_policy::{
    fields::{ACTION, CLASS, PRINCIPAL, RESOURCE},
    Action,
};
use std::sync::Arc;
use std::time::Instant;

fn rss() -> usize {
    let s = std::fs::read_to_string("/proc/self/status").unwrap();
    for line in s.lines() {
        if let Some(rest) = line.strip_prefix("VmRSS:") {
            return rest
                .trim()
                .trim_end_matches(" kB")
                .parse::<usize>()
                .unwrap()
                * 1024;
        }
    }
    0
}

fn vsz() -> usize {
    let s = std::fs::read_to_string("/proc/self/statm").unwrap();
    s.split_whitespace()
        .next()
        .unwrap()
        .parse::<usize>()
        .unwrap()
        * 4096
}

fn cls(v: i64) -> TestExpr {
    TestExpr::atom(
        Comparison::Eq,
        AtomPattern::new(CLASS, Pattern::constant(v)),
    )
}

fn diag(_: &Record) -> (String, Vec<String>) {
    ("hit".to_owned(), Vec::new())
}

fn head() -> Head {
    Head::new([
        (PRINCIPAL, Pattern::variable("p")),
        (ACTION, Pattern::constant(Action::Edit)),
        (RESOURCE, Pattern::variable("r")),
    ])
}

fn rule(tail: RegexExpr) -> Rule {
    Rule::new(RuleMode::Forbid, head(), tail)
}

/// Builds the deep chain ITERATIVELY, so any overflow is the engine's, not the probe's.
fn nest(kind: &str, depth: usize, fan: usize, _k: usize) -> RegexExpr {
    let mut e = RegexExpr::test(cls(0));
    for _ in 0..depth {
        e = match kind {
            "union" => RegexExpr::union([e]),
            "concat" => RegexExpr::concat([e]),
            "intersect" => RegexExpr::intersect([e]),
            "not" => RegexExpr::complement(e),
            "star" => RegexExpr::star(e),
            _ => unreachable!(),
        };
    }
    let _ = fan;
    e
}

/// Rule shapes compared for retained memory per compiled rule.
fn shape(kind: &str, k: usize) -> RegexExpr {
    let tests = |n: usize| (0..n as i64).map(|i| RegexExpr::test(cls(i)));
    match kind {
        "trivial" => RegexExpr::test(cls(-1)),
        "union" => RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::union(tests(k)),
            RegexExpr::all(),
        ]),
        "star-union" => RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::star(RegexExpr::union(tests(k))),
            RegexExpr::all(),
        ]),
        "concat-star" => RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::concat((0..k).map(|_| {
                RegexExpr::star(RegexExpr::union([
                    RegexExpr::test(cls(0)),
                    RegexExpr::test(cls(1)),
                ]))
            })),
            RegexExpr::all(),
        ]),
        "intersect-star" => RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::intersect((0..k).map(|_| {
                RegexExpr::star(RegexExpr::union([
                    RegexExpr::test(cls(0)),
                    RegexExpr::test(cls(1)),
                ]))
            })),
            RegexExpr::all(),
        ]),
        "not-star" => RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::complement(RegexExpr::star(RegexExpr::union(tests(k)))),
            RegexExpr::all(),
        ]),
        "intersect-not" => RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::intersect(
                (0..k as i64).map(|i| RegexExpr::complement(RegexExpr::test(cls(i)))),
            ),
            RegexExpr::all(),
        ]),
        "nested-star" => RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::star(RegexExpr::star(RegexExpr::union(tests(k)))),
            RegexExpr::all(),
        ]),
        "wide-and" => RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::test(TestExpr::or(
                (0..k).map(|_| TestExpr::and([cls(0), cls(1), cls(2)])),
            )),
            RegexExpr::all(),
        ]),
        _ => unreachable!(),
    }
}

fn deep(kind: &str, depth: usize, fan: usize) {
    let stage = |m: &str| {
        eprintln!("    stage {m}");
    };
    let store = Arc::new(Store::new(4).unwrap());
    stage("build source rule (iterative)");
    let r = rule(nest(kind, depth, fan, 1));
    stage("compile");
    let t0 = Instant::now();
    let built = TracePolicy::new(store, [TraceRule::new(r, diag)]);
    let compile = t0.elapsed();
    let ms = compile.as_secs_f64() * 1e3;
    match &built {
        Ok(_) => println!(
            "  kind={kind:<10} depth={depth:>8} fan={fan:>3} compile={ms:>10.1}ms ACCEPTED rss={} vsz={}",
            rss(),
            vsz()
        ),
        Err(e) => println!("  kind={kind:<10} depth={depth:>8} fan={fan:>3} REJECTED: {e:?}"),
    }
    stage("drop compiled policy");
    drop(built);
    stage("done");
}

fn rss_per_rule(kind: &str, k: usize, n: usize) {
    let store = Arc::new(Store::new(4).unwrap());
    let r = rule(shape(kind, k));
    let base = rss();
    let t0 = Instant::now();
    let policy = match TracePolicy::new(
        Arc::clone(&store),
        (0..n).map(|_| TraceRule::new(r.clone(), diag)),
    ) {
        Ok(p) => p,
        Err(e) => {
            println!("  {kind:<14} k={k:>6} rules={n:>5} REJECTED: {e:?}");
            return;
        }
    };
    println!(
        "  {kind:<14} k={k:>6} rules={n:>5} compile={:>10.1}ms d_rss={:>12} ({:>10.0} B/rule) vsz={:>12}",
        t0.elapsed().as_secs_f64() * 1e3,
        rss() - base,
        (rss() - base) as f64 / n as f64,
        vsz(),
    );
    drop(policy);
}

/// Memory retained purely by deciding: one rule, cold scans over a fresh history each round.
fn grow(k: usize, len: usize, rounds: usize) {
    let store = Arc::new(Store::new(4).unwrap());
    let r = rule(shape("star-union", k));
    let mut history = History::new(Arc::clone(&store)).unwrap();
    for i in 0..len {
        history
            .push(Record::new([
                (PRINCIPAL, Value::Int((i % k.max(1)) as i64)),
                (ACTION, Action::Read.into()),
                (CLASS, Value::Int((i % k.max(1)) as i64)),
                (RESOURCE, Value::Int(0)),
            ]))
            .unwrap();
    }
    let mut policy = TracePolicy::new(Arc::clone(&store), [TraceRule::new(r, diag)]).unwrap();
    let base = rss();
    let mut marks = Vec::new();
    for round in 0..rounds {
        // A fresh candidate binding per round forces a cold scan of the history.
        let candidate = Record::new([
            (PRINCIPAL, Value::Int(round as i64)),
            (ACTION, Action::Edit.into()),
            (RESOURCE, Value::Int(0)),
        ]);
        let _ = policy.decide(&history, &candidate);
        if round % 16 == 0 || round == rounds - 1 {
            marks.push((round, rss()));
        }
    }
    let pairs: Vec<String> = marks
        .iter()
        .map(|(r, v)| format!("{r}:{}", v - base))
        .collect();
    println!(
        "  k={k:>5} len={len:>7} retained-by-round {}",
        pairs.join(" ")
    );
}

/// Diagnostics are rendered per denial: cost scales with rule count x payload size.
fn diagnostic(rules: usize, bytes: usize) {
    let store = Arc::new(Store::new(4).unwrap());
    // Every rule fires: the tail matches a single class-0 event anywhere in the history.
    let r = rule(RegexExpr::concat([
        RegexExpr::all(),
        RegexExpr::test(cls(0)),
        RegexExpr::all(),
    ]));
    let mut history = History::new(Arc::clone(&store)).unwrap();
    history
        .push(Record::new([
            (PRINCIPAL, Value::Int(0)),
            (ACTION, Action::Read.into()),
            (CLASS, Value::Int(0)),
            (RESOURCE, Value::Int(0)),
        ]))
        .unwrap();
    let payload = "d".repeat(bytes);
    let t0 = Instant::now();
    let mut policy = TracePolicy::new(
        Arc::clone(&store),
        (0..rules).map(|_| {
            let payload = payload.clone();
            TraceRule::new(r.clone(), move |_: &Record| (payload.clone(), Vec::new()))
        }),
    )
    .unwrap();
    let compile = t0.elapsed();
    let candidate = rec(0, Action::Edit, 0);
    let first = policy.decide(&history, &candidate).unwrap();
    let fired = matches!(first, PolicyDecision::Deny { .. });
    let t1 = Instant::now();
    let reps = 200;
    for _ in 0..reps {
        let _ = policy.decide(&history, &candidate);
    }
    println!(
        "  rules={rules:>5} diag_bytes={bytes:>6} compile={:>8.1}ms {:>11.1} ns/decision fired={fired}",
        compile.as_secs_f64() * 1e3,
        t1.elapsed().as_nanos() as f64 / reps as f64,
    );
}

fn rec(p: i64, a: Action, r: i64) -> Record {
    Record::new([
        (PRINCIPAL, Value::Int(p)),
        (ACTION, a.into()),
        (RESOURCE, Value::Int(r)),
        (CLASS, Value::Int(0)),
    ])
}

/// Candidate payload cost: one big string field, head-bound or not.
fn candidate(bytes: usize, head_bound: bool, rounds: usize) {
    let store = Arc::new(Store::new(4).unwrap());
    let bound = if head_bound { CLASS } else { RESOURCE };
    let r = Rule::new(
        RuleMode::Forbid,
        Head::new([
            (PRINCIPAL, Pattern::variable("p")),
            (ACTION, Pattern::constant(Action::Edit)),
            (bound, Pattern::variable("v")),
        ]),
        RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::test(TestExpr::atom(
                Comparison::Eq,
                AtomPattern::new(bound, Pattern::variable("v")),
            )),
            RegexExpr::all(),
        ]),
    );
    let history = History::new(Arc::clone(&store)).unwrap();
    let mut policy = TracePolicy::new(Arc::clone(&store), [TraceRule::new(r, diag)]).unwrap();
    let base = rss();
    let big = "z".repeat(bytes);
    let t0 = Instant::now();
    for _i in 0..rounds {
        // Same value every round: isolates per-decode cost, not interning growth.
        let candidate = Record::new([
            (PRINCIPAL, Value::Int(0)),
            (ACTION, Action::Edit.into()),
            (CLASS, Value::Int(0)),
            (RESOURCE, Value::Str(big.clone())),
        ]);
        let _ = policy.decide(&history, &candidate);
    }
    println!(
        "  bytes={bytes:>8} head_bound={head_bound:>5} d_rss={:>10} {:>10.1} ns/decision",
        rss() - base,
        t0.elapsed().as_nanos() as f64 / rounds as f64,
    );
}

/// Field-name registry growth: distinct names registered on one store, never evicted.
fn names(n: usize, distinct: bool) {
    let store = Arc::new(Store::new(4).unwrap());
    let base = rss();
    let mut total = 0usize;
    for i in 0..n {
        let field = if distinct {
            format!("f{i}")
        } else {
            "f0".to_owned()
        };
        match History::new(Arc::clone(&store)).unwrap().push(Record::new([
            (PRINCIPAL, Value::Int(0)),
            (field.as_str(), Value::Str("v".repeat(64))),
        ])) {
            Ok(_) => total += 1,
            Err(e) => {
                println!(
                    "  n={n:>7} distinct={distinct:>5} push #{total} failed: {e:?} d_rss={}",
                    rss() - base
                );
                return;
            }
        }
    }
    println!(
        "  n={n:>7} distinct={distinct:>5} pushed={total:>7} d_rss={:>12} ({:.1} B/name)",
        rss() - base,
        (rss() - base) as f64 / n as f64,
    );
}

/// Complement interacting with concatenation/union: does the compiler blow up?
/// Builds Not(<op>([Test(cls=0..k)])) and measures compile cost and RSS.
fn notx(k: usize, op: &str) {
    let base = rss();
    let store = Arc::new(Store::new(4).unwrap());
    let tests: Vec<RegexExpr> = (0..k)
        .map(|i| {
            RegexExpr::test(TestExpr::atom(
                Comparison::Eq,
                AtomPattern::new(CLASS, Pattern::constant(i as i64)),
            ))
        })
        .collect();
    let inner = if op == "union" {
        RegexExpr::union(tests.clone())
    } else {
        RegexExpr::concat(tests)
    };
    let rule = Rule::new(
        RuleMode::Forbid,
        Head::new([
            (PRINCIPAL, Pattern::variable("p")),
            (ACTION, Pattern::constant(Action::Edit)),
        ]),
        RegexExpr::complement(inner),
    );
    let hist_store = Arc::clone(&store);
    let t = Instant::now();
    let built = TracePolicy::new(store, [TraceRule::new(rule, diag)]);
    let ms = t.elapsed().as_secs_f64() * 1e3;
    match built {
        Ok(mut p) => {
            let v = p.decide(&History::new(hist_store).unwrap(), &rec(0, Action::Edit, 0));
            println!(
                "  {op:<6} k={k:>3} compile_ms={:>10.3} rss_delta_kb={:>9} verdict={}",
                ms,
                (rss() - base) / 1024,
                match v {
                    Ok(x) => format!("{:?}", x).chars().take(22).collect::<String>(),
                    Err(e) => format!("{e:?}"),
                }
            );
        }
        Err(e) => println!(
            "  {op:<6} k={k:>3} compile_ms={:>10.3} rss_delta_kb={:>9} REJECTED {e:?}",
            ms,
            (rss() - base) / 1024
        ),
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let cmd = a.get(1).map(String::as_str).unwrap_or("rss");
    let n = |i: usize, d: usize| a.get(i).and_then(|v| v.parse().ok()).unwrap_or(d);
    match cmd {
        "deep" => deep(
            a.get(2).map(String::as_str).unwrap_or("union"),
            n(3, 1_000),
            n(4, 1),
        ),
        "rss" => rss_per_rule(
            a.get(2).map(String::as_str).unwrap_or("trivial"),
            n(3, 0),
            n(4, 64),
        ),
        "grow" => grow(n(2, 8), n(3, 20_000), n(4, 64)),
        "diag" => diagnostic(n(2, 8), n(3, 256)),
        "cand" => candidate(
            n(2, 1024),
            a.get(3).map(String::as_str) == Some("yes"),
            n(4, 200),
        ),
        "names" => names(n(2, 10_000), a.get(3).map(String::as_str) == Some("yes")),
        "notx" => {
            let op = a.get(3).map(String::as_str).unwrap_or("concat").to_string();
            for k in [2, 4, 8, 12, 16, 24, 32] {
                notx(k, &op);
            }
        }
        other => {
            eprintln!("unknown command {other}");
            std::process::exit(2);
        }
    }
}
