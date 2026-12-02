//! TracePolicy-only memory and CPU hogs: `TracePolicy::new` + `decide(&History, &Record)`.
use history_semantics::{PolicyDecision, TracePolicy, TraceRule};
use history_store::{History, Store, StoreLimits};
use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, Record, RegexExpr, Rule, RuleMode, TestExpr, Value,
};
use junco_policy::{
    fields::{ACTION, HANDLE, PRINCIPAL, RESOURCE},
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

fn diag(_: &Record) -> (String, Vec<String>) {
    ("hit".to_owned(), Vec::new())
}

fn rec(p: i64, a: Action, r: i64) -> Record {
    Record::new([
        (PRINCIPAL, Value::Int(p)),
        (ACTION, a.into()),
        (RESOURCE, Value::Int(r)),
    ])
}

/// Forbid `p` editing anything after `p` read resource 0.
fn taint() -> Rule {
    let p = Pattern::variable("p");
    let read = TestExpr::and([
        TestExpr::atom(Comparison::Eq, AtomPattern::new(PRINCIPAL, p.clone())),
        TestExpr::atom(
            Comparison::Eq,
            AtomPattern::new(ACTION, Pattern::constant(Action::Read)),
        ),
        TestExpr::atom(
            Comparison::Eq,
            AtomPattern::new(RESOURCE, Pattern::constant(0)),
        ),
    ]);
    Rule::new(
        RuleMode::Forbid,
        Head::new([
            (PRINCIPAL, p),
            (ACTION, Pattern::constant(Action::Edit)),
            (RESOURCE, Pattern::variable("r")),
        ]),
        RegexExpr::concat([RegexExpr::all(), RegexExpr::test(read), RegexExpr::all()]),
    )
}

/// Retention of numeric history snapshots: one entry per (history, revision) decided.
fn snapshots(h: usize, len: usize, decides: usize, rules: usize, mlimit: Option<usize>) {
    let store = Arc::new(
        Store::with_limits(
            3,
            StoreLimits {
                rlimit: None,
                mlimit,
            },
        )
        .unwrap(),
    );
    let t0 = Instant::now();
    let mut policy = match TracePolicy::new(
        Arc::clone(&store),
        (0..rules).map(|_| TraceRule::new(taint(), diag)),
    ) {
        Ok(p) => p,
        Err(e) => {
            println!("  compile rejected: {e:?}");
            return;
        }
    };
    let compile = t0.elapsed();
    let base = rss();
    let mut verdicts = 0;
    for _ in 0..h {
        let mut history = History::new(Arc::clone(&store)).unwrap();
        for i in 0..len {
            history.push(rec(0, Action::Read, (i % 8) as i64)).unwrap();
            if decides > 1 && i % decides == 0 {
                if let Ok(PolicyDecision::Deny { .. }) =
                    policy.decide(&history, &rec(0, Action::Edit, 1))
                {
                    verdicts += 1;
                }
            }
        }
        if decides == 1 {
            if let Ok(PolicyDecision::Deny { .. }) =
                policy.decide(&history, &rec(0, Action::Edit, 1))
            {
                verdicts += 1;
            }
        }
        drop(history); // the histories themselves are transient; only the policy retains
    }
    println!(
        "  histories={h:>5} len={len:>6} decides/hs={decides:>4} rules={rules:>3} compile={:>9.1}ms d_rss={:>12} ({:>9.1} B/decision) vsz={:>12} verdicts={verdicts}",
        compile.as_secs_f64() * 1e3,
        rss() - base,
        (rss() - base) as f64 / (h * decides).max(1) as f64,
        vsz(),
    );
}

/// Candidate bytes: the string field is bound by the rule head, so it must be encoded.
fn interning(rounds: usize, fresh: bool, pad: usize) {
    let store = Arc::new(Store::new(4).unwrap());
    let rule = Rule::new(
        RuleMode::Forbid,
        Head::new([
            (PRINCIPAL, Pattern::variable("p")),
            (ACTION, Pattern::constant(Action::Edit)),
            (HANDLE, Pattern::variable("n")),
        ]),
        RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::test(TestExpr::and([TestExpr::atom(
                Comparison::Eq,
                AtomPattern::new(HANDLE, Pattern::variable("n")),
            )])),
            RegexExpr::all(),
        ]),
    );
    let history = History::new(Arc::clone(&store)).unwrap();
    let t0 = Instant::now();
    let mut policy = TracePolicy::new(Arc::clone(&store), [TraceRule::new(rule, diag)]).unwrap();
    let compile = t0.elapsed();
    let base = rss();
    let mut denials = 0;
    let mut errors = 0;
    for i in 0..rounds {
        let name = if fresh {
            format!("n-{i}-{}", "x".repeat(pad))
        } else {
            format!("n-{}", i % 16)
        };
        let candidate = Record::new([
            (PRINCIPAL, Value::Int(0)),
            (ACTION, Action::Edit.into()),
            (RESOURCE, Value::Int(0)),
            (HANDLE, Value::Str(name)),
        ]);
        match policy.decide(&history, &candidate) {
            Ok(PolicyDecision::Deny { .. }) => denials += 1,
            Ok(PolicyDecision::Grant) => {}
            Err(_) => errors += 1,
        }
    }
    println!(
        "  rounds={rounds:>7} fresh={fresh:>5} pad={pad:>4} compile={:>7.1}ms d_rss={:>12} ({:>8.1} B/round) denials={denials} errors={errors}",
        compile.as_secs_f64() * 1e3,
        rss() - base,
        (rss() - base) as f64 / rounds as f64,
    );
}

/// `All · Not(Union(k)) · All` and `All · Intersect(Not(a_i))_k · All`:
/// Graph bytes and construction credits are not elapsed-time limits.
fn complement(kind: &str, k: usize, len: usize) {
    let store = Arc::new(Store::new(3).unwrap());
    let inner = |i: i64| {
        RegexExpr::test(TestExpr::and([TestExpr::atom(
            Comparison::Eq,
            AtomPattern::new(RESOURCE, Pattern::constant(i)),
        )]))
    };
    let tail = match kind {
        "not-union" => RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::complement(RegexExpr::union((0..k as i64).map(inner))),
            RegexExpr::all(),
        ]),
        "intersect-not" => RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::intersect((0..k as i64).map(|i| RegexExpr::complement(inner(i)))),
            RegexExpr::all(),
        ]),
        "union" => RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::union((0..k as i64).map(inner)),
            RegexExpr::all(),
        ]),
        _ => unreachable!(),
    };
    let rule = Rule::new(
        RuleMode::Forbid,
        Head::new([
            (PRINCIPAL, Pattern::variable("p")),
            (ACTION, Pattern::constant(Action::Edit)),
            (RESOURCE, Pattern::variable("r")),
        ]),
        tail,
    );
    let mut history = History::new(Arc::clone(&store)).unwrap();
    for i in 0..len {
        history
            .push(rec(0, Action::Read, (i % k.max(1)) as i64))
            .unwrap();
    }
    let before_compile = rss();
    let t0 = Instant::now();
    let mut policy = match TracePolicy::new(Arc::clone(&store), [TraceRule::new(rule, diag)]) {
        Ok(p) => p,
        Err(e) => {
            println!("  {kind:<14} k={k:>5} REJECTED at compile: {e:?}");
            return;
        }
    };
    let compile = t0.elapsed();
    let after_compile = rss();
    let candidate = rec(0, Action::Edit, 0);
    if let Err(e) = policy.decide(&history, &candidate) {
        println!(
            "  {kind:<14} k={k:>5} compile={:>8.1}ms decide ERROR: {e:?}",
            compile.as_secs_f64() * 1e3
        );
        return;
    }
    let t1 = Instant::now();
    let mut denials = 0;
    let reps = 50;
    for _ in 0..reps {
        if let Ok(PolicyDecision::Deny { .. }) = policy.decide(&history, &candidate) {
            denials += 1;
        }
    }
    let per = t1.elapsed().as_nanos() as f64 / reps as f64;
    // Cold phase: 20 distinct principals => cursors miss => derivative work per decision.
    let reps2 = 60;
    let t2 = Instant::now();
    for i in 0..reps2 {
        let c = rec((i % 20) as i64, Action::Edit, 0);
        let _ = policy.decide(&history, &c);
    }
    let cold = t2.elapsed().as_nanos() as f64 / reps2 as f64;
    println!(
        "  {kind:<14} k={k:>5} compile={:>9.1}ms warm={:>10.1}ns cold_scan={:>12.1}ns rss_after_compile={:>10} denials={denials}/{reps}",
        compile.as_secs_f64() * 1e3,
        per,
        cold,
        after_compile as i64 - before_compile as i64,
    );
}

/// CPU: R rules x L history absence scan, with cursor caches warm per rule.
fn fanout(rules: usize, len: usize, keys: usize) {
    let store = Arc::new(Store::new(3).unwrap());
    let mut history = History::new(Arc::clone(&store)).unwrap();
    for i in 0..len {
        history.push(rec(0, Action::Edit, (i % 8) as i64)).unwrap();
    }
    let t0 = Instant::now();
    let mut policy = TracePolicy::new(
        Arc::clone(&store),
        (0..rules).map(|_| TraceRule::new(taint(), diag)),
    )
    .unwrap();
    let compile = t0.elapsed();
    let mut denials = 0;
    let reps = keys * 20;
    let t1 = Instant::now();
    for i in 0..reps {
        let candidate = rec((i % keys) as i64, Action::Edit, 0);
        if matches!(
            policy.decide(&history, &candidate).expect("decide"),
            PolicyDecision::Deny { .. }
        ) {
            denials += 1;
        }
    }
    println!(
        "  rules={rules:>4} len={len:>7} keys={keys:>3} compile={:>8.1}ms {:>12.1} ns/decision denials={denials}/{reps}",
        compile.as_secs_f64() * 1e3,
        t1.elapsed().as_nanos() as f64 / reps as f64,
    );
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let cmd = args.get(1).map(String::as_str).unwrap_or("snapshot");
    match cmd {
        "snapshot" => {
            // One arm per process: RSS deltas are otherwise masked by allocator reuse.
            let h: usize = args[2].parse().unwrap();
            let len: usize = args[3].parse().unwrap();
            let decides: usize = args[4].parse().unwrap();
            let rules: usize = args[5].parse().unwrap();
            let mlimit: Option<usize> = args.get(6).and_then(|v| v.parse().ok());
            snapshots(h, len, decides, rules, mlimit);
        }
        "intern" => {
            println!("candidate bytes bound by the rule head (encoded per decision)");
            interning(2_000, false, 0); // control: 16 reused names
            interning(2_000, true, 0);
            interning(20_000, true, 0);
            interning(20_000, true, 200);
        }
        "complement" => {
            println!(
                "complement/intersection shapes: compile and decision costs measured separately"
            );
            let only = args.get(2).map(String::as_str).unwrap_or("all");
            let len: usize = args.get(3).and_then(|v| v.parse().ok()).unwrap_or(4_000);
            let ks: Vec<usize> = args
                .get(4..)
                .map(|v| v.iter().filter_map(|s| s.parse().ok()).collect())
                .filter(|v: &Vec<usize>| !v.is_empty())
                .unwrap_or_else(|| vec![8, 16, 24, 32, 48, 64, 96]);
            if only == "all" || only == "union" {
                for k in [8usize, 64] {
                    complement("union", k, len);
                }
            }
            if only == "all" || only == "not-union" {
                for k in [8usize, 32, 64, 128] {
                    complement("not-union", k, len);
                }
            }
            if only == "all" || only == "intersect-not" {
                for k in ks {
                    complement("intersect-not", k, len);
                }
            }
        }
        "rules" => {
            // RSS/VSZ held by N rules inside one TracePolicy (one arm per process).
            let n: usize = args[2].parse().unwrap();
            let k: usize = args[3].parse().unwrap();
            let store = Arc::new(Store::new(3).unwrap());
            let rule = if k == 0 {
                taint()
            } else {
                Rule::new(
                    RuleMode::Forbid,
                    Head::new([
                        (PRINCIPAL, Pattern::variable("p")),
                        (ACTION, Pattern::constant(Action::Edit)),
                        (RESOURCE, Pattern::variable("r")),
                    ]),
                    RegexExpr::concat([
                        RegexExpr::all(),
                        RegexExpr::intersect((0..k as i64).map(|i| {
                            RegexExpr::complement(RegexExpr::test(TestExpr::and([TestExpr::atom(
                                Comparison::Eq,
                                AtomPattern::new(RESOURCE, Pattern::constant(i)),
                            )])))
                        })),
                        RegexExpr::all(),
                    ]),
                )
            };
            let base = rss();
            let t0 = Instant::now();
            let made = match TracePolicy::new(
                Arc::clone(&store),
                (0..n).map(|_| TraceRule::new(rule.clone(), diag)),
            ) {
                Ok(_p) => n,
                Err(e) => {
                    println!("  n={n} k={k} compile failed: {e:?}");
                    return;
                }
            };
            let compile = t0.elapsed();
            println!(
                "  rules={made:>6} k={k:>4} compile={:>10.1}ms d_rss={:>12} ({:>8.0} B/rule) vsz={:>12}",
                compile.as_secs_f64() * 1e3,
                rss() - base,
                (rss() - base) as f64 / made as f64,
                vsz(),
            );
        }
        "fanout" => {
            println!("absence scan: cost = rules x history length once cursors thrash");
            for rules in [1usize, 4, 16, 64] {
                fanout(rules, 20_000, 20);
            }
            for len in [2_000usize, 20_000, 80_000] {
                fanout(16, len, 20);
            }
            fanout(16, 20_000, 1); // control: fits the 16-cursor cache
        }
        other => {
            eprintln!("unknown command {other}");
            std::process::exit(2);
        }
    }
}
