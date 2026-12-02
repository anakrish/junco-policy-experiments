//! Retained memory per compiled rule and per interned name.
//! Controls: trivial vs state-heavy rules, reused vs fresh names, and the opt-in
//! StoreLimits { mlimit } that turns the same growth into an error.
use history_semantics::{TracePolicy, TraceRule, Validator};
use history_store::{History, Store, StoreLimits};
use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, Record, RegexExpr, Rule, RuleMode, TestExpr, Value,
};
use junco_policy::{
    fields::{ACTION, HANDLE, PRINCIPAL, RESOURCE},
    Action,
};
use std::sync::Arc;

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
        .nth(0)
        .unwrap()
        .parse::<usize>()
        .unwrap()
        * 4096
}

fn diag(_: &Record) -> (String, Vec<String>) {
    ("d".to_owned(), Vec::new())
}

/// A rule with essentially no structure: All over everything.
fn trivial_rule() -> Rule {
    Rule::new(
        RuleMode::Forbid,
        Head::new([
            (PRINCIPAL, Pattern::variable("p")),
            (ACTION, Pattern::constant(Action::Edit)),
            (RESOURCE, Pattern::variable("r")),
        ]),
        RegexExpr::test(TestExpr::and([cls(-1)])),
    )
}

fn cls(v: i64) -> TestExpr {
    TestExpr::atom(
        Comparison::Eq,
        AtomPattern::new(RESOURCE, Pattern::constant(v)),
    )
}

/// A rule near the accepted shape boundary: a wide union under a star.
fn heavy_rule(width: usize) -> Rule {
    Rule::new(
        RuleMode::Forbid,
        Head::new([
            (PRINCIPAL, Pattern::variable("p")),
            (ACTION, Pattern::constant(Action::Edit)),
            (RESOURCE, Pattern::variable("r")),
        ]),
        RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::star(RegexExpr::union(
                (0..width as i64).map(|i| RegexExpr::test(cls(i))),
            )),
            RegexExpr::all(),
        ]),
    )
}

fn compile_rules(n: usize, width: usize, mlimit: Option<usize>) {
    let store = Arc::new(
        Store::with_limits(
            4,
            StoreLimits {
                rlimit: None,
                mlimit,
            },
        )
        .unwrap(),
    );
    let base = rss();
    let mut builder = Validator::builder(Arc::clone(&store));
    let mut accepted = 0;
    let mut rejected = None;
    for _ in 0..n {
        let rule = if width == 0 {
            trivial_rule()
        } else {
            heavy_rule(width)
        };
        match builder.add_rule(rule) {
            Ok(_) => accepted += 1,
            Err(e) => {
                rejected = Some(format!("{e:?}"));
                break;
            }
        }
    }
    let after_add = rss();
    let finish = builder.finish();
    let peak = rss();
    let held: Option<Validator> = finish.ok();
    let settled = rss();
    let m = mlimit.map(|v| v.to_string()).unwrap_or("unset".into());
    println!(
        "  n={n:>6} width={width:>5} mlimit={m:>9} accepted={accepted:>6} after_add={:>11} peak={:>11} held={:>11} ({:.0} B/rule) vsz={:>12} {:?}",
        after_add - base,
        peak - base,
        settled - base,
        (settled - base) as f64 / accepted.max(1) as f64,
        vsz(),
        rejected,
    );
    drop(held);
}

/// Interning: distinct component bytes carried by candidates that are never appended.
fn interning(rounds: usize, fresh_names: bool, arity_shared: bool, pad: usize) {
    let store = Arc::new(Store::new(4).unwrap());
    let other = if arity_shared {
        // Same arity => same process-wide singleton store.
        Arc::new(Store::new(4).unwrap())
    } else {
        Arc::clone(&store)
    };
    let history = History::new(Arc::clone(&other)).unwrap();
    let mut policy =
        TracePolicy::new(Arc::clone(&store), [TraceRule::new(trivial_rule(), diag)]).unwrap();
    let base = rss();
    for i in 0..rounds {
        let resource = if fresh_names {
            format!("name-{i}-{}-{}", std::process::id(), "x".repeat(pad))
        } else {
            format!("name-{}", i % 8)
        };
        let candidate = Record::new([
            (PRINCIPAL, Value::Int(0)),
            (ACTION, Action::Edit.into()),
            (RESOURCE, Value::Int(7)),
            (HANDLE, Value::Str(resource)),
        ]);
        let _ = policy.decide(&history, &candidate);
    }
    let grown = rss() - base;
    // Nothing in the probe owns a policy anymore; retention is process-lifetime.
    drop(policy);
    drop(history);
    drop(other);
    drop(store);
    println!(
        "  rounds={rounds:>7} fresh_names={fresh_names:>5} d_rss={:>12} ({:>7.1} B/name) after_drop_rss_delta={:>11}",
        grown,
        grown as f64 / rounds as f64,
        rss() - base,
    );
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let cmd = args.get(1).map(String::as_str).unwrap_or("rules");
    match cmd {
        "rules" => {
            println!("retained RSS per compiled rule (default store: mlimit unset)");
            compile_rules(1, 0, None);
            compile_rules(64, 0, None);
            compile_rules(256, 0, None);
            compile_rules(1024, 0, None);
            println!("state-heavy rules (wide union under a star)");
            compile_rules(64, 256, None);
            compile_rules(256, 256, None);
            println!("same work with the opt-in store mlimit = 8 MiB");
            compile_rules(1024, 0, Some(8 * 1024 * 1024));
            compile_rules(256, 256, Some(8 * 1024 * 1024));
        }
        "intern" => {
            println!("candidate bytes interned into the shared byte store");
            let rounds = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(20_000);
            interning(rounds, true, true, 0);
            interning(rounds, false, true, 0);
        }
        "intern2" => {
            let rounds = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(10_000);
            let pad = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(256);
            println!("distinct {pad}-byte candidate names, shared store");
            interning(rounds, true, true, pad);
            interning(rounds, false, true, pad);
        }
        "shared" => {
            // Store::new(arity) hands back a process-wide singleton for that arity, so
            // a field's first-use type is shared by every policy that uses this arity.
            let a = Arc::new(Store::new(4).unwrap());
            let b = Arc::new(Store::new(4).unwrap());
            let mut ha = History::new(Arc::clone(&a)).unwrap();
            ha.push(Record::new([
                (PRINCIPAL, Value::Int(1)),
                (ACTION, Action::Edit.into()),
                (RESOURCE, Value::Int(5)),
                (HANDLE, Value::Int(9)),
            ]))
            .unwrap();
            let conflicting = Record::new([
                (PRINCIPAL, Value::Int(1)),
                (ACTION, Action::Edit.into()),
                (RESOURCE, Value::Int(5)),
                (HANDLE, Value::Str("now-a-string".into())),
            ]);
            let mut hb = History::new(b).unwrap();
            println!("  store A used HANDLE as Int; store B (same arity, separately created) push with HANDLE as Str: {:?}", hb.push(conflicting).map(|_| "accepted"));
            println!("  A history_len={} B history_len={}", ha.len(), hb.len());
        }
        other => {
            eprintln!("unknown command {other}");
            std::process::exit(2);
        }
    }
}
