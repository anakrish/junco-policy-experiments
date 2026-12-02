//! Fixed ceilings in the pinned junco revision: SUCCESSOR_CAPACITY = 256,
//! GUARD_MAX_ATOMS = 8, and a rule accepted at load that consumes graph until
//! decide() starts failing.
use history_semantics::{PolicyDecision, TracePolicy, TraceRule, Validator};
use history_store::{History, Store};
use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, Record, RegexExpr, Rule, RuleMode, TestExpr, Value,
};
use junco_core::Request;
use junco_policy::{
    fields::{ACTION, PRINCIPAL, RESOURCE},
    Action,
};
use std::sync::Arc;
use std::time::Instant;

fn rec(principal: i64, action: Action, resource: i64) -> Record {
    Record::new([
        (PRINCIPAL, Value::Int(principal)),
        (ACTION, action.into()),
        (RESOURCE, Value::Int(resource)),
    ])
}

fn cls(value: i64) -> TestExpr {
    TestExpr::atom(
        Comparison::Eq,
        AtomPattern::new(RESOURCE, Pattern::constant(value)),
    )
}

fn diag(_: &Record) -> (String, Vec<String>) {
    ("match".to_owned(), Vec::new())
}

/// `All · Star(Union(cls_0 .. cls_{k-1})) · All`: one wide union, k event classes.
fn union_rule(k: usize) -> Rule {
    let branches = (0..k as i64).map(|i| RegexExpr::test(cls(i)));
    Rule::new(
        RuleMode::Forbid,
        Head::new([
            (PRINCIPAL, Pattern::variable("p")),
            (ACTION, Pattern::constant(Action::Edit)),
            (RESOURCE, Pattern::variable("r")),
        ]),
        RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::star(RegexExpr::union(branches)),
            RegexExpr::all(),
        ]),
    )
}

/// `All · Test(and[cls_0 .. cls_{n-1}]) · All`: conjunction width crosses GUARD_MAX_ATOMS.
fn conjunct_rule(n: usize) -> Rule {
    Rule::new(
        RuleMode::Forbid,
        Head::new([
            (PRINCIPAL, Pattern::variable("p")),
            (ACTION, Pattern::constant(Action::Edit)),
            (RESOURCE, Pattern::variable("r")),
        ]),
        RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::test(TestExpr::and((0..n as i64).map(cls))),
            RegexExpr::all(),
        ]),
    )
}

/// Wide union inside a star, plus a tail conjunct that can never be satisfied, so
/// every decision is granted (history grows) while the star consumes every event.
fn grow_rule(width: usize) -> Rule {
    let branches = (0..width as i64).map(|i| RegexExpr::test(cls(i)));
    Rule::new(
        RuleMode::Forbid,
        Head::new([
            (PRINCIPAL, Pattern::variable("p")),
            (ACTION, Pattern::constant(Action::Edit)),
            (RESOURCE, Pattern::variable("r")),
        ]),
        RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::star(RegexExpr::union(branches)),
            RegexExpr::test(TestExpr::and([cls(-7), cls(-8)])),
            RegexExpr::all(),
        ]),
    )
}

/// `warm` reuses one compiled rule state; `cold` rebuilds it per decision, which is
/// what the public RulePolicy wrapper does for every candidate.
fn sweep_union(len: usize, k: usize, reps: usize) {
    let store = Arc::new(Store::new(3).unwrap());
    let mut history = History::new(Arc::clone(&store)).unwrap();
    for i in 0..len {
        history.push(rec(0, Action::Read, (i % k) as i64)).unwrap();
    }
    let candidate = rec(0, Action::Edit, 0);
    let rule = union_rule(k);

    // The first compile is NOT counted in `warm`: it would contaminate the first ratio.
    let mut policy =
        TracePolicy::new(Arc::clone(&store), [TraceRule::new(rule.clone(), diag)]).unwrap();
    let mut warm = 0.0f64;
    let mut cold = 0.0f64;
    let mut verdicts = 0;
    let mut errs = 0;
    for _ in 0..reps {
        let t = Instant::now();
        policy.decide(&history, &candidate).unwrap();
        warm += t.elapsed().as_nanos() as f64;

        let t = Instant::now();
        let mut fresh =
            TracePolicy::new(Arc::clone(&store), [TraceRule::new(rule.clone(), diag)]).unwrap();
        match fresh.decide(&history, &candidate) {
            Ok(PolicyDecision::Deny { .. }) => verdicts += 1,
            Ok(_) => {}
            Err(_) => errs += 1,
        }
        cold += t.elapsed().as_nanos() as f64;
        policy = fresh;
    }
    println!(
        "  len={len:>6} k={k:>5} warm={:>10.1}ns cold={:>11.1}ns cold/warm={:>8.1}x denials={verdicts}/{reps} errs={errs}",
        warm / reps as f64,
        cold / reps as f64,
        cold / warm.max(1.0),
    );
}

fn sweep_guard(n_atoms: usize, len: usize) {
    let store = Arc::new(Store::new(3).unwrap());
    let mut builder = Validator::builder(Arc::clone(&store));
    builder.add_rule(conjunct_rule(n_atoms)).unwrap();
    let mut validator = builder.finish().unwrap();
    let start = Instant::now();
    for i in 0..len {
        let event = rec(0, Action::Edit, 9_000 + (i % 7) as i64);
        validator.check(Request::new(event, ())).unwrap();
    }
    println!(
        "  atoms={:>3} len={:>6} {:>10.1} ns/decision history={}",
        n_atoms,
        len,
        start.elapsed().as_nanos() as f64 / len as f64,
        validator.history().len()
    );
}

/// Accepted at compile time, then runs out of graph while deciding.
fn graph_exhaustion(width: usize, budget: usize) {
    let store = Arc::new(Store::new(3).unwrap());
    let mut builder = Validator::builder(Arc::clone(&store));
    if builder.add_rule(grow_rule(width)).is_err() {
        println!("  width={width:>5} compile rejected");
        return;
    }
    let Ok(mut validator) = builder.finish() else {
        println!("  width={width:>5} finish rejected");
        return;
    };
    let mut first_err = None;
    let mut granted = 0;
    for i in 0..budget {
        let event = rec(0, Action::Edit, (i % width.max(1)) as i64);
        match validator.check(Request::new(event, ())) {
            Ok(d) => {
                if d.is_grant() {
                    granted += 1;
                }
            }
            Err(e) => {
                first_err = Some((i, e));
                break;
            }
        }
    }
    match first_err {
        Some((i, e)) => println!(
            "  width={width:>5} ACCEPTED at load, decide() failed after {i} events (granted={granted}): {e:?}"
        ),
        None => println!("  width={width:>5} no failure within {budget} events (granted={granted})"),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let cmd = args.get(1).map(String::as_str).unwrap_or("successor");
    match cmd {
        "successor" => {
            println!("SUCCESSOR_CAPACITY = 256 (history-store/src/cache.rs:40): wide-union star");
            for k in [64usize, 128, 256, 300, 512, 768] {
                sweep_union(4_000, k, 30);
            }
            for k in [64usize, 256, 512] {
                sweep_union(20_000, k, 30);
            }
        }
        "guard" => {
            println!(
                "GUARD_MAX_ATOMS = 8 (history-semantics/src/progress.rs:53): conjunction width"
            );
            for round in 0..2 {
                println!("  -- round {round} --");
                for n in [2usize, 4, 7, 8, 9, 12, 16] {
                    sweep_guard(n, 4_000);
                }
            }
        }
        "exhaust" => {
            println!("accepted-at-load / graph exhaustion at decide (MAX_GRAPH_BYTES = 100 KiB per arena):");
            for w in [256usize, 512, 768, 1024, 1152, 1536, 2048] {
                graph_exhaustion(w, 20_000);
            }
        }
        other => {
            eprintln!("unknown command {other}");
            std::process::exit(2);
        }
    }
}
