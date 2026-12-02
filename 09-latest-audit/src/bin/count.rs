//! Attribution with the engine's OWN counters (needs `--features counters`, which
//! enables history-semantics/test-util). This build is for counting, not timing:
//! the counters change the function bodies, so timings come from cache_ab.
use history_semantics::Validator;
use history_store::Store;
use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, Record, RegexExpr, Rule, RuleMode, TestExpr, Value,
};
use junco_core::Request;
use junco_policy::{
    fields::{ACTION, PRINCIPAL, RESOURCE},
    Action,
};
use std::sync::Arc;

fn rec(p: i64, a: Action, r: i64) -> Record {
    Record::new([
        (PRINCIPAL, Value::Int(p)),
        (ACTION, a.into()),
        (RESOURCE, Value::Int(r)),
    ])
}

fn taint_rule() -> Rule {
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

fn main() {
    #[cfg(not(feature = "counters"))]
    {
        eprintln!("rebuild with --features counters (adds history-semantics/test-util)");
        std::process::exit(2);
    }
    #[cfg(feature = "counters")]
    {
        let args: Vec<String> = std::env::args().collect();
        let n: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(4_000);
        for (label, keys, cache_off) in [
            ("fits cache (1 binding key)", 1usize, false),
            ("fits cache (15 binding keys)", 15usize, false),
            ("thrashes cache (17 binding keys)", 17usize, false),
            ("thrashes cache (32 binding keys)", 32usize, false),
            ("cursor cache disabled", 1usize, true),
        ] {
            let store = Arc::new(Store::new(3).unwrap());
            let mut builder = Validator::builder(Arc::clone(&store));
            builder.add_rule(taint_rule()).unwrap();
            let mut v = if cache_off {
                builder.finish_without_cursor_cache().unwrap()
            } else {
                builder.finish().unwrap()
            };
            let mut work_at = Vec::new();
            for i in 0..n {
                v.reset_work_events();
                v.check(Request::new(rec((i % keys) as i64, Action::Edit, 0), ()))
                    .unwrap();
                work_at.push(v.work_events());
            }
            let first = work_at[..n / 4].iter().sum::<usize>() as f64 / (n / 4) as f64;
            let last = work_at[3 * n / 4..].iter().sum::<usize>() as f64 / (n - 3 * n / 4) as f64;
            println!(
                "  {label:<34} events_scanned/decision: early={first:>8.1} late={last:>9.1} history_len={}",
                v.history().len()
            );
        }
    }
}
