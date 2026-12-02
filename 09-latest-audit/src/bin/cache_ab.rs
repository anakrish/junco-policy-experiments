//! Does junco's speed come from its caches? A/B the 16-entry history-cursor cache.
//!
//! Subcommands:
//!   ab      replay a growing history through Validator, cursor cache ON vs OFF
//!   cliff   sweep distinct candidate bindings across HISTORY_CACHE_CAPACITY = 16
//!   predict one stream, interleaved phases: per-decision latency distribution
use history_semantics::{TracePolicy, TraceRule, Validator};
use history_store::{History, Store};
use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, Record, RegexExpr, Rule, RuleMode, TestExpr, Value,
};
use junco_policy::{
    fields::{ACTION, HANDLE, PRINCIPAL, RESOURCE},
    Action,
};
use std::sync::Arc;
use std::time::Instant;

const CACHE_CAP: usize = 16; // HISTORY_CACHE_CAPACITY, history-store/src/cache.rs:129

fn rec(principal: i64, action: Action, resource: i64) -> Record {
    Record::new([
        (PRINCIPAL, Value::Int(principal)),
        (ACTION, action.into()),
        (RESOURCE, Value::Int(resource)),
    ])
}

/// Forbid `p` editing anything after `p` has read resource 0.
fn taint_rule() -> Rule {
    let p = Pattern::variable("p");
    let r = Pattern::variable("r");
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
            (RESOURCE, r),
        ]),
        RegexExpr::concat([RegexExpr::all(), RegexExpr::test(read), RegexExpr::all()]),
    )
}

fn trace_rule() -> TraceRule {
    TraceRule::new(taint_rule(), |_: &Record| {
        ("tainted".to_owned(), Vec::new())
    })
}

/// Streams `n` granted events through a Validator; `cache_off` drops the cursor cache.
fn replay(n: usize, keys: usize, cache_off: bool) -> (f64, usize) {
    let store = Arc::new(Store::new(3).unwrap());
    let mut builder = Validator::builder(Arc::clone(&store));
    builder.add_rule(taint_rule()).unwrap();
    let mut validator = if cache_off {
        builder.finish_without_cursor_cache().unwrap()
    } else {
        builder.finish().unwrap()
    };
    // Every event is an Edit, so the rule head matches and the rule is evaluated.
    // Nobody has read resource 0, so every decision is granted and appended: the
    // history grows and each decision must account for it.
    let start = Instant::now();
    let mut denials = 0;
    for i in 0..n {
        let event = rec((i % keys) as i64, Action::Edit, 0);
        // check() appends on grant; permits() is a pure query and does not.
        if !validator
            .check(junco_core::Request::new(event, ()))
            .unwrap()
            .is_grant()
        {
            denials += 1;
        }
    }
    assert_eq!(validator.history().len(), n, "every event must be appended");
    let elapsed = start.elapsed().as_nanos() as f64 / n as f64;
    (elapsed, denials)
}

/// `keys` distinct candidate bindings rotate against one frozen history of `len` events.
fn cliff(len: usize, keys: usize, reps: usize) -> (f64, usize) {
    let store = Arc::new(Store::new(3).unwrap());
    let mut history = History::new(Arc::clone(&store)).unwrap();
    for i in 0..len {
        history
            .push(rec((i % keys) as i64, Action::Read, 0))
            .unwrap();
    }
    let mut policy = TracePolicy::new(Arc::clone(&store), [trace_rule()]).unwrap();
    // One warm-up decision per key so nothing cold is measured.
    for k in 0..keys {
        policy
            .decide(&history, &rec(k as i64, Action::Edit, 1))
            .unwrap();
    }
    let start = Instant::now();
    let mut denials = 0;
    for i in 0..reps {
        let candidate = rec((i % keys) as i64, Action::Edit, 1);
        if let history_semantics::PolicyDecision::Deny { .. } =
            policy.decide(&history, &candidate).unwrap()
        {
            denials += 1;
        }
    }
    (start.elapsed().as_nanos() as f64 / reps as f64, denials)
}

/// One growing history, one rule. `keys` = distinct head-binding tuples across
/// candidates; `vary` = distinct candidate RECORDS (extra field outside the head).
/// Frozen history; the only variable is how far each key's satisfying Read sits
/// from the end of the history, i.e. the distance a right-to-left fold must travel.
/// Every candidate is denied in every arm, so the verdict never changes.
fn witness(len: usize, keys: usize, gap: usize) -> (f64, usize) {
    let store = Arc::new(Store::new(3).unwrap());
    // One satisfying Read per key, all `gap` positions before the endpoint.
    let mut witnesses = Vec::new();
    for k in 0..keys {
        let at = len as i64 - 1 - gap as i64 - k as i64;
        if at >= 0 {
            witnesses.push((at as usize, k));
        }
    }
    assert_eq!(witnesses.len(), keys, "every key needs a witness in range");
    let mut history = History::new(Arc::clone(&store)).unwrap();
    for pos in 0..len {
        match witnesses.iter().find(|(at, _)| *at == pos) {
            Some((_, k)) => history.push(rec(*k as i64, Action::Read, 0)).unwrap(),
            None => history.push(rec(999, Action::Edit, 1)).unwrap(),
        }
    }
    let mut policy = TracePolicy::new(Arc::clone(&store), [trace_rule()]).unwrap();
    let reps = keys * 40;
    let mut denials = 0;
    let start = Instant::now();
    for i in 0..reps {
        let candidate = rec((i % keys) as i64, Action::Edit, 0);
        if let history_semantics::PolicyDecision::Deny { .. } =
            policy.decide(&history, &candidate).unwrap()
        {
            denials += 1;
        }
    }
    (start.elapsed().as_nanos() as f64 / reps as f64, denials)
}

fn thrash(total: usize, keys: usize, vary: usize) -> (f64, usize) {
    let store = Arc::new(Store::new(4).unwrap());
    let mut builder = Validator::builder(Arc::clone(&store));
    builder.add_rule(taint_rule()).unwrap();
    let mut v = builder.finish().unwrap();
    let start = Instant::now();
    for i in 0..total {
        let handle = if vary > 1 {
            format!("h-{i}")
        } else {
            "h".to_owned()
        };
        let event = Record::new([
            (PRINCIPAL, Value::Int((i % keys) as i64)),
            (ACTION, Action::Edit.into()),
            (RESOURCE, Value::Int(0)),
            (HANDLE, Value::Str(handle)),
        ]);
        v.check(junco_core::Request::new(event, ())).unwrap();
    }
    (
        start.elapsed().as_nanos() as f64 / total as f64,
        v.history().len(),
    )
}

fn percentiles(mut v: Vec<f64>) -> [f64; 4] {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let pick = |q: f64| v[((v.len() as f64 - 1.0) * q) as usize];
    [pick(0.5), pick(0.99), pick(0.999), *v.last().unwrap()]
}

/// One live Validator, phases alternate the caller's binding diversity.
/// History length is identical at matched positions across phases.
fn predict(total: usize, phases: usize) {
    let mut samples: Vec<(usize, f64)> = Vec::new();
    let mut per_phase: Vec<(usize, f64)> = Vec::new();
    let store = Arc::new(Store::new(3).unwrap());
    let mut builder = Validator::builder(Arc::clone(&store));
    builder.add_rule(taint_rule()).unwrap();
    let mut validator = builder.finish().unwrap();
    let block = total / phases;
    for phase in 0..phases {
        let keys = if phase % 2 == 0 { 1 } else { CACHE_CAP + 4 };
        let start = Instant::now();
        for i in 0..block {
            let event = rec(((phase * block + i) % keys) as i64, Action::Edit, 0);
            let t = Instant::now();
            validator
                .check(junco_core::Request::new(event, ()))
                .unwrap()
                .is_grant();
            samples.push((validator.history().len(), t.elapsed().as_nanos() as f64));
        }
        per_phase.push((keys, start.elapsed().as_nanos() as f64 / block as f64));
    }
    // Matched-length comparison: same history length, different caller diversity.
    let fits: Vec<f64> = samples
        .iter()
        .filter(|(l, _)| *l > total / 2 && *l <= total / 2 + block / 4)
        .map(|(_, t)| *t)
        .collect();
    println!("one Validator, alternating caller diversity (history only ever grows):");
    for (keys, ns) in &per_phase {
        println!("  keys={keys:>3} {:>12.1} ns/decision", ns);
    }
    let flat: Vec<f64> = samples.iter().map(|(_, t)| *t).collect();
    let [p50, p99, p999, max] = percentiles(flat.clone());
    let min = flat.iter().cloned().fold(f64::INFINITY, f64::min);
    println!(
        "  spread p50={p50:.0}ns p99={p99:.0}ns p999={p999:.0}ns max={max:.0}ns min={min:.0}ns ratio={:.1}x",
        max / min
    );
    let _ = fits;
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let cmd = args.get(1).map(String::as_str).unwrap_or("ab");
    match cmd {
        "ab" => {
            println!("replay: per-decision ns through Validator (cursor cache ON vs OFF)");
            println!("-- working set = 1 binding key (fits the 16-slot cache) --");
            for n in [500usize, 2_000, 8_000, 32_000] {
                let (on, d_on) = replay(n, 1, false);
                let (off, d_off) = replay(n, 1, true);
                println!(
                    "  n={n:>6} cache_on={on:>10.1}ns cache_off={off:>12.1}ns ratio={:>9.1}x denials={d_on}/{d_off}",
                    off / on
                );
            }
            println!("-- working set = 20 binding keys (exceeds the 16-slot cache) --");
            for n in [500usize, 2_000, 8_000, 32_000] {
                let (on, d_on) = replay(n, 20, false);
                let (off, d_off) = replay(n, 20, true);
                println!(
                    "  n={n:>6} cache_on={on:>10.1}ns cache_off={off:>12.1}ns ratio={:>9.1}x denials={d_on}/{d_off}",
                    off / on
                );
            }
        }
        "cliff" => {
            println!("cursor-cache cliff: HISTORY_CACHE_CAPACITY={CACHE_CAP}, frozen history");
            for len in [2_000usize, 20_000] {
                for keys in [1, 8, 14, 15, 16, 17, 20, 24] {
                    let (ns, denials) = cliff(len, keys, keys * 200);
                    println!(
                        "  len={len:>6} keys={keys:>3} {ns:>10.1} ns/decision denials={denials}"
                    );
                }
            }
        }
        "predict" => {
            let total = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(8_000);
            let phases = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(8);
            predict(total, phases);
        }
        "thrash" => {
            let total = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(8_000);
            println!(
                "one Validator, one rule, history grows to {total}; only caller diversity changes"
            );
            for (label, keys, vary) in [
                ("baseline: 1 head binding tuple, 1 record", 1usize, 1usize),
                (
                    "control: 1 head binding tuple, 8000 distinct records",
                    1,
                    8_000,
                ),
                ("fits: 16 head binding tuples", 16, 1),
                ("cliff: 17 head binding tuples", 17, 1),
                ("thrash: 20 head binding tuples", 20, 1),
                ("thrash: 64 head binding tuples", 64, 1),
            ] {
                let (ns, len) = thrash(total, keys, vary);
                println!("  {label:<52} {:>11.1} ns/decision history={len}", ns);
            }
        }
        "witness" => {
            let len = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(8_000);
            println!("frozen history len={len}: distance of the satisfying Read from the endpoint");
            for keys in [1usize, 17] {
                for gap in [0usize, 16, 256, len / 4, len - keys - 1] {
                    let (ns, denials) = witness(len, keys, gap);
                    println!(
                        "  keys={keys:>3} gap_from_end={gap:>6} {:>10.1} ns/decision denials={denials}",
                        ns
                    );
                }
            }
        }
        "dbg" => {
            let store = Arc::new(Store::new(3).unwrap());
            let mut builder = Validator::builder(Arc::clone(&store));
            builder.add_rule(taint_rule()).unwrap();
            let mut v = builder.finish().unwrap();
            for (i, e) in [
                rec(0, Action::Edit, 0),
                rec(0, Action::Edit, 1),
                rec(1, Action::Edit, 0),
                rec(0, Action::Read, 0),
                rec(0, Action::Edit, 2),
            ]
            .into_iter()
            .enumerate()
            {
                println!(
                    "  event {i}: permits={:?} history_len={}",
                    v.permits(&e),
                    v.history().len()
                );
            }
        }
        other => {
            eprintln!("unknown command {other}");
            std::process::exit(2);
        }
    }
}
