//! More junco TracePolicy-path axes: append/ingest cost, thread scaling on a shared
//! store, the accepted-at-load -> starts-failing band, and maximum-arity candidates.
use history_semantics::{PolicyDecision, TracePolicy, TraceRule};
use history_store::{History, Store};
use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, Record, RegexExpr, Rule, RuleMode, TestExpr, Value,
};
use junco_policy::{
    fields::{ACTION, CLASS, HANDLE, LABEL, PRINCIPAL, RESOURCE},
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

fn diag(_: &Record) -> (String, Vec<String>) {
    ("hit".to_owned(), Vec::new())
}

fn cls(v: i64) -> TestExpr {
    TestExpr::atom(
        Comparison::Eq,
        AtomPattern::new(CLASS, Pattern::constant(v)),
    )
}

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

fn evt(p: i64, c: i64) -> Record {
    Record::new([
        (PRINCIPAL, Value::Int(p)),
        (ACTION, Action::Read.into()),
        (CLASS, Value::Int(c)),
        (RESOURCE, Value::Int(0)),
    ])
}

/// Cost of appending one event, measured in windows as the history grows.
fn push(len: usize) {
    let store = Arc::new(Store::new(4).unwrap());
    let mut history = History::new(Arc::clone(&store)).unwrap();
    let window = (len / 4).max(1);
    let mut marks = Vec::new();
    let mut i = 0;
    while i < len {
        let end = (i + window).min(len);
        let t = Instant::now();
        for j in i..end {
            history.push(evt((j % 8) as i64, (j % 8) as i64)).unwrap();
        }
        marks.push((end, t.elapsed().as_nanos() as f64 / (end - i) as f64));
        i = end;
    }
    let m: Vec<String> = marks.iter().map(|(n, ns)| format!("{n}:{ns:.0}")).collect();
    println!("  len<={len:>9} ns/push by window {}", m.join(" "));
}

/// Is the compiled policy + store shareable across threads at all, and does it scale?
fn worker(store: Arc<Store>, decisions: usize, tid: usize) -> usize {
    let mut history = History::new(Arc::clone(&store)).unwrap();
    for i in 0..2_000 {
        history.push(evt((i % 8) as i64, (i % 8) as i64)).unwrap();
    }
    let mut policy = TracePolicy::new(Arc::clone(&store), [TraceRule::new(taint(), diag)]).unwrap();
    let mut denials = 0;
    for i in 0..decisions {
        let c = Record::new([
            (PRINCIPAL, Value::Int((i % 20) as i64 + tid as i64)),
            (ACTION, Action::Edit.into()),
            (CLASS, Value::Int(0)),
            (RESOURCE, Value::Int(0)),
        ]);
        if let Ok(PolicyDecision::Deny { .. }) = policy.decide(&history, &c) {
            denials += 1;
        }
    }
    denials
}

fn threads(n: usize, decisions: usize, shared_store: bool) {
    let base_store = Arc::new(Store::new(4).unwrap());
    let t = Instant::now();
    let mut handles = Vec::new();
    for tid in 0..n {
        let store = if shared_store {
            Arc::clone(&base_store)
        } else {
            Arc::new(Store::new(4).unwrap())
        };
        handles.push(std::thread::spawn(move || worker(store, decisions, tid)));
    }
    let mut total = 0;
    for h in handles {
        total += h.join().unwrap();
    }
    let wall = t.elapsed().as_secs_f64();
    println!(
        "  threads={n:>2} decisions/thread={decisions:>6} shared_store={shared_store:>5} wall={:>7.3}s aggregate={:>9.1} us/decision denials={}",
        wall,
        wall * 1e6 / (n * decisions) as f64,
        total,
    );
}

/// Availability band: does a rule accepted at load start failing part-way through a trace?
fn band(k: usize, max_len: usize) {
    let store = Arc::new(Store::new(4).unwrap());
    let rule = Rule::new(
        RuleMode::Forbid,
        Head::new([
            (PRINCIPAL, Pattern::variable("p")),
            (ACTION, Pattern::constant(Action::Edit)),
            (RESOURCE, Pattern::variable("r")),
        ]),
        RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::intersect(
                (0..k as i64).map(|i| RegexExpr::complement(RegexExpr::test(cls(i)))),
            ),
            RegexExpr::all(),
        ]),
    );
    let mut history = History::new(Arc::clone(&store)).unwrap();
    let mut policy = match TracePolicy::new(Arc::clone(&store), [TraceRule::new(rule, diag)]) {
        Ok(p) => p,
        Err(e) => {
            println!("  k={k:>3} REJECTED at compile: {e:?}");
            return;
        }
    };
    let candidate = Record::new([
        (PRINCIPAL, Value::Int(0)),
        (ACTION, Action::Edit.into()),
        (CLASS, Value::Int(0)),
        (RESOURCE, Value::Int(0)),
    ]);
    let mut first_fail = None;
    for i in 0..max_len {
        if let Err(e) = policy.decide(&history, &candidate) {
            first_fail = Some((i, format!("{e:?}")));
            break;
        }
        history.push(evt(0, (i % k) as i64)).unwrap();
    }
    match first_fail {
        Some((i, e)) => println!("  k={k:>3} decides fine for {i} events, then fails: {e}"),
        None => println!("  k={k:>3} no failure in {max_len} events"),
    }
}

/// Maximum-arity candidate: 8 fields, each a large string.
fn wide8(bytes: usize) {
    let store = Arc::new(Store::new(8).unwrap());
    let fields = [PRINCIPAL, ACTION, CLASS, RESOURCE, HANDLE, LABEL];
    let mut entries: Vec<(&str, Value)> =
        vec![(PRINCIPAL, Value::Int(0)), (ACTION, Action::Edit.into())];
    for f in &fields[2..] {
        entries.push((f, Value::Str("q".repeat(bytes))));
    }
    let rule = Rule::new(
        RuleMode::Forbid,
        Head::new([
            (PRINCIPAL, Pattern::variable("p")),
            (ACTION, Pattern::constant(Action::Edit)),
            (HANDLE, Pattern::variable("h")),
        ]),
        RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::test(TestExpr::atom(
                Comparison::Eq,
                AtomPattern::new(HANDLE, Pattern::variable("h")),
            )),
            RegexExpr::all(),
        ]),
    );
    let history = History::new(Arc::clone(&store)).unwrap();
    let mut policy = TracePolicy::new(Arc::clone(&store), [TraceRule::new(rule, diag)]).unwrap();
    let base = rss();
    let reps = 100;
    let t = Instant::now();
    let mut errs = 0;
    for i in 0..reps {
        let mut e = entries.clone();
        if let Some((_, Value::Str(s))) = e.last_mut() {
            *s = format!("{i}-{}", "q".repeat(bytes));
        }
        if policy.decide(&history, &Record::new(e)).is_err() {
            errs += 1;
        }
    }
    println!(
        "  bytes/field={bytes:>8} d_rss={:>12} {:>12.1} ns/decision errs={errs}/{reps}",
        rss() - base,
        t.elapsed().as_nanos() as f64 / reps as f64,
    );
}

/// Does interning enough distinct candidate bytes permanently break the store?
/// Phase A: distinct large values. Phase B: tiny reused values (did A poison it?).
fn poison(big: usize, rounds: usize) {
    let store = Arc::new(Store::new(4).unwrap());
    let rule = Rule::new(
        RuleMode::Forbid,
        Head::new([
            (PRINCIPAL, Pattern::variable("p")),
            (ACTION, Pattern::constant(Action::Edit)),
            (HANDLE, Pattern::variable("h")),
        ]),
        RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::test(TestExpr::atom(
                Comparison::Eq,
                AtomPattern::new(HANDLE, Pattern::variable("h")),
            )),
            RegexExpr::all(),
        ]),
    );
    let history = History::new(Arc::clone(&store)).unwrap();
    let mut policy = TracePolicy::new(Arc::clone(&store), [TraceRule::new(rule, diag)]).unwrap();
    let cand = |name: String| {
        Record::new([
            (PRINCIPAL, Value::Int(0)),
            (ACTION, Action::Edit.into()),
            (CLASS, Value::Int(0)),
            (HANDLE, Value::Str(name)),
        ])
    };
    let mut first_err = None;
    let mut errs_a = 0;
    for i in 0..rounds {
        let name = format!("c{i}-{}", "b".repeat(big));
        if let Err(e) = policy.decide(&history, &cand(name)) {
            errs_a += 1;
            if first_err.is_none() {
                first_err = Some((i, (i + 1) * (big + 8), format!("{e:?}")));
            }
        }
    }
    let (mut errs_b, mut ok_b) = (0usize, 0usize);
    for _ in 0..500 {
        match policy.decide(&history, &cand("small".to_owned())) {
            Ok(_) => ok_b += 1,
            Err(_) => errs_b += 1,
        }
    }
    // Phase C: NEW but tiny distinct values, after the big-value churn.
    let mut errs_c = 0;
    let mut first_c = None;
    for i in 0..100_000 {
        let name = format!("z{i}");
        if let Err(e) = policy.decide(&history, &cand(name)) {
            errs_c += 1;
            if first_c.is_none() {
                first_c = Some((i, format!("{e:?}")));
            }
        }
    }
    println!(
        "  big={big:>7} rounds={rounds:>6} phaseA_errs={errs_a:>6}/{rounds} firstA@round={:>6} after {:>9} bytes: {:<16} | phaseB(already-interned, tiny) ok={ok_b:>4} err={errs_b:>4} | phaseC(NEW distinct tiny) err={errs_c}/100000 firstC@{:<6}",
        first_err.as_ref().map(|(i, _, _)| *i).unwrap_or(usize::MAX),
        first_err.as_ref().map(|(_, b, _)| *b).unwrap_or(0),
        first_err.as_ref().map(|(_, _, e)| e.clone()).unwrap_or("-".into()),
        first_c.as_ref().map(|(i, _)| *i).unwrap_or(usize::MAX),
    );
}

/// Is the ~1 MiB domain arena per coordinate (field) or per store?
fn coord(big: usize, rounds: usize) {
    let store = Arc::new(Store::new(6).unwrap());
    let rule = Rule::new(
        RuleMode::Forbid,
        Head::new([
            (PRINCIPAL, Pattern::variable("p")),
            (ACTION, Pattern::constant(Action::Edit)),
            (HANDLE, Pattern::variable("h")),
        ]),
        RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::test(TestExpr::atom(
                Comparison::Eq,
                AtomPattern::new(HANDLE, Pattern::variable("h")),
            )),
            RegexExpr::all(),
        ]),
    );
    // A history whose string coordinate is churned independently of the candidate's.
    let mut history = History::new(Arc::clone(&store)).unwrap();
    let mut policy = TracePolicy::new(Arc::clone(&store), [TraceRule::new(rule, diag)]).unwrap();
    let mut hist_errs = 0;
    let mut dec_errs = 0;
    let mut first_hist_err = None;
    let mut first_dec_err = None;
    for i in 0..rounds {
        // History append: distinct string in CLASS.
        if let Err(e) = history.push(Record::new([
            (PRINCIPAL, Value::Int(0)),
            (ACTION, Action::Read.into()),
            (CLASS, Value::Int(0)),
            (RESOURCE, Value::Int(0)),
            (LABEL, Value::Str(format!("k{i}-{}", "m".repeat(big)))),
        ])) {
            hist_errs += 1;
            if first_hist_err.is_none() {
                first_hist_err = Some((i, format!("{e:?}")));
            }
        }
        // Candidate: distinct string in HANDLE.
        let outcome = policy.decide(
            &history,
            &Record::new([
                (PRINCIPAL, Value::Int(0)),
                (ACTION, Action::Edit.into()),
                (CLASS, Value::Int(0)),
                (HANDLE, Value::Str(format!("h{i}-{}", "b".repeat(big)))),
            ]),
        );
        if let Err(e) = outcome {
            dec_errs += 1;
            if first_dec_err.is_none() {
                first_dec_err = Some((i, format!("{e:?}")));
            }
        }
    }
    println!(
        "  big={big:>6} rounds={rounds:>6} history-push errs={hist_errs:>6}/{rounds} first={} | candidate errs={dec_errs:>6}/{rounds} first={}",
        first_hist_err.map(|(i, e)| format!("#{i} {e}")).unwrap_or("-".into()),
        first_dec_err.map(|(i, e)| format!("#{i} {e}")).unwrap_or("-".into()),
    );
}

/// Does creating and dropping stores retain engine state? One process per arm.
fn churn(n: usize, reuse: bool) {
    let base = rss();
    let shared = Arc::new(Store::new(5).unwrap());
    for i in 0..n {
        let store = if reuse {
            Arc::clone(&shared)
        } else {
            Arc::new(Store::new(5).unwrap())
        };
        let mut history = History::new(Arc::clone(&store)).unwrap();
        history.push(evt(0, (i % 4) as i64)).unwrap();
        let mut policy = TracePolicy::new(store, [TraceRule::new(taint(), diag)]).unwrap();
        let _ = policy.decide(&history, &evt(0, 0));
    }
    println!(
        "  stores={n:>7} reused={reuse:>5} d_rss={:>12} ({:>8.1} B/store) d_vsz={}",
        rss() - base,
        (rss() - base) as f64 / n as f64,
        {
            let s = std::fs::read_to_string("/proc/self/statm").unwrap();
            s.split_whitespace()
                .next()
                .unwrap()
                .parse::<usize>()
                .unwrap()
                * 4096
        },
    );
}

/// Does the NUMERIC coordinate have a distinct-value ceiling like the byte arena?
fn ints(rounds: usize) {
    let store = Arc::new(Store::new(4).unwrap());
    let mut history = History::new(Arc::clone(&store)).unwrap();
    let mut policy = TracePolicy::new(Arc::clone(&store), [TraceRule::new(taint(), diag)]).unwrap();
    let mut errs = 0;
    let mut first = None;
    let base = rss();
    for i in 0..rounds {
        if let Err(e) = history.push(evt(0, i as i64)) {
            errs += 1;
            if first.is_none() {
                first = Some((i, format!("{e:?}")));
            }
        }
        if policy.decide(&history, &evt(i as i64, i as i64)).is_err() {
            errs += 1;
            if first.is_none() {
                first = Some((i, "decide".into()));
            }
        }
    }
    println!(
        "  distinct_ints={rounds:>9} errs={errs:>7} first={} d_rss={} ({:.1} B/value)",
        first
            .map(|(i, e)| format!("#{i} {e}"))
            .unwrap_or("-".into()),
        rss() - base,
        (rss() - base) as f64 / rounds as f64,
    );
}

/// Verdict correctness under concurrency. The store cursor cache is process-wide shared
/// mutable state (StoreCursorCache, keyed by store_id, 2000 ms TTL, capacity 128), so
/// separate policies over one shared store exercise it without any lock of ours.
fn race(threads: usize, rounds: usize) {
    let store = Arc::new(Store::new(4).unwrap());
    let history = Arc::new(std::sync::RwLock::new(
        History::new(Arc::clone(&store)).unwrap(),
    ));
    // History deliberately contains NO class=0 event, and the writer only appends class=9
    // events, so the taint rule's verdict is Grant for every candidate at every moment.
    for i in 0..40 {
        history
            .write()
            .unwrap()
            .push(evt(0, 1 + (i % 3) as i64))
            .unwrap();
    }
    let mut expect_policy =
        TracePolicy::new(Arc::clone(&store), [TraceRule::new(taint(), diag)]).unwrap();
    let cands: Vec<i64> = (0..30).collect();
    let mut expected = Vec::new();
    for c in &cands {
        let d = expect_policy
            .decide(&history.read().unwrap(), &evt(*c, *c))
            .unwrap();
        expected.push(matches!(d, PolicyDecision::Deny { .. }));
    }
    let bad = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let errs = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let mut handles = Vec::new();
    // One writer appending class=9 events while readers decide.
    let writer = {
        let (store2, h2) = (Arc::clone(&store), Arc::clone(&history));
        std::thread::spawn(move || {
            for i in 0..20_000 {
                let _ = h2.write().unwrap().push(evt(0, 9));
                if i % 4_000 == 0 {
                    let _ = TracePolicy::new(store2.clone(), [TraceRule::new(taint(), diag)]);
                }
            }
        })
    };
    for t in 0..threads {
        let (store2, h2, bad2, err2) = (
            Arc::clone(&store),
            Arc::clone(&history),
            Arc::clone(&bad),
            Arc::clone(&errs),
        );
        let (cands2, expected2) = (cands.clone(), expected.clone());
        handles.push(std::thread::spawn(move || {
            let mut p = TracePolicy::new(store2, [TraceRule::new(taint(), diag)]).unwrap();
            let mut seen = Vec::new();
            for _ in 0..rounds {
                for (i, c) in cands2.iter().enumerate() {
                    let hguard = h2.read().unwrap();
                    match p.decide(&hguard, &evt(*c, *c)) {
                        Ok(d) => {
                            // A Deny here means the shared cache produced a verdict the
                            // history cannot support.
                            if matches!(d, PolicyDecision::Deny { .. }) != expected2[i]
                                && seen.len() < 3
                            {
                                bad2.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                                seen.push(format!("t{t} c{c} {:?}", d));
                            }
                        }
                        Err(_) => {
                            err2.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        }
                    }
                }
            }
            for line in seen {
                println!("    {line}");
            }
        }));
    }
    for h in handles {
        h.join().unwrap();
    }
    writer.join().unwrap();
    let bad = bad.load(std::sync::atomic::Ordering::Relaxed);
    let errs = errs.load(std::sync::atomic::Ordering::Relaxed);
    println!("  threads={threads:>3} rounds={rounds:>4} decisions={} bad_verdicts={bad} errors={errs} history_len={}", threads * rounds * cands.len(), history.read().unwrap().len());
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let cmd = a.get(1).map(String::as_str).unwrap_or("push");
    let n = |i: usize, d: usize| a.get(i).and_then(|v| v.parse().ok()).unwrap_or(d);
    match cmd {
        "push" => push(n(2, 200_000)),
        "threads" => threads(
            n(2, 4),
            n(3, 2_000),
            a.get(4).map(String::as_str) == Some("yes"),
        ),
        "band" => band(n(2, 45), n(3, 4_000)),
        "wide8" => wide8(n(2, 4096)),
        "poison" => poison(n(2, 4096), n(3, 500)),
        "coord" => coord(n(2, 32), n(3, 100_000)),
        "churn" => churn(n(2, 10_000), a.get(3).map(String::as_str) == Some("yes")),
        "ints" => ints(n(2, 200_000)),
        "race" => race(n(2, 4), n(3, 200)),
        other => {
            eprintln!("unknown command {other}");
            std::process::exit(2);
        }
    }
}
