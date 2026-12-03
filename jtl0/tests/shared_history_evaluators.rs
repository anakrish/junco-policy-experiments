// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! G67 — one shared history, several evaluators, each owning its own `Monitor`.
//!
//! The deployment this pins: the event history (`Store`) is shared across threads, and every policy
//! evaluator keeps its own state (`Monitor`, which is `Send`; `Store` and `LoadedPolicy` are `Sync`,
//! asserted at compile time in `src/lib.rs`). Two laws:
//!
//! 1. **Sharing the history changes no verdict.** Evaluator threads that commit and decide against
//!    the shared store, phase by phase as a writer appends, reach exactly the verdicts a single
//!    sequential monitor reaches at the same revisions.
//! 2. **A decision is appended only over the history it was made about.** Evaluators that decide
//!    against the same revision each hold a `Ticket`; `Store::append_checked` admits the first
//!    append and refuses the rest with `StaleDecision`, leaving the store untouched — the
//!    decide-then-append race (two allows against a limit of three writes) cannot overrun it.

use std::sync::{Barrier, RwLock};

use jtl0::admit::{load, Caps, LoadedPolicy};
use jtl0::eval::{Monitor, Verdict};
use jtl0::parse::parse_policy;
use jtl0::report::Report;
use jtl0::store::{Store, StoreError};
use jtl0::value::{Event, Schema, TextIntern, Value};

const SRC: &str = r#"event api(principal: text, resource: text, action: text, amount: decimal, ok: bool)
guard write_op { action == "write" }
guard read_op { action == "read" }
guard failed { ok == false }
guard succeeded { ok == true }
forbid read_after_recent_write on api partition by principal, resource fed by principal, resource horizon 4096 read_op since [0..16] write_op ;
forbid write_burst on api partition by principal horizon 4096 past[3..64] write_op ;
forbid lockout on api partition by principal #(failed) since succeeded >= 3 ;
"#;

const RULES: [&str; 3] = ["read_after_recent_write", "write_burst", "lockout"];
const PRINCIPALS: [&str; 4] = ["alice", "bob", "carol", "dave"];

struct Fixture {
    loaded: LoadedPolicy,
    schema: Schema,
    intern: TextIntern,
}

fn fixture() -> Fixture {
    let mut intern = TextIntern::new();
    let parsed = parse_policy(SRC, &mut intern).expect("policy parses");
    let schema = parsed.policy.schema.clone();
    let caps = Caps { max_keys_per_rule: 64, max_state_bytes_per_rule: 32_768, ..Caps::default() };
    let out = load(&parsed.policy, &caps, 4_096);
    assert!(out.refusals.is_empty(), "policy loads: {:?}", out.refusals.len());
    Fixture { loaded: out.loaded, schema, intern }
}

fn event(f: &mut Fixture, who: &str, action: &str, ok: bool) -> Event {
    f.schema
        .build_event(
            "api",
            &[
                ("principal", Value::Text(f.intern.intern(who).expect("intern"))),
                ("resource", Value::Text(f.intern.intern("doc").expect("intern"))),
                ("action", Value::Text(f.intern.intern(action).expect("intern"))),
                ("amount", Value::decimal(1_000)),
                ("ok", Value::Bool(ok)),
            ],
        )
        .expect("api event")
}

/// A deterministic history: phase `p` appends one event per principal.
fn phase_events(f: &mut Fixture, p: usize) -> Vec<Event> {
    PRINCIPALS
        .iter()
        .enumerate()
        .map(|(i, who)| {
            let action = if (p + i) % 3 == 0 { "read" } else { "write" };
            let ok = (p * 7 + i) % 4 != 0;
            event(f, who, action, ok)
        })
        .collect()
}

/// Every (rule, principal, action) ask, decided by `mon` against `store` after a commit.
fn decide_all(
    mon: &mut Monitor,
    loaded: &LoadedPolicy,
    store: &Store,
    cands: &[(usize, usize, Event)],
) -> Vec<String> {
    let mut rep = Report::new();
    mon.commit(loaded, store, &mut rep);
    let mut out = Vec::new();
    for rule in RULES {
        for (who, act, cand) in cands {
            let v = mon.decide(loaded, store, rule, cand, 1 << 20, &mut rep);
            out.push(format!("rev={} {rule} p{who} a{act}: {v}", store.revision()));
        }
    }
    out
}

fn candidates(f: &mut Fixture) -> Vec<(usize, usize, Event)> {
    let mut c = Vec::new();
    for (i, who) in PRINCIPALS.iter().enumerate() {
        for (j, action) in ["read", "write"].iter().enumerate() {
            c.push((i, j, event(f, who, action, true)));
        }
    }
    c
}

#[test]
fn evaluators_sharing_one_history_reach_the_sequential_verdicts() {
    const PHASES: usize = 12;
    const EVALUATORS: usize = 4;
    let mut f = fixture();
    let cands = candidates(&mut f);
    let phases: Vec<Vec<Event>> = (0..PHASES).map(|p| phase_events(&mut f, p)).collect();

    // The sequential reference: one monitor, one thread.
    let mut reference = Vec::new();
    {
        let mut store = Store::new(4_096);
        let mut mon = Monitor::new(&f.loaded);
        for batch in &phases {
            for e in batch {
                store.append(&f.schema, e).expect("append");
            }
            reference.extend(decide_all(&mut mon, &f.loaded, &store, &cands));
        }
    }

    // The shared history: one writer, EVALUATORS threads each owning its own monitor.
    let store = RwLock::new(Store::new(4_096));
    let barrier = Barrier::new(EVALUATORS + 1);
    let loaded = &f.loaded;
    let schema = &f.schema;
    let results: Vec<Vec<String>> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..EVALUATORS)
            .map(|_| {
                let (store, barrier, cands) = (&store, &barrier, &cands);
                s.spawn(move || {
                    let mut mon = Monitor::new(loaded); // this evaluator's own state
                    let mut seen = Vec::new();
                    for _ in 0..PHASES {
                        barrier.wait(); // the writer has appended this phase
                        let guard = store.read().expect("read lock");
                        seen.extend(decide_all(&mut mon, loaded, &guard, cands));
                        drop(guard);
                        barrier.wait(); // every evaluator has decided this phase
                    }
                    seen
                })
            })
            .collect();
        for batch in &phases {
            {
                let mut w = store.write().expect("write lock");
                for e in batch {
                    w.append(schema, e).expect("append");
                }
            }
            barrier.wait();
            barrier.wait();
        }
        handles.into_iter().map(|h| h.join().expect("evaluator thread")).collect()
    });

    let decided = reference.len();
    for (k, seen) in results.iter().enumerate() {
        assert_eq!(seen.len(), decided, "evaluator {k} decided every ask");
        let diff: Vec<String> = seen
            .iter()
            .zip(&reference)
            .filter(|(a, b)| a != b)
            .map(|(a, b)| format!("shared: {a}\n  sequential: {b}"))
            .take(5)
            .collect();
        assert!(diff.is_empty(), "evaluator {k} disagrees with the sequential monitor:\n{}", diff.join("\n"));
    }
    let denies = reference.iter().filter(|l| l.contains(": deny")).count();
    let allows = reference.iter().filter(|l| l.contains(": allow")).count();
    println!(
        "G67 shared history: {EVALUATORS} evaluators x {decided} asks over {PHASES} phases agree with the \
         sequential monitor (allow {allows}, deny {denies}, other {})",
        decided - allows - denies
    );
    assert!(allows > 0 && denies > 0, "the fixture exercises both verdicts");
}

#[test]
fn a_decision_is_appended_only_over_the_history_it_was_made_about() {
    let mut f = fixture();
    let mut store = Store::new(4_096);
    for _ in 0..2 {
        let e = event(&mut f, "alice", "write", true);
        store.append(&f.schema, &e).expect("append");
    }
    let write = event(&mut f, "alice", "write", true);

    // Two evaluators, each with its own monitor, decide the same write against the same revision.
    let decide = |store: &Store, f: &Fixture| {
        let mut rep = Report::new();
        let mut mon = Monitor::new(&f.loaded);
        mon.commit(&f.loaded, store, &mut rep);
        let v = mon.decide(&f.loaded, store, "write_burst", &write, 1 << 20, &mut rep);
        (v, store.ticket())
    };
    let (v1, t1) = decide(&store, &f);
    let (v2, t2) = decide(&store, &f);
    assert!(matches!(v1, Verdict::Allow) && matches!(v2, Verdict::Allow), "two prior writes: both allow");
    assert_eq!(t1, t2, "both decided against the same history");

    // The first append is admitted; the second is refused and leaves the store as it was.
    store.append_checked(&f.schema, &write, t1).expect("first checked append");
    let (len, rev) = (store.len(), store.revision());
    match store.append_checked(&f.schema, &write, t2) {
        Err(StoreError::StaleDecision { decided_at, now }) => {
            assert_eq!(decided_at, t2);
            assert_eq!(now, store.ticket());
        }
        other => panic!("a stale ticket must be refused with StaleDecision, got {other:?}"),
    }
    assert_eq!((store.len(), store.revision()), (len, rev), "a refused append writes nothing");

    // Re-deciding over the current history gives the verdict the limit requires.
    let (v3, t3) = decide(&store, &f);
    assert!(matches!(v3, Verdict::Deny(_)), "three writes in the window: the next write is denied");
    assert_eq!(t3, store.ticket());

    // A ticket from another store never names this one.
    let other = Store::new(4_096);
    match store.append_checked(&f.schema, &write, other.ticket()) {
        Err(StoreError::StaleDecision { .. }) => {}
        r => panic!("a ticket from another store must be refused, got {r:?}"),
    }
}
