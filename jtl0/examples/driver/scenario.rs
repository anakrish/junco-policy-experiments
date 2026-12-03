// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! The driver scenario, shared by `examples/driver/main.rs` (prints it)
//! `tests/g20_counters.rs` (asserts every line of it).
//!
//! Why this shape, and not a unit test: the hand-run driver took the *ordinary* route
//! through the engine — parse a policy, load it, append events, decide — and printed
//! run's report. Three things came back wrong and none of them was visible in the gate
//! suite at the time
//!
//! * asking for the refused rule's id answered `Uncertified(HorizonExceeded)`, blaming
//!   store for a decision the loader had already made (G18);
//! * the `past[1..4]` denial carried `positions: []`, so nothing in the denial could be
//!   checked against the history it came from (G19);
//! * `state_bytes_measured`, `guard_evals`, `pattern_nodes`, `guard_atoms`
//!   `span_bounded_rules` read 0 even though the run had loaded rules, committed events
//!   evaluated guards (G20).
//!
//! So the driver prints all three, and the test asserts them. Output is deterministic
//! no clock, no addresses, no iteration over a hash map.

use std::fmt::Write;

use jtl0::admit::{load, Caps};
use jtl0::eval::{decide as cold_decide, Monitor, Verdict};
use jtl0::parse::parse_policy;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Schema, TextIntern, Value};

/// Three rules; the middle one is a load refusal (mid-stream `~`), and the driver will
/// still ask for it by name afterwards.
pub const SOURCE: &str = "event login(u: text, ok: bool, n: int)\n\
     guard ok_guard { ok == true }\n\
     guard sign_out { ok == false }\n\
     guard heavy { n >= 5 }\n\
     require r_fast on login prev[1] ok_guard ;\n\
     forbid r_slow on login ok_guard ; ~sign_out ; ok_guard ;\n\
     forbid r_wide on login past[1..4] sign_out ;\n";

/// `(user, ok, n)` for the six appended events, oldest first (absolute positions 0.=5).
pub const HISTORY: [(&str, bool, i64); 6] = [
    ("alice", true, 5),
    ("bob", false, 1),
    ("carol", true, 3),
    ("dave", true, 9),
    ("erin", true, 2),
    ("bob", false, 4),
];

/// The candidate being decided: a `login` event, so all three rules are about it.
pub const CANDIDATE: (&str, bool, i64) = ("alice", true, 1);

/// Rule ids asked for, in the order printed. `r_slow` is the refused one.
pub const ASKED: [&str; 3] = ["r_fast", "r_slow", "r_wide"];

pub fn event(
    intern: &mut TextIntern,
    schema: &Schema,
    who: &str,
    ok: bool,
    n: i64,
) -> jtl0::value::Event {
    schema
        .build_event(
            "login",
            &[
                ("u", Value::Text(intern.intern(who).expect("intern pool: fixture text stays inside Caps::max_intern_*"))),
                ("ok", Value::Bool(ok)),
                ("n", Value::Int(n)),
            ],
        )
        .expect("driver event") // panic-ok: example fixture; the schema and the values are constants above
}

/// The whole run, rendered. Every line is asserted by `tests/g20_counters.rs`.
pub fn report() -> String {
    let mut out = String::new();
    let mut intern = TextIntern::new();
    let parsed = parse_policy(SOURCE, &mut intern).expect("the driver policy must parse"); // panic-ok: constant source, parsed by G11's corpus too
    let policy = parsed.policy;
    let schema = policy.schema.clone();

    // One report for the whole run: load, then commit, then decide. G20 exists because
    // run report that never sees the load-time numbers silently reads 0.
    let mut rep = Report::new();
    let loaded = load(&policy, &Caps { max_rules: 8, ..Caps::default() }, 64);
    rep.merge(&loaded.report);

    let _ = writeln!(
        out,
        "DRIVER rules_in_source={} admitted={} refusals={}",
        policy.rules.len(),
        loaded.loaded.rules.len(),
        loaded.refusals.len()
    );
    for r in &loaded.loaded.rules {
        let _ = writeln!(
            out,
            "DRIVER loaded {} mode={} span=({},{}) reserve={}B bounded={}",
            r.id,
            r.author_mode.glyph(),
            r.span.lo,
            r.span.hi.map(|h| h.to_string()).unwrap_or("inf".to_string()),
            r.state_reserve,
            r.span_bounded
        );
    }
    for rf in &loaded.refusals {
        let _ = writeln!(out, "DRIVER refusal {rf}");
    }

    let mut store = Store::new(64);
    for (who, ok, n) in HISTORY {
        let ev = event(&mut intern, &schema, who, ok, n);
        store.append(&schema, &ev).expect("append"); // panic-ok: six events against a horizon of 64
    }
    let _ = writeln!(
        out,
        "DRIVER store len={} first_retained={} epoch={}",
        store.len(),
        store.first_pos(),
        store.revision()
    );

    let mut mon = Monitor::new(&loaded.loaded);
    mon.commit(&loaded.loaded, &store, &mut rep);

    let cand = event(&mut intern, &schema, CANDIDATE.0, CANDIDATE.1, CANDIDATE.2);
    for id in ASKED {
        let v = mon.decide(&loaded.loaded, &store, id, &cand, 64, &mut rep);
        let _ = writeln!(out, "DRIVER warm {id}: {v}");
        if let Verdict::Deny(d) = &v {
            let _ = writeln!(
                out,
                "DRIVER warm {id} witness positions={:?} read_point={} epoch={} first_retained={} overflow={}",
                d.witness.positions,
                d.witness.read_point,
                d.witness.epoch,
                d.witness.first_retained,
                d.witness.overflow
            );
        }
    }

    // The cold path over the same store: same answer, and it is the arm that *evaluates*
    // guards, so `guard_evals` cannot hide behind the warm read.
    let compiled = loaded.loaded.rule("r_wide").expect("r_wide is loaded"); // panic-ok: constant id, asserted loaded above
    let cold = cold_decide(compiled, &loaded.loaded, &store, &cand, 4096, &mut rep);
    let _ = writeln!(out, "DRIVER cold r_wide: {cold}");
    if let Verdict::Deny(d) = &cold {
        let _ = writeln!(out, "DRIVER cold r_wide witness positions={:?}", d.witness.positions);
    }

    let _ = writeln!(out, "DRIVER counters");
    let _ = write!(out, "{rep}");
    out
}
