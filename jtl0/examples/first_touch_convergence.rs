// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! First-touch convergence at 2^16, measured honestly: a **convergence** claim, not an
//! optimisation claim.
//!
//! This is the arm that answers the question the coverage-watermark fix owes: after that
//! fix, do the `BudgetExhausted` refusals at first touch *converge* rather than repeat, and
//! did first-touch **cost** change? The claim is deliberately not an optimisation claim:
//! refusals disappear (convergence in about `events x steps / event / budget` calls) while
//! **total first-touch work is unchanged**. Any win would have to come from visiting fewer
//! events, and the same events are visited.
//!
//! Shape: the binding-churn shape — one key `(7, 0)`, `N` reads then one `edit` as the
//! newest event, one `require` rule `not_edit since[0..W] same_read` partitioned by
//! `(principal, resource)`, exact routing.
//!
//! Run it contained, the way the other wall-clock arms measure (wall time stays out of
//! `cargo test`): `tools/first-touch-convergence-run.sh`.

use jtl0::admit::{load, Caps, Mode, Policy, Rule};
use jtl0::eval::{Monitor, Verdict};
use jtl0::guard::{g_and, g_cmp, g_field, g_key_field, g_lit, g_not, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, Value};

const RULE_ID: &str = "release_needs_read";

fn schema() -> Schema {
    let mut s = Schema::new();
    for k in ["read", "edit", "release"] {
        s.add_kind(k, &[("principal", Sort::Int), ("resource", Sort::Int), ("action", Sort::Int)])
            .expect("kind");
    }
    s
}

fn policy(window: usize) -> Policy {
    let mut p = Policy::new(schema());
    let same = g_and(
        g_cmp(g_field("principal"), CmpOp::Eq, g_key_field("principal")),
        g_cmp(g_field("resource"), CmpOp::Eq, g_key_field("resource")),
    );
    let g_read = p.add_guard("same_read", g_and(same.clone(), g_cmp(g_field("action"), CmpOp::Eq, g_lit(Value::Int(0)))));
    let g_not_edit = p.add_guard("not_edit", g_not(g_and(same, g_cmp(g_field("action"), CmpOp::Eq, g_lit(Value::Int(1))))));
    p.add_rule(
        Rule::new(RULE_ID, Mode::Require, pattern::since(0, window, g_read, g_not_edit))
            .on_kind(2)
            .partitioned(&["principal", "resource"], &[]),
    );
    p
}

fn rss_kib() -> u64 {
    // Measured held memory, not allocator fiction: the kernel's own status line.
    let Ok(s) = std::fs::read_to_string("/proc/self/status") else { return 0 };
    for line in s.lines() {
        if let Some(rest) = line.strip_prefix("VmRSS:") {
            return rest.trim().trim_end_matches(" kB").trim().parse().unwrap_or(0);
        }
    }
    0
}

fn main() {
    let n: usize = std::env::args().nth(1).and_then(|a| a.parse().ok()).unwrap_or(1 << 16);
    let budgets: Vec<usize> = std::env::args()
        .nth(2)
        .map(|a| a.split(',').filter_map(|s| s.parse().ok()).collect())
        .unwrap_or_else(|| vec![200, 4_096, 100_000]);
    let window = 1 << 16;
    let horizon = n + 1;

    let caps = Caps {
        // Labelled: 1 key carrier per rule, but the `since` ring is `window + 1` bytes
        // the reserve is `key_cap x per-key`. The probe arms raise only this cap
        // too; nothing else (window, horizon, keys, rules) moves.
        max_state_bytes_per_rule: 8_388_608,
        max_state_bytes_total: 33_554_432,
        max_window: window,
        max_horizon: horizon,
        ..Caps::default()
    };
    let out = load(&policy(window), &caps, horizon);
    if !out.accepted() {
        for r in &out.refusals {
            println!("CONVERGE refusal {r:?}");
        }
        panic!("policy must load at these (labelled) caps");
    }
    let loaded = out.loaded;
    let s = loaded.schema.clone();

    let mut st = Store::new(horizon);
    for _ in 0..n {
        st.append(&s, &Event::new(0, vec![Value::Int(7), Value::Int(0), Value::Int(0)])).expect("append read");
    }
    st.append(&s, &Event::new(0, vec![Value::Int(7), Value::Int(0), Value::Int(1)])).expect("append edit");
    println!("CONVERGE shape: history={} store_len={} window={} horizon={} keys=1", n, st.len(), window, horizon);

    for budget in budgets {
        let mut mon = Monitor::new(&loaded);
        let mut rep = Report::new();
        let cand = Event::new(2, vec![Value::Int(7), Value::Int(0), Value::Int(2)]);
        let t0 = std::time::Instant::now();
        let mut calls = 0usize;
        let mut verdict = String::new();
        let mut refusals = 0u64;
        let mut max_partial = 0u64;
        let mut max_lag = 0i64;
        let mut per_call: Vec<u128> = Vec::new();
        {
            loop {
                calls += 1;
                let c0 = std::time::Instant::now();
                let d = mon.decide(&loaded, &st, RULE_ID, &cand, budget, &mut rep);
                per_call.push(c0.elapsed().as_nanos());
                refusals = rep.budget_exhausted;
                max_partial = max_partial.max(rep.partial_carrier_keys);
                max_lag = max_lag.max(rep.watermark_lag_max);
                verdict = match &d {
                    Verdict::Allow => "allow".to_string(),
                    Verdict::Deny(_) => "deny".to_string(),
                    Verdict::Uncertified(u) => format!("uncertified:{:?}", u.why),
                };
                if !d.is_uncertified() || calls >= 100_000 {
                    break;
                }
            }
        }
        let total_us = t0.elapsed().as_micros();
        let first_us = per_call.first().copied().unwrap_or(0);
        let steady_us = per_call.last().copied().unwrap_or(0);
        println!(
            "CONVERGE budget={budget:<7} verdict={verdict:<28} calls_to_converge={calls:<4} \
             refusals={refusals:<4} total_us={total_us:<9} first_call_ns={first_us:<8} \
             last_call_ns={steady_us:<6} decision_steps={} event_visits={} rebuild_events={} \
             scan_resumes={} partial_carrier_keys={max_partial} watermark_lag_max={max_lag}",
            rep.decision_steps, rep.event_visits, rep.rebuild_events, rep.scan_resumes,
        );
    }
    let held = loaded.rules.iter().map(|r| r.state_reserve).sum::<usize>();
    println!(
        "CONVERGE memory: state_reserve={held} B state_bytes_measured={} RSS_KIB={}",
        out.report.state_bytes_measured,
        rss_kib(),
    );
}
