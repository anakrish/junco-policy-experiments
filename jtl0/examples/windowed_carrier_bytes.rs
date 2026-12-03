// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Measurement harness: what a keyed windowed carrier **holds**, in both representations,
//! at the widest window the surface names (65 536). No wall-clock claim is made here — the numbers are
//! engine-side bytes (`LoadedPolicy::state_reserve`, `Report::state_bytes_*`,
//! `Monitor::measured_state_bytes`), which are deterministic by construction. The reps
//! `tools/windowed-carrier-bytes-run.sh` exist to show the run is stable and **contained** (a cgroup scope with
//! `MemoryMax`), not to average noise.
//!
//! Run: `cargo run --release --offline --example windowed_carrier_bytes -- 16`

use jtl0::admit::{load, Caps, KeyMaterialization, Mode, Policy, Rule};
use jtl0::eval::Monitor;
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern::{self, WindowRepr};
use jtl0::value::{Schema, Sort, Value};

fn main() {
    let keys: usize = std::env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(16);
    let window = 65_536usize;

    let mut s = Schema::new();
    s.add_kind("ev", &[("who", Sort::Int), ("n", Sort::Int)]).expect("kind"); // panic-ok: fixture schema
    let mut p = Policy::new(s);
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("two_in_window", Mode::Forbid, pattern::past(2, window, hot))
            .on_kind(0)
            .partitioned(&["who"], &["who"]),
    );

    println!("CARRIER keyed carrier, window {window}, keys {keys} (the window is the byte axis)");
    for repr in [WindowRepr::Ring, WindowRepr::Aggregate] {
        for mode in [KeyMaterialization::Lazy, KeyMaterialization::OnCommit] {
            let caps = Caps {
                // Raised so the earlier arm can be *measured* rather than refused by the default
                // 65 585 B / key x 16 keys is what the default cap exists to stop.
                max_state_bytes_per_rule: 64_000_000,
                max_state_bytes_total: 512_000_000,
                max_window: window,
                max_horizon: window + 64,
                max_keys_per_rule: keys,
                key_materialization: mode,
                window_repr: repr,
                ..Caps::default()
            };
            let out = load(&p, &caps, window + 64);
            assert!(out.accepted(), "{repr:?} {mode:?}: {:?}", out.refusals); // panic-ok: harness fixture
            let rule = &out.loaded.rules[0];
            let per_key = match &rule.partition {
                Some(part) => part.per_key_reserve,
                None => rule.state_reserve,
            };
            let mon = Monitor::new(&out.loaded);
            let held = mon.measured_state_bytes() as u64;
            println!(
                "  {:<9} {:<9} per-key {:>6} B | rule {:>8} B | predicted {:>8} B | held {:>8} B \
                 | summary slots {:>4} | ratio {:.3}",
                repr.glyph(),
                if mode == KeyMaterialization::Lazy { "lazy" } else { "eager" },
                per_key,
                rule.state_reserve,
                out.report.state_bytes_predicted,
                held,
                out.report.summary_slots_held,
                out.report.reserve_ratio(),
            );
        }
    }
}
