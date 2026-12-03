// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Measurement lane — the intern cap priced, not asserted (the gate G26 churn arm plus a
//! per-decision cost table).
//!
//! Same discipline as `examples/g17_scaling.rs`: wall time,
//! allocation counts and `/proc/self/status` RSS live **outside** `cargo test`, in one thread
//! per process, with counters snapshotted and differenced. Run it through
//! `tools/intern-growth-churn-run.sh`, which holds the same containment as the other wall-clock arms (`flock`,
//! `systemd-run --user --scope -p MemoryMax -p CPUQuota`, `taskset`, `timeout`, 3 reps).
//!
//! ```text
//! cargo run --release --example intern_growth_churn -- churn 50000 256
//! cargo run --release --example intern_growth_churn -- cost 20000
//! ```
//!
//! Arms
//! * `churn N WIDTH` — N unique candidate values of `WIDTH` bytes, interned per decision,
//!   empty history: the churn shape that grows an intern pool per decision. Built two ways:
//!   default (capped) and `--features fault-intern-uncapped` (the uncapped control). This is
//!   the gate G26 RSS half; the counter half is `tests/g26_intern_growth.rs`.
//! * `cost N` — the same lock policy at 1 and 32 rules, grant (`Forbid`) and deny
//!   (`Require`) rows, for four pool settings: `cap1`, `default`, `huge`,
//!   `pool_hit` (a resident value per decision, i.e. no bypass at all). Publishes
//!   `allocs_per_decision` and `ns_per_decision` per setting, which is where the price
//!   the slow path lives.

use jtl0::admit::{load, Caps, Mode, Policy, Rule};
use jtl0::eval::{Monitor, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, TextIntern, Value};

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::time::Instant;

struct Counting;
static ALLOCS: AtomicU64 = AtomicU64::new(0);
static LIVE: AtomicU64 = AtomicU64::new(0);

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        ALLOCS.fetch_add(1, Relaxed);
        LIVE.fetch_add(l.size() as u64, Relaxed);
        System.alloc(l)
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        LIVE.fetch_sub(l.size() as u64, Relaxed);
        System.dealloc(p, l)
    }
}

#[global_allocator]
static C: Counting = Counting;

fn snap() -> (u64, i64) {
    (ALLOCS.load(Relaxed), LIVE.load(Relaxed) as i64)
}

fn rss_kib() -> u64 {
    let s = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    for line in s.lines() {
        if let Some(rest) = line.strip_prefix("VmRSS:") {
            return rest.trim().split_whitespace().next().unwrap_or("0").parse().unwrap_or(0);
        }
    }
    0
}

fn big_id(i: usize, width: usize) -> String {
    let head = format!("{i}|");
    let mut s = head.clone();
    s.extend((0..width.saturating_sub(head.len())).map(|_| '0'));
    s
}

fn lock_policy(intern: &mut TextIntern, n_rules: usize, require: bool) -> Policy {
    let mut schema = Schema::new();
    schema
        .add_kind("lock", &[("p", Sort::Text), ("a", Sort::Text), ("r", Sort::Text)])
        .expect("kind");
    let mut p = Policy::new(schema);
    for i in 0..n_rules {
        let sym = intern
            .intern(&format!("v{}", i % 8))
            .expect("policy literal inside the published caps");
        p.add_guard(
            &format!("g{i}"),
            g_cmp(g_field("r"), CmpOp::Eq, g_lit(Value::Text(sym))),
        );
    }
    let mode = if require { Mode::Require } else { Mode::Forbid };
    for i in 0..n_rules {
        p.add_rule(
            Rule::new(
                &format!("r{i}"),
                mode,
                pattern::seq(pattern::test(i as u32), pattern::test(i as u32)),
            )
            .on_kind(0),
        );
    }
    p
}

fn caps_with(entries: usize, bytes: usize) -> Caps {
    Caps { max_intern_entries: entries, max_intern_bytes: bytes, ..Caps::default() }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let arm = args.get(1).map(|s| s.as_str()).unwrap_or("churn");
    let n: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(50_000);
    println!(
        "INTERN build: fault-intern-uncapped={} rust=[optimized]",
        cfg!(feature = "fault-intern-uncapped")
    );
    match arm {
        "churn" => {
            let width: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(256);
            let rss0 = rss_kib();
            let c = Caps::default();
            let mut intern = TextIntern::with_caps(&c);
            let pol = lock_policy(&mut intern, 1, false);
            let out = load(&pol, &c, 4096);
            assert!(out.accepted(), "{:?}", out.refusals);
            let loaded = out.loaded;
            let store = Store::new(4096);
            let mut mon = Monitor::new(&loaded);
            let mut rep = Report::new();
            let (a0, l0) = snap();
            let t = Instant::now();
            let mut answered = 0usize;
            for i in 0..n {
                let v = intern.candidate(&big_id(i, width));
                // The unused middle text field reuses the churned value: `Symbol`'s fields are private now
            // (text identity is `(id, table)`), and a hand-built id is the cross-table alias that gate prices.
            let e = Event::new(0, vec![v.clone(), v.clone(), v]);
                if let Verdict::Allow | Verdict::Deny(_) = mon.decide(&loaded, &store, "r0", &e, 100_000, &mut rep) {
                    answered += 1;
                }
            }
            let ms = t.elapsed().as_secs_f64() * 1e3;
            let (a1, l1) = snap();
            let rss1 = rss_kib();
            drop(mon);
            drop(loaded);
            drop(pol);
            drop(store);
            drop(rep);
            let rss_drop = rss_kib();
            let mut rep2 = Report::new();
            intern.publish(&mut rep2);
            println!(
                "KV tag=intern_churn arm=churn decisions={n} width={width} answered={answered} \
                 ns_per_decision={} allocs={} allocs_per_decision={:.2} live_bytes_window={} \
                 intern_entries={} intern_bytes={} intern_bypasses={} intern_evictions={} \
                 caps={} entries/{} B rss_before_kib={rss0} rss_after_kib={rss1} \
                 rss_after_drop_kib={rss_drop} rss_growth_kib={}",
                (ms * 1e6 / n as f64) as u64,
                a1 - a0,
                (a1 - a0) as f64 / n as f64,
                l1 - l0,
                rep2.intern_entries,
                rep2.intern_bytes,
                rep2.intern_bypasses,
                rep2.intern_evictions,
                intern.max_entries(),
                intern.max_bytes(),
                rss1.saturating_sub(rss0),
            );
        }
        "cost" => {
            let settings: [(&str, usize, usize); 4] = [
                ("cap1", 1, 1 << 20),
                ("default", Caps::default().max_intern_entries, Caps::default().max_intern_bytes),
                ("huge", 1_048_576, 1 << 30),
                ("pool_hit", 1_048_576, 1 << 30),
            ];
            for n_rules in [1usize, 32] {
                for require in [false, true] {
                    for (name, entries, bytes) in settings {
                        let c = caps_with(entries, bytes);
                        let mut intern = TextIntern::with_caps(&c);
                        let pol = lock_policy(&mut intern, n_rules, require);
                        let out = load(&pol, &c, 4096);
                        assert!(out.accepted(), "{:?}", out.refusals);
                        let loaded = out.loaded;
                        let store = Store::new(4096);
                        let mut mon = Monitor::new(&loaded);
                        let mut rep = Report::new();
                        // warmup, outside the window
                        for i in 0..200 {
                            let v = intern.candidate(&big_id(i, 64));
                            // The unused middle text field reuses the churned value: `Symbol`'s fields are private now
            // (text identity is `(id, table)`), and a hand-built id is the cross-table alias that gate prices.
            let e = Event::new(0, vec![v.clone(), v.clone(), v]);
                            mon.decide(&loaded, &store, "r0", &e, 100_000, &mut rep);
                        }
                        let pool_value = intern.candidate(&big_id(999, 64));
                        let (a0, l0) = snap();
                        let t = Instant::now();
                        let mut deny = 0usize;
                        let mut allow = 0usize;
                        for i in 0..n {
                            let v = if name == "pool_hit" {
                                pool_value.clone()
                            } else {
                                intern.candidate(&big_id(i, 64))
                            };
                            // The unused middle text field reuses the churned value: `Symbol`'s fields are private now
            // (text identity is `(id, table)`), and a hand-built id is the cross-table alias that gate prices.
            let e = Event::new(0, vec![v.clone(), v.clone(), v]);
                            match mon.decide(&loaded, &store, "r0", &e, 100_000, &mut rep) {
                                Verdict::Deny(_) => deny += 1,
                                _ => allow += 1,
                            }
                        }
                        let ms = t.elapsed().as_secs_f64() * 1e3;
                        let (a1, l1) = snap();
                        let mut rep2 = Report::new();
                        intern.publish(&mut rep2);
                        println!(
                            "KV tag=intern_cost rules={n_rules} verdict={} arm={name} decisions={n} \
                             ns_per_decision={} allocs_per_decision={:.2} deny={deny} allow={allow} \
                             intern_entries={} intern_bypasses={} intern_evictions={} live_bytes_window={}",
                            if require { "deny" } else { "grant" },
                            (ms * 1e6 / n as f64) as u64,
                            (a1 - a0) as f64 / n as f64,
                            rep2.intern_entries,
                            rep2.intern_bypasses,
                            rep2.intern_evictions,
                            l1 - l0,
                        );
                    }
                }
            }
        }
        other => println!("INTERN: unknown arm `{other}` (expected `churn` or `cost`)"),
    }
}
