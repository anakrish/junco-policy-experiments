// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Shared measurement helpers for the E1-E6 harness.
//!
//! Every measurement is reported as `n / median / min / max`; a single sample is never
//! printed as a result. `run.sh` repeats each binary three times so the artifact can also
//! report the spread *between* repetitions.

use std::fs;

pub fn median(v: &[u128]) -> u128 {
    let mut v = v.to_vec();
    v.sort_unstable();
    v[v.len() / 2]
}

pub fn minmax(v: &[u128]) -> (u128, u128) {
    let mut v = v.to_vec();
    v.sort_unstable();
    (v[0], v[v.len() - 1])
}

/// Nearest-rank quantile, in thousandths (999 = p99.9).
/// With n < 100 a p99 is the max by construction, which is why n is always printed beside it.
pub fn pct_sorted(v: &[u128], p: usize) -> u128 {
    if v.is_empty() {
        return 0;
    }
    let rank = (p * v.len()).div_ceil(1_000);
    v[rank.clamp(1, v.len()) - 1]
}

/// One machine-readable sample block. `ns` is the usual unit for latency; the artifact
/// converts to µs/ms in prose, never the harness. Percentiles are nearest-rank over ALL
/// samples of one process (one posture, one repetition) — they are not pooled across reps.
pub fn samples(tag: &str, v: &[u128]) {
    if v.is_empty() {
        println!("SAMPLE tag={tag} n=0 status=not-measured");
        return;
    }
    let mut s = v.to_vec();
    s.sort_unstable();
    println!(
        "SAMPLE tag={tag} n={} median_ns={} min_ns={} max_ns={} p50_ns={} p90_ns={} p99_ns={} p999_ns={}",
        s.len(),
        median(v),
        s[0],
        s[s.len() - 1],
        pct_sorted(&s, 500),
        pct_sorted(&s, 900),
        pct_sorted(&s, 990),
        pct_sorted(&s, 999),
    );
}

#[cfg(test)]
mod tests {
    #[test]
    fn p999_is_not_the_maximum_of_a_large_sample() {
        let values: Vec<u128> = (1..=10_000).collect();
        assert_eq!(super::pct_sorted(&values, 500), 5_000);
        assert_eq!(super::pct_sorted(&values, 990), 9_900);
        assert_eq!(super::pct_sorted(&values, 999), 9_990);
    }
}

/// A wall-clock duration measured once (compile / load / refusal time). `reps` is the
/// number of identical inner repetitions already reduced into this value.
pub fn once(tag: &str, ns: u128, extra: &str) {
    println!("ONCE tag={tag} ns={ns} {extra}");
}

pub fn kv(tag: &str, extra: &str) {
    println!("KV tag={tag} {extra}");
}

/// Resident set of this process, in KiB, from `/proc/self/status`.
pub fn rss_kib() -> u64 {
    let text = fs::read_to_string("/proc/self/status").unwrap_or_default();
    text.lines()
        .find_map(|l| {
            l.strip_prefix("VmRSS:")
                .and_then(|v| v.trim().split_whitespace().next())
                .and_then(|v| v.parse::<u64>().ok())
        })
        .unwrap_or(0)
}

/// `vm.max_map_count` / cgroup limits are recorded by `run.sh`; the binaries only report
/// what they can see from their own process.
pub fn self_limits() {
    kv(
        "self",
        &format!(
            "pid={} rss_kib_at_start={} cpus={}",
            std::process::id(),
            rss_kib(),
            std::env::var("JTL0_BENCH_CPUS").unwrap_or_else(|_| "unset".to_string())
        ),
    );
}

/// Parse a whitespace-separated list of integers from argv, with a default.
pub fn usizes(args: &[String], default: &[usize]) -> Vec<usize> {
    if args.is_empty() {
        return default.to_vec();
    }
    args.iter().map(|s| s.parse().expect("integer")).collect()
}
