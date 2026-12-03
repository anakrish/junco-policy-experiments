// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Shared measurement harness for the in-tree timing arms.
//!
//! **Why this exists.** At that build, G41 and G42 went red *un-pinned* on this box at
//! `loadavg` ~15: G41 measured 64 ns / event against a 60 ns ceiling while its own control arm
//! measured 166 ns (normally 79–84), and G42 measured a 23 ns guard share against a 20 ns
//! ceiling. Same binaries, same tree, different box state — an unstable gate is an
//! untrustworthy gate, and a ceiling that moves with the load is
//! not a ceiling.
//!
//! Four things, enforced rather than requested
//!
//! 1. **a publish gate.** `publish_gate` refuses (loudly, with the numbers) to let a nanosecond
//!    assertion run when `loadavg(1)` or `PSI cpu some avg10` is over the stated threshold, or
//!    when the process is not pinned to at most `MAX_ALLOWED_CPUS` CPUs. A refusal is *not*
//!    green: it says `MEASURE REFUSED` and names what to raise.
//! 2. **bounded, logged retries.** `arm` re-runs a repetition set whose median breached
//!    sanity floor, up to `MAX_RETRIES` times, printing every attempt's median and the load it
//!    was taken under. A retry is a logged event, never a silent re-roll.
//! 3. **pinning.** This module cannot call `sched_setaffinity` (no `libc`, no external crates),
//!    so it does the honest version: it *checks* `Cpus_allowed_list` from `/proc/self/status`
//!    and refuses to publish unless the runner pinned the CPU set. The pinning itself is done
//!    by `tools/measure-lib.sh` (`taskset -c 8-15` inside a `systemd-run --user --scope`).
//! 4. **a load stamp on every published number.** `publish` prints the measurement together
//!    with the load it was taken under, so a transcript can be re-graded later.
//!
//! The ceilings for the genuinely unsteady arms now live in `tools/g41-run.sh`
//! `tools/g42-run.sh` (the same precedent the other wall-clock arms follow: the wall-clock arm owns the nanoseconds,
//! `cargo test` arm owns counts, bytes and verdicts). The in-test ns assertions run only when
//! `JTL0_NS_ARMS=1` is set, which is what those two scripts set.

#![allow(dead_code)]

use std::fs;
use std::time::Instant;

/// the allocation-counting allocator, with per-window, per-thread accounting.**
///
/// Why this lives here instead of being copied into each measurement binary (it was copied into
/// five: `g10`, `g12`, `g41`, `g43`, `g46`). Every one of those gates registers a **process-wide**
/// `#[global_allocator]`, and every window it opens is therefore charged for *every allocation
/// the process*, not for the work under measurement: libtest's own per-test bookkeeping (thread
/// spawn / join, stdout capture, the result handoff) and any sibling test's work land in whichever
/// window happens to be open. The `MEASURE` mutex each of those binaries takes serializes
/// *tests* — it cannot exclude the harness. That is the mechanism behind the class of claim
/// exists to police (: "reddens under 3 arms only via sibling-test window contamination"),
/// and it is why a per-binary red is not evidence: the same test can read different tallies in
/// multi-test process and alone.
///
/// The fix is a real measurement property rather than a rule about how to write tests: **a window
/// is charged to the thread that opened it.** `Counting` keeps process-wide totals (those are still
/// what `g10`'s allocation table publishes) *and* per-thread tallies; `Mark` closes a window
/// against the calling thread's tally and reports the **foreign** allocations — everything charged
/// in the same interval by another thread — separately, so contamination becomes a published
/// number instead of an invisible inflation of the claim. `g10`/`g41`/`g43`/`g46` print it.
///
/// The thread-local tallies are `const`-initialized and hold no destructor, so reading and updating
/// them cannot allocate: an allocator that allocates would charge itself.
pub mod measure {
    use std::alloc::{GlobalAlloc, Layout, System};
    use std::cell::Cell;
    use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

    /// Process-wide tallies: every allocation the binary made, whoever asked for it.
    pub static ALLOCS: AtomicU64 = AtomicU64::new(0);
    pub static ALLOC_BYTES: AtomicU64 = AtomicU64::new(0);
    pub static DEALLOCS: AtomicU64 = AtomicU64::new(0);
    pub static FREED_BYTES: AtomicU64 = AtomicU64::new(0);

    thread_local! {
        static OWN_ALLOCS: Cell<u64> = const { Cell::new(0) };
        static OWN_BYTES: Cell<u64> = const { Cell::new(0) };
        static OWN_FREED_BYTES: Cell<u64> = const { Cell::new(0) };
    }

    pub struct Counting;

    unsafe impl GlobalAlloc for Counting {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            ALLOCS.fetch_add(1, Relaxed);
            ALLOC_BYTES.fetch_add(layout.size() as u64, Relaxed);
            OWN_ALLOCS.with(|c| c.set(c.get() + 1));
            OWN_BYTES.with(|c| c.set(c.get() + layout.size() as u64));
            System.alloc(layout)
        }
        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            DEALLOCS.fetch_add(1, Relaxed);
            FREED_BYTES.fetch_add(layout.size() as u64, Relaxed);
            OWN_FREED_BYTES.with(|c| c.set(c.get() + layout.size() as u64));
            System.dealloc(ptr, layout)
        }
        unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
            // Charged as G10 charges a realloc: one allocation at the new size plus one free. This
            // must go through `System.realloc`; a hand-rolled free-then-alloc corrupts the heap.
            ALLOCS.fetch_add(1, Relaxed);
            ALLOC_BYTES.fetch_add(new_size as u64, Relaxed);
            DEALLOCS.fetch_add(1, Relaxed);
            FREED_BYTES.fetch_add(layout.size() as u64, Relaxed);
            OWN_ALLOCS.with(|c| c.set(c.get() + 1));
            OWN_BYTES.with(|c| c.set(c.get() + new_size as u64));
            OWN_FREED_BYTES.with(|c| c.set(c.get() + layout.size() as u64));
            System.realloc(ptr, layout, new_size)
        }
    }

    fn own_allocs() -> u64 {
        OWN_ALLOCS.with(|c| c.get())
    }
    fn own_bytes() -> u64 {
        OWN_BYTES.with(|c| c.get())
    }
    fn own_freed_bytes() -> u64 {
        OWN_FREED_BYTES.with(|c| c.get())
    }

    /// Process-wide reads, for the tables that publish totals rather than windows.
    pub fn total_allocs() -> u64 {
        ALLOCS.load(Relaxed)
    }
    pub fn total_bytes() -> u64 {
        ALLOC_BYTES.load(Relaxed)
    }
    pub fn total_deallocs() -> u64 {
        DEALLOCS.load(Relaxed)
    }
    pub fn total_freed_bytes() -> u64 {
        FREED_BYTES.load(Relaxed)
    }

    /// A point in time, on the calling thread. `mark()` and `w.*()` must run on the same thread
    /// which is exactly the property a measurement window is supposed to have.
    #[derive(Clone, Copy)]
    pub struct Mark {
        own_allocs: u64,
        own_bytes: u64,
        own_freed_bytes: u64,
        total_allocs: u64,
        total_bytes: u64,
        deallocs: u64,
    }

    pub fn mark() -> Mark {
        Mark {
            own_allocs: own_allocs(),
            own_bytes: own_bytes(),
            own_freed_bytes: own_freed_bytes(),
            total_allocs: total_allocs(),
            total_bytes: total_bytes(),
            deallocs: total_deallocs(),
        }
    }

    impl Mark {
        /// Allocations this thread made since the mark — the number a gate's ceiling is about.
        pub fn allocs(&self) -> u64 {
            own_allocs() - self.own_allocs
        }
        pub fn bytes(&self) -> u64 {
            own_bytes() - self.own_bytes
        }
        /// Bytes this thread freed since the mark. With [`Mark::bytes`] that is what a window
        /// **leaves behind** (`live = bytes - freed`), which is the quantity G12 publishes per
        /// hostile parse. Bytes allocated on one thread and freed on another are charged to their
        /// own thread, so a window that spans threads says so rather than mixing the two.
        pub fn freed_bytes(&self) -> u64 {
            own_freed_bytes() - self.own_freed_bytes
        }
        /// Allocations by **other** threads in the same interval: harness bookkeeping, a sibling
        /// test. Published, never charged to the claim, and never silently hidden either.
        pub fn foreign_allocs(&self) -> u64 {
            (total_allocs() - self.total_allocs).saturating_sub(self.allocs())
        }
        pub fn deallocs(&self) -> u64 {
            total_deallocs() - self.deallocs
        }
    }
}


/// Refuse to publish a timing number above this `loadavg(1)`. The red run sat at ~15 with
/// a control arm inflated ~2x; the contained runs that produced the published numbers ran at
/// 13–15 with `PSI cpu` near zero, so the load average alone is not the whole story — which is
/// why both signals are checked.
pub const MAX_LOAD1: f64 = 16.0;
/// Refuse above this `PSI cpu some avg10` (percent). 0.2 % on the runs that produced every
/// published number; the red runs were the ones where the box was actually contended.
pub const MAX_PSI_CPU_SOME_AVG10: f64 = 10.0;
/// A publishing process must be pinned to at most this many CPUs (`taskset -c 8-15` = 8).
pub const MAX_ALLOWED_CPUS: usize = 8;
/// Extra repetition sets an arm may be retried for when its median breaches the sanity floor.
pub const MAX_RETRIES: usize = 3;

pub struct Load {
    pub load1: f64,
    pub load5: f64,
    pub psi_cpu_some_avg10: f64,
    pub cpus_allowed: String,
}

impl Load {
    /// The stamp every published number carries.
    pub fn stamp(&self) -> String {
        format!(
            "loadavg={:.2}/{:.2} psi_cpu_some_avg10={:.2}% cpus_allowed={}",
            self.load1, self.load5, self.psi_cpu_some_avg10, self.cpus_allowed
        )
    }
    pub fn allowed_cpus(&self) -> usize {
        // "8-15" -> 8; "3,5,7" -> 3; "0-31" -> 32.
        self.cpus_allowed
            .split(',')
            .map(|part| match part.split_once('-') {
                Some((a, b)) => {
                    let a: usize = a.trim().parse().unwrap_or(0);
                    let b: usize = b.trim().parse().unwrap_or(0);
                    b.saturating_sub(a) + 1
                }
                None => 1,
            })
            .sum()
    }
    pub fn pinned(&self) -> bool {
        self.allowed_cpus() <= MAX_ALLOWED_CPUS && self.allowed_cpus() > 0
    }
}

pub fn sample() -> Load {
    let loadavg = fs::read_to_string("/proc/loadavg").unwrap_or_default();
    let mut it = loadavg.split_whitespace();
    let load1: f64 = it.next().and_then(|s| s.parse().ok()).unwrap_or(f64::MAX);
    let load5: f64 = it.next().and_then(|s| s.parse().ok()).unwrap_or(f64::MAX);
    let psi = fs::read_to_string("/proc/pressure/cpu").unwrap_or_default();
    // `some avg10=0.20 avg60=2.26 avg300=1.31 total=...` — take the `some` line's avg10.
    let psi_cpu_some_avg10 = psi
        .split_whitespace()
        .skip_while(|w| *w != "some")
        .find_map(|w| w.strip_prefix("avg10=").and_then(|v| v.parse::<f64>().ok()))
        .unwrap_or(f64::MAX);
    let status = fs::read_to_string("/proc/self/status").unwrap_or_default();
    let cpus_allowed = status
        .lines()
        .find(|l| l.starts_with("Cpus_allowed_list:"))
        .and_then(|l| l.split_once('\t'))
        .map(|(_, v)| v.trim().to_string())
        .unwrap_or_else(|| "?".to_string());
    Load { load1, load5, psi_cpu_some_avg10, cpus_allowed }
}

/// The publish gate. Panics — loudly, never silently green — when the box is not fit
/// publish a nanosecond claim from, or when the runner did not pin the CPU set.
pub fn publish_gate(tag: &str) -> Load {
    let l = sample();
    let mut why: Vec<String> = Vec::new();
    if l.load1 > MAX_LOAD1 {
        why.push(format!("loadavg(1)={:.2} > {MAX_LOAD1}", l.load1));
    }
    if l.psi_cpu_some_avg10 > MAX_PSI_CPU_SOME_AVG10 {
        why.push(format!("PSI cpu some avg10={:.2}% > {MAX_PSI_CPU_SOME_AVG10}%", l.psi_cpu_some_avg10));
    }
    if !l.pinned() {
        why.push(format!(
            "not pinned: Cpus_allowed_list={} (need <= {MAX_ALLOWED_CPUS} CPUs)",
            l.cpus_allowed
        ));
    }
    if !why.is_empty() {
        panic!(
            "MEASURE REFUSED ({tag}): {}; this is not a green and not a red — re-run under \
             `flock /tmp/bench.lock systemd-run --user --scope -p MemoryMax=6G -p CPUQuota=300% \
             taskset -c 8-15`, i.e. through tools/g41-run.sh / tools/g42-run.sh. Sample: {}",
            why.join("; "),
            l.stamp(),
        ); // panic-ok: a refused measurement, by design loud; it never publishes a number
    }
    l
}

pub struct Arm {
    pub tag: String,
    pub median_ns_per_op: u128,
    pub min_ns_per_op: u128,
    pub max_ns_per_op: u128,
    pub attempts: usize,
    pub load: Load,
}

impl Arm {
    /// The line a gate prints: the number **and** the load it was taken under.
    pub fn publish(&self) {
        println!(
            "MEASURE tag={} median_ns_per_op={} min={} max={} reps={} attempts={} | {}",
            self.tag,
            self.median_ns_per_op,
            self.min_ns_per_op,
            self.max_ns_per_op,
            3,
            self.attempts,
            self.load.stamp(),
        );
    }
}

/// The value at `num / den` of a sample set. Below `den` samples the top slot is the **highest
/// sample**, not an interpolated quantile, and the callers that print `p999` say so rather than
/// dressing the maximum up as a tail estimate.
pub fn percentile(sample: &[u128], num: usize, den: usize) -> u128 {
    let mut v = sample.to_vec();
    v.sort_unstable();
    if v.is_empty() {
        return 0;
    }
    v[(v.len() * num / den).min(v.len() - 1)]
}

fn median(v: &[u128]) -> u128 {
    let mut v = v.to_vec();
    v.sort_unstable();
    v[v.len() / 2]
}

/// Time `ops` operations three times, take the median, and **retry the whole set** (bounded,
/// logged) when the median breaches `sanity_floor_ns_per_op` — the floor that says "this rep
/// was descheduled, the number is not a measurement". The retry is printed every time, so
/// published median can always be traced to the attempts it came.
pub fn arm(tag: &str, ops: usize, sanity_floor_ns_per_op: u128, mut f: impl FnMut()) -> Arm {
    let load = sample();
    let mut attempts = 0usize;
    let (mut med, mut lo, mut hi);
    loop {
        attempts += 1;
        let mut ns: Vec<u128> = Vec::new();
        for _ in 0..3 {
            let t = Instant::now();
            f();
            ns.push(t.elapsed().as_nanos() / ops as u128);
        }
        med = median(&ns);
        lo = *ns.iter().min().unwrap();
        hi = *ns.iter().max().unwrap();
        if med <= sanity_floor_ns_per_op || attempts > MAX_RETRIES {
            break;
        }
        println!(
            "MEASURE retry tag={tag} attempt={attempts} median_ns_per_op={med} (sanity floor \
             {sanity_floor_ns_per_op} breached) spread={lo}..{hi} | {}",
            sample().stamp(),
        );
    }
    Arm { tag: tag.to_string(), median_ns_per_op: med, min_ns_per_op: lo, max_ns_per_op: hi, attempts, load }
}

/// Are the ns assertions in this binary allowed to run? Set by `tools/g41-run.sh`
/// `tools/g42-run.sh`; a plain `cargo test` prints the numbers and asserts only
/// deterministic counts and bytes.
pub fn ns_arms_on() -> bool {
    std::env::var("JTL0_NS_ARMS").is_ok()
}
