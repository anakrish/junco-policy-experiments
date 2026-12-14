//! Deterministic logical-agent playback, shared by the isolated engine binaries.

use std::path::PathBuf;
use std::time::{Duration, Instant};

use anyhow::{ensure, Context, Result};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::{Action, Adapter, Event, Operation, Policy, Reference, Step, JUNCO_REV, REGORUS_REV};

const RATE_SCALE: u128 = 1_000_000_000_000;
pub const WORKLOAD: &str = "release-approval-grouped-playback-v4";
const INPUT_MODE: &str = "prepared-native-events-v1";

#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Config {
    pub users: u32,
    pub group_size: u32,
    pub per_user_millihz: u32,
    pub warmup_ms: u64,
    pub measurement_ms: u64,
    pub drain_ms: u64,
    pub max_p99_ms: u64,
    pub min_completion_ratio: f64,
    pub capacity: bool,
}

impl Config {
    fn validate(&self) -> Result<()> {
        ensure!(self.users > 0, "users must be positive");
        ensure!(self.group_size > 0, "group size must be positive");
        ensure!(self.per_user_millihz > 0, "per-user rate must be positive");
        ensure!(self.measurement_ms > 0, "measurement must be positive");
        ensure!(self.max_p99_ms > 0, "latency threshold must be positive");
        ensure!(
            self.min_completion_ratio > 0.0 && self.min_completion_ratio <= 1.0,
            "completion ratio must be in (0, 1]"
        );
        self.warmup_ms
            .checked_add(self.measurement_ms)
            .and_then(|ms| ms.checked_add(self.drain_ms))
            .and_then(|ms| ms.checked_mul(1_000_000))
            .context("run duration overflows nanoseconds")?;
        if !self.capacity {
            ensure!(
                self.arrivals_before(self.end_ns())? > self.arrivals_before(self.warmup_ns())?,
                "measurement contains no offered calls"
            );
        }
        Ok(())
    }

    fn rate(&self) -> u128 {
        u128::from(self.users) * u128::from(self.per_user_millihz)
    }

    fn warmup_ns(&self) -> u64 {
        self.warmup_ms * 1_000_000
    }

    fn end_ns(&self) -> u64 {
        (self.warmup_ms + self.measurement_ms) * 1_000_000
    }

    fn arrival_ns(&self, ordinal: u64) -> u64 {
        (u128::from(ordinal) * RATE_SCALE / self.rate()) as u64
    }

    fn arrivals_before(&self, ns: u64) -> Result<u64> {
        (u128::from(ns) * self.rate())
            .div_ceil(RATE_SCALE)
            .try_into()
            .context("offered call count overflows u64")
    }
}

fn step(users: u32, group_size: u32, ordinal: u64) -> Step {
    let group_limit = u64::from(group_size);
    let position = ordinal % (4 * u64::from(users));
    let group_start = (position / (4 * group_limit)) * group_limit;
    let group_size = group_limit.min(u64::from(users) - group_start);
    let offset = position % (4 * group_limit);
    let user = (group_start + offset % group_size) as i64;
    let owner = 2 * user + 1;
    let reviewer = owner + 1;
    let (actor, action, allowed) = match offset / group_size {
        0 => (owner, Action::Edit, true),
        1 => (owner, Action::Release, false),
        2 => (reviewer, Action::Remove, true),
        _ => (owner, Action::Release, true),
    };
    Step {
        op: Operation::Commit,
        event: Event::new(actor, action, user + 1),
        allowed,
    }
}

struct PreparedStep<P> {
    step: Step,
    event: P,
}

fn prepare_cycle<A: Adapter>(
    adapter: &A,
    users: u32,
    group_size: u32,
) -> Result<Vec<PreparedStep<A::Prepared>>> {
    (0..u64::from(users) * 4)
        .map(|ordinal| {
            let step = step(users, group_size, ordinal);
            Ok(PreparedStep {
                event: adapter.prepare(step.event)?,
                step,
            })
        })
        .collect()
}

fn preflight<A: Adapter>() -> Result<()> {
    let mut adapter = A::new(Policy::ReleaseApproval)?;
    let cycle = prepare_cycle(&adapter, 3, 17)?;
    let mut reference = Reference::new(Policy::ReleaseApproval);
    for ordinal in 0..96 {
        let step = step(3, 17, ordinal);
        ensure!(
            reference.apply(step.op, step.event) == step.allowed,
            "playback oracle disagrees at step {ordinal}"
        );
        ensure!(
            adapter.apply_prepared(step.op, &cycle[ordinal as usize % cycle.len()].event)?
                == step.allowed,
            "playback preflight disagrees at step {ordinal}"
        );
    }
    Ok(())
}

#[derive(Debug, PartialEq, Serialize)]
struct Conformance {
    workload: &'static str,
    input_mode: &'static str,
    junco_rev: &'static str,
    regorus_rev: &'static str,
    config: Config,
    events: u64,
    allowed: u64,
    denied: u64,
    dataset_sha256: String,
    outcome_sha256: String,
    reference_outcome_sha256: String,
    accepted_history_sha256: String,
}

fn hash_record(hash: &mut Sha256, value: &impl Serialize) -> Result<()> {
    hash.update(serde_json::to_vec(value)?);
    hash.update(b"\n");
    Ok(())
}

fn verify<A: Adapter>(adapter: &mut A, config: Config, events: u64) -> Result<Conformance> {
    config.validate()?;
    if !config.capacity {
        ensure!(
            events == config.arrivals_before(config.end_ns())?,
            "paced verification must cover every warmup and measurement event"
        );
    }
    let cycle = prepare_cycle(adapter, config.users, config.group_size)?;
    let mut reference = Reference::new(Policy::ReleaseApproval);
    let mut dataset = Sha256::new();
    let mut outcomes = Sha256::new();
    let mut reference_outcomes = Sha256::new();
    let mut accepted = Sha256::new();
    let mut allowed = 0;
    for ordinal in 0..events {
        let step = step(config.users, config.group_size, ordinal);
        let arrival = (!config.capacity).then(|| config.arrival_ns(ordinal));
        hash_record(&mut dataset, &(ordinal, arrival, &step))?;
        let expected = reference.apply(step.op, step.event);
        ensure!(
            expected == step.allowed,
            "reference mismatch at step {ordinal}, event {:?}: script {}, reference {expected}",
            step.event,
            step.allowed
        );
        let actual = adapter
            .apply_prepared(
                step.op,
                &cycle[(ordinal % cycle.len() as u64) as usize].event,
            )
            .with_context(|| format!("full replay step {ordinal}, event {:?}", step.event))?;
        ensure!(
            actual == expected,
            "full replay mismatch at step {ordinal}, event {:?}: expected {expected}, got {actual}",
            step.event
        );
        hash_record(&mut outcomes, &(ordinal, actual))?;
        hash_record(&mut reference_outcomes, &(ordinal, expected))?;
        if actual {
            allowed += 1;
            hash_record(&mut accepted, &(ordinal, step.event))?;
        }
    }
    Ok(Conformance {
        workload: WORKLOAD,
        input_mode: INPUT_MODE,
        junco_rev: JUNCO_REV,
        regorus_rev: REGORUS_REV,
        config,
        events,
        allowed,
        denied: events - allowed,
        dataset_sha256: format!("{:x}", dataset.finalize()),
        outcome_sha256: format!("{:x}", outcomes.finalize()),
        reference_outcome_sha256: format!("{:x}", reference_outcomes.finalize()),
        accepted_history_sha256: format!("{:x}", accepted.finalize()),
    })
}

struct Histogram {
    buckets: [u64; 1920],
    count: u64,
    sum: u128,
    max: u64,
}

impl Default for Histogram {
    fn default() -> Self {
        Self {
            buckets: [0; 1920],
            count: 0,
            sum: 0,
            max: 0,
        }
    }
}

impl Histogram {
    fn record(&mut self, ns: u64) {
        let index = if ns < 64 {
            ns as usize
        } else {
            let exponent = 63 - ns.leading_zeros();
            let mantissa = ns >> (exponent - 5);
            64 + (exponent as usize - 6) * 32 + mantissa as usize - 32
        };
        self.buckets[index] += 1;
        self.count += 1;
        self.sum += u128::from(ns);
        self.max = self.max.max(ns);
    }

    fn percentile(&self, percent: u64) -> u64 {
        let rank = (u128::from(self.count) * u128::from(percent)).div_ceil(100);
        let mut cumulative = 0_u128;
        for (index, count) in self.buckets.iter().enumerate() {
            cumulative += u128::from(*count);
            if rank > 0 && cumulative >= rank {
                let upper = if index < 64 {
                    index as u128
                } else {
                    let index = index - 64;
                    (((33 + index % 32) as u128) << (index / 32 + 1)) - 1
                };
                return upper.min(u128::from(self.max)) as u64;
            }
        }
        0
    }

    fn summary(&self) -> Latency {
        Latency {
            count: self.count,
            mean_us: if self.count == 0 {
                0.0
            } else {
                self.sum as f64 / self.count as f64 / 1000.0
            },
            p50_us: self.percentile(50) as f64 / 1000.0,
            p95_us: self.percentile(95) as f64 / 1000.0,
            p99_us: self.percentile(99) as f64 / 1000.0,
            max_us: self.max as f64 / 1000.0,
        }
    }
}

#[derive(Debug, Serialize)]
pub struct Latency {
    pub count: u64,
    pub mean_us: f64,
    pub p50_us: f64,
    pub p95_us: f64,
    pub p99_us: f64,
    pub max_us: f64,
}

#[derive(Default)]
struct Measurements {
    latency: Histogram,
    service: Histogram,
    offered: u64,
    completed_in_window: u64,
    allowed: u64,
    denied: u64,
    completed_before_warmup: u64,
    completed_before_end: u64,
    error: Option<String>,
}

impl Measurements {
    fn record(
        &mut self,
        config: &Config,
        arrival_ns: u64,
        finished_ns: u64,
        service_ns: u64,
        allowed: bool,
    ) {
        if finished_ns < config.warmup_ns() {
            self.completed_before_warmup += 1;
        }
        if finished_ns < config.end_ns() {
            self.completed_before_end += 1;
        }
        if arrival_ns >= config.warmup_ns() {
            self.latency.record(finished_ns - arrival_ns);
            self.service.record(service_ns);
            self.completed_in_window += u64::from(finished_ns < config.end_ns());
            if allowed {
                self.allowed += 1;
            } else {
                self.denied += 1;
            }
        }
    }

    fn sustained(&self, config: &Config, backlog_start: u64, backlog_end: u64) -> bool {
        self.error.is_none()
            && self.offered > 0
            && self.completed_in_window as f64 / self.offered as f64 >= config.min_completion_ratio
            && self.latency.percentile(99) as u128 <= u128::from(config.max_p99_ms) * 1_000_000
            && backlog_end <= backlog_start.saturating_add(1)
    }
}

#[derive(Serialize)]
pub struct Report {
    workload: &'static str,
    input_mode: &'static str,
    junco_rev: &'static str,
    regorus_rev: &'static str,
    config: Config,
    engine_configuration: serde_json::Value,
    cpu_affinity: Option<String>,
    processed: u64,
    offered: u64,
    offered_per_second: Option<f64>,
    completed_in_window: u64,
    completed_including_drain: u64,
    achieved_per_second: f64,
    allowed: u64,
    denied: u64,
    backlog_start: Option<u64>,
    backlog_end: Option<u64>,
    remaining_after_drain: Option<u64>,
    latency: Latency,
    service: Latency,
    sustained: Option<bool>,
    error: Option<String>,
    elapsed_seconds: f64,
    rss_before_kib: Option<u64>,
    rss_after_kib: Option<u64>,
    peak_rss_kib: Option<u64>,
}

#[cfg(target_os = "linux")]
fn process_status() -> Result<(Option<u64>, Option<u64>, Option<String>)> {
    let status = std::fs::read_to_string("/proc/self/status")?;
    let number = |name| -> Result<Option<u64>> {
        status
            .lines()
            .find_map(|line| line.strip_prefix(name))
            .map(|value| {
                value
                    .split_whitespace()
                    .next()
                    .context("missing /proc memory value")?
                    .parse()
                    .context("invalid /proc memory value")
            })
            .transpose()
    };
    Ok((
        number("VmRSS:")?,
        number("VmHWM:")?,
        status
            .lines()
            .find_map(|line| line.strip_prefix("Cpus_allowed_list:"))
            .map(|value| value.trim().to_owned()),
    ))
}

#[cfg(not(target_os = "linux"))]
fn process_status() -> Result<(Option<u64>, Option<u64>, Option<String>)> {
    Ok((None, None, None))
}

fn run<A: Adapter>(config: Config) -> Result<Report> {
    config.validate()?;
    preflight::<A>()?;
    let mut adapter = A::new(Policy::ReleaseApproval)?;
    let cycle = prepare_cycle(&adapter, config.users, config.group_size)?;
    let (rss_before_kib, _, cpu_affinity) = process_status()?;
    let warmup_ns = config.warmup_ns();
    let end_ns = config.end_ns();
    let stop_ns = end_ns + config.drain_ms * 1_000_000;
    let warmup_offered = config.arrivals_before(warmup_ns)?;
    let total_offered = config.arrivals_before(end_ns)?;
    let mut metrics = Measurements {
        offered: if config.capacity {
            0
        } else {
            total_offered - warmup_offered
        },
        ..Measurements::default()
    };
    let start = Instant::now();
    let mut ordinal = 0_u64;
    loop {
        let mut now_ns = start.elapsed().as_nanos() as u64;
        let arrival_ns = if config.capacity {
            if now_ns >= end_ns {
                break;
            }
            now_ns
        } else {
            if ordinal >= total_offered || now_ns >= stop_ns {
                break;
            }
            let arrival = config.arrival_ns(ordinal);
            if now_ns < arrival {
                std::thread::sleep(Duration::from_nanos(arrival - now_ns));
                now_ns = start.elapsed().as_nanos() as u64;
                if now_ns >= stop_ns {
                    break;
                }
            }
            arrival
        };
        let measured = arrival_ns >= warmup_ns;
        if config.capacity && measured {
            metrics.offered += 1;
        }
        let prepared = &cycle[(ordinal % cycle.len() as u64) as usize];
        let step = &prepared.step;
        let service_start = Instant::now();
        let result = adapter.apply_prepared(step.op, std::hint::black_box(&prepared.event));
        let service_ns = service_start.elapsed().as_nanos() as u64;
        let finished_ns = start.elapsed().as_nanos() as u64;
        match result {
            Ok(allowed) if allowed == step.allowed => {
                metrics.record(&config, arrival_ns, finished_ns, service_ns, allowed);
            }
            result => {
                metrics.error = Some(match result {
                    Ok(actual) => format!(
                        "step {ordinal}, user {}: expected {}, got {actual}",
                        prepared.step.event.resource - 1,
                        step.allowed
                    ),
                    Err(error) => format!("step {ordinal}: {error:#}"),
                });
                break;
            }
        }
        ordinal += 1;
    }
    if metrics.error.is_none() {
        let remaining = Duration::from_nanos(end_ns).saturating_sub(start.elapsed());
        std::thread::sleep(remaining);
    }
    let elapsed_seconds = start.elapsed().as_secs_f64();
    let backlog_start = warmup_offered.saturating_sub(metrics.completed_before_warmup);
    let backlog_end = total_offered.saturating_sub(metrics.completed_before_end);
    let (rss_after_kib, peak_rss_kib, _) = process_status()?;
    let seconds = config.measurement_ms as f64 / 1000.0;
    Ok(Report {
        workload: WORKLOAD,
        input_mode: INPUT_MODE,
        junco_rev: JUNCO_REV,
        regorus_rev: REGORUS_REV,
        engine_configuration: A::configuration(),
        cpu_affinity,
        processed: ordinal,
        offered: metrics.offered,
        offered_per_second: (!config.capacity).then_some(metrics.offered as f64 / seconds),
        completed_in_window: metrics.completed_in_window,
        completed_including_drain: metrics.latency.count,
        achieved_per_second: metrics.completed_in_window as f64 / seconds,
        allowed: metrics.allowed,
        denied: metrics.denied,
        backlog_start: (!config.capacity).then_some(backlog_start),
        backlog_end: (!config.capacity).then_some(backlog_end),
        remaining_after_drain: (!config.capacity).then_some(total_offered.saturating_sub(ordinal)),
        latency: metrics.latency.summary(),
        service: metrics.service.summary(),
        sustained: (!config.capacity)
            .then(|| metrics.sustained(&config, backlog_start, backlog_end)),
        error: metrics.error,
        elapsed_seconds,
        rss_before_kib,
        rss_after_kib,
        peak_rss_kib,
        config,
    })
}

pub fn main<A: Adapter>() -> Result<()> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let verification = args.first().is_some_and(|arg| arg == "--verify");
    let args = if verification { &args[1..] } else { &args[..] };
    ensure!(
        args.len() == if verification { 3 } else { 2 },
        "usage: playback CONFIG.json OUTPUT.json | playback --verify CONFIG.json OUTPUT.json EVENTS"
    );
    let config = serde_json::from_slice(&std::fs::read(PathBuf::from(&args[0]))?)
        .context("parsing playback configuration")?;
    if verification {
        let events = args[2]
            .to_str()
            .context("event count must be UTF-8")?
            .parse()
            .context("invalid verification event count")?;
        let mut adapter = A::new(Policy::ReleaseApproval)?;
        let report = verify(&mut adapter, config, events)?;
        std::fs::write(PathBuf::from(&args[1]), serde_json::to_vec_pretty(&report)?)?;
        return Ok(());
    }
    let report = run::<A>(config)?;
    std::fs::write(PathBuf::from(&args[1]), serde_json::to_vec_pretty(&report)?)?;
    ensure!(
        report.error.is_none(),
        "playback failed: {}",
        report.error.as_deref().unwrap_or_default()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;

    use super::*;

    fn config() -> Config {
        Config {
            users: 3,
            group_size: 17,
            per_user_millihz: 930,
            warmup_ms: 1000,
            measurement_ms: 2000,
            drain_ms: 100,
            max_p99_ms: 100,
            min_completion_ratio: 0.99,
            capacity: false,
        }
    }

    struct ReferenceAdapter {
        reference: Reference,
        calls: u64,
        wrong_at: Option<u64>,
        preparations: Cell<u64>,
    }

    impl Adapter for ReferenceAdapter {
        type Prepared = Event;

        fn configuration() -> serde_json::Value {
            serde_json::json!({"test": true})
        }

        fn new(policy: Policy) -> Result<Self> {
            Ok(Self {
                reference: Reference::new(policy),
                calls: 0,
                wrong_at: None,
                preparations: Cell::new(0),
            })
        }

        fn reset(&mut self) -> Result<()> {
            *self = Self::new(Policy::ReleaseApproval)?;
            Ok(())
        }

        fn apply(&mut self, step: &Step) -> Result<bool> {
            self.apply_prepared(step.op, &step.event)
        }

        fn apply_prepared(&mut self, op: Operation, event: &Event) -> Result<bool> {
            let actual = self.reference.apply(op, *event);
            let wrong = self.wrong_at == Some(self.calls);
            self.calls += 1;
            Ok(actual != wrong)
        }

        fn prepare(&self, event: Event) -> Result<Event> {
            ensure!(self.calls == 0, "preparation after evaluation started");
            self.preparations.set(self.preparations.get() + 1);
            Ok(event)
        }

        fn query(&mut self, event: &Event) -> Result<bool> {
            Ok(self.reference.permits(*event))
        }
    }

    #[test]
    fn full_replay_covers_warmup_and_all_offered_events_with_matching_outcomes() {
        let config = config();
        let events = config.arrivals_before(config.end_ns()).unwrap();
        let mut adapter = ReferenceAdapter::new(Policy::ReleaseApproval).unwrap();
        let report = verify(&mut adapter, config.clone(), events).unwrap();
        assert_eq!(adapter.calls, 9);
        assert_eq!(report.events, 9);
        assert_eq!(report.allowed, 6);
        assert_eq!(report.denied, 3);
        assert_eq!(report.outcome_sha256, report.reference_outcome_sha256);
        assert!(verify(&mut adapter, config, events - 1).is_err());
    }

    #[test]
    fn full_replay_detects_disagreement_beyond_the_old_preflight_prefix() {
        let config = Config {
            per_user_millihz: 100_000,
            warmup_ms: 50,
            measurement_ms: 350,
            ..config()
        };
        let events = config.arrivals_before(config.end_ns()).unwrap();
        let mut adapter = ReferenceAdapter::new(Policy::ReleaseApproval).unwrap();
        adapter.wrong_at = Some(97);
        let error = verify(&mut adapter, config, events).unwrap_err();
        assert!(error.to_string().contains("mismatch at step 97"));
        assert_eq!(adapter.calls, 98);
    }

    #[test]
    fn prepared_events_are_reused_without_freezing_temporal_state() {
        let config = Config {
            per_user_millihz: 100_000,
            warmup_ms: 50,
            measurement_ms: 350,
            ..config()
        };
        let events = config.arrivals_before(config.end_ns()).unwrap();
        let mut adapter = ReferenceAdapter::new(Policy::ReleaseApproval).unwrap();
        let report = verify(&mut adapter, config, events).unwrap();
        assert_eq!(adapter.preparations.get(), 12);
        assert_eq!(adapter.calls, 120);
        assert_eq!(report.allowed, 90);
        assert_eq!(report.denied, 30);
    }

    #[test]
    fn dataset_digest_includes_arrival_timing_not_just_verdicts() {
        let first = config();
        let second = Config {
            per_user_millihz: 1860,
            warmup_ms: 500,
            measurement_ms: 1000,
            ..first.clone()
        };
        let replay = |config: Config| {
            let events = config.arrivals_before(config.end_ns()).unwrap();
            let mut adapter = ReferenceAdapter::new(Policy::ReleaseApproval).unwrap();
            verify(&mut adapter, config, events).unwrap()
        };
        let first = replay(first);
        let second = replay(second);
        assert_eq!(first.events, second.events);
        assert_ne!(first.dataset_sha256, second.dataset_sha256);
        assert_eq!(first.outcome_sha256, second.outcome_sha256);
        assert_eq!(
            first.accepted_history_sha256,
            second.accepted_history_sha256
        );
    }

    #[test]
    fn schedule_is_staggered_and_excludes_end_boundary() {
        let config = config();
        assert_eq!(config.arrivals_before(0).unwrap(), 0);
        assert_eq!(config.arrivals_before(1).unwrap(), 1);
        for boundary in [1, 1000, 1_000_000_000, config.end_ns()] {
            let count = config.arrivals_before(boundary).unwrap();
            assert!(config.arrival_ns(count - 1) < boundary);
            assert!(config.arrival_ns(count) >= boundary);
        }
        for ordinal in 0..20 {
            let time = config.arrival_ns(ordinal);
            assert_eq!(config.arrivals_before(time).unwrap(), ordinal);
            assert_eq!(config.arrivals_before(time + 1).unwrap(), ordinal + 1);
        }
    }

    #[test]
    fn groups_complete_each_phase_before_advancing() {
        for group_size in [1, 2, 8, 16, 17, 18, 35, u32::MAX] {
            for users in [1_u32, 3, 17, 18, 33, 34, 35] {
                let mut reference = Reference::new(Policy::ReleaseApproval);
                let mut ordinal = 0;
                for _ in 0..3 {
                    for start in (0..users).step_by(group_size as usize) {
                        for phase in 0..4 {
                            for user in start..users.min(start.saturating_add(group_size)) {
                                let owner = 2 * i64::from(user) + 1;
                                let (actor, action, allowed) = match phase {
                                    0 => (owner, Action::Edit, true),
                                    1 => (owner, Action::Release, false),
                                    2 => (owner + 1, Action::Remove, true),
                                    _ => (owner, Action::Release, true),
                                };
                                let actual = step(users, group_size, ordinal);
                                assert_eq!(
                                    actual.event,
                                    Event::new(actor, action, i64::from(user) + 1),
                                    "users {users}, ordinal {ordinal}"
                                );
                                assert_eq!(actual.op, Operation::Commit);
                                assert_eq!(actual.allowed, allowed);
                                assert_eq!(reference.apply(actual.op, actual.event), allowed);
                                ordinal += 1;
                            }
                        }
                    }
                }
                assert_eq!(ordinal, 12 * u64::from(users));
            }
        }
    }

    #[test]
    fn playback_verdicts_match_literal_history_across_users_and_cycles() {
        let mut reference = Reference::new(Policy::ReleaseApproval);
        let mut denied = 0;
        for ordinal in 0..120 {
            let step = step(3, 17, ordinal);
            assert_eq!(
                reference.apply(step.op, step.event),
                step.allowed,
                "step {ordinal}"
            );
            denied += usize::from(!step.allowed);
        }
        assert_eq!(denied, 30);
    }

    #[test]
    fn latency_histogram_is_bounded_and_conservative() {
        let mut histogram = Histogram::default();
        for value in [0, 1, 63, 64, 127, 128, 1_000_000, u64::MAX] {
            histogram.record(value);
            assert_eq!(histogram.percentile(100), value);
        }
        let mut histogram = Histogram::default();
        for value in 1..=10_000 {
            histogram.record(value);
        }
        for percent in [50, 95, 99] {
            let expected = percent * 100;
            let estimate = histogram.percentile(percent);
            assert!(estimate >= expected);
            assert!(estimate <= expected + expected / 32);
        }
    }

    #[test]
    fn throughput_alone_does_not_pass_sustainability() {
        let config = config();
        let mut metrics = Measurements {
            offered: 100,
            completed_in_window: 100,
            ..Measurements::default()
        };
        metrics.latency.record(1_000_000);
        assert!(metrics.sustained(&config, 0, 0));
        assert!(!metrics.sustained(&config, 0, 2));
        metrics.completed_in_window = 98;
        assert!(!metrics.sustained(&config, 0, 0));
        metrics.completed_in_window = 100;
        metrics.latency.record(200_000_000);
        assert!(!metrics.sustained(&config, 0, 0));
        metrics.latency = Histogram::default();
        metrics.error = Some("evaluation limit".to_owned());
        assert!(!metrics.sustained(&config, 0, 0));
    }

    #[test]
    fn late_warmup_and_drain_are_not_counted_as_in_window_throughput() {
        let config = config();
        let mut metrics = Measurements::default();
        metrics.record(&config, 900_000_000, 1_100_000_000, 10_000, true);
        assert_eq!(metrics.completed_before_warmup, 0);
        assert_eq!(metrics.completed_before_end, 1);
        assert_eq!(metrics.latency.count, 0);
        metrics.record(&config, 1_000_000_000, 1_200_000_000, 10_000, true);
        metrics.record(&config, 2_900_000_000, 3_100_000_000, 10_000, false);
        assert_eq!(metrics.completed_in_window, 1);
        assert_eq!(metrics.completed_before_end, 2);
        assert_eq!(metrics.latency.count, 2);
        assert_eq!(metrics.allowed, 1);
        assert_eq!(metrics.denied, 1);
        assert_eq!(metrics.latency.max, 200_000_000);
        assert_eq!(metrics.service.max, 10_000);
    }

    #[test]
    fn invalid_or_overflowing_configurations_are_rejected() {
        for invalid in [
            Config {
                users: 0,
                ..config()
            },
            Config {
                group_size: 0,
                ..config()
            },
            Config {
                per_user_millihz: 0,
                ..config()
            },
            Config {
                measurement_ms: 0,
                ..config()
            },
            Config {
                warmup_ms: u64::MAX,
                ..config()
            },
            Config {
                min_completion_ratio: f64::NAN,
                ..config()
            },
        ] {
            assert!(invalid.validate().is_err());
        }
    }
}
