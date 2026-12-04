//! Bounded Linux retained-memory checks; run with diagnostics/run.py memory.

use std::time::{Duration, Instant};

use regorus::Value;
use regorus_mimalloc::{current_thread_live_bytes, global_allocation_stats_snapshot};
use vanilla_rego::{HistoryMode, Runner};

#[derive(Default)]
struct Slowest {
    wall: Duration,
    event: usize,
    before: i64,
    after: i64,
}

fn evaluate(
    runner: &mut Runner,
    event: &Value,
    expected: bool,
    index: usize,
    slowest: &mut Slowest,
) {
    let before = current_thread_live_bytes();
    let started = Instant::now();
    let outcome = runner.evaluate(event.clone()).unwrap();
    let wall = started.elapsed();
    assert_eq!(outcome.allowed(), expected);
    if wall > slowest.wall {
        *slowest = Slowest {
            wall,
            event: index,
            before,
            after: current_thread_live_bytes(),
        };
    }
}

fn rss_kib() -> usize {
    let status = std::fs::read_to_string("/proc/self/status").unwrap();
    status
        .lines()
        .find_map(|line| line.strip_prefix("VmRSS:"))
        .unwrap()
        .split_whitespace()
        .next()
        .unwrap()
        .parse()
        .unwrap()
}

fn sample(name: &str, events: usize, runner: Option<&Runner>, slowest: &Slowest) {
    let (keys, serialized) = runner.map_or((0, 0), |runner| {
        (
            runner.state().as_object().unwrap().len(),
            runner.state().to_json_str().unwrap().len(),
        )
    });
    let stats = global_allocation_stats_snapshot();
    println!(
        "{name},{events},{keys},{serialized},{},{},{},{},{},{},{}",
        stats.allocated,
        stats.peak,
        rss_kib(),
        slowest.wall.as_nanos(),
        slowest.event,
        slowest.before,
        slowest.after
    );
}

fn main() {
    println!("scenario,events,state_keys,state_json_bytes,live_bytes,peak_bytes,rss_kib,max_wall_ns,max_event,max_before_bytes,max_after_bytes");
    let source = std::fs::read_to_string("vanilla-rego/compare/policies/taint.rego").unwrap();
    let filler = Value::from_json_str(r#"{"actor":999,"kind":"edit","resource":1}"#).unwrap();
    let read = Value::from_json_str(r#"{"actor":0,"kind":"read","resource":0}"#).unwrap();
    let query = Value::from_json_str(r#"{"actor":0,"kind":"edit","resource":0}"#).unwrap();

    for (name, event, count) in [
        ("empty_state", &filler, 3_000_000),
        ("overwrite_one_key", &read, 500_000),
    ] {
        let mut runner = Runner::compile(&source, HistoryMode::Accepted).unwrap();
        let mut slowest = Slowest::default();
        for index in 0..1000 {
            evaluate(&mut runner, event, true, index, &mut slowest);
        }
        slowest = Slowest::default();
        sample(name, 0, Some(&runner), &slowest);
        for index in 1..=count {
            evaluate(&mut runner, event, true, index, &mut slowest);
            if index % 100_000 == 0 {
                sample(name, index, Some(&runner), &slowest);
            }
        }
        runner.reset();
        sample(&format!("{name}_reset"), count, Some(&runner), &slowest);
        drop(runner);
        sample(&format!("{name}_drop"), count, None, &slowest);
    }

    let mut runner = Runner::compile(&source, HistoryMode::Accepted).unwrap();
    let mut slowest = Slowest::default();
    for cycle in 1..=200 {
        runner.reset();
        for index in 0..7999 {
            evaluate(
                &mut runner,
                &filler,
                true,
                (cycle - 1) * 8040 + index,
                &mut slowest,
            );
        }
        evaluate(
            &mut runner,
            &read,
            true,
            (cycle - 1) * 8040 + 7999,
            &mut slowest,
        );
        for index in 8000..8040 {
            evaluate(
                &mut runner,
                &query,
                false,
                (cycle - 1) * 8040 + index,
                &mut slowest,
            );
        }
        assert_eq!(runner.state().as_object().unwrap().len(), 1);
        if cycle % 20 == 0 {
            sample("exact_trace_replay", cycle * 8040, Some(&runner), &slowest);
            runner.reset();
            sample("exact_trace_reset", cycle * 8040, Some(&runner), &slowest);
        }
    }
    drop(runner);
    sample("exact_trace_drop", 200 * 8040, None, &slowest);

    let mut runner = Runner::compile(&source, HistoryMode::Accepted).unwrap();
    let mut slowest = Slowest::default();
    sample("distinct_keys_control", 0, Some(&runner), &slowest);
    for index in 1..=5000 {
        let event = Value::from_json_str(&format!(
            r#"{{"actor":{index},"kind":"read","resource":0}}"#
        ))
        .unwrap();
        evaluate(&mut runner, &event, true, index, &mut slowest);
        if index % 500 == 0 {
            assert_eq!(runner.state().as_object().unwrap().len(), index);
            sample("distinct_keys_control", index, Some(&runner), &slowest);
        }
    }
    runner.reset();
    sample("distinct_keys_reset", 5000, Some(&runner), &slowest);
    drop(runner);
    sample("distinct_keys_drop", 5000, None, &slowest);
}
