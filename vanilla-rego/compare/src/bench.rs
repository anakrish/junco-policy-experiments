use std::cell::RefCell;
use std::path::PathBuf;
use std::time::Duration;

use anyhow::{ensure, Context, Result};
use criterion::{BatchSize, BenchmarkId, Criterion, PlottingBackend, Throughput};

use crate::{replay, Adapter, Suite};

pub fn configuration() -> Criterion {
    Criterion::default()
        .plotting_backend(PlottingBackend::Plotters)
        .sample_size(30)
        .warm_up_time(Duration::from_millis(500))
        .measurement_time(Duration::from_secs(2))
}

pub fn run<A: Adapter>(criterion: &mut Criterion) {
    run_checked::<A>(criterion).expect("matched benchmark failed");
}

fn run_checked<A: Adapter>(criterion: &mut Criterion) -> Result<()> {
    let path =
        PathBuf::from(std::env::var_os("VANILLA_COMPARE_SUITE").context(
            "set VANILLA_COMPARE_SUITE; use compare/run.py to generate one shared suite",
        )?);
    let suite = Suite::load(&path)?;
    if let Some(path) = std::env::var_os("VANILLA_COMPARE_METADATA") {
        std::fs::write(path, serde_json::to_vec_pretty(&A::configuration())?)
            .context("writing engine configuration")?;
    }
    for case in &suite.preflight {
        let mut adapter = A::new(case.policy)?;
        replay(&mut adapter, case).context("semantic edge-case preflight")?;
    }
    let mut replay_group = criterion.benchmark_group("full_replay");
    for case in &suite.cases {
        let mut adapter = A::new(case.policy)?;
        replay(&mut adapter, case).context("conformance preflight")?;
        let adapter = RefCell::new(adapter);
        replay_group.throughput(Throughput::Elements(case.operation_count() as u64));
        replay_group.bench_with_input(
            BenchmarkId::from_parameter(&case.name),
            case,
            |bencher, case| {
                bencher.iter_batched_ref(
                    || {
                        let mut adapter = adapter.borrow_mut();
                        adapter.reset().expect("resetting adapter");
                        adapter
                    },
                    |adapter| replay(&mut **adapter, case).expect("full replay verdicts"),
                    BatchSize::PerIteration,
                );
            },
        );
    }
    replay_group.finish();

    let mut snapshot_group = criterion.benchmark_group("snapshot_query");
    for case in &suite.cases {
        if case.snapshot.is_empty() {
            continue;
        }
        let mut adapter = A::new(case.policy)?;
        replay(&mut adapter, case).context("snapshot preflight")?;
        let prepared = case
            .snapshot
            .iter()
            .map(|step| Ok((adapter.prepare(step.event)?, step.allowed)))
            .collect::<Result<Vec<_>>>()?;
        for (event, expected) in &prepared {
            ensure!(
                adapter.query(event)? == *expected,
                "snapshot warmup verdict"
            );
        }
        snapshot_group.throughput(Throughput::Elements(prepared.len() as u64));
        snapshot_group.bench_function(BenchmarkId::from_parameter(&case.name), |bencher| {
            bencher.iter(|| {
                for (event, expected) in &prepared {
                    let allowed = adapter
                        .query(std::hint::black_box(event))
                        .expect("snapshot query");
                    assert_eq!(allowed, *expected, "snapshot verdict");
                    std::hint::black_box(allowed);
                }
            });
        });
    }
    snapshot_group.finish();
    Ok(())
}
