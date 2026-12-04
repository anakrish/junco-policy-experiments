use std::cell::RefCell;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::time::Duration;

use anyhow::{bail, ensure, Context, Result};
use criterion::{
    criterion_group, criterion_main, BatchSize, BenchmarkId, Criterion, PlottingBackend, Throughput,
};
use std::hint::black_box;
use vanilla_rego::{trace::Trace, EvaluationLimits, Runner};

struct Case {
    name: String,
    policy_name: String,
    source: String,
    trace: Trace,
}

fn load_case(trace_path: &Path, policy_path: Option<&Path>, root: &Path) -> Result<Case> {
    let trace = Trace::load(trace_path)?;
    let policy_path = match policy_path {
        Some(path) => path.to_owned(),
        None => root.join("policies").join(
            trace
                .policy()
                .context("benchmark trace needs a policy field")?,
        ),
    };
    let name = |path: &Path| -> Result<String> {
        Ok(path
            .file_stem()
            .and_then(|name| name.to_str())
            .context("benchmark file name must be UTF-8")?
            .to_owned())
    };
    Ok(Case {
        name: name(trace_path)?,
        policy_name: name(&policy_path)?,
        source: std::fs::read_to_string(&policy_path)
            .with_context(|| format!("reading {}", policy_path.display()))?,
        trace,
    })
}

fn load_cases() -> Result<Vec<Case>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    match (
        std::env::var_os("VANILLA_REGO_POLICY"),
        std::env::var_os("VANILLA_REGO_TRACE"),
    ) {
        (Some(policy), Some(trace)) => {
            return Ok(vec![load_case(
                Path::new(&trace),
                Some(Path::new(&policy)),
                root,
            )?]);
        }
        (None, None) => {}
        _ => bail!("set both VANILLA_REGO_POLICY and VANILLA_REGO_TRACE, or neither"),
    }
    let mut paths = std::fs::read_dir(root.join("fixtures"))?
        .map(|entry| entry.map(|entry| entry.path()))
        .collect::<std::io::Result<Vec<PathBuf>>>()?;
    paths.retain(|path| path.extension().is_some_and(|ext| ext == "json"));
    paths.sort();
    ensure!(!paths.is_empty(), "no benchmark traces found");
    paths
        .iter()
        .map(|path| load_case(path, None, root))
        .collect()
}

fn temporal(criterion: &mut Criterion) {
    eprintln!(
        "RVM configuration: {}",
        serde_json::json!({
            "allocator": "regorus-mimalloc",
            "state_keys": "native-rego",
            "evaluation_limits": EvaluationLimits::default(),
        })
    );
    let cases = load_cases().expect("loading benchmark traces");
    let mut compile = criterion.benchmark_group("compile");
    let mut seen = BTreeSet::new();
    for case in &cases {
        if !seen.insert(&case.policy_name) {
            continue;
        }
        compile.bench_with_input(
            BenchmarkId::from_parameter(&case.policy_name),
            case,
            |bencher, case| {
                bencher.iter(|| {
                    black_box(
                        Runner::compile(black_box(&case.source), case.trace.history_mode())
                            .expect("compiling RVM policy"),
                    )
                });
            },
        );
    }
    compile.finish();

    let mut replay = criterion.benchmark_group("replay");
    for case in &cases {
        let mut runner =
            Runner::compile(&case.source, case.trace.history_mode()).expect("compiling RVM policy");
        case.trace
            .replay(&mut runner)
            .expect("correctness preflight verdicts");
        case.trace
            .verify_state(&runner)
            .expect("correctness preflight state");
        let runner = RefCell::new(runner);
        replay.throughput(Throughput::Elements(case.trace.event_count() as u64));
        replay.bench_with_input(
            BenchmarkId::from_parameter(&case.name),
            case,
            |bencher, case| {
                bencher.iter_batched_ref(
                    || {
                        let mut runner = runner.borrow_mut();
                        case.trace
                            .verify_state(&runner)
                            .expect("previous replay final state");
                        runner.reset();
                        runner
                    },
                    |runner| {
                        black_box(case.trace.replay(runner).expect("replaying trace"));
                    },
                    BatchSize::PerIteration,
                );
                case.trace
                    .verify_state(&runner.borrow())
                    .expect("last replay final state");
            },
        );
    }
    replay.finish();
}

criterion_group! {
    name = benches;
    config = Criterion::default()
        .plotting_backend(PlottingBackend::Plotters)
        .sample_size(30)
        .warm_up_time(Duration::from_millis(500))
        .measurement_time(Duration::from_secs(2));
    targets = temporal
}
criterion_main!(benches);
