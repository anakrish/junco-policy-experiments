//! Linux x86_64 VM-only wall/CPU sampling; run with diagnostics/run.py latency.

use std::os::raw::{c_int, c_long};
use std::time::{Duration, Instant};

use regorus::languages::rego::compiler::Compiler;
use regorus::rvm::vm::{RegoVM, VmError};
#[cfg(feature = "tracking-mimalloc")]
use regorus::utils::limits::ExecutionTimerConfig;
#[cfg(feature = "tracking-mimalloc")]
use regorus::MemoryBudgetConfig;
use regorus::{Engine, Rc, Value};

#[repr(C)]
struct Timespec {
    seconds: c_long,
    nanoseconds: c_long,
}

unsafe extern "C" {
    fn clock_gettime(clock: c_int, value: *mut Timespec) -> c_int;
}

fn cpu_time() -> Duration {
    let mut time = Timespec {
        seconds: 0,
        nanoseconds: 0,
    };
    // Linux CLOCK_THREAD_CPUTIME_ID measures only this thread's consumed CPU.
    let status = unsafe { clock_gettime(3, &mut time) };
    assert_eq!(status, 0, "{}", std::io::Error::last_os_error());
    Duration::new(
        time.seconds.try_into().unwrap(),
        time.nanoseconds.try_into().unwrap(),
    )
}

fn quantile(histogram: &[u64], samples: u64, fraction: f64) -> u64 {
    let target = (samples as f64 * fraction).ceil() as u64;
    let mut count = 0;
    for (index, frequency) in histogram.iter().enumerate() {
        count += frequency;
        if count >= target {
            return (index as u64 + 1) * 100;
        }
    }
    unreachable!()
}

fn main() {
    const SAMPLES: u64 = 3_000_000;
    let mut unlimited = false;
    let mut serialized_keys = false;
    for argument in std::env::args().skip(1) {
        match argument.as_str() {
            "--unlimited" => unlimited = true,
            "--serialized-keys" => serialized_keys = true,
            _ => panic!("unknown argument: {argument}"),
        }
    }
    let mut source = std::fs::read_to_string("vanilla-rego/compare/policies/taint.rego").unwrap();
    if serialized_keys {
        const NATIVE_KEY: &str = "key := event.actor";
        assert_eq!(
            source.matches(NATIVE_KEY).count(),
            1,
            "taint key rule changed"
        );
        source = source.replace(NATIVE_KEY, "key := json.marshal(event.actor)");
    }
    println!(
        "Key encoding: {}",
        if serialized_keys {
            "json.marshal"
        } else {
            "native"
        }
    );
    let allocator = if cfg!(feature = "tracking-mimalloc") {
        "tracking mimalloc"
    } else {
        "system allocator"
    };
    let mut engine = Engine::new();
    engine.add_policy("policy.rego".to_owned(), source).unwrap();
    let entrypoint: Rc<str> = "data.policy.result".into();
    let compiled = engine.compile_with_entrypoint(&entrypoint).unwrap();
    let program = Compiler::compile_from_policy(&compiled, &["data.policy.result"]).unwrap();
    let mut vm = RegoVM::new();
    vm.load_program(program);
    vm.set_data(Value::new_object()).unwrap();
    if unlimited {
        vm.set_max_instructions(usize::MAX);
        println!("Limits: disabled; {allocator}; instruction ceiling usize::MAX");
    } else {
        #[cfg(not(feature = "tracking-mimalloc"))]
        panic!("budgeted mode requires tracking mimalloc; use --unlimited");
        #[cfg(feature = "tracking-mimalloc")]
        {
            vm.set_memory_budget_config(Some(MemoryBudgetConfig {
                limit: std::num::NonZeroU64::new(64 * 1024).unwrap(),
            }));
            vm.set_max_instructions(10_000);
            vm.set_execution_timer_config(Some(ExecutionTimerConfig {
                limit: Duration::from_millis(1),
                check_interval: std::num::NonZeroU32::new(16).unwrap(),
            }));
            println!("Limits: 65536 bytes, 10000 instructions, 1ms, interval 16; {allocator}");
        }
    }
    let input = Value::from_json_str(
        r#"{"event":{"actor":999,"kind":"edit","resource":1},"temporal_state":{}}"#,
    )
    .unwrap();
    for _ in 0..50 {
        vm.set_input(input.clone());
        vm.execute().unwrap();
    }
    let mut wall_histogram = [0; 10_001];
    let mut cpu_histogram = [0; 10_001];
    let mut maximum = (Duration::ZERO, Duration::ZERO, Duration::ZERO, 0);
    let mut timeouts = 0;
    let mut over_1ms = 0;
    let mut slow = Vec::new();
    let started = Instant::now();
    for index in 0..SAMPLES {
        vm.set_input(input.clone());
        let total_start = Instant::now();
        let cpu_start = cpu_time();
        let wall_start = Instant::now();
        let result = vm.execute();
        let wall = wall_start.elapsed();
        let cpu = cpu_time() - cpu_start;
        let clock_overhead = total_start.elapsed().saturating_sub(wall);
        if wall > Duration::from_millis(1) {
            over_1ms += 1;
        }
        wall_histogram[(wall.as_nanos() / 100).min(10_000) as usize] += 1;
        cpu_histogram[(cpu.as_nanos() / 100).min(10_000) as usize] += 1;
        if wall > maximum.0 {
            maximum = (wall, cpu, clock_overhead, index);
        }
        match result {
            Ok(value) => assert!(value["deny"].as_set().unwrap().is_empty()),
            Err(error) => {
                assert!(
                    matches!(error, VmError::TimeLimitExceeded { .. }),
                    "{error:#}"
                );
                timeouts += 1;
            }
        }
        if wall >= Duration::from_micros(100) && slow.len() < 32 {
            slow.push((index, wall, cpu, clock_overhead));
        }
        vm.set_input(Value::Undefined);
    }
    println!(
        "Samples={SAMPLES}; elapsed={:?}; 1ms_VM_timeouts={timeouts}",
        started.elapsed()
    );
    println!("Whole VM calls over 1ms: {over_1ms}");
    for (name, fraction) in [("p50", 0.50), ("p99", 0.99), ("p99.9", 0.999)] {
        println!(
            "{name}: wall<={}ns; thread_CPU<={}ns",
            quantile(&wall_histogram, SAMPLES, fraction),
            quantile(&cpu_histogram, SAMPLES, fraction)
        );
    }
    println!(
        "Maximum VM wall={:?}; thread_CPU_envelope={:?}; clock_overhead={:?}; index={}",
        maximum.0, maximum.1, maximum.2, maximum.3
    );
    for (index, wall, cpu, overhead) in slow {
        println!("Slow event {index}: VM_wall={wall:?}; thread_CPU_envelope={cpu:?}; clock_overhead={overhead:?}");
    }
}
