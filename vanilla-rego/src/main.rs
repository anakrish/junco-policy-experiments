use anyhow::{ensure, Context, Result};
use serde_json::json;
use std::path::Path;
use vanilla_rego::{trace::Trace, Runner};

const USAGE: &str = "\
Usage:
  vanilla-rego run POLICY.rego TRACE.json

Benchmarks: cargo bench --bench temporal
Trace: {\"history_mode\":\"accepted|observed\",\"events\":[{\"event\":{},\"allowed\":true}]}
Optional trace fields: policy, description, final_state or final_state_entries.
";

#[cfg(target_os = "linux")]
fn process_memory() -> Result<serde_json::Value> {
    let status = std::fs::read_to_string("/proc/self/status")?;
    let field = |name: &str| -> Result<u64> {
        let line = status
            .lines()
            .find_map(|line| line.strip_prefix(name))
            .with_context(|| format!("missing {name} in /proc/self/status"))?;
        let mut words = line.split_whitespace();
        let kib: u64 = words.next().context("missing memory value")?.parse()?;
        ensure!(words.next() == Some("kB"), "unexpected memory unit");
        kib.checked_mul(1024).context("memory value overflow")
    };
    Ok(json!({
        "rss_bytes": field("VmRSS:")?,
        "peak_rss_bytes": field("VmHWM:")?,
        "scope": "whole process, including compilation and preloaded trace"
    }))
}

#[cfg(not(target_os = "linux"))]
fn process_memory() -> Result<serde_json::Value> {
    Ok(json!({"available": false, "reason": "RSS reporting requires Linux"}))
}

fn execute(args: &[String]) -> Result<()> {
    if args.len() == 1 && matches!(args[0].as_str(), "--help" | "-h") {
        print!("{USAGE}");
        return Ok(());
    }
    ensure!(args.len() == 3 && args[0] == "run", "{USAGE}");
    let source =
        std::fs::read_to_string(&args[1]).with_context(|| format!("reading policy {}", args[1]))?;
    let trace = Trace::load(Path::new(&args[2]))?;
    let mut runner = Runner::compile(&source, trace.history_mode())?;
    let stats = trace.replay(&mut runner)?;
    trace.verify_state(&runner)?;
    let state_debug = format!("{:?}", runner.state());
    println!(
        "{}",
        serde_json::to_string_pretty(&json!({
            "engine": "regorus-rvm",
            "events": trace.event_count(),
            "denied": stats.denied,
            "applied_puts": stats.puts,
            "applied_deletes": stats.deletes,
            "history_mode": trace.history_mode_name(),
            "state_debug_bytes": state_debug.len(),
            "state_debug": state_debug,
            "state_entries": runner.state().as_object()?.len(),
            "process_memory": process_memory()?,
            "verified": true
        }))?
    );
    Ok(())
}

fn main() -> std::process::ExitCode {
    match execute(&std::env::args().skip(1).collect::<Vec<_>>()) {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error:#}");
            std::process::ExitCode::FAILURE
        }
    }
}
