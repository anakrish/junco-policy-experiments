use std::path::PathBuf;

use anyhow::{ensure, Context, Result};
use vanilla_rego_compare::Suite;

fn run() -> Result<()> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    ensure!(args.len() == 1, "usage: vanilla-rego-compare OUTPUT.json");
    let output = PathBuf::from(&args[0]);
    let parent = output.parent().context("output needs a parent directory")?;
    std::fs::create_dir_all(parent)?;
    let suite = Suite::generate(&parent.join("e7-raw"))?;
    std::fs::write(&output, serde_json::to_vec(&suite)?)?;
    println!(
        "Shared suite: {} cases, {} operations, {}",
        suite.cases.len(),
        suite
            .cases
            .iter()
            .map(|case| case.operation_count())
            .sum::<usize>(),
        output.display()
    );
    Ok(())
}

fn main() -> Result<()> {
    run()
}
