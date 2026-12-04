use std::{fs, path::PathBuf};

use anyhow::{Context, Result};
use vanilla_rego::{trace::Trace, Runner};

#[test]
fn temporal_policy_fixtures() -> Result<()> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let mut paths = fs::read_dir(root.join("fixtures"))?
        .map(|entry| entry.map(|entry| entry.path()))
        .collect::<std::io::Result<Vec<_>>>()?;
    paths.retain(|path| {
        path.extension()
            .is_some_and(|extension| extension == "json")
    });
    paths.sort();
    assert!(!paths.is_empty(), "no temporal policy fixtures found");

    for path in paths {
        let run = || -> Result<()> {
            let trace = Trace::load(&path)?;
            let policy = trace.policy().context("fixture needs a policy")?;
            let source = fs::read_to_string(root.join("policies").join(policy))?;
            let mut runner = Runner::compile(&source, trace.history_mode())
                .with_context(|| format!("compiling {policy}"))?;
            trace.replay(&mut runner)?;
            trace.verify_state(&runner)?;
            Ok(())
        };
        run().with_context(|| format!("fixture {}", path.display()))?;
    }
    Ok(())
}
