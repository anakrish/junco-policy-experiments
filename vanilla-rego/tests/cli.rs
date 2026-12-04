use serde_json::{json, Value};
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};
use vanilla_rego::{trace::Trace, Runner};

static CASE_ID: AtomicUsize = AtomicUsize::new(0);

struct Case {
    dir: PathBuf,
}

impl Case {
    fn new(trace: Value) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "vanilla-rego-cli-{}-{}",
            std::process::id(),
            CASE_ID.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir(&dir).unwrap();
        std::fs::write(
            dir.join("policy.rego"),
            r#"package policy
import rego.v1
n := object.get(input.temporal_state, "n", 0)
deny contains "blocked" if input.event.block
put := {"n": n + 1}
delete := set()
result := {"deny": deny, "put": put, "delete": delete}
"#,
        )
        .unwrap();
        std::fs::write(dir.join("trace.json"), trace.to_string()).unwrap();
        Self { dir }
    }

    fn run(&self, command: &str, extra: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_vanilla-rego"))
            .arg(command)
            .arg(self.dir.join("policy.rego"))
            .arg(self.dir.join("trace.json"))
            .args(extra)
            .output()
            .unwrap()
    }
}

impl Drop for Case {
    fn drop(&mut self) {
        std::fs::remove_file(self.dir.join("policy.rego")).unwrap();
        std::fs::remove_file(self.dir.join("trace.json")).unwrap();
        std::fs::remove_dir(&self.dir).unwrap();
    }
}

fn trace() -> Value {
    json!({
        "history_mode": "observed",
        "events": [
            {"event": {"block": false}, "allowed": true},
            {"event": {"block": true}, "allowed": false},
            {"event": {"block": false}, "allowed": true}
        ],
        "final_state": {"n": 3}
    })
}

#[test]
fn run_checks_denials_and_observed_final_state() {
    let case = Case::new(trace());
    let output = case.run("run", &[]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(
        report["state_debug"],
        format!("{:?}", regorus::Value::from_json_str(r#"{"n":3}"#).unwrap())
    );
    assert_eq!(report["denied"], 1);
    assert_eq!(report["verified"], true);
}

#[test]
fn shared_replay_resets_state_and_counts_all_transitions() {
    let case = Case::new(trace());
    let trace = Trace::load(&case.dir.join("trace.json")).unwrap();
    let source = std::fs::read_to_string(case.dir.join("policy.rego")).unwrap();
    let mut runner = Runner::compile(&source, trace.history_mode()).unwrap();
    let mut denied = 0;
    let mut puts = 0;
    for _ in 0..3 {
        runner.reset();
        let stats = trace.replay(&mut runner).unwrap();
        trace.verify_state(&runner).unwrap();
        denied += stats.denied;
        puts += stats.puts;
    }
    assert_eq!(denied, 3);
    assert_eq!(puts, 9);
    assert_eq!(trace.event_count(), 3);
}

#[test]
fn accepted_mode_excludes_denied_state_writes_from_replay_counts() {
    let mut input = trace();
    input["history_mode"] = json!("accepted");
    input["final_state"] = json!({"n": 2});
    let case = Case::new(input);
    let output = case.run("run", &[]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["denied"], 1);
    assert_eq!(report["applied_puts"], 2);
    assert_eq!(
        report["state_debug"],
        format!("{:?}", regorus::Value::from_json_str(r#"{"n":2}"#).unwrap())
    );
}

#[test]
fn incorrect_fixture_fails_instead_of_reporting_replay_success() {
    let mut input = trace();
    input["events"][1]["allowed"] = json!(true);
    let case = Case::new(input);
    let output = case.run("run", &[]);
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    assert!(String::from_utf8_lossy(&output.stderr).contains("event 1"));
}

#[test]
fn native_final_state_entries_are_compared_without_json_key_coercion() {
    let input = json!({
        "history_mode": "accepted",
        "events": [{"event": {}, "allowed": true}],
        "final_state_entries": [[1, "number"], ["1", "string"], [[1,"x"], "tuple"]]
    });
    let case = Case::new(input.clone());
    std::fs::write(
        case.dir.join("policy.rego"),
        r#"package policy
result := {"deny": set(), "put": {1: "number", "1": "string", [1,"x"]: "tuple"}, "delete": set()}
"#,
    )
    .unwrap();
    let output = case.run("run", &[]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["state_entries"], 3);
    let debug = report["state_debug"].as_str().unwrap();
    assert!(debug.contains("Number(") && debug.contains("String(") && debug.contains("Array("));

    let mut wrong = input;
    wrong["final_state_entries"][0][0] = json!("1");
    wrong["final_state_entries"][1][0] = json!(1);
    std::fs::write(case.dir.join("trace.json"), wrong.to_string()).unwrap();
    let output = case.run("run", &[]);
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("final state mismatch"));
}

#[test]
fn invalid_or_ambiguous_final_state_encodings_are_rejected() {
    for extra in [
        json!({"final_state_entries": [["n",1],["n",2]]}),
        json!({"final_state": {}, "final_state_entries": []}),
        json!({"final_state": []}),
    ] {
        let mut input = json!({
            "history_mode": "accepted",
            "events": [{"event": {}, "allowed": true}]
        });
        input
            .as_object_mut()
            .unwrap()
            .extend(extra.as_object().unwrap().clone());
        let case = Case::new(input);
        assert!(Trace::load(&case.dir.join("trace.json")).is_err());
    }
}

#[test]
fn old_benchmark_command_points_to_criterion() {
    let case = Case::new(trace());
    let output = case.run("bench", &["0"]);
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("cargo bench --bench temporal"));
}

#[test]
fn cli_accepts_all_shipped_fixtures() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    for fixture in std::fs::read_dir(root.join("fixtures")).unwrap() {
        let path = fixture.unwrap().path();
        if path.extension().is_none_or(|ext| ext != "json") {
            continue;
        }
        let trace: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
        let policy = root
            .join("policies")
            .join(trace["policy"].as_str().unwrap());
        let output = Command::new(env!("CARGO_BIN_EXE_vanilla-rego"))
            .arg("run")
            .arg(policy)
            .arg(&path)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}: {}",
            path.display(),
            String::from_utf8_lossy(&output.stderr)
        );
    }
}
