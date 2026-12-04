use std::num::{NonZeroU32, NonZeroU64, NonZeroUsize};
use std::time::Duration;

use regorus::{rvm::vm::VmError, Value};
use vanilla_rego::{EvaluationLimits, HistoryMode, Runner};

fn json(source: &str) -> Value {
    Value::from_json_str(source).unwrap()
}

fn compile(body: &str, mode: HistoryMode) -> Runner {
    Runner::compile(&format!("package policy\n{body}"), mode).unwrap()
}

const MUTATIONS: &str = r#"
deny contains "blocked" if { input.event.blocked == true }
delete contains key if { some key in input.event.delete }
put := object.get(input.event, "put", {})
result := {"deny": deny, "put": put, "delete": delete}
"#;

#[test]
fn retained_vm_reads_current_state_and_reset_starts_fresh() {
    let mut runner = compile(
        r#"
deny contains "unexpected history" if {
    object.get(input.temporal_state, "counter", 0) != input.event.expected
}
result := {
    "deny": deny,
    "put": {"counter": object.get(input.temporal_state, "counter", 0) + 1},
    "delete": set(),
}
"#,
        HistoryMode::Accepted,
    );
    for expected in 0..5 {
        let outcome = runner
            .evaluate(json(&format!(r#"{{"expected":{expected}}}"#)))
            .unwrap();
        assert!(outcome.allowed(), "{outcome:?}");
        assert_eq!(outcome.put_count, 1);
        assert_eq!(runner.state()["counter"], Value::from(expected + 1));
    }
    runner.reset();
    assert_eq!(runner.state(), &json("{}"));
    assert!(runner
        .evaluate(json(r#"{"expected":0}"#))
        .unwrap()
        .allowed());
    assert_eq!(runner.state(), &json(r#"{"counter":1}"#));
}

#[test]
fn puts_replace_whole_entries_and_deletes_are_idempotent() {
    let mut runner = compile(MUTATIONS, HistoryMode::Accepted);
    runner
        .evaluate(json(r#"{"put":{"a":{"old":1,"keep":2},"b":3}}"#))
        .unwrap();
    runner.evaluate(json(r#"{"put":{"a":{"new":4}}}"#)).unwrap();
    assert_eq!(runner.state(), &json(r#"{"a":{"new":4},"b":3}"#));
    let outcome = runner
        .evaluate(json(r#"{"delete":["a","absent"]}"#))
        .unwrap();
    assert_eq!(outcome.delete_count, 2);
    assert_eq!(runner.state(), &json(r#"{"b":3}"#));
    runner.evaluate(json(r#"{"delete":["a"]}"#)).unwrap();
    assert_eq!(runner.state(), &json(r#"{"b":3}"#));
}

#[test]
fn native_keys_preserve_types_tuple_boundaries_and_deletion() {
    let mut runner = compile(
        r#"
deny := set()
put := {input.event.key: input.event.value} if {
    not input.event.delete
} else := {}
delete contains input.event.key if { input.event.delete }
result := {"deny": deny, "put": put, "delete": delete}
"#,
        HistoryMode::Accepted,
    );
    let keys = [
        r#"1"#,
        r#""1""#,
        r#"[1,"x"]"#,
        r#"["1","x"]"#,
        r#"["a,b","c"]"#,
        r#"["a","b,c"]"#,
        r#"false"#,
        r#"null"#,
    ];
    for (index, key) in keys.iter().enumerate() {
        runner
            .evaluate(json(&format!(r#"{{"key":{key},"value":{index}}}"#)))
            .unwrap();
    }
    assert_eq!(runner.state().as_object().unwrap().len(), keys.len());
    for (index, key) in keys.iter().enumerate() {
        assert_eq!(
            runner.state().as_object().unwrap().get(&json(key)),
            Some(&Value::from(index as u64))
        );
    }
    runner
        .evaluate(json(r#"{"key":[1,"x"],"value":{"replacement":true}}"#))
        .unwrap();
    assert_eq!(
        runner.state().as_object().unwrap().get(&json(r#"[1,"x"]"#)),
        Some(&json(r#"{"replacement":true}"#))
    );
    for key in [r#"[1,"x"]"#, "1"] {
        for _ in 0..2 {
            let outcome = runner
                .evaluate(json(&format!(r#"{{"key":{key},"delete":true}}"#)))
                .unwrap();
            assert_eq!(outcome.delete_count, 1);
        }
        assert!(!runner.state().as_object().unwrap().contains_key(&json(key)));
    }
    assert!(runner
        .state()
        .as_object()
        .unwrap()
        .contains_key(&json(r#""1""#)));
    assert!(runner
        .state()
        .as_object()
        .unwrap()
        .contains_key(&json(r#"["1","x"]"#)));
}

#[test]
fn native_key_conflicts_are_atomic_and_denied_updates_follow_mode() {
    for mode in [HistoryMode::Accepted, HistoryMode::Observed] {
        let mut runner = compile(
            r#"
deny contains "blocked" if { input.event.blocked }
put := {input.event.key: input.event.value}
delete contains input.event.key if { input.event.conflict }
result := {"deny": deny, "put": put, "delete": delete}
"#,
            mode,
        );
        runner.evaluate(json(r#"{"key":[1,2],"value":1}"#)).unwrap();
        let before = runner.state().clone();
        for key in ["1", r#"[1,2]"#] {
            let error = runner
                .evaluate(json(&format!(
                    r#"{{"key":{key},"value":2,"conflict":true}}"#
                )))
                .unwrap_err();
            assert!(error.to_string().contains("both put and delete"));
            assert_eq!(runner.state(), &before);
        }
        let outcome = runner
            .evaluate(json(r#"{"key":[1,2],"value":3,"blocked":true}"#))
            .unwrap();
        assert!(!outcome.allowed());
        let expected = if mode == HistoryMode::Accepted { 1 } else { 3 };
        assert_eq!(
            runner.state().as_object().unwrap().get(&json("[1,2]")),
            Some(&Value::from(expected))
        );
    }
}

#[test]
fn denied_updates_follow_history_mode() {
    for mode in [HistoryMode::Accepted, HistoryMode::Observed] {
        let mut runner = compile(MUTATIONS, mode);
        runner.evaluate(json(r#"{"put":{"old":1}}"#)).unwrap();
        let outcome = runner
            .evaluate(json(r#"{"blocked":true,"put":{"new":2},"delete":["old"]}"#))
            .unwrap();
        assert_eq!(outcome.deny, ["blocked"]);
        assert!(!outcome.allowed());
        match mode {
            HistoryMode::Accepted => {
                assert_eq!(runner.state(), &json(r#"{"old":1}"#));
                assert_eq!((outcome.put_count, outcome.delete_count), (0, 0));
            }
            HistoryMode::Observed => {
                assert_eq!(runner.state(), &json(r#"{"new":2}"#));
                assert_eq!((outcome.put_count, outcome.delete_count), (1, 1));
            }
        }
    }
}

#[test]
fn malformed_outputs_are_rejected_atomically() {
    let invalid = [
        "true",
        "null",
        "[]",
        "{}",
        r#"{"deny":set(),"put":{},"delete":set(),"extra":true}"#,
        r#"{"deny":[],"put":{"new":1},"delete":set()}"#,
        r#"{"deny":{1},"put":{"new":1},"delete":set()}"#,
        r#"{"deny":set(),"put":[],"delete":set()}"#,
        r#"{"deny":set(),"put":{"new":1},"delete":[]}"#,
        r#"{"deny":set(),"put":{"new":1},"delete":{"new"}}"#,
        "input.event.missing",
    ];
    for mode in [HistoryMode::Accepted, HistoryMode::Observed] {
        for expression in invalid {
            let mut runner = compile(
                &format!(
                    r#"
result := {{"deny":set(),"put":{{"seed":1}},"delete":set()}} if {{
    input.event.seed == true
}} else := {expression}
"#
                ),
                mode,
            );
            runner.evaluate(json(r#"{"seed":true}"#)).unwrap();
            let before = runner.state().clone();
            assert!(
                runner.evaluate(json("{}")).is_err(),
                "accepted invalid result: {expression}"
            );
            assert_eq!(runner.state(), &before, "{expression}");
            // A rejected output must not poison the retained VM.
            assert!(runner.evaluate(json(r#"{"seed":true}"#)).unwrap().allowed());
        }
    }
}

#[test]
fn malformed_events_do_not_change_state() {
    let mut runner = compile(MUTATIONS, HistoryMode::Observed);
    runner.evaluate(json(r#"{"put":{"seed":1}}"#)).unwrap();
    for event in [
        Value::Undefined,
        Value::new_set(),
        json("null"),
        json("true"),
        json("5"),
        json(r#""string""#),
        json("[]"),
    ] {
        assert!(runner.evaluate(event).is_err());
        assert_eq!(runner.state(), &json(r#"{"seed":1}"#));
    }
    assert!(runner.evaluate(json("{}")).unwrap().allowed());
}

#[test]
fn vm_errors_preserve_state_and_allow_recovery() {
    let mut runner = Runner::compile_with_limits(
        r#"
package policy
result := {
    "deny": set(),
    "put": {"seed": count([value |
        some value in object.get(input.event, "items", [1])
    ])},
    "delete": set(),
}
"#,
        HistoryMode::Observed,
        EvaluationLimits {
            instructions: NonZeroUsize::new(128).unwrap(),
            memory_bytes: NonZeroU64::new(1024 * 1024).unwrap(),
            wall_time: Duration::from_secs(5),
            ..EvaluationLimits::default()
        },
    )
    .unwrap();
    runner.evaluate(json("{}")).unwrap();
    // Exceed the VM's instruction limit to exercise its failed-run cleanup.
    let items = vec![0; 30_000];
    let event = json(&serde_json::json!({"items": items}).to_string());
    let error = runner.evaluate(event.clone()).unwrap_err();
    assert!(matches!(
        error.downcast_ref::<VmError>(),
        Some(VmError::InstructionLimitExceeded { .. })
    ));
    assert_eq!(runner.state(), &json(r#"{"seed":1}"#));
    assert!(runner.evaluate(json("{}")).unwrap().allowed());
    runner.reset();
    assert_eq!(runner.state(), &json("{}"));
    assert!(runner.evaluate(json("{}")).unwrap().allowed());
    let error = runner.evaluate(event).unwrap_err();
    assert!(matches!(
        error.downcast_ref::<VmError>(),
        Some(VmError::InstructionLimitExceeded { .. })
    ));
}

#[test]
fn memory_budget_is_per_execution_and_failures_preserve_state() {
    let mut runner = Runner::compile_with_limits(
        r#"
package policy
result := {
    "deny": set(),
    "put": {"seed": array.concat(input.event.items, input.event.items)},
    "delete": set(),
}
"#,
        HistoryMode::Observed,
        EvaluationLimits {
            memory_bytes: NonZeroU64::new(8 * 1024).unwrap(),
            wall_time: Duration::from_secs(5),
            ..EvaluationLimits::default()
        },
    )
    .unwrap();
    let large = json(&serde_json::json!({"items": vec![0; 4096]}).to_string());
    for _ in 0..3 {
        assert!(runner.evaluate(json(r#"{"items":[1]}"#)).unwrap().allowed());
        let error = runner.evaluate(large.clone()).unwrap_err();
        assert!(matches!(
            error.downcast_ref::<VmError>(),
            Some(VmError::MemoryBudgetExceeded { .. })
        ));
        assert_eq!(runner.state(), &json(r#"{"seed":[1,1]}"#));
        runner.reset();
    }
}

#[test]
fn wall_timer_is_enforced_after_reset() {
    let mut runner = Runner::compile_with_limits(
        &format!("package policy\n{MUTATIONS}"),
        HistoryMode::Observed,
        EvaluationLimits {
            wall_time: Duration::ZERO,
            timer_check_interval: NonZeroU32::new(1).unwrap(),
            ..EvaluationLimits::default()
        },
    )
    .unwrap();
    for _ in 0..2 {
        let error = runner.evaluate(json(r#"{"put":{"seed":1}}"#)).unwrap_err();
        assert!(matches!(
            error.downcast_ref::<VmError>(),
            Some(VmError::TimeLimitExceeded { .. })
        ));
        assert_eq!(runner.state(), &json("{}"));
        runner.reset();
    }
}
