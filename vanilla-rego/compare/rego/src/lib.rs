use std::time::Duration;

use anyhow::{ensure, Result};
use regorus::Value;
use vanilla_rego::{EvaluationLimits, HistoryMode, Runner};
use vanilla_rego_compare::{Adapter, Event, Operation, Policy, Step};

// Benchmark-only: the 5 ms default can trip on load stalls and abort a run.
fn limits() -> EvaluationLimits {
    EvaluationLimits {
        wall_time: Duration::from_millis(50),
        ..EvaluationLimits::default()
    }
}

pub struct Rego {
    policy: Policy,
    runner: Runner,
}

impl Rego {
    fn value(&self, event: Event) -> Result<Value> {
        let mut value = Value::new_object();
        let object = value.as_object_mut()?;
        object.insert(Value::from("kind"), Value::from(event.action.as_str()));
        if self.policy == Policy::LastFour {
            object.insert(Value::from("who"), Value::from(event.actor));
            object.insert(Value::from("where"), Value::from(event.resource));
            object.insert(Value::from("n"), Value::from(event.n));
        } else {
            object.insert(Value::from("actor"), Value::from(event.actor));
            object.insert(Value::from("resource"), Value::from(event.resource));
        }
        Ok(value)
    }

    fn apply_value(&mut self, op: Operation, event: Value) -> Result<bool> {
        let outcome = self.runner.evaluate(event)?;
        if op == Operation::Observe {
            ensure!(outcome.allowed(), "observation unexpectedly denied");
        }
        if op == Operation::Query {
            ensure!(
                outcome.put_count == 0 && outcome.delete_count == 0,
                "a query must not mutate temporal state"
            );
        }
        Ok(outcome.allowed())
    }
}

impl Adapter for Rego {
    type Prepared = Value;

    fn configuration() -> serde_json::Value {
        serde_json::json!({
            "allocator": "regorus-mimalloc (allocation tracking for memory limits)",
            "state_keys": "native-rego",
            "evaluation_limits": limits(),
        })
    }

    fn new(policy: Policy) -> Result<Self> {
        let source = match policy {
            Policy::PriorEdit => include_str!("../../../policies/junco_ever_edited.rego"),
            Policy::ReleaseApproval => {
                include_str!("../../../policies/junco_release_approval.rego")
            }
            Policy::Taint => include_str!("../../policies/taint.rego"),
            Policy::LastFour => include_str!("../../../policies/keyed_last_four.rego"),
        };
        Ok(Self {
            policy,
            runner: Runner::compile_with_limits(source, HistoryMode::Accepted, limits())?,
        })
    }

    fn reset(&mut self) -> Result<()> {
        self.runner.reset();
        Ok(())
    }

    fn apply(&mut self, step: &Step) -> Result<bool> {
        let value = self.value(step.event)?;
        self.apply_value(step.op, value)
    }

    fn apply_prepared(&mut self, op: Operation, event: &Value) -> Result<bool> {
        self.apply_value(op, event.clone())
    }

    fn prepare(&self, event: Event) -> Result<Value> {
        self.value(event)
    }

    fn query(&mut self, event: &Value) -> Result<bool> {
        self.apply_value(Operation::Query, event.clone())
    }
}
