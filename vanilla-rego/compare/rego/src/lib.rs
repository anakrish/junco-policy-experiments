use anyhow::{ensure, Result};
use regorus::Value;
use vanilla_rego::{EvaluationLimits, HistoryMode, Runner};
use vanilla_rego_compare::{Adapter, Event, Operation, Policy, Step};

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
}

impl Adapter for Rego {
    type Prepared = Value;

    fn configuration() -> serde_json::Value {
        serde_json::json!({
            "allocator": "regorus-mimalloc",
            "state_keys": "native-rego",
            "evaluation_limits": EvaluationLimits::default(),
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
            runner: Runner::compile(source, HistoryMode::Accepted)?,
        })
    }

    fn reset(&mut self) -> Result<()> {
        self.runner.reset();
        Ok(())
    }

    fn apply(&mut self, step: &Step) -> Result<bool> {
        let value = self.value(step.event)?;
        if step.op == Operation::Query {
            return self.query(&value);
        }
        let outcome = self.runner.evaluate(value)?;
        if step.op == Operation::Observe {
            ensure!(outcome.allowed(), "observation unexpectedly denied");
        }
        Ok(outcome.allowed())
    }

    fn prepare(&self, event: Event) -> Result<Value> {
        self.value(event)
    }

    fn query(&mut self, event: &Value) -> Result<bool> {
        let outcome = self.runner.evaluate(event.clone())?;
        ensure!(
            outcome.put_count == 0 && outcome.delete_count == 0,
            "a query must not mutate temporal state"
        );
        Ok(outcome.allowed())
    }
}
