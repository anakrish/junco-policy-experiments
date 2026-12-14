use std::collections::BTreeMap;

use anyhow::{anyhow, bail, ensure, Context, Result};
use tldr::{
    atom, val, var, Caps, Cmp, Event as NativeEvent, Mode, Policy as NativePolicy, Re, Rule, Tail,
    Test, Value, Verdict,
};
use vanilla_rego_compare::{Adapter, Event, Operation, Policy, Step};

// Upstream junco-oracle limits; keys/bytes raised so a key cap is not reported as throughput.
const CAPS: Caps = Caps {
    keys: 1 << 24,
    states: 1 << 16,
    count: 1 << 10,
    depth: 1 << 10,
    leaves: 1 << 12,
    rules: 1 << 12,
    bytes: 1 << 31,
};

pub struct Tldr {
    policy: NativePolicy,
    empty: NativePolicy,
    sequence: u64,
}

fn kind(action: &str, cmp: Cmp) -> Test {
    Test::Atom(atom("kind", cmp, val(action)))
}

fn resource(cmp: Cmp) -> Test {
    Test::Atom(atom("resource", cmp, var("resource")))
}

fn approval_rule() -> Rule {
    let non_edit = Test::Or(vec![resource(Cmp::Ne), kind("edit", Cmp::Ne)]);
    Rule {
        mode: Mode::Require,
        head: vec![
            atom("actor", Cmp::Eq, var("actor")),
            atom("kind", Cmp::Eq, val("release")),
            atom("resource", Cmp::Eq, var("resource")),
        ],
        tail: Tail::Re(Re::Concat(vec![
            Re::All,
            Re::Test(Test::And(vec![resource(Cmp::Eq), kind("edit", Cmp::Eq)])),
            Re::Star(Box::new(Re::Test(non_edit.clone()))),
            Re::Test(Test::And(vec![
                resource(Cmp::Eq),
                kind("remove", Cmp::Eq),
                Test::Atom(atom("actor", Cmp::Ne, var("actor"))),
            ])),
            Re::Star(Box::new(Re::Test(non_edit))),
        ])),
    }
}

impl Adapter for Tldr {
    type Prepared = Value;

    fn configuration() -> serde_json::Value {
        serde_json::json!({
            "allocator": "regorus-mimalloc (untracked)",
            "history_retained": false,
            "caps_source": "upstream junco-oracle benchmark; keys and bytes raised",
            "caps": {
                "keys": CAPS.keys, "states": CAPS.states, "count": CAPS.count,
                "depth": CAPS.depth, "leaves": CAPS.leaves, "rules": CAPS.rules,
                "bytes": CAPS.bytes,
            },
        })
    }

    fn new(policy: Policy) -> Result<Self> {
        ensure!(
            policy == Policy::ReleaseApproval,
            "TLDR playback adapter supports only release approval"
        );
        let mut policy = NativePolicy::new(CAPS);
        policy
            .rule(&approval_rule())
            .map_err(|error| anyhow!("loading TLDR approval rule: {error:?}"))?;
        Ok(Self {
            empty: policy.clone(),
            policy,
            sequence: 0,
        })
    }

    fn reset(&mut self) -> Result<()> {
        self.policy = self.empty.clone();
        self.sequence = 0;
        Ok(())
    }

    fn apply(&mut self, step: &Step) -> Result<bool> {
        let event = self.prepare(step.event)?;
        self.apply_prepared(step.op, &event)
    }

    fn apply_prepared(&mut self, op: Operation, event: &Value) -> Result<bool> {
        self.sequence = self
            .sequence
            .checked_add(1)
            .context("TLDR sequence overflow")?;
        let event = NativeEvent {
            ts: self.sequence,
            seq: self.sequence,
            rec: event.clone(),
        };
        let result = match op {
            Operation::Commit => self.policy.check(&event),
            Operation::Query => self.policy.decide(&event),
            Operation::Observe => self.policy.commit(&event).map(|()| Verdict::Allow),
        }
        .map_err(|error| anyhow!("TLDR {op:?} failed: {error:?}"))?;
        match result {
            Verdict::Allow => Ok(true),
            Verdict::Deny(..) => Ok(false),
            Verdict::Uncertified(rule, why) => {
                bail!("TLDR could not certify rule {rule}: {why:?}")
            }
        }
    }

    fn prepare(&self, event: Event) -> Result<Value> {
        Ok(Value::from(BTreeMap::from([
            (Value::from("kind"), Value::from(event.action.as_str())),
            (Value::from("actor"), Value::from(event.actor)),
            (Value::from("resource"), Value::from(event.resource)),
        ])))
    }

    fn query(&mut self, event: &Value) -> Result<bool> {
        self.apply_prepared(Operation::Query, event)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vanilla_rego_compare::{replay, Action, Case};

    #[test]
    fn approvals_match_literal_history_across_actors_resources_and_invalidation() {
        use Action::{Edit, Release, Remove};
        let case = Case {
            name: "tldr-approval-boundaries".to_owned(),
            policy: Policy::ReleaseApproval,
            seed: vec![],
            steps: [
                (1, Release, 1, false),
                (2, Remove, 1, true),
                (1, Edit, 1, true),
                (1, Release, 1, false),
                (1, Remove, 1, true),
                (1, Release, 1, false),
                (2, Remove, 1, true),
                (1, Release, 1, true),
                (2, Release, 1, true),
                (1, Release, 2, false),
                (3, Edit, 1, true),
                (1, Release, 1, false),
                (2, Remove, 2, true),
                (1, Release, 1, false),
                (2, Remove, 1, true),
                (1, Release, 1, true),
            ]
            .into_iter()
            .map(|(actor, action, resource, allowed)| Step {
                op: Operation::Commit,
                event: Event::new(actor, action, resource),
                allowed,
            })
            .collect(),
            snapshot: vec![],
        };
        case.validate().unwrap();
        let mut adapter = Tldr::new(case.policy).unwrap();
        replay(&mut adapter, &case).unwrap();
        adapter.reset().unwrap();
        replay(&mut adapter, &case).unwrap();
    }

    #[test]
    fn prepared_queries_do_not_commit_and_observations_do() {
        let mut adapter = Tldr::new(Policy::ReleaseApproval).unwrap();
        let edit = adapter.prepare(Event::new(1, Action::Edit, 1)).unwrap();
        let approve = adapter.prepare(Event::new(2, Action::Remove, 1)).unwrap();
        let release = adapter.prepare(Event::new(1, Action::Release, 1)).unwrap();
        for _ in 0..3 {
            assert!(adapter.apply_prepared(Operation::Commit, &edit).unwrap());
            assert!(adapter.query(&approve).unwrap());
            assert!(!adapter.query(&release).unwrap());
            assert!(adapter
                .apply_prepared(Operation::Observe, &approve)
                .unwrap());
            assert!(adapter.query(&edit).unwrap());
            assert!(adapter.query(&release).unwrap());
        }
        adapter.reset().unwrap();
        assert!(!adapter.query(&release).unwrap());
    }
}
