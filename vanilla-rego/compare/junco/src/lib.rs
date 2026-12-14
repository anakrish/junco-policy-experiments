//! Named-record Junco adapters. Rule shapes are adapted from Junco's progress benchmark
//! and this repository's cache_ab/E7 benchmarks (MIT or Apache-2.0 as applicable).

use std::sync::Arc;

use anyhow::{bail, Result};
use history_semantics::{PolicyDecision, TracePolicy, TraceRule};
use history_store::{Checkpoint, History, Store};
use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, Record, RegexExpr, Rule, RuleMode, TestExpr, Ty, Value,
};
use junco_policy::{
    fields::{ACTION, PRINCIPAL, RESOURCE},
    Action,
};
use vanilla_rego_compare::{Action as InputAction, Adapter, Event, Operation, Policy, Step};

const LOCK_TYPE: &[(&str, Ty)] = &[(PRINCIPAL, Ty::Int), (ACTION, Ty::Str), (RESOURCE, Ty::Int)];
const KEYED_TYPE: &[(&str, Ty)] = &[("who", Ty::Int), ("n", Ty::Int), ("where", Ty::Int)];

pub struct Junco {
    workload: Policy,
    history: History,
    policy: TracePolicy,
    empty: Checkpoint,
}

fn actor(comparison: Comparison) -> TestExpr {
    TestExpr::atom(
        comparison,
        AtomPattern::new(PRINCIPAL, Pattern::variable("actor")),
    )
}

fn resource(comparison: Comparison) -> TestExpr {
    TestExpr::atom(
        comparison,
        AtomPattern::new(RESOURCE, Pattern::variable("resource")),
    )
}

fn action(value: Action, comparison: Comparison) -> TestExpr {
    TestExpr::atom(
        comparison,
        AtomPattern::new(ACTION, Pattern::constant(Value::from(value))),
    )
}

fn lock_rule(policy: Policy) -> Result<Rule> {
    let head = |action| {
        Head::new([
            (PRINCIPAL, Pattern::variable("actor")),
            (ACTION, Pattern::constant(Value::from(action))),
            (RESOURCE, Pattern::variable("resource")),
        ])
    };
    match policy {
        Policy::PriorEdit => Ok(Rule::new(
            RuleMode::Require,
            head(Action::Release),
            RegexExpr::concat([
                RegexExpr::all(),
                RegexExpr::test(TestExpr::and([
                    actor(Comparison::Eq),
                    action(Action::Edit, Comparison::Eq),
                    resource(Comparison::Eq),
                ])),
                RegexExpr::all(),
            ]),
        )),
        Policy::ReleaseApproval => {
            let edit = TestExpr::and([
                resource(Comparison::Eq),
                action(Action::Edit, Comparison::Eq),
            ]);
            let non_edit = TestExpr::or([
                resource(Comparison::Neq),
                action(Action::Edit, Comparison::Neq),
            ]);
            let approval = TestExpr::and([
                resource(Comparison::Eq),
                action(Action::Remove, Comparison::Eq),
                actor(Comparison::Neq),
            ]);
            Ok(Rule::new(
                RuleMode::Require,
                head(Action::Release),
                RegexExpr::concat([
                    RegexExpr::all(),
                    RegexExpr::test(edit),
                    RegexExpr::star(RegexExpr::test(non_edit.clone())),
                    RegexExpr::test(approval),
                    RegexExpr::star(RegexExpr::test(non_edit)),
                ]),
            ))
        }
        Policy::Taint => Ok(Rule::new(
            RuleMode::Forbid,
            head(Action::Edit),
            RegexExpr::concat([
                RegexExpr::all(),
                RegexExpr::test(TestExpr::and([
                    actor(Comparison::Eq),
                    action(Action::Read, Comparison::Eq),
                    TestExpr::atom(
                        Comparison::Eq,
                        AtomPattern::new(RESOURCE, Pattern::constant(Value::int(0))),
                    ),
                ])),
                RegexExpr::all(),
            ]),
        )),
        Policy::LastFour => bail!("keyed policy requires the keyed adapter"),
    }
}

fn own(comparison: Comparison) -> TestExpr {
    let parts = [
        TestExpr::atom(comparison, AtomPattern::new("who", Pattern::variable("p"))),
        TestExpr::atom(
            comparison,
            AtomPattern::new("where", Pattern::variable("r")),
        ),
    ];
    if comparison == Comparison::Eq {
        TestExpr::and(parts)
    } else {
        TestExpr::or(parts)
    }
}

fn keyed_rule() -> Rule {
    let at_most_own = |count| {
        let mut parts = vec![RegexExpr::star(RegexExpr::test(own(Comparison::Neq)))];
        for _ in 0..count {
            parts.push(RegexExpr::test(own(Comparison::Eq)));
            parts.push(RegexExpr::star(RegexExpr::test(own(Comparison::Neq))));
        }
        RegexExpr::concat(parts)
    };
    Rule::new(
        RuleMode::Forbid,
        Head::new([
            ("who", Pattern::variable("p")),
            ("n", Pattern::variable("n")),
            ("where", Pattern::variable("r")),
        ]),
        RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::test(TestExpr::and([
                own(Comparison::Eq),
                TestExpr::atom(
                    Comparison::Eq,
                    AtomPattern::new("n", Pattern::constant(Value::int(1))),
                ),
            ])),
            RegexExpr::union((0..=3).map(at_most_own)),
        ]),
    )
}

fn lock_event(event: Event) -> Result<Record> {
    let action = match event.action {
        InputAction::Read => Action::Read,
        InputAction::Edit => Action::Edit,
        InputAction::Release => Action::Release,
        InputAction::Remove => Action::Remove,
        _ => bail!("non-lock action in lock workload"),
    };
    Ok(Record::new([
        (PRINCIPAL, Value::int(event.actor)),
        (ACTION, action.into()),
        (RESOURCE, Value::int(event.resource)),
    ]))
}

fn keyed_event(event: Event) -> Record {
    Record::new([
        ("who", Value::int(event.actor)),
        ("n", Value::int(event.n)),
        ("where", Value::int(event.resource)),
    ])
}

impl Adapter for Junco {
    type Prepared = Record;

    fn configuration() -> serde_json::Value {
        serde_json::json!({
            "allocator": "system",
            "api": "TracePolicy::decide + History::push",
            "event_format": "named-record",
            "history_retained": true,
            "store_limits": {"mlimit": null, "rlimit": null},
        })
    }

    fn new(workload: Policy) -> Result<Self> {
        let (fields, rule) = if workload == Policy::LastFour {
            (KEYED_TYPE, keyed_rule())
        } else {
            (LOCK_TYPE, lock_rule(workload)?)
        };
        let store = Arc::new(Store::new(fields)?);
        let history = History::new(store.clone())?;
        let empty = history.checkpoint();
        let policy = TracePolicy::new(
            store,
            [TraceRule::new(rule, |_| {
                ("temporal policy violation".to_owned(), vec![])
            })],
        )?;
        Ok(Self {
            workload,
            history,
            policy,
            empty,
        })
    }

    fn reset(&mut self) -> Result<()> {
        self.history.rollback(self.empty)?;
        Ok(())
    }

    fn apply(&mut self, step: &Step) -> Result<bool> {
        let prepared = self.prepare(step.event)?;
        self.apply_prepared(step.op, &prepared)
    }

    fn apply_prepared(&mut self, op: Operation, event: &Record) -> Result<bool> {
        let allowed = op == Operation::Observe || self.query(event)?;
        if op == Operation::Observe || (op == Operation::Commit && allowed) {
            self.history.push(event.clone())?;
        }
        Ok(allowed)
    }

    fn prepare(&self, event: Event) -> Result<Record> {
        if self.workload == Policy::LastFour {
            Ok(keyed_event(event))
        } else {
            lock_event(event)
        }
    }

    fn query(&mut self, event: &Record) -> Result<bool> {
        Ok(matches!(
            self.policy.decide(&self.history, event)?,
            PolicyDecision::Grant
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prepared_calls_preserve_accepted_history_and_nonmutating_queries() {
        let mut adapter = Junco::new(Policy::ReleaseApproval).unwrap();
        let edit = adapter
            .prepare(Event::new(1, InputAction::Edit, 1))
            .unwrap();
        let approve = adapter
            .prepare(Event::new(2, InputAction::Remove, 1))
            .unwrap();
        let release = adapter
            .prepare(Event::new(1, InputAction::Release, 1))
            .unwrap();
        assert!(!adapter.query(&release).unwrap());
        assert!(adapter
            .apply_prepared(Operation::Observe, &release)
            .unwrap());
        for _ in 0..3 {
            assert!(adapter.apply_prepared(Operation::Commit, &edit).unwrap());
            assert!(adapter.query(&approve).unwrap());
            assert!(!adapter.apply_prepared(Operation::Commit, &release).unwrap());
            assert!(adapter
                .apply_prepared(Operation::Observe, &approve)
                .unwrap());
            assert!(adapter.query(&edit).unwrap());
            assert!(adapter.apply_prepared(Operation::Commit, &release).unwrap());
        }
        adapter.reset().unwrap();
        assert!(!adapter.query(&release).unwrap());
    }
}
