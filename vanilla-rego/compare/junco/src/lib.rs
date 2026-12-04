//! Typed Junco adapters. Rule shapes are adapted from Junco's progress benchmark
//! and this repository's cache_ab/E7 benchmarks (MIT or Apache-2.0 as applicable).

use std::sync::Arc;

use anyhow::{bail, ensure, Result};
use history_semantics::{PolicyDecision, TracePolicy, TraceRule, Validator};
use history_store::{Checkpoint, History, Store};
use history_syntax::{
    AtomPattern, Comparison, Component, Component3, ComponentPattern, Head, RegexExpr, Rule,
    RuleMode, TestExpr,
};
use junco_core::Request;
use junco_policy::{Action, LockComponent, LockEvent};
use vanilla_rego_compare::{Action as InputAction, Adapter, Event, Operation, Policy, Step};

type Lock = LockEvent<i64, i64>;
type Keyed = (u64, u64, u64);

pub enum Prepared {
    Lock(Lock),
    Keyed(Keyed),
}

pub struct Junco {
    state: State,
}

enum State {
    Rules {
        validator: Validator<Lock>,
        empty: Checkpoint,
    },
    Keyed {
        history: History<Keyed>,
        policy: TracePolicy<Keyed>,
        empty: Checkpoint,
    },
}

fn actor(comparison: Comparison) -> TestExpr<Lock> {
    TestExpr::atom(
        comparison,
        AtomPattern::new(Component(0), ComponentPattern::variable("actor")),
    )
}

fn resource(comparison: Comparison) -> TestExpr<Lock> {
    TestExpr::atom(
        comparison,
        AtomPattern::new(Component(2), ComponentPattern::variable("resource")),
    )
}

fn action(value: Action, comparison: Comparison) -> TestExpr<Lock> {
    TestExpr::atom(
        comparison,
        AtomPattern::new(
            Component(1),
            ComponentPattern::constant(LockComponent::Action(value)),
        ),
    )
}

fn lock_rule(policy: Policy) -> Result<Rule<Lock>> {
    let head = |action| {
        Head::new([
            ComponentPattern::variable("actor"),
            ComponentPattern::constant(LockComponent::Action(action)),
            ComponentPattern::variable("resource"),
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
                        AtomPattern::new(
                            Component(2),
                            ComponentPattern::constant(LockComponent::Resource(0)),
                        ),
                    ),
                ])),
                RegexExpr::all(),
            ]),
        )),
        Policy::LastFour => bail!("keyed policy requires the keyed adapter"),
    }
}

fn own(comparison: Comparison) -> TestExpr<Keyed> {
    let parts = [
        TestExpr::atom(
            comparison,
            AtomPattern::new(Component(0), ComponentPattern::variable("p")),
        ),
        TestExpr::atom(
            comparison,
            AtomPattern::new(Component(2), ComponentPattern::variable("r")),
        ),
    ];
    if comparison == Comparison::Eq {
        TestExpr::and(parts)
    } else {
        TestExpr::or(parts)
    }
}

fn keyed_rule() -> Rule<Keyed> {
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
            ComponentPattern::variable("p"),
            ComponentPattern::variable("n"),
            ComponentPattern::variable("r"),
        ]),
        RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::test(TestExpr::and([
                own(Comparison::Eq),
                TestExpr::atom(
                    Comparison::Eq,
                    AtomPattern::new(Component(1), ComponentPattern::constant(Component3::C1(1))),
                ),
            ])),
            RegexExpr::union((0..=3).map(at_most_own)),
        ]),
    )
}

fn lock_event(event: Event) -> Result<Lock> {
    let action = match event.action {
        InputAction::Read => Action::Read,
        InputAction::Edit => Action::Edit,
        InputAction::Release => Action::Release,
        InputAction::Remove => Action::Remove,
        _ => bail!("non-lock action in lock workload"),
    };
    Ok(LockEvent::new(event.actor, action, event.resource))
}

fn keyed_event(event: Event) -> Result<Keyed> {
    Ok((
        event.actor.try_into()?,
        event.n.try_into()?,
        event.resource.try_into()?,
    ))
}

impl Adapter for Junco {
    type Prepared = Prepared;

    fn configuration() -> serde_json::Value {
        serde_json::json!({"allocator": "system"})
    }

    fn new(policy: Policy) -> Result<Self> {
        let state = if policy == Policy::LastFour {
            let store = Arc::new(Store::<Keyed>::new()?);
            let history = History::new(store.clone())?;
            let empty = history.checkpoint();
            let policy = TracePolicy::new(
                store,
                [TraceRule::new(keyed_rule(), |_| {
                    ("keyed last-four violation".to_owned(), vec![])
                })],
            )?;
            State::Keyed {
                history,
                policy,
                empty,
            }
        } else {
            let store = Arc::new(Store::<Lock>::new()?);
            let mut builder = Validator::builder(store);
            builder.add_rule(lock_rule(policy)?)?;
            let validator = builder.finish()?;
            let empty = validator.checkpoint();
            State::Rules { validator, empty }
        };
        Ok(Self { state })
    }

    fn reset(&mut self) -> Result<()> {
        match &mut self.state {
            State::Rules { validator, empty } => validator.rollback(*empty)?,
            State::Keyed { history, empty, .. } => history.rollback(*empty)?,
        }
        Ok(())
    }

    fn apply(&mut self, step: &Step) -> Result<bool> {
        if step.op == Operation::Query {
            let prepared = self.prepare(step.event)?;
            return self.query(&prepared);
        }
        match &mut self.state {
            State::Rules { validator, .. } => {
                let allowed = validator
                    .check(Request::new(lock_event(step.event)?, ()))?
                    .is_grant();
                if step.op == Operation::Observe {
                    ensure!(allowed, "source observation unexpectedly denied");
                }
                Ok(allowed)
            }
            State::Keyed { history, .. } => {
                ensure!(step.op == Operation::Observe, "E7 feeds are observations");
                history.push(keyed_event(step.event)?)?;
                Ok(true)
            }
        }
    }

    fn prepare(&self, event: Event) -> Result<Prepared> {
        match &self.state {
            State::Rules { .. } => Ok(Prepared::Lock(lock_event(event)?)),
            State::Keyed { .. } => Ok(Prepared::Keyed(keyed_event(event)?)),
        }
    }

    fn query(&mut self, event: &Prepared) -> Result<bool> {
        match (&mut self.state, event) {
            (State::Rules { validator, .. }, Prepared::Lock(event)) => {
                Ok(validator.permits(event)?)
            }
            (
                State::Keyed {
                    history, policy, ..
                },
                Prepared::Keyed(event),
            ) => Ok(matches!(
                policy.decide(history, event)?,
                PolicyDecision::Grant
            )),
            _ => bail!("prepared query belongs to a different workload"),
        }
    }
}
