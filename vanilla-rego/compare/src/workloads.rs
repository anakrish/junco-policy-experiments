//! Adapted progress seeds: junco-policy/benches/progress.rs at 726f1c7 (MIT/Apache-2.0).
//! Audit seeds: 09-latest-audit/src/bin/cache_ab.rs in this repository.
//! E7 uses the original fixture writer, not a separately implemented generator.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{bail, Context, Result};
use serde::Deserialize;

use crate::{Action, Case, Event, Operation, Policy, Reference, Step};

#[path = "../../../jtl0/bench/e7/src/fixture.rs"]
mod e7_fixture;

fn make_case(
    name: String,
    policy: Policy,
    seed: Vec<(Operation, Event)>,
    steps: Vec<(Operation, Event)>,
    snapshot: Vec<Event>,
) -> Case {
    let mut reference = Reference::new(policy);
    let mut annotate = |events: Vec<(Operation, Event)>| -> Vec<Step> {
        events
            .into_iter()
            .map(|(op, event)| Step {
                op,
                event,
                allowed: reference.apply(op, event),
            })
            .collect()
    };
    let seed = annotate(seed);
    let steps = annotate(steps);
    let snapshot = annotate(
        snapshot
            .into_iter()
            .map(|event| (Operation::Query, event))
            .collect(),
    );
    Case {
        name,
        policy,
        seed,
        steps,
        snapshot,
    }
}

#[derive(Clone, Copy)]
enum ReleaseCase {
    Approved,
    StaleApproval,
    SelfApproval,
    WrongResource,
    MissingApproval,
    MissingEdit,
    ApprovalBeforeEdit,
    UnrelatedEditAfterApproval,
}

// Keep the event positions and eight branches from Junco's progress.rs.
fn release_event(case: ReleaseCase, index: usize, length: usize) -> Event {
    let (mut actor, mut action, mut resource) = (0, Action::Read, 0);
    if index == length / 3 {
        match case {
            ReleaseCase::ApprovalBeforeEdit => (actor, action) = (1, Action::Remove),
            ReleaseCase::MissingEdit => {}
            _ => action = Action::Edit,
        }
    } else if index == 2 * length / 3 {
        match case {
            ReleaseCase::ApprovalBeforeEdit => action = Action::Edit,
            ReleaseCase::MissingApproval => {}
            ReleaseCase::SelfApproval => action = Action::Remove,
            ReleaseCase::WrongResource => (actor, action, resource) = (1, Action::Remove, 1),
            _ => (actor, action) = (1, Action::Remove),
        }
    } else if index == length - 1 {
        match case {
            ReleaseCase::StaleApproval => action = Action::Edit,
            ReleaseCase::UnrelatedEditAfterApproval => (action, resource) = (Action::Edit, 1),
            _ => {}
        }
    }
    Event::new(actor, action, resource)
}

pub fn preflight() -> Vec<Case> {
    let mut cases: Vec<_> = [
        ("approved", ReleaseCase::Approved),
        ("stale", ReleaseCase::StaleApproval),
        ("self", ReleaseCase::SelfApproval),
        ("wrong-resource", ReleaseCase::WrongResource),
        ("missing-approval", ReleaseCase::MissingApproval),
        ("missing-edit", ReleaseCase::MissingEdit),
        ("approval-before-edit", ReleaseCase::ApprovalBeforeEdit),
        ("unrelated-edit", ReleaseCase::UnrelatedEditAfterApproval),
    ]
    .into_iter()
    .map(|(name, case)| {
        make_case(
            name.to_owned(),
            Policy::ReleaseApproval,
            (0..16)
                .map(|index| (Operation::Commit, release_event(case, index, 16)))
                .collect(),
            vec![(Operation::Query, Event::new(0, Action::Release, 0))],
            vec![],
        )
    })
    .collect();
    cases.push(make_case(
        "two-approvers".to_owned(),
        Policy::ReleaseApproval,
        vec![],
        vec![
            (Operation::Commit, Event::new(0, Action::Edit, 0)),
            (Operation::Commit, Event::new(1, Action::Remove, 0)),
            (Operation::Commit, Event::new(0, Action::Remove, 0)),
            (Operation::Query, Event::new(0, Action::Release, 0)),
        ],
        vec![],
    ));
    let feed = |actor, resource, n| {
        (
            Operation::Observe,
            Event {
                actor,
                resource,
                n,
                action: Action::Feed,
            },
        )
    };
    let query = || (Operation::Query, Event::new(102, Action::Ask, 0));
    cases.push(make_case(
        "keyed-boundaries".to_owned(),
        Policy::LastFour,
        vec![],
        vec![
            feed(102, 1, 1),
            query(),
            feed(102, 0, 1),
            query(),
            feed(102, 0, 0),
            feed(102, 0, 0),
            feed(102, 0, 0),
            query(),
            feed(102, 0, 0),
            query(),
        ],
        vec![],
    ));
    cases
}

pub fn generate(raw_directory: &Path) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for length in [16, 4096, 8192, 16384] {
        for policy in [Policy::PriorEdit, Policy::ReleaseApproval] {
            let seed = (0..length)
                .map(|index| {
                    let event = match policy {
                        Policy::PriorEdit if index == length / 2 => Event::new(0, Action::Edit, 0),
                        Policy::ReleaseApproval => {
                            release_event(ReleaseCase::Approved, index, length)
                        }
                        _ => Event::new(0, Action::Read, 0),
                    };
                    (Operation::Commit, event)
                })
                .collect();
            let query = Event::new(0, Action::Release, 0);
            let name = match policy {
                Policy::PriorEdit => "prior_edit",
                _ => "release_approval",
            };
            cases.push(make_case(
                format!("progress/{name}/{length}"),
                policy,
                seed,
                vec![(Operation::Query, query)],
                vec![query],
            ));
        }
    }

    // Same growing stream as cache_ab::replay, with the cursor cache enabled.
    for length in [500, 8000] {
        for keys in [1, 20] {
            let steps = (0..length)
                .map(|index| {
                    (
                        Operation::Commit,
                        Event::new((index % keys) as i64, Action::Edit, 0),
                    )
                })
                .collect();
            cases.push(make_case(
                format!("audit/growing/keys-{keys}/{length}"),
                Policy::Taint,
                vec![],
                steps,
                vec![],
            ));
        }
    }
    for keys in [1, 20] {
        let seed = (0..8000)
            .map(|index| {
                (
                    Operation::Observe,
                    Event::new((index % keys) as i64, Action::Read, 0),
                )
            })
            .collect();
        let queries: Vec<_> = (0..keys * 40)
            .map(|index| Event::new((index % keys) as i64, Action::Edit, 1))
            .collect();
        cases.push(make_case(
            format!("audit/frozen/keys-{keys}/8000"),
            Policy::Taint,
            seed,
            queries
                .iter()
                .map(|event| (Operation::Query, *event))
                .collect(),
            queries,
        ));
    }
    for keys in [1, 17] {
        for gap in [0, 8000 - keys] {
            let seed = (0..8000)
                .map(|position| {
                    let event = (0..keys)
                        .find(|key| position == 8000 - 1 - gap - key)
                        .map_or_else(
                            || Event::new(999, Action::Edit, 1),
                            |key| Event::new(key as i64, Action::Read, 0),
                        );
                    (Operation::Observe, event)
                })
                .collect();
            let queries: Vec<_> = (0..keys * 40)
                .map(|index| Event::new((index % keys) as i64, Action::Edit, 0))
                .collect();
            cases.push(make_case(
                format!("audit/witness/keys-{keys}/gap-{gap}/8000"),
                Policy::Taint,
                seed,
                queries
                    .iter()
                    .map(|event| (Operation::Query, *event))
                    .collect(),
                queries,
            ));
        }
    }
    for scenario in ["append-all", "append7", "append1", "snapshot"] {
        cases.push(e7(raw_directory, scenario)?);
    }
    Ok(cases)
}

#[derive(Deserialize)]
struct Grid {
    grid: Vec<Candidate>,
}

#[derive(Deserialize)]
struct Candidate {
    id: String,
    who: i64,
    #[serde(rename = "where")]
    resource: i64,
    n: i64,
}

#[derive(Deserialize)]
#[serde(tag = "op")]
enum E7Op {
    #[serde(rename = "ev")]
    Event {
        who: i64,
        #[serde(rename = "where")]
        resource: i64,
        n: i64,
    },
    #[serde(rename = "ask")]
    Ask { cand: String },
}

fn e7(raw_directory: &Path, scenario: &str) -> Result<Case> {
    let directory = raw_directory.join(scenario);
    e7_fixture::write(
        directory.to_str().context("E7 directory must be UTF-8")?,
        scenario,
    );
    let grid: Grid = serde_json::from_slice(&std::fs::read(directory.join("candidates.json"))?)?;
    let grid: BTreeMap<_, _> = grid
        .grid
        .into_iter()
        .map(|candidate| (candidate.id.clone(), candidate))
        .collect();
    let mut steps = Vec::new();
    for line in std::fs::read_to_string(directory.join("trace.jsonl"))?.lines() {
        let (op, event) = match serde_json::from_str::<E7Op>(line)? {
            E7Op::Event { who, resource, n } => (
                Operation::Observe,
                Event {
                    actor: who,
                    action: Action::Feed,
                    resource,
                    n,
                },
            ),
            E7Op::Ask { cand } => {
                let candidate = grid.get(&cand).context("unknown E7 candidate")?;
                (
                    Operation::Query,
                    Event {
                        actor: candidate.who,
                        action: Action::Ask,
                        resource: candidate.resource,
                        n: candidate.n,
                    },
                )
            }
        };
        steps.push((op, event));
    }
    let snapshot = if scenario == "snapshot" {
        let Some((Operation::Query, candidate)) = steps.last().copied() else {
            bail!("snapshot trace must end in a query");
        };
        vec![candidate; 8]
    } else {
        vec![]
    };
    Ok(make_case(
        format!("e7/{scenario}"),
        Policy::LastFour,
        vec![],
        steps,
        snapshot,
    ))
}
