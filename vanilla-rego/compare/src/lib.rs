//! Shared workloads and paired adapters for Junco and retained Regorus RVM.

pub mod bench;
pub mod playback;
mod workloads;

use std::path::Path;

use anyhow::{ensure, Context, Result};
use serde::{Deserialize, Serialize};

pub const JUNCO_REV: &str = "ec25661c235d6237586aac408101c04dc17d7157";
pub const REGORUS_REV: &str = "159f9143dde28a3856dd18f12765a0c75e06d355";

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Policy {
    PriorEdit,
    ReleaseApproval,
    Taint,
    LastFour,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Action {
    Read,
    Edit,
    Release,
    Remove,
    Feed,
    Ask,
}

impl Action {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Read => "read",
            Self::Edit => "edit",
            Self::Release => "release",
            Self::Remove => "remove",
            Self::Feed => "feed",
            Self::Ask => "ask",
        }
    }
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct Event {
    pub actor: i64,
    pub action: Action,
    pub resource: i64,
    pub n: i64,
}

impl Event {
    pub fn new(actor: i64, action: Action, resource: i64) -> Self {
        Self {
            actor,
            action,
            resource,
            n: 0,
        }
    }
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Operation {
    /// Authorize, and append only if allowed.
    Commit,
    /// Ingest an external fact without authorizing it.
    Observe,
    /// Authorize without appending, regardless of verdict.
    Query,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct Step {
    pub op: Operation,
    pub event: Event,
    pub allowed: bool,
}

#[derive(Debug, Deserialize, Serialize)]
pub struct Case {
    pub name: String,
    pub policy: Policy,
    pub seed: Vec<Step>,
    pub steps: Vec<Step>,
    pub snapshot: Vec<Step>,
}

impl Case {
    pub fn all_steps(&self) -> impl Iterator<Item = &Step> {
        self.seed.iter().chain(&self.steps)
    }

    pub fn operation_count(&self) -> usize {
        self.seed.len() + self.steps.len()
    }

    pub fn validate(&self) -> Result<()> {
        ensure!(self.operation_count() > 0, "empty case {}", self.name);
        let mut reference = Reference::new(self.policy);
        for (index, step) in self.all_steps().enumerate() {
            ensure!(
                reference.apply(step.op, step.event) == step.allowed,
                "{} step {index}: stored verdict disagrees with literal reference",
                self.name
            );
        }
        for step in &self.snapshot {
            ensure!(step.op == Operation::Query, "snapshot must contain queries");
            ensure!(
                reference.apply(step.op, step.event) == step.allowed,
                "{} snapshot verdict disagrees with literal reference",
                self.name
            );
        }
        Ok(())
    }
}

#[derive(Debug, Deserialize, Serialize)]
pub struct Suite {
    pub format_version: u32,
    pub junco_rev: String,
    pub regorus_rev: String,
    pub preflight: Vec<Case>,
    pub cases: Vec<Case>,
}

impl Suite {
    pub fn generate(raw_directory: &Path) -> Result<Self> {
        let cases = workloads::generate(raw_directory)?;
        let suite = Self {
            format_version: 1,
            junco_rev: JUNCO_REV.to_owned(),
            regorus_rev: REGORUS_REV.to_owned(),
            preflight: workloads::preflight(),
            cases,
        };
        suite.validate()?;
        Ok(suite)
    }

    pub fn load(path: &Path) -> Result<Self> {
        let suite: Self = serde_json::from_slice(
            &std::fs::read(path).with_context(|| format!("reading {}", path.display()))?,
        )
        .with_context(|| format!("parsing {}", path.display()))?;
        suite.validate()?;
        Ok(suite)
    }

    pub fn validate(&self) -> Result<()> {
        ensure!(self.format_version == 1, "unsupported shared trace format");
        ensure!(self.junco_rev == JUNCO_REV, "wrong Junco revision in suite");
        ensure!(
            self.regorus_rev == REGORUS_REV,
            "wrong Regorus revision in suite"
        );
        ensure!(!self.cases.is_empty(), "empty comparison suite");
        let mut names = std::collections::BTreeSet::new();
        for case in self.preflight.iter().chain(&self.cases) {
            ensure!(names.insert(&case.name), "duplicate case {}", case.name);
            case.validate()?;
        }

        Ok(())
    }
}

pub trait Adapter: Sized {
    type Prepared;

    fn configuration() -> serde_json::Value;
    fn new(policy: Policy) -> Result<Self>;
    fn reset(&mut self) -> Result<()>;
    fn apply(&mut self, step: &Step) -> Result<bool>;
    fn apply_prepared(&mut self, op: Operation, event: &Self::Prepared) -> Result<bool>;
    fn prepare(&self, event: Event) -> Result<Self::Prepared>;
    fn query(&mut self, event: &Self::Prepared) -> Result<bool>;
}

pub fn replay<A: Adapter>(adapter: &mut A, case: &Case) -> Result<()> {
    for (index, step) in case.all_steps().enumerate() {
        let allowed = adapter
            .apply(std::hint::black_box(step))
            .with_context(|| format!("{} step {index}", case.name))?;
        ensure!(
            allowed == step.allowed,
            "{} step {index}: expected {}, got {allowed}",
            case.name,
            step.allowed
        );
        std::hint::black_box(allowed);
    }
    Ok(())
}

struct Reference {
    policy: Policy,
    history: Vec<Event>,
    resource_history: std::collections::BTreeMap<i64, Vec<Event>>,
}

impl Reference {
    fn new(policy: Policy) -> Self {
        Self {
            policy,
            history: Vec::new(),
            resource_history: std::collections::BTreeMap::new(),
        }
    }

    fn permits(&self, event: Event) -> bool {
        match self.policy {
            Policy::PriorEdit => {
                event.action != Action::Release
                    || self.history.iter().any(|old| {
                        old.action == Action::Edit
                            && old.actor == event.actor
                            && old.resource == event.resource
                    })
            }
            Policy::ReleaseApproval => {
                if event.action != Action::Release {
                    return true;
                }
                self.resource_history
                    .get(&event.resource)
                    .is_some_and(|history| {
                        history
                            .iter()
                            .rposition(|old| old.action == Action::Edit)
                            .is_some_and(|edit| {
                                history[edit + 1..].iter().any(|old| {
                                    old.action == Action::Remove && old.actor != event.actor
                                })
                            })
                    })
            }
            Policy::Taint => {
                event.action != Action::Edit
                    || !self.history.iter().any(|old| {
                        old.actor == event.actor && old.action == Action::Read && old.resource == 0
                    })
            }
            Policy::LastFour => !self
                .history
                .iter()
                .rev()
                .filter(|old| old.actor == event.actor && old.resource == event.resource)
                .take(4)
                .any(|old| old.n == 1),
        }
    }

    fn apply(&mut self, op: Operation, event: Event) -> bool {
        let allowed = op == Operation::Observe || self.permits(event);
        if op == Operation::Observe || (op == Operation::Commit && allowed) {
            if self.policy == Policy::ReleaseApproval {
                self.resource_history
                    .entry(event.resource)
                    .or_default()
                    .push(event);
            } else {
                self.history.push(event);
            }
        }
        allowed
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn original_approval_preflight_verdicts() {
        let cases = workloads::preflight();
        let expected = [true, false, false, false, false, false, false, true];
        for (case, expected) in cases.iter().take(8).zip(expected) {
            assert_eq!(
                case.steps.last().unwrap().allowed,
                expected,
                "{}",
                case.name
            );
            case.validate().unwrap();
        }
    }

    #[test]
    fn literal_reference_checks_key_boundaries_and_retains_prior_approvers() {
        let cases = workloads::preflight();
        let approval = cases
            .iter()
            .find(|case| case.name == "two-approvers")
            .unwrap();
        assert!(approval.steps.last().unwrap().allowed);
        let keyed = cases
            .iter()
            .find(|case| case.name == "keyed-boundaries")
            .unwrap();
        let verdicts: Vec<_> = keyed
            .steps
            .iter()
            .filter(|step| step.op == Operation::Query)
            .map(|step| step.allowed)
            .collect();
        assert_eq!(verdicts, [true, false, false, true]);
    }

    #[test]
    fn changed_expected_verdict_is_rejected() {
        let mut case = workloads::preflight().remove(0);
        case.steps.last_mut().unwrap().allowed = false;
        assert!(case.validate().is_err());
    }

    #[test]
    fn resource_indexed_history_matches_unindexed_approval_oracle() {
        let mut reference = Reference::new(Policy::ReleaseApproval);
        let mut history: Vec<Event> = Vec::new();
        let mut random = 17_u64;
        for _ in 0..10_000 {
            random = random.wrapping_mul(6364136223846793005).wrapping_add(1);
            let action = [Action::Edit, Action::Remove, Action::Release, Action::Read]
                [(random >> 32) as usize % 4];
            let event = Event::new(
                ((random >> 40) % 4) as i64,
                action,
                ((random >> 48) % 16) as i64 - 8,
            );
            let op = [Operation::Commit, Operation::Observe, Operation::Query]
                [(random >> 56) as usize % 3];
            let expected = op == Operation::Observe
                || action != Action::Release
                || history
                    .iter()
                    .rposition(|old| old.action == Action::Edit && old.resource == event.resource)
                    .is_some_and(|edit| {
                        history[edit + 1..].iter().any(|old| {
                            old.action == Action::Remove
                                && old.resource == event.resource
                                && old.actor != event.actor
                        })
                    });
            assert_eq!(reference.apply(op, event), expected, "{op:?} {event:?}");
            if op == Operation::Observe || (op == Operation::Commit && expected) {
                history.push(event);
            }
        }
        assert_eq!(
            reference
                .resource_history
                .values()
                .map(Vec::len)
                .sum::<usize>(),
            history.len()
        );
    }
}
