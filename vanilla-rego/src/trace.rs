use std::hint::black_box;
use std::path::Path;

use anyhow::{bail, ensure, Context, Result};
use regorus::Value;
use serde::Deserialize;

use crate::{HistoryMode, Runner};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Document {
    policy: Option<String>,
    #[serde(rename = "description")]
    _description: Option<String>,
    history_mode: String,
    events: Vec<Step>,
    final_state: Option<serde_json::Value>,
    final_state_entries: Option<Vec<(serde_json::Value, serde_json::Value)>>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Step {
    event: serde_json::Value,
    allowed: bool,
    #[serde(rename = "description")]
    _description: Option<String>,
}

struct Event {
    value: Value,
    allowed: bool,
}

pub struct Trace {
    policy: Option<String>,
    mode: HistoryMode,
    events: Vec<Event>,
    final_state: Option<Value>,
}

#[derive(Debug, Default, Eq, PartialEq)]
pub struct ReplayStats {
    pub denied: usize,
    pub puts: usize,
    pub deletes: usize,
}

impl Trace {
    pub fn load(path: &Path) -> Result<Self> {
        let document: Document = serde_json::from_slice(
            &std::fs::read(path).with_context(|| format!("reading {}", path.display()))?,
        )
        .with_context(|| format!("parsing {}", path.display()))?;
        ensure!(!document.events.is_empty(), "trace must contain events");
        let mode = match document.history_mode.as_str() {
            "accepted" => HistoryMode::Accepted,
            "observed" => HistoryMode::Observed,
            other => bail!("unknown history_mode {other:?}; expected accepted or observed"),
        };
        ensure!(
            document.final_state.is_none() || document.final_state_entries.is_none(),
            "use final_state or final_state_entries, not both"
        );
        let final_state = if let Some(entries) = document.final_state_entries {
            let mut state = Value::new_object();
            let object = state.as_object_mut()?;
            for (key, value) in entries {
                let key: Value = serde_json::from_value(key)?;
                ensure!(
                    !object.contains_key(&key),
                    "duplicate final state key {key:?}"
                );
                object.insert(key, serde_json::from_value(value)?);
            }
            Some(state)
        } else {
            document
                .final_state
                .map(serde_json::from_value::<Value>)
                .transpose()?
        };
        if let Some(state) = &final_state {
            state.as_object().context("final state must be an object")?;
        }
        let events = document
            .events
            .into_iter()
            .enumerate()
            .map(|(index, step)| {
                ensure!(step.event.is_object(), "event {index} must be an object");
                Ok(Event {
                    value: serde_json::from_value(step.event)?,
                    allowed: step.allowed,
                })
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(Self {
            policy: document.policy,
            mode,
            events,
            final_state,
        })
    }

    pub fn policy(&self) -> Option<&str> {
        self.policy.as_deref()
    }

    pub fn history_mode(&self) -> HistoryMode {
        self.mode
    }

    pub fn history_mode_name(&self) -> &'static str {
        match self.mode {
            HistoryMode::Accepted => "accepted",
            HistoryMode::Observed => "observed",
        }
    }

    pub fn event_count(&self) -> usize {
        self.events.len()
    }

    /// Replay and check every verdict; callers separately verify final state.
    pub fn replay(&self, runner: &mut Runner) -> Result<ReplayStats> {
        let mut stats = ReplayStats::default();
        for (index, event) in self.events.iter().enumerate() {
            let outcome = runner
                .evaluate(black_box(event.value.clone()))
                .with_context(|| format!("event {index}"))?;
            ensure!(
                outcome.allowed() == event.allowed,
                "event {index}: expected allowed={}, got denials {:?}",
                event.allowed,
                outcome.deny
            );
            stats.denied += usize::from(!outcome.allowed());
            stats.puts += outcome.put_count;
            stats.deletes += outcome.delete_count;
            black_box(outcome);
        }
        Ok(stats)
    }

    pub fn verify_state(&self, runner: &Runner) -> Result<()> {
        if let Some(expected) = &self.final_state {
            ensure!(
                runner.state() == expected,
                "final state mismatch: expected {expected:?}, got {:?}",
                runner.state()
            );
        }
        Ok(())
    }
}
