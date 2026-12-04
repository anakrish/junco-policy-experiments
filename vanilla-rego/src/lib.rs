//! Generic retained-RVM execution of the `data.policy.result` mutation protocol.

pub mod trace;

use std::num::{NonZeroU32, NonZeroU64, NonZeroUsize};
use std::sync::Arc;
use std::time::Duration;

use anyhow::{bail, ensure, Context, Result};
use regorus::languages::rego::compiler::Compiler;
use regorus::rvm::{program::Program, vm::RegoVM};
use regorus::utils::limits::ExecutionTimerConfig;
use regorus::{Engine, MemoryBudgetConfig, Rc, Value};
use serde::Serialize;

const ENTRYPOINT: &str = "data.policy.result";

#[derive(Clone, Copy, Debug, Serialize)]
pub struct EvaluationLimits {
    pub memory_bytes: NonZeroU64,
    pub instructions: NonZeroUsize,
    pub wall_time: Duration,
    pub timer_check_interval: NonZeroU32,
}

impl Default for EvaluationLimits {
    fn default() -> Self {
        Self {
            memory_bytes: NonZeroU64::new(64 * 1024).unwrap(),
            instructions: NonZeroUsize::new(10_000).unwrap(),
            wall_time: Duration::from_millis(5),
            timer_check_interval: NonZeroU32::new(16).unwrap(),
        }
    }
}

impl EvaluationLimits {
    fn apply(self, vm: &mut RegoVM) {
        vm.set_memory_budget_config(Some(MemoryBudgetConfig {
            limit: self.memory_bytes,
        }));
        vm.set_max_instructions(self.instructions.get());
        vm.set_execution_timer_config(Some(ExecutionTimerConfig {
            limit: self.wall_time,
            check_interval: self.timer_check_interval,
        }));
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HistoryMode {
    /// Only allowed events contribute to temporal state.
    Accepted,
    /// All successfully evaluated events contribute, including denied attempts.
    Observed,
}

#[derive(Debug, Eq, PartialEq)]
pub struct Outcome {
    pub deny: Vec<String>,
    /// Number of put operations actually applied.
    pub put_count: usize,
    /// Number of delete operations actually applied, including absent keys.
    pub delete_count: usize,
}

impl Outcome {
    pub fn allowed(&self) -> bool {
        self.deny.is_empty()
    }
}

pub struct Runner {
    program: Arc<Program>,
    vm: RegoVM,
    mode: HistoryMode,
    state: Value,
    limits: EvaluationLimits,
}

impl Runner {
    pub fn compile(source: &str, mode: HistoryMode) -> Result<Self> {
        Self::compile_with_limits(source, mode, EvaluationLimits::default())
    }

    pub fn compile_with_limits(
        source: &str,
        mode: HistoryMode,
        limits: EvaluationLimits,
    ) -> Result<Self> {
        let mut engine = Engine::new();
        engine
            .add_policy("policy.rego".to_owned(), source.to_owned())
            .context("parsing policy")?;
        let entrypoint: Rc<str> = ENTRYPOINT.into();
        let policy = engine
            .compile_with_entrypoint(&entrypoint)
            .context("compiling policy entrypoint")?;
        let program = Compiler::compile_from_policy(&policy, &[ENTRYPOINT])
            .context("compiling RVM program")?;
        let mut vm = RegoVM::new();
        vm.load_program(program.clone());
        vm.set_data(Value::new_object())
            .context("initializing RVM data")?;
        limits.apply(&mut vm);
        Ok(Self {
            program,
            vm,
            mode,
            state: Value::new_object(),
            limits,
        })
    }

    /// Evaluate an object envelope and atomically apply the validated mutation.
    ///
    /// `deny` must be a Rego set of strings; `delete` a Rego set of native keys.
    /// Every result must contain exactly `deny`, `put`, and `delete`.
    pub fn evaluate(&mut self, event: Value) -> Result<Outcome> {
        ensure!(matches!(event, Value::Object(_)), "event must be an object");
        let mut input = Value::new_object();
        let object = input.as_object_mut()?;
        object.insert(Value::from("event"), event);
        object.insert(Value::from("temporal_state"), self.state.clone());
        self.vm.set_input(input);
        let result = self.vm.execute().context("executing RVM policy");
        self.vm.set_input(Value::Undefined);
        let result = result?;

        let object = result
            .as_object()
            .context("policy result must be an object")?;
        ensure!(
            object.len() == 3
                && object.contains_key(&Value::from("deny"))
                && object.contains_key(&Value::from("put"))
                && object.contains_key(&Value::from("delete")),
            "policy result must contain exactly deny, put, and delete"
        );
        let deny = result["deny"]
            .as_set()
            .context("result.deny must be a Rego set of strings")?;
        let put = result["put"]
            .as_object()
            .context("result.put must be an object")?;
        let delete = result["delete"]
            .as_set()
            .context("result.delete must be a Rego set of keys")?;

        let deny = deny
            .iter()
            .map(|value| {
                value
                    .as_string()
                    .map(|message| message.to_string())
                    .context("result.deny elements must be strings")
            })
            .collect::<Result<Vec<_>>>()?;
        for key in delete.iter() {
            if put.contains_key(key) {
                bail!("a state key cannot appear in both put and delete");
            }
        }

        let mut outcome = Outcome {
            deny,
            put_count: 0,
            delete_count: 0,
        };
        if outcome.allowed() || self.mode == HistoryMode::Observed {
            if !put.is_empty() || !delete.is_empty() {
                let state = self.state.as_object_mut()?;
                for (key, value) in put.iter() {
                    state.insert(key.clone(), value.clone());
                }
                for key in delete.iter() {
                    state.remove(key);
                }
            }
            outcome.put_count = put.len();
            outcome.delete_count = delete.len();
        }
        Ok(outcome)
    }

    pub fn state(&self) -> &Value {
        &self.state
    }

    /// Start a fresh replay while retaining the compiled program and VM pools.
    pub fn reset(&mut self) {
        self.vm.set_input(Value::Undefined);
        // Loading the same program releases registers, rule/builtin caches, and
        // execution frames without replacing the VM or its reusable pools.
        self.vm.load_program(self.program.clone());
        self.limits.apply(&mut self.vm);
        self.state = Value::new_object();
    }
}
