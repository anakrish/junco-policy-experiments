use anyhow::{anyhow, bail, ensure, Result};
use dogwood_language::{
    Authorizer, Event as NativeEvent, LoweredPolicySet, PolicySchema, ServiceSchema, Value,
};
use dogwood_local_engine::LocalTemporalEngine;
use vanilla_rego_compare::{Adapter, Event, Operation, Policy, Step};

const SCHEMA: &str = r#"
namespace Bench {
  type Input = { actor: Long, resource: Long };
  entity User;
  entity Resource;
  action "edit", "remove", "release" appliesTo {
    principal: [User], resource: [Resource], context: { input: Input }
  };
}
"#;

const EVENT_SCHEMA: &str = r#"
decision event <A>::request {
    ...inputs(A),
    callerPrincipal: principalType(A),
    pin callerResource: resourceType(A) = resource,
    requestId: String,
}
event <A>::response {
    ...inputs(A),
    ...outputs(A),
    callerPrincipal: principalType(A),
    pin callerResource: resourceType(A) = resource,
    requestId: String,
}
"#;

// `formerly` stays outside the `since` anchor: nesting it makes each verdict
// quadratic in per-resource history.
const POLICY: &str = r#"
permit (principal, action == Bench::Action::"edit", resource);
permit (principal, action == Bench::Action::"remove", resource);
permit (principal, action == Bench::Action::"release", resource)
when temporal {
    (!Bench::Action::"edit"::request{ input.resource: context.input.resource }
     since within 24h
     (exists (a: Long). (
         Bench::Action::"remove"::request{ input.resource: context.input.resource, input.actor: a }
         && a != context.input.actor
     )))
    && formerly within 24h Bench::Action::"edit"::request{ input.resource: context.input.resource }
};
"#;

pub struct Dogwood {
    engine: Authorizer,
}

fn lower_policy() -> Result<LoweredPolicySet> {
    let service = ServiceSchema::builder()
        .event_schema_str(EVENT_SCHEMA)
        .build()
        .map_err(|e| anyhow!("{e}"))?;
    let schema = PolicySchema::from_cedarschema_str(SCHEMA).map_err(|e| anyhow!("{e}"))?;
    let policy =
        LoweredPolicySet::from_str(POLICY, &service, &schema).map_err(|e| anyhow!("{e}"))?;
    ensure!(policy.partition_keys().len() == 1, "expected resource pin");
    Ok(policy)
}

fn new_engine() -> Result<Authorizer> {
    Authorizer::builder(lower_policy()?)
        .temporal_engine(LocalTemporalEngine::new())
        .partition_temporal()
        .build()
        .map_err(|e| anyhow!("{e}"))
}

impl Adapter for Dogwood {
    type Prepared = NativeEvent;

    fn configuration() -> serde_json::Value {
        serde_json::json!({
            "allocator": "regorus-mimalloc (untracked)",
            "api": "Authorizer::is_authorized + LocalTemporalEngine",
            "policy_shape": "formerly edit outside the since anchor",
            "temporal_partitioning": "enabled, resource entity pin; actor-specific principals",
            "durability": "none: in-memory engine; no log, persistence or fsync",
            "language_rev": "929f49e7305534ac61ef06cf8e47269c596dc851",
            "timestamps": "constant logical time: no window expiry",
            "decision_events_recorded": "all, including denied releases; policy ignores release history",
        })
    }

    fn new(policy: Policy) -> Result<Self> {
        ensure!(
            policy == Policy::ReleaseApproval,
            "Dogwood supports only release approval"
        );
        Ok(Self {
            engine: new_engine()?,
        })
    }

    fn reset(&mut self) -> Result<()> {
        self.engine = new_engine()?;
        Ok(())
    }

    fn apply(&mut self, step: &Step) -> Result<bool> {
        self.apply_prepared(step.op, &self.prepare(step.event)?)
    }

    fn apply_prepared(&mut self, op: Operation, event: &NativeEvent) -> Result<bool> {
        ensure!(
            op == Operation::Commit,
            "Dogwood playback supports only commit events"
        );
        self.engine
            .is_authorized(event)
            .map(|response| response.allowed())
            .ok_or_else(|| anyhow!("Dogwood returned no decision"))
    }

    fn prepare(&self, event: Event) -> Result<NativeEvent> {
        Ok(NativeEvent::builder(
            &format!("Bench::Action::{}", event.action.as_str()),
            "request",
        )
        .timestamp(0)
        .principal(&format!("Bench::User::\"{}\"", event.actor))
        .resource(&format!("Bench::Resource::\"{}\"", event.resource))
        .field("input", "actor", Value::Int(event.actor))
        .field("input", "resource", Value::Int(event.resource))
        .request_context("input", "actor", Value::Int(event.actor))
        .request_context("input", "resource", Value::Int(event.resource))
        .build())
    }

    fn query(&mut self, _event: &NativeEvent) -> Result<bool> {
        bail!("Dogwood playback does not support non-mutating queries")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dogwood_language::TemporalEngine;
    use vanilla_rego_compare::Action;

    #[test]
    fn matches_reference_for_repeated_edits_approvals_and_distinct_actors() {
        let mut engine = Dogwood::new(Policy::ReleaseApproval).unwrap();
        for (actor, action, resource, expected) in [
            (1, Action::Release, 1, false),
            (2, Action::Remove, 1, true),
            (1, Action::Edit, 1, true),
            (1, Action::Release, 1, false),
            (1, Action::Remove, 1, true),
            (1, Action::Release, 1, false),
            (2, Action::Remove, 1, true),
            (1, Action::Release, 1, true),
            (2, Action::Release, 1, true),
            (1, Action::Edit, 2, true),
            (3, Action::Edit, 1, true),
            (1, Action::Release, 1, false),
            (2, Action::Remove, 2, true),
            (1, Action::Release, 2, true),
            (2, Action::Remove, 1, true),
            (1, Action::Release, 1, true),
            // An approval with no edit ever on the resource does not permit release.
            (2, Action::Remove, 3, true),
            (1, Action::Release, 3, false),
        ] {
            let event = Event::new(actor, action, resource);
            assert_eq!(
                engine
                    .apply_prepared(Operation::Commit, &engine.prepare(event).unwrap())
                    .unwrap(),
                expected,
                "{event:?}"
            );
        }
    }

    #[test]
    fn resource_pin_routes_actors_together_and_resources_apart() {
        let policy = lower_policy().unwrap();
        let mut engine = LocalTemporalEngine::new();
        engine.set_partition_keys(policy.partition_keys());
        let leaves: Vec<_> = policy.nonrelativized_temporal_fields().cloned().collect();
        let signatures: Vec<_> = policy.event_signatures().collect();
        engine
            .prepare(&leaves, policy.cedar_schema(), &signatures)
            .unwrap();
        let adapter = Dogwood::new(Policy::ReleaseApproval).unwrap();
        let event = |actor, resource| {
            adapter
                .prepare(Event::new(actor, Action::Edit, resource))
                .unwrap()
        };
        engine.observe(&event(1, 1));
        let one_resource = engine.shard_count();
        assert!(one_resource > 0);
        engine.observe(&event(2, 1));
        assert_eq!(engine.shard_count(), one_resource);
        engine.observe(&event(1, 2));
        assert!(engine.shard_count() > one_resource);
    }
}
