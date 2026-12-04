package policy

import rego.v1

event := input.event

key_for(stage, e) := [stage, e.partition, e.user, e.refund_id, e.amount]

fresh(ts) if {
	age := event.ts - ts
	age >= 0
	age <= 3600
}

positive_amount if {
	is_number(event.amount)
	event.amount > 0
}

witness(stage) if {
	entry := input.temporal_state[key_for(stage, event)]
	fresh(entry.ts)
}

deny contains "refund amounts must be positive numbers" if {
	event.kind == "refund_request"
	not positive_amount
}

deny contains "a fresh matching request is required" if {
	event.kind == "refund_request"
	not witness("request")
}

deny contains "a fresh matching approval after a request is required" if {
	event.kind == "refund_request"
	not witness("approval")
}

stage := "request" if {
	event.kind == "request_response"
	event.success == true
	positive_amount
}

stage := "approval" if {
	event.kind == "approval_response"
	event.success == true
	event.approved == true
	positive_amount
	witness("request")
}

put[key] := {
	"stage": stage,
	"partition": event.partition,
	"user": event.user,
	"refund_id": event.refund_id,
	"amount": event.amount,
	"ts": event.ts,
} if {
	key := key_for(stage, event)
}

completed(key) if {
	event.kind == "refund_response"
	event.success == true
	some candidate_stage in {"request", "approval"}
	key == key_for(candidate_stage, event)
}

delete contains key if {
	some key, entry in input.temporal_state
	not fresh(entry.ts)
	not put[key]
}

delete contains key if {
	some key, _ in input.temporal_state
	completed(key)
}

result := {"deny": deny, "put": put, "delete": delete}
