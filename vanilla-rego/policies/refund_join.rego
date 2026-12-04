package policy

import rego.v1

event := input.event

key_for(kind, e, amount) := [kind, e.partition, e.user, e.account, amount]

fresh(ts) if {
	age := event.ts - ts
	age >= 0
	age <= 3600
}

positive(amount) if {
	is_number(amount)
	amount > 0
}

witness(kind) if {
	entry := input.temporal_state[key_for(kind, event, event.amount)]
	fresh(entry.ts)
}

deny contains "refund amounts must be positive numbers" if {
	event.kind == "refund_request"
	not positive(event.amount)
}

deny contains "a fresh matching successful Grant response is required" if {
	event.kind == "refund_request"
	not witness("grant")
}

deny contains "a fresh matching successful Charge response is required" if {
	event.kind == "refund_request"
	not witness("charge")
}

observation := {"kind": "grant", "amount": event.output.amount} if {
	event.kind == "grant_response"
	event.success == true
	positive(event.output.amount)
}

observation := {"kind": "charge", "amount": event.input.amount} if {
	event.kind == "charge_response"
	event.success == true
	positive(event.input.amount)
}

put[key] := {
	"kind": observation.kind,
	"partition": event.partition,
	"user": event.user,
	"account": event.account,
	"amount": observation.amount,
	"ts": event.ts,
} if {
	key := key_for(observation.kind, event, observation.amount)
}

delete contains key if {
	some key, entry in input.temporal_state
	not fresh(entry.ts)
	not put[key]
}

result := {"deny": deny, "put": put, "delete": delete}
