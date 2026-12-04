package policy

import rego.v1

event := input.event

key_for(e) := [e.partition, e.user, e.resource]

fresh(ts) if {
	age := event.ts - ts
	age >= 0
	age <= 3600
}

has_grant if {
	entry := input.temporal_state[key_for(event)]
	fresh(entry.ts)
}

deny contains "an unrevoked grant for this resource within the last hour is required" if {
	event.kind == "access_request"
	not has_grant
}

put[key] := {
	"partition": event.partition,
	"user": event.user,
	"resource": event.resource,
	"ts": event.ts,
} if {
	event.kind == "grant_response"
	event.success == true
	key := key_for(event)
}

delete contains key if {
	event.kind == "revoke_response"
	event.success == true
	key := key_for(event)
}

delete contains key if {
	some key, entry in input.temporal_state
	event.ts - entry.ts > 3600
	not put[key]
}

result := {"deny": deny, "put": put, "delete": delete}
