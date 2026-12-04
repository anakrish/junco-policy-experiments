package policy

import rego.v1

event := input.event

key_for(e) := [e.partition, e.resource, e.user]

fresh(ts) if {
	age := event.ts - ts
	age >= 0
	age <= 3600
}

recent_users := {entry.user |
	some _, entry in input.temporal_state
	entry.partition == event.partition
	entry.resource == event.resource
	fresh(entry.ts)
}

deny contains "at most two distinct users may use this resource per rolling hour" if {
	event.kind == "session_request"
	candidates := recent_users | {event.user}
	count(candidates) > 2
}

put[key] := {
	"partition": event.partition,
	"resource": event.resource,
	"user": event.user,
	"ts": event.ts,
} if {
	event.kind == "session_response"
	event.success == true
	key := key_for(event)
}

delete contains key if {
	some key, entry in input.temporal_state
	not fresh(entry.ts)
	not put[key]
}

result := {"deny": deny, "put": put, "delete": delete}
