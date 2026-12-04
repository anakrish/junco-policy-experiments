package policy

import rego.v1

event := input.event

key_for(e) := [e.partition, e.user]

fresh(ts) if {
	age := event.ts - ts
	age >= 0
	age <= 3600
}

has_login if {
	entry := input.temporal_state[key_for(event)]
	fresh(entry.ts)
}

deny contains "a successful login within the last hour is required" if {
	event.kind == "access_request"
	not has_login
}

put[key] := {"partition": event.partition, "user": event.user, "ts": event.ts} if {
	event.kind == "login_response"
	event.success == true
	key := key_for(event)
}

delete contains key if {
	some key, entry in input.temporal_state
	not fresh(entry.ts)
	not put[key]
}

result := {"deny": deny, "put": put, "delete": delete}
