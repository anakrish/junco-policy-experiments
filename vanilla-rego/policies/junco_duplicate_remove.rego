package policy

import rego.v1

event := input.event

deny contains "resource was already removed" if {
	event.kind == "remove"
	input.temporal_state[event.resource]
}

put[key] := true if {
	event.kind == "remove"
	key := event.resource
}

delete := set()
result := {"deny": deny, "put": put, "delete": delete}
