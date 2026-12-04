package policy

import rego.v1

event := input.event
key_for(e) := [e.actor, e.resource]

deny contains "release requires an earlier matching edit" if {
	event.kind == "release"
	not input.temporal_state[key_for(event)]
}

put[key] := true if {
	event.kind == "edit"
	key := key_for(event)
}

delete := set()
result := {"deny": deny, "put": put, "delete": delete}
