package policy

import rego.v1

event := input.event
key_for(label) := [event.actor, event.handle, label]

forbidden_label := "untrusted" if event.label == "sink"
forbidden_label := "private" if event.label == "peer"

deny contains "contact requires declassification of this actor's handle" if {
	event.kind == "contact"
	input.temporal_state[key_for(forbidden_label)]
}

put[key] := true if {
	event.kind in {"read", "receive"}
	event.label in {"untrusted", "private"}
	key := key_for(event.label)
}

delete contains key if {
	event.kind == "declassify"
	event.label in {"untrusted", "private"}
	key := key_for(event.label)
}

result := {"deny": deny, "put": put, "delete": delete}
