package policy
import rego.v1

event := input.event
key := event.actor

deny contains "actor previously read resource zero" if {
    event.kind == "edit"
    input.temporal_state[key]
}

put[key] := true if {
    event.kind == "read"
    event.resource == 0
}

delete := set()
result := {"deny": deny, "put": put, "delete": delete}
