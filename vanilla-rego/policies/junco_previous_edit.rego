package policy

import rego.v1

event := input.event

# validator.rs prior_edit_rule has no trailing All: this is GLOBAL adjacency.
matching_previous if {
	previous := input.temporal_state.previous
	previous.kind == "edit"
	previous.actor == event.actor
	previous.resource == event.resource
}

deny contains "release requires an immediately previous matching edit" if {
	event.kind == "release"
	not matching_previous
}

put := {"previous": event}
delete := set()
result := {"deny": deny, "put": put, "delete": delete}
