package policy

import rego.v1

event := input.event
key := event.resource
current := object.get(input.temporal_state, key, {"edited": false, "approvers": []})

approved if {
	current.edited
	some actor in current.approvers
	actor != event.actor
}

deny contains "release requires another actor's approval since the latest edit" if {
	event.kind == "release"
	not approved
}

put[key] := {"edited": true, "approvers": []} if {
	event.kind == "edit"
}

# Two distinct identities suffice for every possible future releaser.
put[key] := {"edited": true, "approvers": array.concat(current.approvers, [event.actor])} if {
	event.kind == "remove"
	current.edited
	count(current.approvers) < 2
	not event.actor in current.approvers
}

delete := set()
result := {"deny": deny, "put": put, "delete": delete}
