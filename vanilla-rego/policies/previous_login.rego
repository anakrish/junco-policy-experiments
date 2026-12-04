package policy

import rego.v1

event := input.event

previous_is_login if {
	previous := input.temporal_state.previous
	previous.kind == "login_response"
	previous.success == true
	previous.partition == event.partition
	previous.user == event.user
	age := event.ts - previous.ts
	age >= 0
	age <= 3600
}

deny contains "the immediately previous event must be a matching successful login" if {
	event.kind == "access_request"
	not previous_is_login
}

put := {"previous": event}

delete := set()

result := {"deny": deny, "put": put, "delete": delete}
