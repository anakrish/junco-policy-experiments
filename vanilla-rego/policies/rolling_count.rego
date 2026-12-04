package policy

import rego.v1

event := input.event

key_for(e) := [e.partition, e.user]

fresh(ts) if {
	age := event.ts - ts
	age >= 0
	age <= 3600
}

retained := {key: object.union(entry, {"timestamps": timestamps}) |
	some key, entry in input.temporal_state
	timestamps := [ts | some ts in entry.timestamps; fresh(ts)]
	count(timestamps) > 0
}

is_target(key) if {
	event.kind == "login_attempt"
	key == key_for(event)
}

default prior := {"timestamps": []}
prior := retained[key_for(event)]

deny contains "at most three login attempts are allowed per rolling hour, including this attempt" if {
	event.kind == "login_attempt"
	count(prior.timestamps) + 1 > 3
}

put[key] := {
	"partition": event.partition,
	"user": event.user,
	"timestamps": array.concat(prior.timestamps, [event.ts]),
} if {
	event.kind == "login_attempt"
	key := key_for(event)
}

put[key] := entry if {
	some key, entry in retained
	not is_target(key)
}

delete contains key if {
	some key, _ in input.temporal_state
	not put[key]
}

result := {"deny": deny, "put": put, "delete": delete}
