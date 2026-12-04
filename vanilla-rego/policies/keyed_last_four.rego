package policy

import rego.v1

event := input.event
key := [event.who, event.where]
default previous := []
previous := input.temporal_state[key]

# E7 unwindowed B: only this COMPLETE key's feeds count as own events.
deny contains "one of this key's last four feed values equals one" if {
	event.kind == "ask"
	1 in previous
}

put[key] := array.slice(values, start, count(values)) if {
	event.kind == "feed"
	values := array.concat(previous, [event.n])
	start := max([0, count(values) - 4])
}

delete := set()
result := {"deny": deny, "put": put, "delete": delete}
