package policy

import rego.v1

event := input.event
key := event.resource
actor_key := event.actor
empty := {"owner": null, "reader": null, "editor": null, "readers": {}}
current := object.get(input.temporal_state, key, empty)

mutating if event.kind in {"edit", "remove"}

# Three owner, two stale-view and two last-reader predicates.
deny contains "resource is owned by another actor" if {
	event.kind in {"edit", "release", "remove"}
	current.owner != null
	current.owner != event.actor
}

deny contains "actor must reread the resource after a foreign edit" if {
	mutating
	current.editor != null
	current.editor != event.actor
	not current.readers[actor_key]
}

deny contains "resource was last read by another actor" if {
	mutating
	current.reader != null
	current.reader != event.actor
}

put[key] := object.union(current, {
	"reader": event.actor,
	"readers": object.union(current.readers, {actor_key: true}),
}) if {
	event.kind == "read"
}

put[key] := object.union(current, {
	"owner": event.actor,
	"editor": event.actor,
	"readers": {},
}) if {
	event.kind == "edit"
}

put[key] := object.union(current, {"owner": null}) if {
	event.kind == "release"
}

delete contains key if event.kind == "remove"

result := {"deny": deny, "put": put, "delete": delete}
