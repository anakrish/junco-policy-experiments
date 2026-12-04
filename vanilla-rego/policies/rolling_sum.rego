package policy

import rego.v1

event := input.event

key_for(e) := [e.partition, e.account]

fresh(ts) if {
	age := event.ts - ts
	age >= 0
	age <= 3600
}

positive_amount if {
	is_number(event.amount)
	event.amount > 0
}

completed if {
	event.kind == "transfer_response"
	event.success == true
	positive_amount
}

retained := {key: object.union(entry, {"transfers": transfers}) |
	some key, entry in input.temporal_state
	transfers := [transfer | some transfer in entry.transfers; fresh(transfer.ts)]
	count(transfers) > 0
}

is_target(key) if {
	completed
	key == key_for(event)
}

default prior := {"transfers": []}
prior := retained[key_for(event)]

deny contains "transfer amounts must be positive numbers" if {
	event.kind == "transfer_request"
	not positive_amount
}

deny contains "completed transfers plus this request exceed the hourly amount limit of 100" if {
	event.kind == "transfer_request"
	positive_amount
	amounts := [transfer.amount | some transfer in prior.transfers]
	sum(amounts) + event.amount > 100
}

put[key] := {
	"partition": event.partition,
	"account": event.account,
	"transfers": array.concat(prior.transfers, [{"ts": event.ts, "amount": event.amount}]),
} if {
	completed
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
