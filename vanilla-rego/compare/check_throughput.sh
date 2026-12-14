#!/usr/bin/env bash
# Usage: check_throughput.sh ENGINE USERS GROUP_SIZE [playback_cases.py flags]
#
# ENGINE      junco | rego | tldr | dogwood
# USERS       logical users (0.96 judged calls/user/s by default)
# GROUP_SIZE  1 = each user's four events consecutive; all = every user
#             interleaved; N = users phased in groups of N
#
# Runs the full independent-oracle replay, then a 25 s warmup + 125 s paced
# measurement on one CPU. Prints PASS (>= 99% of offered calls completed in
# the window), FAIL or ERROR.
#
# Environment:
#   MEMORY_MAX         timed-run memory cap, no swap (default 2G)
#   VERIFY_MEMORY_MAX  full-replay cap, includes oracle history (default 8G)
#   CPU                pinned CPU, locked against concurrent checks (default 2)
#   OUTPUT             output directory (default: new one under target/playback/)
set -euo pipefail

if [ $# -lt 3 ]; then
    sed -n '2,17p' "$0" | sed 's/^# \{0,1\}//'
    exit 2
fi

engine=$1 users=$2 label=$3 group=$3
shift 3
[ "$group" = all ] && group=4294967295

here=$(cd "$(dirname "$0")" && pwd)
cpu=${CPU:-2}
output=${OUTPUT:-$here/target/playback/check-$engine-$users-g$label-$(date -u +%Y%m%dT%H%M%SZ)}

"$here/fetch_deps.sh" "$engine"

lock=${TMPDIR:-/tmp}/vanilla-compare-cpu-$cpu.lock
exec {fd}>"$lock"
if ! flock -n "$fd"; then
    echo "waiting for another benchmark using CPU $cpu ($lock)" >&2
    flock "$fd"
fi

python3 "$here/playback_cases.py" \
    --cases "$engine:$users" --group-size "$group" --cpu "$cpu" \
    --memory-max "${MEMORY_MAX:-2G}" --verify-memory-max "${VERIFY_MEMORY_MAX:-8G}" \
    --output "$output" "$@"
