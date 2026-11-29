#!/usr/bin/env bash
# Run one test binary under Intel SDE with a host-side wall-clock limit.
#
# An emulated run can stall on a hosted runner and consume the whole job. This
# bounds each binary, prints where its threads are waiting shortly before the
# limit, and retries a timeout (not a failure) once. Any other exit status is
# returned immediately: a test failure is evidence and is never retried.
set -uo pipefail

: "${SDE64:?SDE64 must name the pinned Intel SDE executable}"
limit=${SDE_TEST_TIMEOUT:-300} # seconds
attempts=${SDE_TEST_ATTEMPTS:-2}

status=1
for ((attempt = 1; attempt <= attempts; attempt++)); do
	(
		sleep $((limit - 5)) &
		sleeper=$!
		trap 'kill "$sleeper" 2>/dev/null; exit 0' TERM
		wait "$sleeper"
		echo "--- threads 5 seconds before the timeout" >&2
		ps -eLo pid,ppid,tid,stat,wchan:32,etime,time,args >&2
	) &
	watchdog=$!
	timeout --signal=TERM --kill-after=15 "$limit" "$SDE64" -icx -- "$@"
	status=$?
	kill "$watchdog" 2>/dev/null
	wait "$watchdog" 2>/dev/null
	case "$status" in
	124 | 137 | 143)
		echo "::warning::$1 timed out under Intel SDE after ${limit}s (attempt $attempt/$attempts)" >&2
		;;
	*) exit "$status" ;;
	esac
done
exit "$status"
