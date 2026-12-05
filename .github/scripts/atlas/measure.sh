#!/usr/bin/env bash
set -uo pipefail
report=$1
shift
cgroup=$(awk -F: '$1 == 0 { print "/sys/fs/cgroup" $3 }' /proc/self/cgroup)
/usr/bin/time -v -o "$report.time" timeout --kill-after=15s 30m "$@"
status=$?
{
  for field in memory.peak memory.max memory.events memory.stat; do
    printf '=== %s ===\n' "$field"
    cat "$cgroup/$field"
  done
} > "$report.cgroup"
exit "$status"
