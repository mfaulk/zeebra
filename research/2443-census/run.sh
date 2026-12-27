#!/usr/bin/env bash
# Run #2443's jobs in the order given, attended, and stop at the first that does not finish.
#
#   [PRIOR_JOBS="JOB_ID ..."] run.sh NAME=JOB_ID...     e.g. run.sh c412=0123456789ab c8bb=ba9876543210
#
# Before each job the child wall already spent by every job named is summed from the journals
# (`tables.py ledger`); a job whose estimate would pass the budget is not started (exit 5).
# The caller holds the reservation (`tools/bench-reserve.sh reserve 1,2,3,4`) and releases it.
set -u
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
jobs_root="${ZEEBRA_BENCH_JOBS:-/buildcache/bench-jobs}"
budget="$(python3 "$here/plan.py" --budget)" || exit 2
dirs=()
for id in ${PRIOR_JOBS:-}; do dirs+=("$jobs_root/$id"); done
for spec in "$@"; do
    IFS='=' read -r _ id <<<"$spec"
    dirs+=("$jobs_root/$id")
done
for spec in "$@"; do
    IFS='=' read -r name id <<<"$spec"
    estimate="$(python3 "$here/plan.py" --estimate "$name")" || exit 2
    started=()
    for d in "${dirs[@]}"; do [ -f "$d/journal/journal.jsonl" ] && started+=("$d"); done
    spent="$(python3 "$here/tables.py" ledger "${started[@]}")" || { echo "ledger read failed" >&2; exit 2; }
    echo "$(date -u +%FT%TZ) ledger: $spent s spent; $name ($id) estimate $estimate s"
    if [ $((spent + estimate)) -gt "$budget" ]; then
        echo "$(date -u +%FT%TZ) NOT STARTED: $name would pass the budget of $budget s"
        exit 5
    fi
    "$root/tools/bench-job" run "$id" >"$jobs_root/$id.log" 2>&1
    rc=$?
    echo "$(date -u +%FT%TZ) $name ($id) ended rc=$rc"
    [ "$rc" -eq 0 ] || exit "$rc"
done
echo "$(date -u +%FT%TZ) chain complete"
