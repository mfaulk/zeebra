#!/usr/bin/env bash
# Run #2274's jobs in the order given, attended, and stop at the first that does not finish.
#
#   run.sh NAME=JOB_ID=ALLOWANCE_S...     e.g. run.sh named=0123456789ab=800 m40=ba9876543210=4060
#
# Before each job the child wall already spent by every job named is summed from the journals
# (`tables.py ledger`); a job whose allowance would pass the 14,400 s budget is not started
# (exit 5). LEDGER_ALSO names job ids of an earlier chain whose spend counts too. The caller holds the reservation (`tools/bench-reserve.sh reserve 1,2,3,4`) and
# releases it.
set -u
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
jobs_root="${ZEEBRA_BENCH_JOBS:-/buildcache/bench-jobs}"
budget=14400
dirs=()
for id in ${LEDGER_ALSO:-}; do dirs+=("$jobs_root/$id"); done
for spec in "$@"; do
    IFS='=' read -r _ id _ <<<"$spec"
    dirs+=("$jobs_root/$id")
done
for spec in "$@"; do
    IFS='=' read -r name id allowance <<<"$spec"
    started=()
    for d in "${dirs[@]}"; do [ -f "$d/journal/journal.jsonl" ] && started+=("$d"); done
    spent=0
    if [ "${#started[@]}" -gt 0 ]; then
        spent="$(python3 "$here/tables.py" ledger "${started[@]}")" || { echo "ledger read failed" >&2; exit 2; }
    fi
    echo "$(date -u +%FT%TZ) ledger: $spent s spent; $name ($id) allowance $allowance s"
    if [ $((spent + allowance)) -gt "$budget" ]; then
        echo "$(date -u +%FT%TZ) NOT STARTED: $name would pass the budget of $budget s"
        exit 5
    fi
    "$root/tools/bench-job" run "$id" >"$jobs_root/$id.log" 2>&1
    rc=$?
    echo "$(date -u +%FT%TZ) $name ($id) ended rc=$rc"
    [ "$rc" -eq 0 ] || exit "$rc"
done
echo "$(date -u +%FT%TZ) chain complete"
