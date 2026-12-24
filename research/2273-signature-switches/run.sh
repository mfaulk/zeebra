#!/usr/bin/env bash
# Run #2273's jobs in the order given, attended, and stop at the first that does not finish.
#
#   [PRIOR_JOBS="JOB_ID ..."] run.sh NAME=JOB_ID[=ESTIMATE_S]...     e.g. run.sh guards=0123456789ab claims=ba9876543210
#
# Before each job the child wall already spent by every job named is summed from the journals
# (`tables.py ledger`); a job whose estimate would pass the 18,000 s budget is not started (exit 5).
# The caller holds the reservation (`tools/bench-reserve.sh reserve 1,2,3,4`) and releases it.
set -u
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
jobs_root="${ZEEBRA_BENCH_JOBS:-/buildcache/bench-jobs}"
budget=18000
dirs=()
# Jobs of this read that have already run count toward the ledger: PRIOR_JOBS="id id ...".
for id in ${PRIOR_JOBS:-}; do dirs+=("$jobs_root/$id"); done
for spec in "$@"; do
    IFS='=' read -r _ id _ <<<"$spec"
    dirs+=("$jobs_root/$id")
done
for spec in "$@"; do
    IFS='=' read -r name id estimate <<<"$spec"
    if [ -z "${estimate:-}" ]; then
        estimate="$(python3 - "$here" "$name" <<'PY'
import sys
sys.path.insert(0, sys.argv[1])
import plan
print(plan.JOBS[sys.argv[2]][4])
PY
)" || exit 2
    fi
    started=()
    for d in "${dirs[@]}"; do [ -f "$d/journal/journal.jsonl" ] && started+=("$d"); done
    spent="$(python3 "$here/tables.py" ledger "${started[@]}" 2>/dev/null)" || { echo "ledger read failed" >&2; exit 2; }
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
