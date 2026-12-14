#!/bin/bash
# run-job.sh REPO JOB [extra plan.py args]: generate, submit and run one job; print a one-line summary.
set -uo pipefail
W=/buildcache/cargo-target/zeebra-1911-i
REPO="$1"; JOB="$2"
bash "$(dirname "$0")/gen.sh" "$@" || exit 64
cd "$REPO"
out="$(tools/bench-job submit "$W/jobs/$JOB.json" 2>&1)"; rc=$?
echo "submit rc=$rc: $out" | tail -3
[ $rc -eq 0 ] || exit $rc
id="$(echo "$out" | grep -oE '[0-9a-f]{12}' | tail -1)"
echo "$JOB $id" >> "$W/jobs/ids.txt"
cp "$W/jobs/$JOB.json" "research/1911-integration/jobs/$id.json"
start=$(date -u +%H:%M:%S)
TMPDIR="$W/tmp" tools/bench-job run "$id" > "/buildcache/bench-jobs/$id.log" 2>&1; rc=$?
echo "run rc=$rc $JOB $id $start-$(date -u +%H:%M:%S)"
tools/bench-job status "$id" 2>&1 | tail -2
python3 research/1911-integration/tables.py extract "/buildcache/bench-jobs/$id" --out "$W/jobs/$JOB.records.jsonl.gz"
