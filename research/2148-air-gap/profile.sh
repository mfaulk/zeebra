#!/usr/bin/env bash
# profile.sh BIN CATALOG ID LABEL OUTDIR: one phase-marked, perf-sampled m34_matrix call at one
# worker. User-mode cycles only and no stacks (perf_event_paranoid 2); one perf at a time.
set -euo pipefail
bin=$1 catalog=$2 id=$3 label=$4 out=$5
cpu=${CPU:-57}
mkdir -p "$out"
ZB_PHASE_LOG="$out/$label.phases" perf record -q -m 64 -k mono -e cycles:u -F 1999 \
    -o "$out/$label.perf.data" -- taskset -c "$cpu" "$bin" --catalog "$catalog" --id "$id" \
    --workers 1 --task gb --engine adaptive --wall-s 300 --live-budget-mb 68720 \
    --matrix-side 100000000 --conversion-mb 68720 --conversion-dimension 40000 \
    > "$out/$label.reply.json"
perf script -i "$out/$label.perf.data" -F tid,time,ip,sym --ns > "$out/$label.samples" 2>/dev/null
python3 "$(dirname "$0")/join.py" "$out/$label.samples" "$out/$label.phases" \
    --json "$out/$label.phases.json"
