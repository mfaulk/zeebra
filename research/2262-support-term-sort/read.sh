#!/bin/bash
# #2262: one m34_matrix binary, two arms (off, support), interleaved with the arm order alternated
# per repetition, unstaged (the call) and staged (setup and setup-sort clocks), at one worker.
# Pinned with taskset where there is one (CPUS); unpinned on macOS.
# Usage: S=<scratch> B=<m34_matrix> ROWS="<catalog>:<id>:<engine> ..." REPS=5 bash read.sh
set -u
S=${S:?scratch dir}
B=${B:?m34_matrix binary}
ROWS=${ROWS:?rows, one catalog:id:engine a line}
REPS=${REPS:-5}
OUT=${OUT:-$S/read.jsonl}
COMMON="--task gb --live-budget-mb 68720 --matrix-side 100000000 --wall-s 900 --workers 1"
PIN=""
if command -v taskset >/dev/null 2>&1; then PIN="taskset -c ${CPUS:?a cpu list}"; fi
ARMS=(off support)
for row in $ROWS; do
  IFS=: read -r cat id engine <<<"$row"
  for r in $(seq 1 "$REPS"); do
    for staged in 0 1; do
      for k in 0 1; do
        arm=${ARMS[$(( (k + r + staged) % 2 ))]}
        extra=""
        [ "$arm" = support ] && extra="--support-term-sort"
        [ "$staged" = 1 ] && extra="$extra --stages"
        # shellcheck disable=SC2086
        line=$($PIN "$B" --catalog "$cat" --id "$id" --engine "$engine" $COMMON $extra 2>/dev/null)
        echo "{\"row\":\"$id\",\"rep\":$r,\"arm\":\"$arm\",\"staged\":$staged,\"reply\":${line:-null}}" >> "$OUT"
      done
    done
  done
  echo "$id done"
done
