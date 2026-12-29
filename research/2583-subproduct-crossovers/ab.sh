#!/usr/bin/env bash
# research/2549-alloc-churn/ab.sh with reps as a parameter: arm order alternating by round.
#   ab.sh <base> <new> <rounds> <reps> <out.tsv> <job>...
set -euo pipefail
base="$1"; new="$2"; rounds="$3"; reps="$4"; out="$5"; shift 5
printf 'round\tjob\tarm\ttime_ns\tmin_ns\n' > "$out"
for round in $(seq 1 "$rounds"); do
  for job in "$@"; do
    if [ $((round % 2)) -eq 1 ]; then arms="base new"; else arms="new base"; fi
    for arm in $arms; do
      bin="$base"; [ "$arm" = new ] && bin="$new"
      result="$("$bin" run path="$job" reps="$reps")"
      get() { awk -v key="$1" '$1 == key { print $2 }' <<< "$result"; }
      printf '%s\t%s\t%s\t%s\t%s\n' "$round" "$(basename "$job" .job)" "$arm" "$(get time_ns)" "$(get min_ns)" >> "$out"
    done
  done
done
