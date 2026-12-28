#!/usr/bin/env bash
# The #2549 A/B: two builds of examples/univariate_primitives.rs on the same job files, arm order
# alternating by round, one `run ... reps=5` per arm, job and round. Prints one TSV row per run:
# the median and minimum of the five timed calls and the counted call's allocations.
#
#   research/2549-alloc-churn/ab.sh <base-binary> <new-binary> <rounds> <out.tsv> <job>...
#
# Jobs come from `<binary> export dir=<d> field=<f> primitive=<p> n=<n>`.
set -euo pipefail
base="$1"
new="$2"
rounds="$3"
out="$4"
shift 4
printf 'round\tjob\tarm\ttime_ns\tmin_ns\tallocs\talloc_bytes\tpeak_heap_bytes\n' > "$out"
for round in $(seq 1 "$rounds"); do
  for job in "$@"; do
    if [ $((round % 2)) -eq 1 ]; then arms="base new"; else arms="new base"; fi
    for arm in $arms; do
      bin="$base"
      [ "$arm" = new ] && bin="$new"
      result="$("$bin" run path="$job" reps=5)"
      get() { awk -v key="$1" '$1 == key { print $2 }' <<< "$result"; }
      printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$round" "$(basename "$job" .job)" "$arm" \
        "$(get time_ns)" "$(get min_ns)" "$(get allocs)" "$(get alloc_bytes)" \
        "$(get peak_heap_bytes)" >> "$out"
    done
  done
done
