#!/usr/bin/env bash
# User-mode front-end counters of one row in each named build, REPS times each, interleaved.
# usage: frontend.sh CPU REPS ROW NAME...      (EVENTS=a:u,b:u,... replaces the default six)
set -eu
root=${ROOT:-/buildcache/cargo-target/zeebra-1488}
cat=${CATALOG:-/buildcache/cargo-target/zeebra-1424/catalog.json}
cpu=$1 reps=$2 row=$3
shift 3
events=${EVENTS:-cycles:u,instructions:u,stalled-cycles-frontend:u,op_cache_hit_miss.all_op_cache_accesses:u,op_cache_hit_miss.op_cache_miss:u,branch-misses:u}
for r in $(seq 1 "$reps"); do
  for name in "$@"; do
    perf stat -x, -e "$events" -o "$root/frontend.stat" -- taskset -c "$cpu" \
      "$root/t/$name/release/examples/m34_matrix" --catalog "$cat" --id "$row" --engine adaptive \
      --workers 1 --wall-s 300 > /dev/null
    awk -F, -v name="$name" -v r="$r" '/:u/ {printf "%s%s", sep, $1; sep=" "} END {print " " name " " r}' "$root/frontend.stat"
  done
done
