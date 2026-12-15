#!/usr/bin/env bash
# usage: run.sh <id> <workers> <reps> [extra args]: interleaved off/on, pinned to CPUs 0-31
set -u
bin=/buildcache/cargo-target/zeebra-2156-rel/release/examples/m34_matrix
cat=/buildcache/cargo-target/zeebra-2156/runs/catalog.json
id=$1; w=$2; reps=$3; shift 3
out=/buildcache/cargo-target/zeebra-2156/runs
for r in $(seq 1 "$reps"); do
  if [ $((r % 2)) -eq 1 ]; then arms="off on"; else arms="on off"; fi
  for arm in $arms; do
    flag=--no-ranked-cascade; [ "$arm" = on ] && flag=--ranked-cascade
    f=$out/$id-w$w-$arm-r$r
    s=$(date +%s.%N)
    taskset -c "${MASK:-0-31}" "$bin" --catalog "$cat" --id "$id" --engine adaptive --workers "$w" $flag "$@" > "$f.out" 2> "$f.err"
    rc=$?
    e=$(date +%s.%N)
    echo "$id w=$w $arm r=$r rc=$rc wall_s=$(echo "$e - $s" | bc)" | tee -a "$out/summary.txt"
  done
done
