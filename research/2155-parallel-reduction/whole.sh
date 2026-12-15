#!/usr/bin/env bash
# Interleaved whole-call arms on m34_matrix for #2155: rounds outermost, one process per call.
set -u
cd "$(dirname "$0")"
cpus=${CPUS:-48-63}
rounds=${ROUNDS:-3}
out=${OUT:-runs/whole.jsonl}
id=${ID:-poseidon2-rf2-rp2-s0@goldilocks}
workers=${WORKERS:-"1 8 16"}
: > "$out"
for round in $(seq 1 "$rounds"); do
  for w in $workers; do
    for arm in default fit fl-fit; do
      [ "$w" = 1 ] && [ "$arm" != default ] && [ "$arm" != fl-fit ] && continue
      flags=()
      case $arm in
        fit) flags=(--fit-parallel-workers) ;;
        fl-fit) flags=(--fit-parallel-workers --faugere-lachartre) ;;
      esac
      line=$(timeout 3000 taskset -c "$cpus" ./bin/m34_matrix --catalog p2.json --id "$id" \
        --engine adaptive --workers "$w" --wall-s 2900 --stages "${flags[@]}" 2>/dev/null | tail -1)
      rc=$?
      echo "{\"round\":$round,\"arm\":\"$arm\",\"workers\":$w,\"rc\":$rc,\"record\":${line:-null}}" >> "$out"
    done
  done
done
