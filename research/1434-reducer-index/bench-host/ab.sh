#!/usr/bin/env bash
# Development-mode paired A/B, interleaved, arm order alternating per round.
# usage: ab2.sh OUT.jsonl CPU ROUNDS ENGINE "LABEL_A BIN_A [FLAGS]" "LABEL_B BIN_B [FLAGS]" ROW...
set -u
out=$1 cpu=$2 rounds=$3 engine=$4 a=$5 b=$6
shift 6
cat=${CATALOG:-/buildcache/cargo-target/zeebra-1424/catalog.json}
for r in $(seq 1 "$rounds"); do
  for row in "$@"; do
    if (( r % 2 )); then order=("$a" "$b"); else order=("$b" "$a"); fi
    for arm in "${order[@]}"; do
      read -r label bin flags <<<"$arm"
      # shellcheck disable=SC2086
      line=$(taskset -c "$cpu" "$bin" --catalog "$cat" --id "$row" --engine "$engine" --workers 1 --wall-s 300 --stages $flags)
      printf '{"arm":"%s","round":%d,"cpu":%d,"load1":%s,"reply":%s}\n' "$label" "$r" "$cpu" "$(cut -d' ' -f1 /proc/loadavg)" "$line" >> "$out"
    done
  done
done
echo finished
