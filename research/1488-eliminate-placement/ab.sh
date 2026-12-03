#!/usr/bin/env bash
# Development-mode read of N arms, interleaved, the arm order rotating by one each round. Every
# run is one process pinned to one CPU under `perf stat` (user-mode cycles, instructions and
# branch misses), so a row has a clock-independent figure beside its seconds.
# usage: ab.sh OUT.jsonl CPU ROUNDS ENGINE "ROW..." "LABEL BIN [FLAGS]"...
set -u
out=$1 cpu=$2 rounds=$3 engine=$4 rows=$5
shift 5
arms=("$@")
cat=${CATALOG:-/buildcache/cargo-target/zeebra-1424/catalog.json}
stat=$(mktemp "${TMPDIR:-/buildcache/cargo-target/zeebra-1488}/stat.XXXXXX")
for r in $(seq 1 "$rounds"); do
  for row in $rows; do
    for k in $(seq 0 $(( ${#arms[@]} - 1 ))); do
      read -r label bin flags <<<"${arms[$(( (k + r) % ${#arms[@]} ))]}"
      # shellcheck disable=SC2086
      line=$(perf stat -x, -o "$stat" -e cycles:u,instructions:u,branch-misses:u -- \
        taskset -c "$cpu" "$bin" --catalog "$cat" --id "$row" --engine "$engine" --workers 1 --wall-s 300 --stages $flags)
      counts=$(awk -F, '/:u/ {printf "%s\"%s\":%s", sep, $3, $1; sep=","}' "$stat")
      printf '{"arm":"%s","round":%d,"cpu":%d,"load1":%s,"perf":{%s},"reply":%s}\n' \
        "$label" "$r" "$cpu" "$(cut -d' ' -f1 /proc/loadavg)" "$counts" "$line" >> "$out"
    done
  done
done
rm -f "$stat"
echo finished
