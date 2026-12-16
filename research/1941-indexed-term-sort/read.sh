#!/bin/bash
# #1941: one m34_matrix binary, two arms (off, indexed), interleaved with the arm order alternated
# per repetition, unstaged (the call) and staged (setup and setup-sort clocks), at one worker,
# taskset to one CCD. Usage: S=<scratch> B=<m34_matrix> K=<kept dir> REPS=5 bash read.sh
set -u
S=${S:?scratch dir holding controls.json}
B=${B:?m34_matrix binary}
K=${K:?directory of the kept AIR chain records}
REPS=${REPS:-5}
CPUS=${CPUS:-8-15}
ROWS=${ROWS:-"$K/poseidon2-air-chain-1@babybear.json:poseidon2-air-chain-1@babybear:adaptive
$K/poseidon2-air-chain-2@babybear.json:poseidon2-air-chain-2@babybear:adaptive
$S/controls.json:katsura-11@m31:f4
$S/controls.json:mq-dense-16-s16@m31:f4
$S/controls.json:eco-12@m31:f4"}
OUT=${OUT:-$S/read.jsonl}
COMMON="--task gb --live-budget-mb 68720 --matrix-side 100000000 --wall-s 900 --workers 1"
ARMS=(off indexed)
for row in $ROWS; do
  IFS=: read -r cat id engine <<<"$row"
  for r in $(seq 1 "$REPS"); do
    for staged in 0 1; do
      for k in 0 1; do
        arm=${ARMS[$(( (k + r + staged) % 2 ))]}
        extra=""
        [ "$arm" = indexed ] && extra="--indexed-term-sort"
        [ "$staged" = 1 ] && extra="$extra --stages"
        # shellcheck disable=SC2086
        line=$(taskset -c "$CPUS" "$B" --catalog "$cat" --id "$id" --engine "$engine" \
          $COMMON $extra 2>/dev/null)
        echo "{\"row\":\"$id\",\"rep\":$r,\"arm\":\"$arm\",\"staged\":$staged,\"reply\":${line:-null}}" >> "$OUT"
      done
    done
  done
  echo "$id done"
done
