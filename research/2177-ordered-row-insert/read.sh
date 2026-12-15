#!/bin/bash
# #2177/#1941: one m34_matrix binary, four arms (off, ordered, indexed, both), interleaved with
# the arm order rotated per repetition, unstaged (the call) and staged (stage clocks), at 1 and 8
# workers, taskset to one CCD. Usage: S=<scratch> B=<m34_matrix> K=<kept dir> REPS=3 bash read.sh
set -u
S=${S:?scratch dir holding controls.json}
B=${B:?m34_matrix binary}
K=${K:?directory of the kept AIR chain records}
REPS=${REPS:-3}
CPUS=${CPUS:-8-15}
OUT=$S/read.jsonl
COMMON="--task gb --live-budget-mb 68720 --matrix-side 100000000 --wall-s 900"
ROWS="$K/poseidon2-air-chain-1@babybear.json:poseidon2-air-chain-1@babybear:adaptive
$K/poseidon2-air-chain-2@babybear.json:poseidon2-air-chain-2@babybear:adaptive
$S/controls.json:katsura-11@m31:f4
$S/controls.json:mq-dense-16-s16@m31:f4
$S/controls.json:cyclic-7@m31:f4"
ARMS=(off ordered indexed both)
flags_of() {
  case $1 in
    off) echo "" ;;
    ordered) echo "--ordered-row-insert" ;;
    indexed) echo "--indexed-term-sort" ;;
    both) echo "--ordered-row-insert --indexed-term-sort" ;;
  esac
}
for row in $ROWS; do
  IFS=: read -r cat id engine <<<"$row"
  for workers in 1 8; do
    for r in $(seq 1 "$REPS"); do
      for staged in 0 1; do
        for k in 0 1 2 3; do
          arm=${ARMS[$(( (k + r + staged) % 4 ))]}
          extra=$(flags_of "$arm"); [ "$staged" = 1 ] && extra="$extra --stages"
          line=$(taskset -c "$CPUS" "$B" --catalog "$cat" --id "$id" --engine "$engine" \
            --workers "$workers" $COMMON $extra 2>/dev/null)
          echo "{\"row\":\"$id\",\"workers\":$workers,\"rep\":$r,\"arm\":\"$arm\",\"staged\":$staged,\"reply\":${line:-null}}" >> "$OUT"
        done
      done
    done
    echo "$id w$workers done"
  done
done
