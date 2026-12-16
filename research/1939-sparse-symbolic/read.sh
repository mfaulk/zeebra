#!/usr/bin/env bash
# #1939: the sparse symbolic closure on and off, from one m34_matrix binary, interleaved with the
# arm order alternating by repetition. Both arms run with --sparse-pair-leads (#2190). Each cell is
# a staged run (stage clocks) and an unstaged run (the call). One JSON line per run to OUT. The AIR
# rows run under `--engine adaptive`, which routes them to conventional F4; the narrow controls
# under `--engine f4`. AIR_REPS=0 or CONTROL_REPS=0 skips a set.
#   M34=<m34_matrix> KEPT=<dir with the AIR catalogs> S=<dir with controls.json, cyclic.json>
#   OUT=<jsonl> CPUS=<taskset list> bash read.sh
set -euo pipefail
: "${M34:?}" "${KEPT:?}" "${S:?}" "${OUT:?}"
cpus=${CPUS:-56-63}
air_reps=${AIR_REPS:-5}
control_reps=${CONTROL_REPS:-3}
control_workers=${CONTROL_WORKERS:-1}
common=(--task gb --wall-s 300 --live-budget-mb 68720 --matrix-side 100000000
  --conversion-mb 68720 --conversion-dimension 40000 --sparse-pair-leads)

cell() { # engine catalog id workers rep
  local engine=$1 catalog=$2 id=$3 workers=$4 rep=$5 staged arm order flags line
  for staged in 1 0; do
    if [ $(((rep + staged) % 2)) = 0 ]; then order="on off"; else order="off on"; fi
    for arm in $order; do
      flags=()
      [ "$staged" = 1 ] && flags+=(--stages)
      [ "$arm" = on ] && flags+=(--sparse-symbolic)
      line=$(taskset -c "$cpus" "$M34" --catalog "$catalog" --id "$id" --workers "$workers" \
        --engine "$engine" "${common[@]}" "${flags[@]}" 2>/dev/null | tail -1)
      printf '{"row":"%s","workers":%d,"rep":%d,"arm":"%s","staged":%d,"reply":%s}\n' \
        "$id" "$workers" "$rep" "$arm" "$staged" "${line:-null}" >>"$OUT"
    done
  done
}

for rep in $(seq 1 "$air_reps"); do
  for row in 1 2; do
    for workers in 1 8; do
      id="poseidon2-air-chain-$row@babybear"
      cell adaptive "$KEPT/$id.json" "$id" "$workers" "$rep"
    done
  done
  echo "air rep $rep done" >&2
done
for rep in $(seq 1 "$control_reps"); do
  for workers in $control_workers; do
    cell f4 "$S/controls.json" katsura-11@m31 "$workers" "$rep"
    cell f4 "$S/controls.json" mq-dense-16-s16@m31 "$workers" "$rep"
    cell f4 "$S/controls.json" eco-12@m31 "$workers" "$rep"
    cell f4 "$S/cyclic.json" zb-cyclic-7@p31 "$workers" "$rep"
  done
  echo "control rep $rep done" >&2
done
