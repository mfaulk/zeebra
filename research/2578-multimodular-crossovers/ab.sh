#!/usr/bin/env bash
# The #2578 laptop read: base against head on the primitives the multi-modular crossover reaches.
#
#   research/2578-multimodular-crossovers/ab.sh <base-binary> <head-binary> <out-file>
#
# Both binaries are `examples/univariate_primitives`. Every (field, primitive, n, workers) cell
# runs ROUNDS rounds of one process per arm, each timing REPS calls, the arm order reversed every
# other round: `field primitive n arm workers round time_ns` per line. ARMS lists `name=binary`
# pairs; `base` and `head` by default. Bash 3.2 compatible (macOS).
set -euo pipefail
base="$1"
head="$2"
out="$3"
ROUNDS="${ROUNDS:-5}"
REPS="${REPS:-5}"
FIELDS="${FIELDS:-m31 p64m59}"
PRIMITIVES="${PRIMITIVES:-divrem mul mulfft}"
SIZES="${SIZES:-1024 1536 2048 3072 4096 6144 8192 12288 16384 32768}"
THREADS_LIST="${THREADS_LIST:-1}"
ARMS="${ARMS:-base=$base head=$head}"
work="${TMPDIR:-/tmp}/univariate-2578-jobs"
mkdir -p "$work"
: > "$out"
reversed=""
for a in $ARMS; do reversed="$a $reversed"; done
for f in $FIELDS; do for p in $PRIMITIVES; do for n in $SIZES; do
  rm -f "$work"/*.job
  "$head" export "dir=$work" "field=$f" "primitive=$p" "n=$n" > /dev/null
  job="$(ls "$work"/*.job)"
  for r in $(seq 1 "$ROUNDS"); do for t in $THREADS_LIST; do
    order="$ARMS"
    [ $((r % 2)) = 0 ] && order="$reversed"
    for arm in $order; do
      name="${arm%%=*}"
      bin="${arm#*=}"
      ns="$(PRIMITIVE_THREADS="$t" "$bin" run "path=$job" "reps=$REPS" | awk '$1 == "time_ns" { print $2 }')"
      echo "$f $p $n $name $t $r $ns" >> "$out"
    done
  done; done
done; done; done
rm -f "$work"/*.job
