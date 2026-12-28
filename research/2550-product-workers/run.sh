#!/usr/bin/env bash
# The #2550 laptop read: the transform product and Newton division at 1, 2, 4 and 8 workers.
#
#   research/2550-product-workers/run.sh <base-binary> <head-binary> <out-dir>
#
# Both binaries are `examples/univariate_primitives` (`PRIMITIVE_THREADS` sets the workers; the
# base binary ignores it for `mulfft` and `divrem`). Two sets:
#
#   ab.txt      base and head alternately, every (field, primitive, n, workers) cell, ROUNDS
#               rounds of one process each timing REPS calls: `field primitive n binary workers
#               round time_ns` per line.
#   harness.md  head against FLINT and NTL at equal thread counts on the #1206 harness, with the
#   harness.jsonl  outputs compared byte for byte before anything is timed.
#
# Bash 3.2 compatible (macOS).
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
base="$1"
head="$2"
out="$3"
ROUNDS="${ROUNDS:-5}"
REPS="${REPS:-5}"
FIELDS="${FIELDS:-goldilocks koalabear p64m59}"
PRIMITIVES="${PRIMITIVES:-mulfft divrem}"
SIZES="${SIZES:-16384 65536}"
THREADS_LIST="${THREADS_LIST:-1 2 4 8}"
work="${TMPDIR:-/tmp}/univariate-2550-jobs"
mkdir -p "$out" "$work"

: > "$out/ab.txt"
for f in $FIELDS; do for p in $PRIMITIVES; do for n in $SIZES; do
  rm -f "$work"/*.job
  "$head" export "dir=$work" "field=$f" "primitive=$p" "n=$n" > /dev/null
  job="$(ls "$work"/*.job)"
  for r in $(seq 1 "$ROUNDS"); do for t in $THREADS_LIST; do
    for arm in base head; do
      bin="$base"; [ "$arm" = head ] && bin="$head"
      ns="$(PRIMITIVE_THREADS="$t" "$bin" run "path=$job" "reps=$REPS" | awk '$1 == "time_ns" { print $2 }')"
      echo "$f $p $n $arm $t $r $ns" >> "$out/ab.txt"
    done
  done; done
done; done; done
rm -f "$work"/*.job

: > "$out/harness.md"
for t in $THREADS_LIST; do
  env THREADS="$t" FIELDS="goldilocks koalabear" PRIMITIVES="$PRIMITIVES" SIZES="$SIZES" \
    ROUNDS=2 CAP_S=2 RECORDS="$out/harness.jsonl" \
    "$here/../../tools/external/univariate-primitives-compare.sh" "$head" "$work" >> "$out/harness.md"
done
