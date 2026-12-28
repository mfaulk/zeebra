#!/usr/bin/env bash
# The #2567 laptop read: Newton division on cyclic products against the linear products it
# replaces, and against FLINT and NTL.
#
#   research/2567-middle-product-division/run.sh <base-binary> <head-binary> <out-dir>
#
# Both binaries are `examples/univariate_primitives` (`PRIMITIVE_THREADS` sets the workers). Two
# sets:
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
PRIMITIVES="${PRIMITIVES:-divrem}"
SIZES="${SIZES:-16384 32768 65536 131072 262144}"
THREADS_LIST="${THREADS_LIST:-1 4}"
HARNESS="${HARNESS:-1}"
work="${TMPDIR:-/tmp}/univariate-2567-jobs"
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

[ "$HARNESS" = 1 ] || exit 0
: > "$out/harness.md"
for t in $THREADS_LIST; do
  env THREADS="$t" FIELDS="$FIELDS" PRIMITIVES="mulfft divrem" SIZES="$SIZES" \
    ROUNDS=2 CAP_S=4 RECORDS="$out/harness.jsonl" \
    "$here/../../tools/external/univariate-primitives-compare.sh" "$head" "$work" >> "$out/harness.md"
done
