#!/usr/bin/env bash
# The #2570 laptop read: the multi-modular product over the small primes against the 64-bit
# primes it replaces on aarch64, and against FLINT and NTL.
#
#   research/2570-multimodular-product/run.sh <base-binary> <head-binary> <out-dir>
#
# Both binaries are `examples/univariate_primitives` (`PRIMITIVE_THREADS` sets the workers). Two
# sets:
#
#   ab.txt      base and head alternately, every (field, primitive, n, workers) cell, ROUNDS
#               rounds of one process each timing REPS calls: `field primitive n binary workers
#               round time_ns` per line. The arm order swaps every round.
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
FIELDS="${FIELDS:-p64m59 m31 goldilocks koalabear}"
PRIMITIVES="${PRIMITIVES:-mulfft divrem}"
SIZES="${SIZES:-16384 32768 65536 131072 262144}"
THREADS_LIST="${THREADS_LIST:-1 4}"
HARNESS="${HARNESS:-1}"
HARNESS_FIELDS="${HARNESS_FIELDS:-p64m59 m31 goldilocks}"
work="${TMPDIR:-/tmp}/univariate-2570-jobs"
mkdir -p "$out" "$work"

: > "$out/ab.txt"
for f in $FIELDS; do for p in $PRIMITIVES; do for n in $SIZES; do
  rm -f "$work"/*.job
  "$head" export "dir=$work" "field=$f" "primitive=$p" "n=$n" > /dev/null
  job="$(ls "$work"/*.job)"
  for r in $(seq 1 "$ROUNDS"); do for t in $THREADS_LIST; do
    arms="base head"
    [ $((r % 2)) = 0 ] && arms="head base"
    for arm in $arms; do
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
  env THREADS="$t" FIELDS="$HARNESS_FIELDS" PRIMITIVES="mulfft divrem" SIZES="$SIZES" \
    ROUNDS=2 CAP_S=4 RECORDS="$out/harness.jsonl" \
    "$here/../../tools/external/univariate-primitives-compare.sh" "$head" "$work" >> "$out/harness.md"
done
