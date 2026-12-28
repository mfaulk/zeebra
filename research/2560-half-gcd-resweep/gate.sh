#!/bin/bash
# usage: B=<dir with before/ and after/ binaries of univariate_primitives> gate.sh <rounds> <out.tsv>
# Times the dispatched gcd, xgcd and resultant at degrees around the old and new crossovers with
# both arms, alternating which goes first per round, and cmp-s their outputs. Records
# `<job> <arm> <round> <min_ns of reps=3>` lines, as #2548's run.sh does.
set -eu
ROUNDS=${1:-3}
out=${2:-results.tsv}
jobs=$B/jobs
mkdir -p "$jobs"
: > "$out"
export_job() { "$B/after/univariate_primitives" export dir="$jobs" field="$1" primitive="$2" n="$3" > /dev/null; }
for field in koalabear goldilocks bn254fr; do
  for n in 64 128 192 256 384 512 768 1024 1280 1536 1792 2048 2560 3072 3584 4096 6144 8192 16384; do
    if [ $field = bn254fr ] && [ $n -gt 8192 ]; then continue; fi
    for primitive in gcd resultant xgcd; do export_job $field $primitive $n; done
  done
done
for r in $(seq 1 "$ROUNDS"); do
  for job in "$jobs"/*.job; do
    name=$(basename "$job" .job)
    if [ $((r % 2)) = 1 ]; then arms="before after"; else arms="after before"; fi
    for arm in $arms; do
      t=$("$B/$arm/univariate_primitives" run path="$job" reps=3 out="$B/out-$arm-$name.txt" | awk '/^min_ns/{print $2}')
      printf '%s\t%s\t%s\t%s\n' "$name" "$arm" "$r" "$t" >> "$out"
    done
    cmp -s "$B/out-before-$name.txt" "$B/out-after-$name.txt" || echo "MISMATCH $name" >> "$out"
  done
done
