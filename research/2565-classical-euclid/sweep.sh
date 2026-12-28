#!/bin/bash
# usage: B=<dir holding gcd_crossover and bezout_crossover> sweep.sh <rounds> <out dir>
# #2560's crossover sweeps, re-read after the classical routes moved into reused buffers. Each
# example interleaves its classical and half-GCD arms per repetition.
set -eu
ROUNDS=${1:-3}
OUT=${2:-.}
mkdir -p "$OUT"
for r in $(seq 1 "$ROUNDS"); do
  for field in koalabear goldilocks bn254; do
    "$B/gcd_crossover" "$field" > "$OUT/gcd-$field-r$r.md"
    "$B/bezout_crossover" "$field" > "$OUT/bezout-$field-r$r.md"
  done
  uptime >&2
done
