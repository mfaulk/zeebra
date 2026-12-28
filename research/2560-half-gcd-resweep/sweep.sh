#!/bin/bash
# usage: B=<dir holding gcd_crossover, resultant_crossover, bezout_crossover> sweep.sh <rounds> <out dir>
# Runs each crossover sweep once per round, fields in turn, and keeps each run's table as
# <out>/<sweep>-<field>-r<round>.md. Each example interleaves its own two arms per repetition.
set -eu
ROUNDS=${1:-3}
OUT=${2:-.}
mkdir -p "$OUT"
for r in $(seq 1 "$ROUNDS"); do
  for field in koalabear goldilocks bn254; do
    "$B/gcd_crossover" "$field" > "$OUT/gcd-$field-r$r.md"
    "$B/resultant_crossover" "$field" > "$OUT/resultant-$field-r$r.md"
    "$B/bezout_crossover" "$field" > "$OUT/bezout-$field-r$r.md"
  done
  "$B/gcd_crossover" base-half > "$OUT/base-half-r$r.md"
done
