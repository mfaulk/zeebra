#!/bin/bash
# usage: ab.sh <base classical_ab> <new classical_ab> <rounds> <out.tsv>
# Runs both builds of examples/classical_ab.rs (kept here as classical_ab.rs) once per round,
# alternating which goes first, and appends "arm round field primitive degree ns digest" lines.
set -eu
BASE=$1
NEW=$2
ROUNDS=$3
OUT=$4
: > "$OUT"
for r in $(seq 1 "$ROUNDS"); do
  if [ $((r % 2)) -eq 1 ]; then order="base new"; else order="new base"; fi
  for arm in $order; do
    if [ "$arm" = base ]; then bin=$BASE; else bin=$NEW; fi
    "$bin" | sed "s/^/$arm\t$r\t/" >> "$OUT"
  done
  uptime >&2
done
