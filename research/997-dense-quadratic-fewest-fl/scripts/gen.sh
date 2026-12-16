#!/usr/bin/env bash
# Writes one msolve input per (field, row) through m33_qualify --input-only.
set -euo pipefail
S=/tmp/claude-1000/-home-mfaulk-projects-zeebra/f97b4d1e-327e-4fa7-aa84-845d6e080610/scratchpad
Q=$S/m33q
mkdir -p "$S/inputs"
rows_m31="mq-random-10-s1 mq-random-10-s2 mq-random-10-s3 mq-random-11-s1 mq-random-12-s1 mq-full-10-s1 mq-full-11-s1 cyclic-8 katsura-10 eco-10 noon-8 katsura-11 reimer-6"
rows_32003="mq-random-10-s1 cyclic-8"
for r in $rows_m31; do
  "$Q" --field m31 --name "$r" --input-only | python3 -I "$S/to_ms.py" "$S/inputs/m31__$r.ms"
done
for r in $rows_32003; do
  "$Q" --field gf32003 --name "$r" --input-only | python3 -I "$S/to_ms.py" "$S/inputs/gf32003__$r.ms"
done
ls "$S/inputs" | wc -l
