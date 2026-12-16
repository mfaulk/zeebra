#!/usr/bin/env bash
# Serial counts, shipping arm then the switch on, one JSON line each into counts.jsonl.
set -uo pipefail
S=/tmp/claude-1000/-home-mfaulk-projects-zeebra/f97b4d1e-327e-4fa7-aa84-845d6e080610/scratchpad
out=$S/counts.jsonl
: > "$out"
for f in "$S"/inputs/*.ms; do
  field=$(basename "$f" | sed 's/__.*//')
  for arm in "" "--dense-quadratic"; do
    timeout 900 "$S/spw" --field "$field" --input "$f" $arm >> "$out" || echo "{\"row\":\"$(basename "$f")\",\"failed\":\"$arm\"}" >> "$out"
  done
done
for arm in "" "--dense-quadratic"; do
  "$S/spw" --field m31 --name mq-planted-10 $arm >> "$out"
done
wc -l "$out"
