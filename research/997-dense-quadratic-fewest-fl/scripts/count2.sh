#!/usr/bin/env bash
# Rule v2: the switch-on arm on every row except mq-full (identical to v1's), and the shipping arm on rows new since v1.
set -uo pipefail
S=/tmp/claude-1000/-home-mfaulk-projects-zeebra/f97b4d1e-327e-4fa7-aa84-845d6e080610/scratchpad
out=$S/counts_v2.jsonl
: > "$out"
for f in "$S"/inputs/*.ms; do
  b=$(basename "$f")
  field=${b%%__*}
  case "$b" in *mq-full*|*mq-random-12*) continue ;; esac
  case "$b" in *mq-random-10-s4*|*mq-random-11-s2*) "$S/spw2" --field "$field" --input "$f" >> "$out" ;; esac
  "$S/spw2" --field "$field" --input "$f" --dense-quadratic >> "$out"
done
"$S/spw2" --field m31 --name mq-planted-10 --dense-quadratic >> "$out"
wc -l < "$out"
