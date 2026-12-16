#!/usr/bin/env bash
# One run per arm at 4 workers on the rows the A/B does not cover, for basis digests.
set -uo pipefail
S=/tmp/claude-1000/-home-mfaulk-projects-zeebra/f97b4d1e-327e-4fa7-aa84-845d6e080610/scratchpad
for c in m31:mq-random-11-s1:grevlex m31:mq-random-11-s2:grevlex m31:mq-full-11-s1:grevlex m31:katsura-11:grevlex m31:eco-10:grevlex m31:noon-8:grevlex m31:reimer-6:grevlex m31:mq-random-10-s1:lex m31:katsura-10:grlex; do
  IFS=: read -r field row order <<< "$c"
  line="$row $order"
  for e in f4 mq-fewest-fl; do
    d=$(timeout 900 "$S/m33q2" --field "$field" --name "$row" --order "$order" --workers 4 --engine "$e" --wall-s 800 \
      | python3 -I -c 'import json,sys; r=json.load(sys.stdin); print(r["status"], (r["basis_m33"] or "-")[:16], round(r["call_ns"]/1e9,2))')
    line="$line | $e $d"
  done
  echo "$line"
done
