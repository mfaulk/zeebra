#!/usr/bin/env bash
# Paired, interleaved development A/B: shipping f4 against mq-fewest-fl, one binary, ABBA order.
set -uo pipefail
S=/tmp/claude-1000/-home-mfaulk-projects-zeebra/f97b4d1e-327e-4fa7-aa84-845d6e080610/scratchpad
Q=$S/m33q2
out=$S/ab.jsonl
pairs=${PAIRS:-5}
: > "$out"
run() { # field row order workers engine pair
  "$Q" --field "$1" --name "$2" --order "$3" --workers "$4" --engine "$5" --wall-s 600 \
    | python3 -I -c 'import json,sys; r=json.loads(sys.stdin.read()); r.update(pair=int(sys.argv[1]), order=sys.argv[2], workers=int(sys.argv[3]), engine=sys.argv[4]); print(json.dumps({k: r[k] for k in ["field","name","order","workers","engine","pair","status","basis_m33","call_ns"]}))' "$6" "$3" "$4" "$5" >> "$out"
}
cells="m31:mq-random-10-s1:grevlex gf32003:mq-random-10-s1:grevlex m31:mq-random-10-s2:grevlex m31:mq-random-10-s3:grevlex m31:mq-full-10-s1:grevlex m31:cyclic-8:grevlex gf32003:cyclic-8:grevlex m31:katsura-10:grevlex m31:mq-random-10-s1:grlex"
for w in 1 4; do
  for c in $cells; do
    IFS=: read -r field row order <<< "$c"
    for k in $(seq 1 "$pairs"); do
      if (( k % 2 )); then a=f4; b=mq-fewest-fl; else a=mq-fewest-fl; b=f4; fi
      run "$field" "$row" "$order" "$w" "$a" "$k"
      run "$field" "$row" "$order" "$w" "$b" "$k"
    done
  done
done
wc -l < "$out"
