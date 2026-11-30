#!/usr/bin/env bash
# Point task, exact against Monte Carlo basis, development rows, one worker, side by side.
B=${B:?path to a release m34_matrix built with --features research-sigf4}
C=${C:?the M36 panel catalog (research/1333-m36-panel/catalog.py build)}
O=${O:-point-probe.jsonl}
rm -f "$O"
cpu=40
for row in eco-12@m31 katsura-12@m31 gen-chandrasekhar-h-11@m31 mq-full-11-s0@m31 noon-9@m31 eco-12@goldilocks; do
  for engine in adaptive mc; do
    taskset -c $cpu "$B" --catalog "$C" --id "$row" --engine $engine --seed 1 --task point --workers 1 --wall-s 300 >>"$O.$cpu" 2>/dev/null &
    cpu=$((cpu + 1))
  done
done
wait
cat "$O".* >"$O"
rm -f "$O".*
python3 - "$O" <<'EOF'
import json, sys
for line in open(sys.argv[1]):
    d = json.loads(line)
    s = lambda k: f"{d.get(k, 0) / 1e9:7.2f}" if d.get(k) is not None else "      -"
    print(f"{d['id']:28} {d['engine']:9} {d['status']:9} call={s('call_ns')} grevlex={s('grevlex_ns')} fglm={s('fglm_ns')} search={s('search_ns')} point={d.get('point')} {str(d.get('error'))[:50]}")
EOF
