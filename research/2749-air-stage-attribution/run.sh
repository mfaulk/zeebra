#!/bin/bash
# #2749 laptop runs: interleaved arms, one JSON line per attempt in $S/runs.jsonl
S=/private/tmp/claude-501/-Users-mfaulk-projects-zeebra/1665e31a-b6f9-4614-bc64-fbc3fc5abc83/scratchpad
M=$S/target/release/examples/m34_matrix; G=$S/target-probe/release/grobx-probe
OUT=$S/runs.jsonl
for h in ${HEIGHTS:-1 2 3 4}; do
  for r in 1 2 3; do
    for w in 1 8; do
      for arm in plain staged route grobx-plain grobx-default; do
        [ $arm = route ] && [ $r -gt 1 -o $w -gt 1 ] && continue
        t=$S/tmp.time; o=$S/tmp.out
        case $arm in
          plain)  /usr/bin/time -l $M --catalog $S/inputs/chain$h.json --id poseidon2-air-chain-$h@babybear --task gb --engine adaptive --workers $w > $o 2> $t ;;
          staged) /usr/bin/time -l $M --catalog $S/inputs/chain$h.json --id poseidon2-air-chain-$h@babybear --task gb --engine adaptive --workers $w --stages > $o 2> $t ;;
          route)  /usr/bin/time -l $M --catalog $S/inputs/chain$h.json --id poseidon2-air-chain-$h@babybear --task gb --engine adaptive --workers 1 --route-only > $o 2> $t ;;
          grobx-plain)   /usr/bin/time -l $G $S/inputs/chain$h.ms $w 0 0 1 > $o 2> $t ;;
          grobx-default) /usr/bin/time -l $G $S/inputs/chain$h.ms $w 1 1 1 > $o 2> $t ;;
        esac
        rc=$?
        python3 - "$h" "$r" "$w" "$arm" "$rc" "$o" "$t" >> $OUT <<'PY'
import json, sys, re
h, r, w, arm, rc, o, t = sys.argv[1:]
rec = dict(height=int(h), rep=int(r), workers=int(w), arm=arm, rc=int(rc))
tt = open(t).read()
m = re.search(r'(\d+)\s+maximum resident set size', tt); rec['max_rss'] = int(m.group(1)) if m else None
m = re.search(r'([\d.]+) real', tt); rec['wall_s'] = float(m.group(1)) if m else None
out = open(o).read()
if arm.startswith('grobx'):
    line = [l for l in out.splitlines() if l.startswith('probe ')]
    rec['probe'] = dict(re.findall(r'(\w+)=(\S+)', line[-1])) if line else None
    m = re.search(r'process-rss-peak=(\d+)', out); rec['grobx_rss_peak'] = int(m.group(1)) if m else None
else:
    lines = [l for l in out.splitlines() if l.startswith('{')]
    rec['reply'] = json.loads(lines[-1]) if lines else None
print(json.dumps(rec))
PY
        echo "h=$h r=$r w=$w $arm rc=$rc $(tail -c 300 $S/runs.jsonl | grep -o '"wall_s": [0-9.]*')" >&2
      done
    done
  done
done
