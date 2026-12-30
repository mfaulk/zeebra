#!/bin/bash
# hole.sh out arm...   two interleaved rounds, pad 0, 0.2 s
out=$1; shift
for r in 1 2; do for b in "$@"; do for n in 40 42 43 44 45 47 48; do for f in kb m31; do echo "$b $f $n $(ONE=$f,$n,0,0.2 /private/tmp/claude-501/s/006766905503/scratchpad/bin/loop_$b)"; done; done; done; done > $out
python3 - "$out" "$@" <<'PY'
import statistics,collections,sys
d=collections.defaultdict(list)
for l in open(sys.argv[1]):
    b,f,n,v,_=l.split(); d[(b,f,int(n))].append(float(v))
for b in sys.argv[2:]:
    for f in ['kb','m31']:
        m={n:statistics.median(d[(b,f,n)]) for n in [40,42,43,44,45,47,48]}
        print(b,f,' '.join(f"{n}:{m[n]:.0f}" for n in m), '43/42 %.3f 47/45 %.3f'%(m[43]/m[42], m[47]/m[45]))
PY
