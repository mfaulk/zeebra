#!/usr/bin/env python3
"""profdiff.py A.txt B.txt [min]: per-symbol sample counts side by side, largest difference first."""
import re, sys
def load(p):
    d = {}
    for line in open(p):
        m = re.match(r'\s*[\d.]+%\s+(\d+)\s+\[.\] (.*)', line.rstrip())
        if m: d[m.group(2).strip()[:150]] = d.get(m.group(2).strip()[:150], 0) + int(m.group(1))
    return d
a, b = load(sys.argv[1]), load(sys.argv[2])
lim = int(sys.argv[3]) if len(sys.argv) > 3 else 30
print('total', sum(a.values()), sum(b.values()))
for k in sorted(set(a) | set(b), key=lambda k: -abs(a.get(k, 0) - b.get(k, 0))):
    x, y = a.get(k, 0), b.get(k, 0)
    if abs(x - y) < lim and max(x, y) < 300: continue
    print(f'{x:6d} {y:6d} {y - x:+6d}  {k[:140]}')
