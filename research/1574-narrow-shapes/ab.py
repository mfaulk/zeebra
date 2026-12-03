#!/usr/bin/env python3
"""ab.py --rounds R --out FILE --arm name=binary ... --cell name::catalog::id::extra-args ...

#1574's runtime re-check, after research/1462-build-time/ab.py: one m34_matrix process per arm per
cell per round, the arm order rotating by round. Unpinned (macOS has no taskset): a direction read.
Records process wall and the reply's `call_ns`; ratios are taken inside each round against the
first arm, and the median, minimum and maximum over rounds are printed.
"""
import argparse
import json
import os
import statistics
import subprocess
import time

ap = argparse.ArgumentParser()
ap.add_argument('--rounds', type=int, default=5)
ap.add_argument('--arm', action='append', required=True)
ap.add_argument('--cell', action='append', required=True)
ap.add_argument('--out', required=True)
a = ap.parse_args()
arms = [x.split('=', 1) for x in a.arm]
cells = [x.split('::', 3) for x in a.cell]

records = []
for r in range(a.rounds):
    for cname, catalog, rid, extra in cells:
        order = arms[r % len(arms):] + arms[:r % len(arms)]
        for aname, binary in order:
            cmd = [binary, '--catalog', catalog, '--id', rid] + extra.split()
            load = os.getloadavg()[0]
            t0 = time.perf_counter()
            p = subprocess.run(cmd, capture_output=True, text=True)
            wall = time.perf_counter() - t0
            reply = json.loads(p.stdout.strip().splitlines()[-1]) if p.returncode == 0 else {}
            rec = dict(round=r, cell=cname, arm=aname, wall=wall, rc=p.returncode, load=load,
                       call_ns=reply.get('call_ns'), status=reply.get('status'),
                       basis=reply.get('basis_sha256'), shape_set=reply.get('shape_set'))
            records.append(rec)
            print(json.dumps(rec), flush=True)
json.dump(records, open(a.out, 'w'))

print('--- summary (ratio to first arm, paired per round)')
base = arms[0][0]
for cname, *_ in cells:
    for key in ('wall', 'call_ns'):
        by_round = {}
        for rec in records:
            if rec['cell'] == cname and rec['rc'] == 0 and rec[key] is not None:
                by_round.setdefault(rec['round'], {})[rec['arm']] = rec[key]
        for aname, _ in arms[1:]:
            ratios = [v[aname] / v[base] for v in by_round.values() if aname in v and base in v]
            if ratios:
                b = statistics.median(v[base] for v in by_round.values() if base in v)
                print(f'{cname}\t{key}\t{aname}/{base}\tmedian={statistics.median(ratios):.4f}'
                      f'\tmin={min(ratios):.4f}\tmax={max(ratios):.4f}\tn={len(ratios)}\tbase_median={b:.4g}')
    digests = {rec['basis'] for rec in records if rec['cell'] == cname}
    print(f'{cname}\tbasis digests: {sorted(d or "none" for d in digests)}')
