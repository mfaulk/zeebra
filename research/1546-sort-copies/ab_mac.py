#!/usr/bin/env python3
"""ab.py --rounds R --arm name=dir ... --cell name::relbinary::argv ...

Interleaved A/B of the same program built two or more ways, for macOS (#1546): as
research/1462-build-time/ab.py, with no taskset and no /proc/loadavg, so nothing is pinned. Each
round runs every arm once per
cell, in an order that rotates by round. The figure is process wall, or for a
criterion cell (name starts with `crit:`) the point estimate of each benchmark it prints. Ratios
are taken inside a round, against the first arm, and the median, minimum and maximum over rounds
are printed.
"""
import argparse, json, os, re, statistics, subprocess, sys, time

ap = argparse.ArgumentParser()
ap.add_argument('--cpu', default='unpinned')
ap.add_argument('--rounds', type=int, default=5)
ap.add_argument('--arm', action='append', required=True)
ap.add_argument('--cell', action='append', required=True)
ap.add_argument('--out', required=True)
a = ap.parse_args()
arms = [x.split('=', 1) for x in a.arm]
cells = [x.split('::', 2) for x in a.cell]
UNIT = {'ps': 1e-3, 'ns': 1.0, 'µs': 1e3, 'us': 1e3, 'ms': 1e6, 's': 1e9}


def criterion(text):
    out = {}
    name = None
    for line in text.splitlines():
        m = re.match(r'^(\S.*?)\s+time:\s+\[\S+ \S+ (\S+) (\S+) \S+ \S+\]', line)
        if m:
            out[m.group(1)] = float(m.group(2)) * UNIT[m.group(3)]
            continue
        m2 = re.match(r'^\s+time:\s+\[\S+ \S+ (\S+) (\S+) \S+ \S+\]', line)
        if m2 and name:
            out[name] = float(m2.group(1)) * UNIT[m2.group(2)]
            continue
        if line and not line.startswith(' '):
            name = line.strip()
    return out


records = []
for r in range(a.rounds):
    for cname, rel, argv in cells:
        order = arms[r % len(arms):] + arms[:r % len(arms)]
        for aname, adir in order:
            cmd = [os.path.join(adir, rel)] + argv.split()
            load = os.getloadavg()[0]
            t0 = time.perf_counter()
            p = subprocess.run(cmd, capture_output=True, text=True)
            wall = time.perf_counter() - t0
            rec = dict(round=r, cell=cname, arm=aname, wall=wall, rc=p.returncode, load=load)
            if cname.startswith('crit:'):
                rec['benches'] = criterion(p.stdout)
            records.append(rec)
            print(json.dumps({k: v for k, v in rec.items() if k != 'benches'}), flush=True)
json.dump(records, open(a.out, 'w'))


def summarize(key, values):
    base = arms[0][0]
    for aname, _ in arms[1:]:
        ratios = [v[aname] / v[base] for v in values if aname in v and base in v]
        if not ratios:
            continue
        b = statistics.median(v[base] for v in values if base in v)
        print(f'{key}\t{aname}/{base}\tmedian={statistics.median(ratios):.4f}\tmin={min(ratios):.4f}\tmax={max(ratios):.4f}'
              f'\tn={len(ratios)}\tbase_median={b:.4g}')


print('--- summary (ratio to first arm, paired per round)')
for cname, _, _ in cells:
    rounds = {}
    for rec in records:
        if rec['cell'] != cname or rec['rc'] != 0:
            continue
        if cname.startswith('crit:'):
            for bname, v in rec['benches'].items():
                rounds.setdefault(bname, {}).setdefault(rec['round'], {})[rec['arm']] = v
        else:
            rounds.setdefault(cname, {}).setdefault(rec['round'], {})[rec['arm']] = rec['wall']
    for key, by_round in rounds.items():
        summarize(key, list(by_round.values()))
