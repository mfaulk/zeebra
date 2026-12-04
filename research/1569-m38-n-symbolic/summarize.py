"""#1569: summarize direction.sh records (plain or gzipped JSON lines): per row, median call and
symbolic ms by arm, the paired on/off ratio's median and range, and whether the digest and every work
counter agree across the arms."""
import gzip
import json
import statistics
import sys
from collections import defaultdict

TIMES = {'bookkeeping_ns', 'element_hashing_ns', 'symbolic_ns', 'elimination_ns',
         'interreduction_ns', 'total_ns'}


def lines(path):
    return (gzip.open if path.endswith(".gz") else open)(path, "rt")


runs = defaultdict(dict)
for line in lines(sys.argv[1]):
    r = json.loads(line)
    runs[(r['out']['id'], r['rep'])][r['arm']] = r

rows = sorted({k[0] for k in runs})
print('| Row | Reps | Call off ms | Call on ms | Call on/off median [min, max] | '
      'Symbolic off ms | Symbolic on ms | Symbolic on/off median [min, max] | Digest, counters |')
print('|---|--:|--:|--:|---|--:|--:|---|---|')
for row in rows:
    pairs = [v for (rid, _), v in sorted(runs.items()) if rid == row and len(v) == 2]
    same = True
    call = {a: [] for a in ('off', 'on')}
    sym = {a: [] for a in ('off', 'on')}
    rc, rs = [], []
    for p in pairs:
        off, on = p['off']['out'], p['on']['out']
        if off['basis_sha256'] != on['basis_sha256']:
            same = False
        co = {k: v for k, v in off['counters'].items() if k not in TIMES}
        cn = {k: v for k, v in on['counters'].items() if k not in TIMES}
        if co != cn:
            same = False
        for a, o in (('off', off), ('on', on)):
            call[a].append(o['call_ns'] / 1e6)
            sym[a].append(o['counters']['symbolic_ns'] / 1e6)
        rc.append(on['call_ns'] / off['call_ns'])
        rs.append(on['counters']['symbolic_ns'] / off['counters']['symbolic_ns'])
    med = statistics.median
    print(f"| {row} | {len(pairs)} | {med(call['off']):.0f} | {med(call['on']):.0f} | "
          f"{med(rc):.3f} [{min(rc):.3f}, {max(rc):.3f}] | {med(sym['off']):.0f} | "
          f"{med(sym['on']):.0f} | {med(rs):.3f} [{min(rs):.3f}, {max(rs):.3f}] | "
          f"{'identical' if same else 'DIFFER'} |")
loads = [json.loads(l)["load1"] for l in lines(sys.argv[1])]
print(f'\nload average (1 min) at each run: {min(loads):.1f}-{max(loads):.1f}')
