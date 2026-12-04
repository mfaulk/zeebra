"""#1410 (M38): summarize ab.sh records (plain or gzipped JSON lines).

Per row and worker count: each arm's median CPU seconds (user + system, the whole process), engine
call and symbolic stage, and the median and range of its ratio to `off` paired by repetition.
Exits 1 if any arm's digest or any non-time work counter differs from `off`'s in the same
repetition, or if a run did not complete."""
import gzip
import json
import statistics
import sys
from collections import defaultdict

TIMES = {'bookkeeping_ns', 'element_hashing_ns', 'symbolic_ns', 'elimination_ns',
         'interreduction_ns', 'total_ns'}


def lines(path):
    with (gzip.open if path.endswith('.gz') else open)(path, 'rt') as f:
        yield from f


runs = defaultdict(dict)
loads = []
ok = True
for path in sys.argv[1:]:
    for line in lines(path):
        r = json.loads(line)
        if r['out'].get('status') != 'complete':
            print(f"incomplete: {r['out'].get('id')} {r['arm']} rep {r['rep']}", file=sys.stderr)
            ok = False
            continue
        loads.append(r['load1'])
        runs[(r['out']['id'], r['workers'], r['rep'])][r['arm']] = r


def cpu(r):
    return r['user_s'] + r['sys_s']


def call(r):
    return r['out']['call_ns'] / 1e9


def symbolic(r):
    return r['out']['counters']['symbolic_ns'] / 1e9


def counters(r):
    return {k: v for k, v in r['out']['counters'].items() if k not in TIMES}


med = statistics.median
keys = sorted({(k[0], k[1]) for k in runs})
arms = sorted({a for v in runs.values() for a in v if a != 'off'})
print('| Row | Workers | Arm | Reps | CPU s off | CPU ratio, median [min, max] | '
      'Call s off | Call ratio | Symbolic s off | Symbolic ratio | Digest, counters |')
print('|---|--:|---|--:|--:|---|--:|---|--:|---|---|')
for row, workers in keys:
    reps = [v for (rid, w, _), v in sorted(runs.items()) if rid == row and w == workers]
    for arm in arms:
        pairs = [v for v in reps if 'off' in v and arm in v]
        same = all(p[arm]['out']['basis_sha256'] == p['off']['out']['basis_sha256']
                   and counters(p[arm]) == counters(p['off']) for p in pairs)
        ok &= same
        cells = []
        for f in (cpu, call, symbolic):
            ratio = [f(p[arm]) / f(p['off']) for p in pairs]
            cells.append(f"{med([f(p['off']) for p in pairs]):.3f}")
            cells.append(f"{med(ratio):.3f} [{min(ratio):.3f}, {max(ratio):.3f}]")
        print(f"| {row} | {workers} | {arm} | {len(pairs)} | {' | '.join(cells)} | "
              f"{'identical' if same else 'DIFFER'} |")
print(f'\nload average (1 min) at each run: {min(loads):.1f}-{max(loads):.1f}')
sys.exit(0 if ok else 1)
