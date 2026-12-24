"""#2218: B/A per row, engine and worker count from one run file of ab.sh."""
import gzip, json, math, statistics, sys
from collections import defaultdict

runs = defaultdict(dict)  # (row, engine, workers, round) -> arm -> median call ns
digests = defaultdict(set)
loads = []
for line in gzip.open(sys.argv[1], "rt"):
    rec = json.loads(line)
    run = rec['run']
    key = (f"{run['name']}@{run['field']}", run['engine'], run['workers'], rec['round'])
    assert run['status'] == 'complete', run
    assert run['route'] == ('Signature' if run['engine'] == 'adaptive' else None), run
    runs[key][rec['arm']] = statistics.median(run['calls_ns'])
    digests[key[:3]].add(run['basis_m33'])
    loads.append(float(rec['load']))

by_row = defaultdict(list)
for (row, engine, workers, _), arms in runs.items():
    if 'A' in arms and 'B' in arms:
        by_row[(row, engine, workers)].append((arms['A'], arms['B']))

print('| Row | Engine | Workers | Pairs | A median (ms) | B median (ms) | B/A median | B/A geomean | B/A range |')
print('|---|---|---|---|---|---|---|---|---|')
for (row, engine, workers), pairs in sorted(by_row.items(), key=lambda kv: (kv[0][2], kv[0][1], kv[0][0])):
    ratios = [b / a for a, b in pairs]
    geo = math.exp(sum(map(math.log, ratios)) / len(ratios))
    a = statistics.median(p[0] for p in pairs) / 1e6
    b = statistics.median(p[1] for p in pairs) / 1e6
    assert len(digests[(row, engine, workers)]) == 1, 'arms disagree on the basis'
    print(f'| {row} | {engine} | {workers} | {len(pairs)} | {a:.1f} | {b:.1f} | {statistics.median(ratios):.3f} '
          f'| {geo:.3f} | {min(ratios):.3f}–{max(ratios):.3f} |')
print(f'\nload average 1 min over the session: {min(loads):.1f}–{max(loads):.1f}')
