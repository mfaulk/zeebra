#!/usr/bin/env python3
"""guard_arms.py RECORDS...: each candidate commit over the Z0 binary per guard cell, paired by job and repetition."""
import collections
import gzip
import json
import statistics
import sys

cells = collections.defaultdict(dict)
for path in sys.argv[1:]:
    for line in gzip.open(path, 'rt'):
        r = json.loads(line)
        if r['complete'] and not r['flagged']:
            arm = 'z0' if r['arm'] == 'z0' else r['commit'][:8]
            cells[(r['instance'], r['workers'])][(arm, r['job'], r['rep'])] = r['clock_ns']
arms = sorted({k[0] for v in cells.values() for k in v} - {'z0'})
for arm in arms:
    rows = []
    for (instance, workers), values in cells.items():
        ratios = [values[(arm, j, k)] / v for (a, j, k), v in values.items() if a == 'z0' and (arm, j, k) in values]
        if ratios:
            rows.append((statistics.median(ratios), instance, workers, ratios))
    rows.sort(reverse=True)
    allr = [x for r in rows for x in r[3]]
    print(f'{arm}: {len(rows)} cells, {len(allr)} pairs; cells over 1.02: {sum(r[0] > 1.02 for r in rows)}; '
          f'median of medians {statistics.median(r[0] for r in rows):.3f}; median of pairs {statistics.median(allr):.3f}')
    for median, instance, workers, ratios in rows[:4]:
        print(f'  {instance} w{workers} median={median:.3f} ' + ' '.join(f'{x:.3f}' for x in ratios))
