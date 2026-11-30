#!/usr/bin/env python3
"""#1321: the Z0 arms side by side, per development row, as markdown.

    table.py r-5.jsonl.gz long.jsonl.gz

Medians in seconds over uncontaminated complete attempts. The two grobx columns are the Zeebra
times a ratio of 1.00 corresponds to. Exact and probabilistic arms keep their own columns.
"""
import gzip
import json
import statistics
import sys
from collections import defaultdict

ARMS = (('zeebra-exact', 1), ('zeebra-prob', 1), ('zeebra-exact', 16), ('zeebra-prob', 16),
        ('grobx', 1), ('grobx-gated', 1))


def main(paths):
    times, seen, digests = defaultdict(list), defaultdict(int), defaultdict(set)
    for path in paths:
        for line in gzip.open(path, 'rt'):
            r = json.loads(line)
            key = (r['id'], r['arm'], r['workers'])
            seen[key] += 1
            if r['status'] == 'complete' and not r.get('contaminated'):
                times[key].append(r['call_ns'] / 1e9)
                digests[r['id']].add(r['basis_sha256'])
    print('| Row | Exact, 1 | Prob., 1 | Exact, 16 | Prob., 16 | grobx default | grobx gated | n '
          '| Exact ÷ default | Exact ÷ gated | Exact@16 ÷ default | Prob. ÷ exact @16 |')
    print('|---|' + '---:|' * 11)
    for rid in sorted({k[0] for k in seen}):
        m = [statistics.median(times[(rid, *a)]) if times.get((rid, *a)) else None for a in ARMS]
        e1, _, e16, p16, g, gated = m
        assert len(digests[rid]) <= 1, rid

        def ratio(a, b):
            return f'{a / b:.2f}' if a and b else '—'
        cells = [f'{x:.2f}' if x else 'stop' for x in m]
        print(f'| {rid} | ' + ' | '.join(cells) + f' | {seen[(rid, "grobx", 1)]} | {ratio(e1, g)} '
              f'| {ratio(e1, gated)} | {ratio(e16, g)} | {ratio(p16, e16)} |')


if __name__ == '__main__':
    main(sys.argv[1:])
