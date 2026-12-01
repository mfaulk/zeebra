#!/usr/bin/env python3
"""#1328: the unscored comparand columns, as markdown, one table per guarantee class.

    comparands.py COMPARANDS.jsonl.gz --reference TIMED.jsonl.gz [TIMED.jsonl.gz ...]

Median seconds per arm and thread count. `—` is no completed attempt. A cell is marked `!` when
its basis digest differs from the reference arms' on the row. Reference columns are Zeebra's and
grobx's arms of the same class from the timed jobs.
"""
import argparse
import gzip
import json
import statistics
from collections import defaultdict

CLASSES = {
    'exact': [('zeebra-exact', 1), ('zeebra-exact', 16), ('grobx-gated', 1), ('msolve-exact', 1),
              ('msolve-exact', 16), ('groebner-jl-certified', 1), ('groebner-jl-certified', 16)],
    'probabilistic, no bound stated': [('grobx', 1), ('msolve-prob-42', 1), ('msolve-prob-42', 16),
                                       ('msolve-prob-44', 1), ('msolve-prob-44', 16),
                                       ('groebner-jl', 1), ('groebner-jl', 16)],
}


def read(paths):
    times, digests = defaultdict(list), defaultdict(set)
    for path in paths:
        for line in gzip.open(path, 'rt'):
            r = json.loads(line)
            if r['status'] == 'complete' and not r.get('contaminated'):
                seconds = (r['call_ns'] or r['process_wall_ns']) / 1e9
                times[(r['id'], r['arm'], r['workers'])].append(seconds)
                digests[(r['id'], r['arm'], r['workers'])].add(r['basis_sha256'])
    return times, digests


def main():
    p = argparse.ArgumentParser()
    p.add_argument('comparands')
    p.add_argument('--reference', nargs='+', required=True)
    a = p.parse_args()
    times, digests = read([a.comparands, *a.reference])
    reference = defaultdict(set)
    for (rid, arm, _), d in digests.items():
        if arm.startswith(('zeebra', 'grobx')):
            reference[rid] |= d
    rows = sorted({k[0] for k in read([a.comparands])[0]})
    for label, arms in CLASSES.items():
        arms = [x for x in arms if any((rid, *x) in times for rid in rows)]
        print(f'\n**{label.capitalize()}**\n')
        print('| Row | ' + ' | '.join(f'{arm}@{w}' for arm, w in arms) + ' |')
        print('|---|' + '---:|' * len(arms))
        for rid in rows:
            cells = []
            for arm, w in arms:
                v = times.get((rid, arm, w))
                wrong = v and reference[rid] and not digests[(rid, arm, w)] <= reference[rid]
                cells.append('—' if not v else f'{statistics.median(v):.2f}{"!" if wrong else ""}')
            print(f'| {rid} | ' + ' | '.join(cells) + ' |')


if __name__ == '__main__':
    main()
