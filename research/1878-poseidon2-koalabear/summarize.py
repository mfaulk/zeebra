#!/usr/bin/env python3
"""#1878's tables from the runner's JSON lines: per row, count and arm, the median basis clock
(`grevlex_ns` on the point task, the call on the gb task), the route and the digests.

    summarize.py RUNS.jsonl[.gz] ...
"""
import gzip
import json
import statistics
import sys
from collections import defaultdict


def lines(path):
    opener = gzip.open if path.endswith('.gz') else open
    with opener(path, 'rt') as f:
        for line in f:
            if line.strip():
                yield json.loads(line)


def basis_s(rec):
    r = rec.get('reply') or {}
    if r.get('status') != 'complete':
        return None
    if r.get('grevlex_ns') is not None:
        return r['grevlex_ns'] / 1e9
    for key in ('call_ns', 'solve_ns'):
        if r.get(key) is not None:
            return r[key] / 1e9
    return None


def main():
    cells = defaultdict(list)
    meta = defaultdict(set)
    digests = defaultdict(set)
    for path in sys.argv[1:]:
        for rec in lines(path):
            key = (rec['label'], rec['row'], rec['workers'], rec['arm'])
            cells[key].append(basis_s(rec))
            r = rec.get('reply') or {}
            meta[key].add(str(r.get('route')))
            if r.get('basis_sha256'):
                digests[(rec['label'], rec['row'])].add(r['basis_sha256'])
    by_row = defaultdict(dict)
    for (label, row, w, arm), values in cells.items():
        by_row[(label, row, w)][arm] = values
    arms_seen = sorted({k[3] for k in cells})
    print('| Set | Row | W | ' + ' | '.join(f'{a} (s)' for a in arms_seen) + ' | sig ÷ f4 | regret, shipped | regret, rule | reps |')
    print('|---|---|--:|' + '--:|' * len(arms_seen) + '--:|--:|--:|--:|')
    for (label, row, w) in sorted(by_row):
        arms = by_row[(label, row, w)]
        med = {}
        out = []
        for a in arms_seen:
            vals = arms.get(a)
            if not vals:
                out.append('')
                continue
            done = [v for v in vals if v is not None]
            if len(done) < len(vals):
                out.append(f'{statistics.median(done):.2f} ({len(vals) - len(done)} not completed)'
                           if done else 'not completed')
            else:
                out.append(f'{statistics.median(done):.2f}')
            if done:
                med[a] = statistics.median(done)
        ratio = f'{med["sig"] / med["f4"]:.2f}' if 'sig' in med and 'f4' in med else ''
        best = min(med[a] for a in ('sig', 'f4') if a in med) if ('sig' in med or 'f4' in med) else None
        regret = ' | '.join(f'{med[a] / best:.2f}' if best and a in med else '' for a in ('adaptive', 'rule'))
        reps = max(len(v) for v in arms.values())
        print(f'| {label} | {row} | {w} | ' + ' | '.join(out) + f' | {ratio} | {regret} | {reps} |')
    print()
    print('Routes by arm:')
    for key in sorted(meta):
        print(' ', key, sorted(meta[key]))
    print()
    for key, ds in sorted(digests.items()):
        print(f'digests {key}: {len(ds)}')


if __name__ == '__main__':
    main()
