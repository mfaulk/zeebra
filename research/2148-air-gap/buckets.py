#!/usr/bin/env python3
"""Group `join.py --json` profiles into the mechanisms the candidates act on: buckets.py A.json ...

Each sample is in exactly one bucket, so a column sums to 100% of the call. A bucket is a phase,
or a phase and a symbol class within it.
"""
import json
import sys

# (bucket, phase, predicate on the class or symbol name); the first match wins.
RULES = [
    ('pair update: full-width lcm per older lead', 'pairs',
     lambda s: s.endswith('push_pairs_from_leads') or 'memmove' in s or 'memset' in s),
    ('pair update: criterion B over every pending pair', 'pairs', lambda s: True),
    ('chain and product criteria at selection', 'criteria', lambda s: True),
    ('selection (heap pops)', 'selection', lambda s: True),
    ('setup: generator term sort (cmp + moves)', 'setup',
     lambda s: s.startswith('comparison') or s.startswith('copy')),
    ('setup: other (initial pair updates, normalization)', 'setup', lambda s: True),
    ('extraction: row to hash-map polynomial', 'extraction', lambda s: True),
    ('basis insert: re-sort of the extracted row (cmp + moves)', 'update', lambda s: True),
    ('symbolic preprocessing', 'symbolic', lambda s: True),
    ('interreduction', 'interreduction', lambda s: True),
    ('construction', 'construction', lambda s: True),
    ('elimination', 'elimination', lambda s: True),
    ('other', 'other', lambda s: True),
]


def buckets(profile):
    out = {name: 0 for name, _, _ in RULES}
    for phase, counts in profile['phases'].items():
        for symbol, count in counts.items():
            for name, rule_phase, predicate in RULES:
                if phase == rule_phase and predicate(symbol):
                    out[name] += count
                    break
            else:
                raise SystemExit(f'unbucketed: {phase} {symbol}')
    return out


def main():
    profiles = [(path, json.load(open(path))) for path in sys.argv[1:]]
    columns = [(path, buckets(p), p['samples'], p['call_s']) for path, p in profiles]
    names = [path.rsplit('/', 1)[-1].split('.')[0] for path, *_ in columns]
    print('| Mechanism | ' + ' | '.join(names) + ' |')
    print('|---|' + '--:|' * len(names))
    for name, _, _ in RULES:
        cells = [f'{100 * b[name] / n:.1f}%' for _, b, n, _ in columns]
        print(f'| {name} | ' + ' | '.join(cells) + ' |')
    print('| call under perf (s) | ' + ' | '.join(f'{c:.2f}' for *_, c in columns) + ' |')


if __name__ == '__main__':
    main()
