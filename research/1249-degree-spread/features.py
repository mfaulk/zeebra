#!/usr/bin/env python3
"""#1249: pre-solve features of `corpus-instance-v1` records, one JSON line per record.

    features.py CATALOG [--spread] [ID-substring ...]

`--spread` keeps only the rows today's dispatcher refuses by `DegreeSpread`: at least six variables
and nonlinear degrees more than one apart. The features are the ones `signature_route` reads
(`src/grobner/sigf4/dispatch.rs`), computed here so a row can be classified without a solve.
"""
import json
import sys
from collections import Counter
from math import comb


def features(record):
    equations = [e for e in record['equations'] if e]
    n = len(record['variables'])
    used, covered = [False] * n, [False] * n
    degrees, terms, inhomogeneous = [], 0, 0
    for e in equations:
        d = max(sum(t['exponents']) for t in e)
        inhomogeneous += any(sum(t['exponents']) < d for t in e)
        degrees.append(d)
        terms += len(e)
        for t in e:
            support = [i for i, x in enumerate(t['exponents']) if x]
            for i in support:
                used[i] = True
            if len(support) == 1 and t['exponents'][support[0]] == d:
                covered[support[0]] = True
    variables = sum(used)
    monomials = sum(comb(variables + d, d) for d in degrees)
    nonlinear = sorted(d for d in degrees if d > 1)
    return dict(
        id=record['id'], variables=variables, generators=len(equations),
        degrees=' '.join(f'{d}^{k}' for d, k in sorted(Counter(degrees).items())),
        distinct_nonlinear=len(set(nonlinear)), least_class=min(Counter(nonlinear).values(), default=0),
        spread=nonlinear[-1] - nonlinear[0] if nonlinear else 0,
        terms=terms, inhomogeneous=inhomogeneous, density=round(terms / monomials, 4) if monomials else 0.0,
        infinity_witness=any(u and not c for u, c in zip(used, covered)))


def main():
    args = sys.argv[1:]
    spread = '--spread' in args
    args = [a for a in args if a != '--spread']
    for record in json.load(open(args[0])):
        if args[1:] and not any(s in record['id'] for s in args[1:]):
            continue
        f = features(record)
        if spread and not (f['variables'] >= 6 and f['spread'] > 1):
            continue
        print(json.dumps(f))


if __name__ == '__main__':
    main()
