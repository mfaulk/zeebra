#!/usr/bin/env python3
"""Score candidate rules for #1858 on a set of cells: fit.py [--sets S,...] [--top K]

A candidate moves a cell to conventional F4 when its degree-two share is under `share`, its
generators per variable at least `ratio`, and it has at least `variables` variables (the call
size; 0 means any). Per candidate and worker count: the cells it moves, how many of those are
within 1.10 of the faster of `f4` and the signature route (the regret rule asks this of every
cell a rule fires on), the worst moved cell, and over every cell the count within 1.10 and the
geometric mean regret. Ranked by moved cells over 1.10 (fewest first), then by cells within 1.10.
"""
import argparse
import math
from fractions import Fraction as Q

import cells as C

SHARES = (Q(1, 2), Q(3, 5), Q(2, 3), Q(7, 10), Q(3, 4), Q(4, 5), Q(9, 10))
RATIOS = (Q(7, 6), Q(6, 5), Q(5, 4), Q(4, 3), Q(3, 2))
VARIABLES = (0, 13, 14, 16)
CURRENT = (Q(9, 10), Q(5, 4), 0)


def score(cells, candidate, workers):
    share, ratio, variables = candidate if candidate else (None, None, None)
    regrets, moved = [], []
    for c in cells:
        if c.workers != workers:
            continue
        on = candidate is not None and (c.share < share and c.ratio >= ratio
                                        and c.variables >= variables)
        r = c.regret(on)
        regrets.append(r)
        if on:
            moved.append((r, c.row))
    finite = [r for r in regrets if math.isfinite(r)]
    return {
        'moved': len(moved),
        'moved_bad': sum(r > 1.10 for r, _ in moved),
        'worst_moved': max(moved, default=(1.0, '-')),
        'within': sum(r <= 1.10 for r in regrets),
        'cells': len(regrets),
        'geomean': math.exp(sum(map(math.log, finite)) / len(finite)) if finite else 1.0,
        'unbounded': len(regrets) - len(finite),
    }


def label(candidate):
    if candidate is None:
        return 'off | | '
    s, r, v = candidate
    return f'{float(s):.2f} | {float(r):.2f} | {v or "any"}'


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--sets', default='fit,heldout,1999,band-fit')
    parser.add_argument('--top', type=int, default=15)
    parser.add_argument('--only', help='score one candidate, SHARE,RATIO,VARIABLES as fractions')
    args = parser.parse_args()
    sets = set(args.sets.split(','))
    cells = [c for c in C.load() if c.set in sets]
    if args.only:
        s, r, v = args.only.split(',')
        candidates = [None, CURRENT, (Q(s), Q(r), int(v))]
    else:
        candidates = [None, CURRENT] + [(s, r, v) for s in SHARES for r in RATIOS
                                        for v in VARIABLES]
    rows = []
    for cand in candidates:
        one, eight = score(cells, cand, 1), score(cells, cand, 8)
        rows.append((cand, one, eight))
    fixed, ranked = rows[:2], rows[2:]
    ranked.sort(key=lambda t: (t[1]['moved_bad'] + t[2]['moved_bad'],
                               -(t[1]['within'] + t[2]['within'])))
    print(f'Sets: {", ".join(sorted(sets))}. Moved: cells the candidate sends to conventional '
          'F4; bad: of those, over 1.10.\n')
    print('| Share < | m/n ≥ | Variables ≥ | W | Moved | Bad | Worst moved | Within 1.10 '
          '| Geomean | Unbounded |')
    print('|--:|--:|--:|--:|--:|--:|---|--:|--:|--:|')
    for cand, one, eight in fixed + ranked[:args.top]:
        for w, s in ((1, one), (8, eight)):
            worst = f'{s["worst_moved"][0]:.2f} `{s["worst_moved"][1]}`' if s['moved'] else ''
            print(f'| {label(cand)} | {w} | {s["moved"]} | {s["moved_bad"]} | {worst} | '
                  f'{s["within"]}/{s["cells"]} | {s["geomean"]:.2f} | {s["unbounded"]} |')


if __name__ == '__main__':
    main()
