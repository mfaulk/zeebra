#!/usr/bin/env python3
"""Tables for #1188's Mac probe: summarize.py mac-probe.jsonl

Prints the per-row route table (median process wall of completed attempts, or the stop) and the
stage split of Zeebra's adaptive pipeline beside grobx's own stage split.
"""
import collections
import gzip
import json
import statistics
import sys

ARMS = ('direct-lex', 'adaptive', 'planned', 'grobx', 'grobx-f4lex')


def completed(rec):
    if rec['arm'].startswith('grobx'):
        return rec['rc'] == 0 and not rec.get('stopped')
    return rec.get('report', {}).get('status') == 'complete'


def stop(rec):
    if rec['rc'] is None:
        return 'cap'
    if rec['arm'].startswith('grobx'):
        return rec.get('stopped') or f"rc {rec['rc']}"
    error = rec.get('report', {}).get('error') or ''
    for name in ('TooManyNonzeros', 'QuotientDimensionExceeded', 'ConversionInfeasible'):
        if name in error:
            return name
    return error[:40] or f"rc {rec['rc']}"


def main():
    opener = gzip.open if sys.argv[1].endswith('.gz') else open
    with opener(sys.argv[1], 'rt') as f:
        recs = [json.loads(line) for line in f]
    by = collections.defaultdict(list)
    rows = []
    for r in recs:
        by[(r['row'], r['arm'])].append(r)
        if r['row'] not in rows:
            rows.append(r['row'])
    ms = lambda xs: statistics.median(xs) * 1e3  # noqa: E731

    print('| Row | D | ' + ' | '.join(ARMS) + ' | digests | planner |')
    print('|---|--:|' + '--:|' * len(ARMS) + '---|---|')
    for row in rows:
        cells, digests = [], set()
        for arm in ARMS:
            rs = by[(row, arm)]
            ok = [r for r in rs if completed(r)]
            cells.append(f'{ms([r["wall_s"] for r in ok]):,.0f} (n={len(ok)})' if ok else
                         f'stopped: {stop(rs[0])}')
            for r in ok:
                d = r.get('basis_m33') if arm.startswith('grobx') else r['report'].get('basis_m33')
                if d:
                    digests.add(d)
        reports = [r['report'] for r in by[(row, 'adaptive')] if r.get('report')]
        dim = reports[0].get('dimension') if reports else None
        planned = [r['report'] for r in by[(row, 'planned')] if r.get('report')]
        plan = ''
        if planned:
            p = planned[0]
            plan = f"{p.get('planned_outcome')}, {p.get('route') or stop(by[(row, 'planned')][0])}"
        print(f'| `{row}` | {dim} | ' + ' | '.join(cells) +
              f' | {len(digests)} | {plan} |')

    print()
    print('| Row | Zeebra F4 | quotient basis | operators | Wiedemann (seq+rec+cert) | classical walk '
          '| route | grobx grevlex | grobx FGLM | grobx lex |')
    print('|---|' + '--:|' * 5 + '---|' + '--:|' * 3)
    for row in rows:
        a = [r['report'] for r in by[(row, 'adaptive')] if completed(r)]
        g = [r for r in by[(row, 'grobx')] if completed(r)]
        if not a:
            continue
        med = lambda k: statistics.median([x.get(k) or 0 for x in a]) / 1e6  # noqa: E731
        wied = med('sequence_ns') + med('reconstruction_ns') + med('certificate_ns')
        gs = (lambda k: statistics.median([x['stages'][k] for x in g]) * 1e3) if g else None
        grobx = ' | '.join(f'{gs(k):,.1f}' for k in ('grevlex_s', 'fglm_s', 'lex_s')) if g else '— | — | —'
        route = f"{a[0].get('route')}" + (f" ({a[0]['fallback']})" if a[0].get('fallback') else '')
        print(f"| `{row}` | {med('f4_ns'):,.1f} | {med('quotient_basis_ns'):,.1f} | "
              f"{med('operator_ns'):,.1f} | {wied:,.1f} | {med('classical_walk_ns'):,.1f} | {route} | {grobx} |")


if __name__ == '__main__':
    main()
