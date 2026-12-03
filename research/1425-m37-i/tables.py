#!/usr/bin/env python3
"""The ZF tables `m37_scoreboard.py` does not render (#1425): the per-row scoreboard in seconds, the
ranges the report quotes, and the msolve cells. Usage: python3 research/1425-m37-i/tables.py"""
import collections
import gzip
import json
import statistics
from pathlib import Path

HERE = Path(__file__).parent


def records(*names):
    for name in names:
        path = HERE / f'{name}.jsonl.gz'
        if path.exists():
            with gzip.open(path, 'rt') as handle:
                yield from map(json.loads, handle)


def medians(names, timed):
    """Median seconds per (row, arm, workers) over clean completed attempts, and the digests seen."""
    cells, digests, flagged, total = collections.defaultdict(list), collections.defaultdict(set), 0, 0
    for r in records(*names):
        total += 1
        flagged += bool(r.get('contaminated'))
        if r['status'] != 'complete':
            continue
        if r.get('basis_sha256'):
            digests[r['id']].add(r['basis_sha256'])
        if not r.get('contaminated'):
            cells[(r['id'], r['arm'], r['workers'])].append(r[timed] / 1e9)
    return {k: (statistics.median(v), len(v)) for k, v in cells.items()}, digests, flagged, total


def cell(value):
    return '—' if value is None else f'{value:.2f}'


def ratio(a, b):
    return None if a is None or b is None else a / b


def scoreboard():
    m, digests, flagged, total = medians(('r-5', 'r-3'), 'call_ns')
    print('### Scoreboard: untouched rows at ZF (median seconds of the call)\n')
    print(f'{flagged} of {total} attempts flagged contaminated and excluded. '
          f'Rows with more than one digest: {sorted(k for k, v in digests.items() if len(v) > 1) or "none"}.\n')
    print('| Row | Exact, 1 | Exact, 16 | grobx default | grobx gated | Exact ÷ default | Exact ÷ gated | '
          'Exact@16 ÷ gated | n |')
    print('|---|--:|--:|--:|--:|--:|--:|--:|--:|')
    spans = collections.defaultdict(list)
    for row in sorted({k[0] for k in m}, key=lambda s: (s.split('@')[1], s)):
        def t(arm, workers=1):
            return m.get((row, arm, workers), (None, 0))[0]
        z1, z16, d, g = t('zeebra-exact'), t('zeebra-exact', 16), t('grobx'), t('grobx-gated')
        n = min(v[1] for k, v in m.items() if k[0] == row)
        print(f'| `{row}` | {cell(z1)} | {cell(z16)} | {cell(d)} | {cell(g)} | {cell(ratio(z1, d))} | '
              f'{cell(ratio(z1, g))} | {cell(ratio(z16, g))} | {n} |')
        width = '31' if row.endswith('babybear') else '64'
        family = 'noon-9' if row.startswith('noon-9') else 'noon-10' if row.startswith('noon-10') else 'rest'
        for name, value in (('E', ratio(z1, g)), ('D', ratio(z1, d)), ('Q4b', ratio(z16, g)),
                            ('16 ÷ 1', ratio(z16, z1))):
            spans[(name + width, family)].append(value)
    print('\n### Ranges of the row medians\n')
    print('| Ratio | Rows but Noon | Noon-9 | Noon-10 |')
    print('|---|---|--:|--:|')
    for name in ('E31', 'E64', 'D31', 'D64', 'Q4b31', 'Q4b64', '16 ÷ 131', '16 ÷ 164'):
        rest = spans[(name, 'rest')]
        print(f"| {name} | {min(rest):.2f}–{max(rest):.2f} | {spans[(name, 'noon-9')][0]:.2f} | "
              f"{spans[(name, 'noon-10')][0]:.2f} |")


def msolve():
    m, digests, _, total = medians(('comparands',), 'process_wall_ns')
    if not total:
        return
    z, _, _, _ = medians(('r-5', 'r-3'), 'call_ns')
    print('\n### msolve on the untouched 31-bit rows (process wall, one attempt a cell)\n')
    print('| Row | w | Zeebra exact (s) | msolve exact (s) | msolve 2⁻⁴² (s) | msolve 2⁻⁴⁴ (s) | '
          'Zeebra ÷ msolve exact | ÷ 2⁻⁴⁴ |')
    print('|---|--:|--:|--:|--:|--:|--:|--:|')
    for row in sorted({k[0] for k in m}):
        for workers in (1, 16):
            def t(arm):
                return m.get((row, arm, workers), (None, 0))[0]
            zeebra = z.get((row, 'zeebra-exact', workers), (None, 0))[0]
            e, p42, p44 = t('msolve-exact'), t('msolve-prob-42'), t('msolve-prob-44')
            print(f'| `{row}` | {workers} | {cell(zeebra)} | {cell(e)} | {cell(p42)} | {cell(p44)} | '
                  f'{cell(ratio(zeebra, e))} | {cell(ratio(zeebra, p44))} |')


if __name__ == '__main__':
    scoreboard()
    msolve()
