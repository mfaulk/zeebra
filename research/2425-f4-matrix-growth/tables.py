#!/usr/bin/env python3
"""#2425: the per-degree counts of both engines (and msolve) against the dense Macaulay count and
the column, row and pair bounds of ePrint 2026/3150.

    tables.py counts.jsonl[.gz]            # the tables of docs/research/2425-f4-matrix-growth.md
    tables.py counts.jsonl[.gz] --exceedances   # every round where an engine is above a bound
    tables.py --self-test

A record is one cell of `counts.py`. Per degree `d` the conventional arm's figures are the matrix
of lcm degree `d` (one batch a degree on this corpus; where there are several, the largest, and the
degree profile's sums for rows and pivots), the signature arm's the rounds of signature degree `d`
(summed rows, largest column count), msolve's its round of degree `d`. Degree 2 is input
elimination, `N(m, 2)` columns in every engine, which the paper's bounds exclude (`d >= 3`).

The bounds are the ones `bounds.py` computes, in two families. A priori, from `m` alone, for a
regular sequence whose initial ideal is the almost-revlex staircase: `L_d` (Corollary 3.14; proved
for generic input in characteristic zero), `B_d` (Corollary 3.11), `|L_2(d)|` (Theorem 3.22) and
`|R_d|` (Theorem 3.23). From the cell's own initial ideal, for a strongly stable one: `V_d`
(Corollary 3.9) and `|A_d|` (Proposition 3.8). A bound is read against a cell only where its
hypothesis holds in that cell, and the hypothesis columns say how often it did.
"""
import argparse
from collections import defaultdict
from functools import lru_cache
import gzip
import json
from math import comb, isqrt
from pathlib import Path
import statistics
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import bounds  # noqa: E402

FIELDS = ('gf31', 'm31', 'goldilocks')


def load(path):
    opener = gzip.open if str(path).endswith('.gz') else open
    with opener(path, 'rt') as f:
        return [json.loads(line) for line in f if line.strip()]


@lru_cache(maxsize=None)
def model(m):
    return {r['degree']: r for r in bounds.model(m)}


# --- one record, by degree -----------------------------------------------------------------------

def f4_by_degree(record):
    """degree -> dict(columns, rows, nonzeros, pairs, batches, at, above, reducer_rows, pair_rows,
    pivots, zeros, new_elements, max_column_degree)."""
    arm = record.get('f4') or {}
    stats = arm.get('statistics') or {}
    out = {}
    for b in stats.get('batches', []):
        d = out.setdefault(b['degree'], dict(columns=0, rows=0, nonzeros=0, pairs=0, batches=0, at=0, above=0))
        d['batches'] += 1
        d['pairs'] += b['pairs']
        if b['columns'] > d['columns']:
            d['columns'], d['at'], d['above'] = b['columns'], b.get('columns_at_degree', 0), b.get('columns_above_degree', 0)
        d['rows'] = max(d['rows'], b['rows'])
        d['nonzeros'] = max(d['nonzeros'], b['nonzeros'])
    for p in stats.get('degrees', []):
        d = out.setdefault(p['degree'], dict(columns=0, rows=0, nonzeros=0, pairs=0, batches=0, at=0, above=0))
        d.update(reducer_rows=p['reducer_rows'], pair_rows=p['pair_rows'], pivots=p['new_pivots'],
                 zeros=p['zero_reductions'], new_elements=p['new_basis_elements'],
                 max_column_degree=p['max_column_degree'], pairs_reduced=p['pairs_reduced'])
    return out


def sig_by_degree(record):
    """degree -> dict(columns, rows, nonzeros, rounds, reducer_rows, selected, zeros)."""
    arm = record.get('sigf4') or {}
    stats = arm.get('statistics') or {}
    out = {}
    for b in stats.get('batches', []):
        d = out.setdefault(b['degree'], dict(columns=0, rows=0, nonzeros=0, rounds=0, reducer_rows=0, selected=0, zeros=0))
        d['rounds'] += 1
        d['columns'] = max(d['columns'], b['columns'])
        d['rows'] += b['rows']
        d['nonzeros'] = max(d['nonzeros'], b['nonzeros'])
        d['reducer_rows'] += b['reducer_rows']
        d['selected'] += b['selected']
        d['zeros'] += b['zero_rows']
    return out


def msolve_by_degree(record, arm_name='msolve'):
    arm = record.get(arm_name) or {}
    if arm.get('status') != 'complete':
        return {}
    out = {}
    first = arm.get('input')
    if first:
        out[2] = dict(columns=first['columns'], rows=first['rows'], new=first['new'], zeros=first['zero'])
    for r in arm.get('rounds', []):
        d = out.setdefault(r['degree'], dict(columns=0, rows=0, new=0, zeros=0))
        d['columns'] = max(d['columns'], r['columns'])
        d['rows'] += r['rows']
        d['new'] += r['new']
        d['zeros'] += r['zero']
    return out


def msolve_f4_by_degree(record):
    return msolve_by_degree(record, 'msolve_f4')


def measured_bounds(record):
    """degree -> the generator-dependent row of `bounds.measured` for the cell's initial ideal."""
    ideal = record.get('initial_ideal') or {}
    return {r['degree']: r for r in ideal.get('degrees', [])}


def regular(record):
    return bool((record.get('f4') or {}).get('regular_sequence'))


def almost_revlex(record):
    return bool((record.get('initial_ideal') or {}).get('almost_revlex'))


def strongly_stable(record):
    return bool((record.get('initial_ideal') or {}).get('strongly_stable'))


def generic(record):
    return regular(record) and almost_revlex(record)


# --- formatting ----------------------------------------------------------------------------------

def table(header, rows):
    out = ['| ' + ' | '.join(header) + ' |', '|' + '|'.join('---' for _ in header) + '|']
    out += ['| ' + ' | '.join(str(c) for c in r) + ' |' for r in rows]
    return '\n'.join(out)


def span(values):
    """`v` when every value is `v`, else `min–max`."""
    values = [v for v in values if v is not None]
    if not values:
        return '—'
    lo, hi = min(values), max(values)
    return f'{lo:,}' if lo == hi else f'{lo:,}–{hi:,}'


def fmt(v):
    return '—' if v is None else f'{v:,}'


# --- the tables ----------------------------------------------------------------------------------

def status_table(records):
    rows = []
    by = defaultdict(list)
    for r in records:
        by[(r['n'], r['field'])].append(r)
    for n in sorted({k[0] for k in by}):
        for field in FIELDS:
            cells = by.get((n, field), [])
            if not cells:
                continue
            f4 = sum((c.get('f4') or {}).get('status') == 'complete' for c in cells)
            sig = sum((c.get('sigf4') or {}).get('status') == 'complete' for c in cells)
            ms = sum((c.get('msolve') or {}).get('status') == 'complete' for c in cells)
            msf = sum((c.get('msolve_f4') or {}).get('status') == 'complete' for c in cells)
            agree = sum(c.get('bases_agree') is True for c in cells)
            disagree = sum(c.get('bases_agree') is False for c in cells)
            leads = sum(c.get('leads_agree') is True for c in cells)
            reg = sum(regular(c) for c in cells)
            ar = sum(almost_revlex(c) for c in cells)
            ss = sum(strongly_stable(c) for c in cells)
            odd = sorted(c['seed'] for c in cells if regular(c) and not almost_revlex(c))
            bad = sorted(c['seed'] for c in cells if not regular(c))
            rows.append([n, field, len(cells), f4, sig, ms if ms else 'no comparand', msf if msf else '—', agree, disagree, leads, reg, ar, ss,
                         ', '.join(map(str, bad)) or 'none', ', '.join(map(str, odd)) or 'none'])
    return table(['n', 'field', 'cells', 'F4', 'sigF4', 'msolve', 'msolve_f4', 'bases agree', 'disagree', 'leads agree',
                  'regular', 'almost-revlex', 'strongly stable', 'not regular (seeds)', 'regular, not almost-revlex (seeds)'], rows)


def degree_tables(records):
    """One table per n over the generic cells of all three fields: bounds and the three engines."""
    out = []
    by_n = defaultdict(list)
    for r in records:
        if generic(r):
            by_n[r['n']].append(r)
    for n in sorted(by_n):
        cells = by_n[n]
        mo = model(n)
        rows = []
        for d in range(2, n + 3):
            f4c = [f4_by_degree(c).get(d, {}).get('columns') for c in cells]
            f4r = [f4_by_degree(c).get(d, {}).get('rows') for c in cells]
            f4p = [f4_by_degree(c).get(d, {}).get('pivots') for c in cells]
            f4z = [f4_by_degree(c).get(d, {}).get('zeros') for c in cells]
            sgc = [sig_by_degree(c).get(d, {}).get('columns') for c in cells]
            sgr = [sig_by_degree(c).get(d, {}).get('rows') for c in cells]
            msc = [msolve_by_degree(c).get(d, {}).get('columns') for c in cells]
            mfc = [msolve_f4_by_degree(c).get(d, {}).get('columns') for c in cells]
            vd = [measured_bounds(c).get(d, {}).get('seed_bound') for c in cells]
            ad = [measured_bounds(c).get(d, {}).get('region') for c in cells]
            m = mo[d]
            rows.append([d, fmt(m['hilbert']), fmt(m['ambient']), fmt(m['lefschetz']), span(ad), span(vd), fmt(m['prefix']),
                         fmt(m['reachable']), span(f4c), span(f4r), span(f4p), span(f4z), span(sgc), span(sgr), span(mfc), span(msc)])
        out.append(f'**n = {n}**, {len(cells)} generic cells '
                   f'({", ".join(f"{sum(c["field"] == f for c in cells)} at {f}" for f in FIELDS)}).\n\n'
                   + table(['d', 'H_d', 'N(m,d)', 'L_d', '|A_d|', 'V_d', '|L_2(d)|', '|R_d|', 'F4 columns', 'F4 rows',
                            'F4 pivots', 'F4 zero', 'sigF4 columns', 'sigF4 rows', 'msolve F4 columns', 'msolve sig columns'], rows))
    return '\n\n'.join(out)


def peak(record, by_degree):
    per = by_degree(record)
    if not per:
        return None, None, None
    d, best = max(((d, v['columns']) for d, v in per.items()), key=lambda x: x[1])
    return best, d, max(v['rows'] for v in per.values())


def peak_table(records):
    rows = []
    by_n = defaultdict(list)
    for r in records:
        if generic(r):
            by_n[r['n']].append(r)
    for n in sorted(by_n):
        cells = by_n[n]
        mo = model(n)
        f4 = [peak(c, f4_by_degree) for c in cells]
        sg = [peak(c, sig_by_degree) for c in cells]
        ms = [peak(c, msolve_by_degree) for c in cells if msolve_by_degree(c)]
        mf = [peak(c, msolve_f4_by_degree) for c in cells if msolve_f4_by_degree(c)]
        w = max(p[0] for p in f4)
        rows.append([n, f'{2 ** n:,}', f'{comb(2 * n, n + 1):,}', f'{max(r["ambient"] for r in mo.values()):,}',
                     f'{max(r["reachable"] for r in mo.values()):,}', f'{max(r["prefix"] for r in mo.values()):,}',
                     f'{max(r["lefschetz"] for r in mo.values()):,}',
                     span([p[0] for p in f4]), span([p[1] for p in f4]), f'{w / 2 ** n:.3f}', span([p[2] for p in f4]),
                     span([p[0] for p in sg]), span([p[1] for p in sg]), span([p[2] for p in sg]),
                     span([p[0] for p in mf]), span([p[1] for p in mf]), span([p[0] for p in ms]), span([p[1] for p in ms])])
    return table(['n', '2^n', 'N(n, n+1)', 'max N(n,d), d ≤ n+2', 'max |R_d|', 'max |L_2(d)|', 'max L_d',
                  'F4 W', 'at d', 'W / 2^n', 'F4 max rows', 'sigF4 W', 'at d', 'sigF4 max rows', 'msolve F4 W', 'at d',
                  'msolve sig W', 'at d'], rows)


# Table 24 of the paper: msolve 0.11.0's homogeneous-learning matrices on ten quadrics in ten
# variables over F_17, seed 1701 (rows x columns by degree, degree 2 the input).
PAPER_TABLE_24 = {2: (10, 55), 3: (99, 219), 4: (410, 560), 5: (950, 1006), 6: (1484, 1289), 7: (1726, 1222),
                  8: (1552, 862), 9: (1129, 499), 10: (505, 200), 11: (135, 55), 12: (19, 10)}
PAPER_TABLE_24_MODEL = {2: (10, 55), 3: (100, 220), 4: (530, 680), 5: (1554, 1610), 6: (3030, 2835), 7: (4269, 3765),
                        8: (2300, 1610), 9: (1310, 680), 10: (525, 220), 11: (135, 55), 12: (19, 10)}


def table_24(records):
    """The paper's ten-variable trace beside the three engines' generic n = 10 cells."""
    cells = [r for r in records if r['n'] == 10 and generic(r)]
    if not cells:
        return 'no generic n = 10 cell'
    rows = []
    for d in range(2, 13):
        f4 = [f4_by_degree(c).get(d) for c in cells]
        sg = [sig_by_degree(c).get(d) for c in cells]
        ms = [msolve_by_degree(c).get(d) for c in cells if msolve_by_degree(c)]
        mf = [msolve_f4_by_degree(c).get(d) for c in cells if msolve_f4_by_degree(c)]
        pm, pr = PAPER_TABLE_24_MODEL[d], PAPER_TABLE_24[d]
        rows.append([d, f'{pm[0]:,} × {pm[1]:,}', f'{pr[0]:,} × {pr[1]:,}',
                     f'{span([v["rows"] for v in f4 if v])} × {span([v["columns"] for v in f4 if v])}',
                     f'{span([v["rows"] for v in mf if v])} × {span([v["columns"] for v in mf if v])}',
                     f'{span([v["rows"] for v in sg if v])} × {span([v["columns"] for v in sg if v])}',
                     f'{span([v["rows"] for v in ms if v])} × {span([v["columns"] for v in ms if v])}'])
    return table(['d', 'paper model (Table 24)', 'msolve 0.11.0, F_17 s1701 (Table 24)', 'F4, this corpus',
                  'msolve 0.12.0 `--signature-f4 0`', 'sigF4, this corpus', 'msolve 0.12.0 as shipped'], rows)


def work_table(records):
    """Per n, generic cells: what each engine reduced in all, as sums over its rounds. `area` is
    Σ rows × columns, the dense footprint the paper's cost model charges; nonzeros are the matrix
    as built. Pairs are what reached a matrix (F4) or targets selected (sigF4); zero are rows that
    reduced to zero."""
    rows = []
    by_n = defaultdict(list)
    for r in records:
        if generic(r):
            by_n[r['n']].append(r)
    for n in sorted(by_n):
        cells = by_n[n]
        f4 = [f4_by_degree(c) for c in cells]
        sg = [sig_by_degree(c) for c in cells]
        ms = [msolve_by_degree(c) for c in cells if msolve_by_degree(c)]
        mf = [msolve_f4_by_degree(c) for c in cells if msolve_f4_by_degree(c)]
        area = lambda per: sum(v['rows'] * v['columns'] for v in per.values())
        rows.append([n,
                     span([area(p) for p in f4]), span([sum(v['rows'] for v in p.values()) for p in f4]),
                     span([sum(v.get('pairs_reduced', 0) for v in p.values()) for p in f4]),
                     span([sum(v.get('zeros', 0) for v in p.values()) for p in f4]),
                     span([area(p) for p in sg]), span([sum(v['rows'] for v in p.values()) for p in sg]),
                     span([sum(v['selected'] for v in p.values()) for p in sg]),
                     span([sum(v['zeros'] for v in p.values()) for p in sg]),
                     span([area(p) for p in mf]), span([sum(v['zeros'] for v in p.values()) for p in mf]),
                     span([area(p) for p in ms]), span([sum(v['zeros'] for v in p.values()) for p in ms]),
                     f'{statistics.median([area(a) / area(b) for a, b in zip(f4, sg)]):.2f}'])
    return table(['n', 'F4 area', 'F4 rows', 'F4 pairs', 'F4 zero', 'sigF4 area', 'sigF4 rows', 'sigF4 targets', 'sigF4 zero',
                  'msolve F4 area', 'zero', 'msolve sig area', 'zero', 'F4 / sigF4 area'], rows)


def explicit_bounds_table(records):
    """Corollary 3.26 / Corollary 5.3 explicit constants, m >= 5: 2^m/32 <= W <= 256 m 2^m and
    2^m/(4 m^1.5) <= R <= 512 m^1.5 2^m, against the F4 arm's peaks."""
    rows = []
    by_n = defaultdict(list)
    for r in records:
        if generic(r):
            by_n[r['n']].append(r)
    for n in sorted(by_n):
        if n < 5:
            continue
        cells = by_n[n]
        f4 = [peak(c, f4_by_degree) for c in cells]
        sg = [peak(c, sig_by_degree) for c in cells]
        lo_w, hi_w = 2 ** n / 32, 256 * n * 2 ** n
        lo_r, hi_r = 2 ** n / (4 * n ** 1.5), 512 * n ** 1.5 * 2 ** n
        drop = max(r['drop'] for r in model(n).values())
        rows.append([n, f'{lo_w:,.1f}', span([p[0] for p in f4]), span([p[0] for p in sg]), f'{hi_w:,}',
                     f'{lo_r:,.1f}', span([p[2] for p in f4]), span([p[2] for p in sg]), f'{hi_r:,.0f}', drop])
    return table(['n', '2^n / 32', 'F4 W', 'sigF4 W', '256 n 2^n', '2^n / (4 n^1.5)', 'F4 R', 'sigF4 R', '512 n^1.5 2^n',
                  'max_d (H_{d-1} − H_d), forced pivots'], rows)


BOUND_HYPOTHESIS = {
    'L_d': ('lefschetz', regular), 'B_d': ('uniform', regular), '|L_2(d)|': ('prefix', generic),
    '|R_d|': ('reachable', generic), 'V_d': ('seed_bound', strongly_stable), '|A_d|': ('region', strongly_stable),
}


def bound_value(record, name, d):
    key, _ = BOUND_HYPOTHESIS[name]
    if name in ('V_d', '|A_d|'):
        return measured_bounds(record).get(d, {}).get(key)
    return model(record['n']).get(d, {}).get(key)


def exceedances(records):
    """Every (cell, engine, degree, bound) with columns above the bound where its hypothesis holds,
    plus the row and pair checks for the conventional arm."""
    found = []
    checks = defaultdict(lambda: [0, 0])  # (engine, bound) -> [rounds checked, rounds above]
    for r in records:
        arms = {'F4': f4_by_degree(r), 'sigF4': sig_by_degree(r), 'msolve F4': msolve_f4_by_degree(r),
                'msolve sig': msolve_by_degree(r)}
        for engine, per in arms.items():
            for d, v in per.items():
                if d < 3:
                    continue
                for name, (_, holds) in BOUND_HYPOTHESIS.items():
                    if not holds(r):
                        continue
                    b = bound_value(r, name, d)
                    if b is None:
                        continue
                    checks[(engine, name)][0] += 1
                    if v['columns'] > b:
                        checks[(engine, name)][1] += 1
                        found.append(dict(field=r['field'], name=r['name'], engine=engine, degree=d,
                                          what='columns', count=v['columns'], bound=name, value=b))
        # Rows and pairs, conventional arm, strongly stable cells: r_red <= V_d - h_seed (C.1),
        # p_d <= pair_bound (3.1), r_all <= 2 p_d + |A_d| - H_d (4.2).
        if strongly_stable(r):
            for d, v in arms['F4'].items():
                if d < 3 or 'reducer_rows' not in v:
                    continue
                mb = measured_bounds(r).get(d, {})
                if mb.get('seed_bound') is not None and mb.get('seed_standard') is not None:
                    cap = mb['seed_bound'] - mb['seed_standard']
                    checks[('F4', 'reducer rows ≤ V_d − h_seed')][0] += 1
                    if v['reducer_rows'] > cap:
                        checks[('F4', 'reducer rows ≤ V_d − h_seed')][1] += 1
                        found.append(dict(field=r['field'], name=r['name'], engine='F4', degree=d, what='reducer rows',
                                          count=v['reducer_rows'], bound='V_d − h_seed', value=cap))
                if mb.get('pair_bound') is not None:
                    checks[('F4', 'pairs ≤ Σ (maxvar − 1)')][0] += 1
                    if v.get('pairs_reduced', v['pairs']) > mb['pair_bound']:
                        checks[('F4', 'pairs ≤ Σ (maxvar − 1)')][1] += 1
                        found.append(dict(field=r['field'], name=r['name'], engine='F4', degree=d, what='pairs',
                                          count=v.get('pairs_reduced', v['pairs']), bound='Σ (maxvar − 1)', value=mb['pair_bound']))
                if mb.get('region') is not None and mb.get('hilbert') is not None:
                    cap = 2 * v.get('pairs_reduced', v['pairs']) + mb['region'] - mb['hilbert']
                    checks[('F4', 'rows ≤ 2 p_d + |A_d| − H_d')][0] += 1
                    if v['rows'] > cap:
                        checks[('F4', 'rows ≤ 2 p_d + |A_d| − H_d')][1] += 1
                        found.append(dict(field=r['field'], name=r['name'], engine='F4', degree=d, what='rows',
                                          count=v['rows'], bound='2 p_d + |A_d| − H_d', value=cap))
    return found, checks


def exceedance_table(records):
    found, checks = exceedances(records)
    rows = [[engine, name, checked, above] for (engine, name), (checked, above) in sorted(checks.items())]
    summary = table(['engine', 'bound', 'rounds checked (d ≥ 3, hypothesis holds)', 'rounds above'], rows)
    if not found:
        return summary + '\n\nNo round of any engine is above any bound whose hypothesis holds in its cell.'
    detail = table(['field', 'cell', 'engine', 'd', 'what', 'count', 'bound', 'value'],
                   [[f['field'], f['name'], f['engine'], f['degree'], f['what'], f'{f["count"]:,}', f['bound'], f'{f["value"]:,}'] for f in found])
    return summary + '\n\n' + detail


def characteristic_table(records):
    """Per n: do the generic cells' counts depend on the field? Columns, rows, pivots and zero
    reductions per degree pooled across the three fields; nonzeros per field."""
    rows = []
    by_n = defaultdict(lambda: defaultdict(list))
    for r in records:
        if generic(r):
            by_n[r['n']][r['field']].append(r)
    for n in sorted(by_n):
        fields = by_n[n]
        shape_sets = {f: set() for f in fields}
        nz = {f: [] for f in fields}
        sig_shape = {f: set() for f in fields}
        sig_nz = {f: [] for f in fields}
        for f, cells in fields.items():
            for c in cells:
                per = f4_by_degree(c)
                shape_sets[f].add(tuple((d, v['columns'], v['rows'], v.get('pivots'), v.get('zeros')) for d, v in sorted(per.items())))
                nz[f].append(sum(v['nonzeros'] for v in per.values()))
                sper = sig_by_degree(c)
                sig_shape[f].add(tuple((d, v['columns'], v['rows'], v['zeros']) for d, v in sorted(sper.items())))
                sig_nz[f].append(sum(v['nonzeros'] for v in sper.values()))
        all_shapes = set().union(*shape_sets.values())
        all_sig = set().union(*sig_shape.values())
        rows.append([n, ', '.join(f'{len(fields[f])}' for f in FIELDS if f in fields),
                     len(all_shapes), ', '.join(str(len(shape_sets[f])) for f in FIELDS if f in fields),
                     len(all_sig), ', '.join(str(len(sig_shape[f])) for f in FIELDS if f in fields),
                     ', '.join(f'{statistics.median(nz[f]):,.0f}' for f in FIELDS if f in fields),
                     ', '.join(f'{statistics.median(sig_nz[f]):,.0f}' for f in FIELDS if f in fields)])
    return table(['n', 'generic cells (gf31, m31, goldilocks)', 'distinct F4 (columns, rows, pivots, zero) profiles',
                  'per field', 'distinct sigF4 profiles', 'per field', 'F4 Σ nonzeros, median per field',
                  'sigF4 Σ nonzeros, median per field'], rows)


def nonzero_table(records):
    """Nonzeros of the largest conventional matrix per field, generic cells: the one count that
    carries the coefficients."""
    rows = []
    by = defaultdict(list)
    for r in records:
        if generic(r):
            by[(r['n'], r['field'])].append(r)
    for n in sorted({k[0] for k in by}):
        row = [n]
        for f in FIELDS:
            cells = by.get((n, f), [])
            if not cells:
                row += ['—', '—']
                continue
            peaks = []
            for c in cells:
                per = f4_by_degree(c)
                d, v = max(per.items(), key=lambda kv: kv[1]['columns'])
                peaks.append((v['nonzeros'], v['rows'] * v['columns']))
            dens = [a / b for a, b in peaks if b]
            row += [span([a for a, _ in peaks]), f'{min(dens):.3f}–{max(dens):.3f}' if min(dens) != max(dens) else f'{dens[0]:.3f}']
        rows.append(row)
    return table(['n', 'gf31 nonzeros', 'density', 'm31 nonzeros', 'density', 'goldilocks nonzeros', 'density'], rows)


def off_generic_table(records):
    """The cells whose initial ideal is not the almost-revlex staircase: what they are and how
    their conventional matrices compare with the generic ones of the same n."""
    rows = []
    generic_profile = {}
    for r in records:
        if generic(r):
            generic_profile.setdefault(r['n'], f4_by_degree(r))
    for r in sorted(records, key=lambda r: (r['n'], FIELDS.index(r['field']), r['seed'])):
        if almost_revlex(r):
            continue
        per = f4_by_degree(r)
        ref = generic_profile.get(r['n'], {})
        ideal = r.get('initial_ideal') or {}
        hil = (r.get('f4') or {}).get('hilbert')
        gens = ideal.get('generators')
        ref_gens = sum(x['generators'] for x in model(r['n']).values())
        diff = []
        for d in sorted(set(per) | set(ref)):
            a, b = per.get(d, {}).get('columns'), ref.get(d, {}).get('columns')
            if a != b:
                diff.append(f'd={d}: {fmt(a)} vs {fmt(b)}')
        degs = {x['degree']: x for x in ideal.get('degrees', [])}
        gen_by_degree = ', '.join(f'{d}:{x["generators"]}' for d, x in sorted(degs.items()) if x['generators'])
        ref_by_degree = ', '.join(f'{d}:{x["generators"]}' for d, x in sorted(model(r['n']).items()) if x['generators'])
        rows.append([r['field'], r['name'], 'yes' if regular(r) else 'no', fmt((r.get('f4') or {}).get('quotient_dimension')),
                     'yes' if strongly_stable(r) else 'no', f'{gens} vs {ref_gens}', gen_by_degree, ref_by_degree,
                     max(per) if per else '—', max(ref) if ref else '—', '; '.join(diff) or 'identical',
                     ' '.join(map(str, hil)) if hil else '—'])
    return table(['field', 'cell', 'regular', 'quotient', 'strongly stable', 'generators (cell vs generic)',
                  'generators by degree', 'generic by degree', 'last F4 degree', 'generic', 'F4 columns that differ',
                  'Hilbert function'], rows)


def render(records):
    parts = [
        '# #2425: per-degree counts against the Macaulay count and the 2026/3150 bounds',
        '',
        f'Generated by `tables.py` from {len(records)} cell records. A `v–w` entry is a min–max over the cells of the row.',
        '',
        '## Cells', '', status_table(records), '',
        '## Columns by degree, generic cells', '', degree_tables(records), '',
        '## Peak widths', '', peak_table(records), '',
        '## Work by engine', '', work_table(records), '',
        '## The paper\'s Table 24 beside this corpus at n = 10', '', table_24(records), '',
        '## Explicit constants (Corollaries 3.26 and 5.3)', '', explicit_bounds_table(records), '',
        '## Exceedances', '', exceedance_table(records), '',
        '## Characteristic', '', characteristic_table(records), '', nonzero_table(records), '',
        '## Cells off the almost-revlex staircase', '', off_generic_table(records), '',
    ]
    return '\n'.join(parts)


def self_test():
    # The paper's six-variable trace (Table 16): V_d and |A_d| from the almost-revlex staircase
    # equal the measured route when the staircase is the generic one.
    S, G = bounds.almost_revlex(6)
    leads = [g for d in G for g in G[d]]
    rows = {r['degree']: r for r in bounds.measured(6, leads)}
    assert rows[4]['seed_bound'] == 101 and rows[4]['region'] == 111, rows[4]
    assert rows[8]['seed_bound'] == 6 and rows[8]['region'] == 21, rows[8]
    assert bounds.is_strongly_stable(6, leads) and bounds.is_almost_revlex(6, leads)
    # A synthetic cell: one F4 batch at degree 4 with 200 columns is above V_4 = 101 and |A_4|.
    record = dict(field='gf31', name='t', n=6, seed=0,
                  f4=dict(status='complete', regular_sequence=True, statistics=dict(
                      batches=[dict(degree=4, pairs=3, rows=10, columns=200, nonzeros=50)],
                      degrees=[dict(degree=4, reducer_rows=5, pair_rows=5, new_pivots=3, zero_reductions=2,
                                    new_basis_elements=3, max_column_degree=4, pairs_reduced=3)])),
                  sigf4=dict(status='complete', statistics=dict(batches=[])),
                  msolve=dict(status='not run'),
                  initial_ideal=dict(almost_revlex=True, strongly_stable=True, generators=len(leads),
                                     degrees=list(rows.values())))
    found, checks = exceedances([record])
    names = {(f['engine'], f['bound']) for f in found}
    assert ('F4', 'V_d') in names and ('F4', '|A_d|') in names and ('F4', '|R_d|') in names, names
    assert checks[('F4', 'L_d')] == [1, 1], checks
    assert span([3, 3]) == '3' and span([1, 5]) == '1–5' and span([]) == '—'
    print('tables.py self-test ok')


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('records', nargs='?')
    p.add_argument('--exceedances', action='store_true')
    p.add_argument('--self-test', action='store_true')
    args = p.parse_args()
    if args.self_test:
        self_test()
        return
    records = load(args.records)
    if args.exceedances:
        found, checks = exceedances(records)
        for f in found:
            print(json.dumps(f))
        print(json.dumps({f'{e}/{b}': c for (e, b), c in sorted(checks.items())}), file=sys.stderr)
        return
    print(render(records))


if __name__ == '__main__':
    main()
