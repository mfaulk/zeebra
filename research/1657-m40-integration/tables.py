#!/usr/bin/env python3
"""Tables for M40's integration read on the untouched BabyBear rows (#1657).

    tables.py extract JOB_DIR... records.jsonl.gz    one line per attempt, from the jobs' journals
    tables.py tables records.jsonl.gz [--flagged]    the tables in tables.md
    tables.py extract-stages JOB_DIR stage-records.jsonl.gz
    tables.py stages stage-records.jsonl.gz          the tables in stage-tables.md
    tables.py msolve msolve-records.jsonl.gz         the tables in msolve.md

`extract` takes the job directories first and the output path last and refuses an output inside a
job directory. Records and samples are #1573's (`../1573-m38-integration/tables.py`): a sample is
an attempt that completed and was not flagged, and a time is the in-process call. A one-worker
ratio against grobx is #1573's `row_ratio`. A Zeebra ÷ Zeebra ratio is paired over the repetitions
both arms hold clean, when there are three or more. A regime mean is the geometric mean within a
family, then across the regime's families. An X31 ratio is a ratio of medians at each side's
fastest count, each side resampled on its own; its regime interval resamples every row at once.
The stage tables are package A's (`../1651-m40-a/tables.py stages`), read on this package's stage
job. `msolve` reads `../1351-small-prime-panel/panel.py extract`'s records.
"""
import collections
import gzip
import importlib.util
import json
import math
import pathlib
import random
import statistics
import sys

HERE = pathlib.Path(__file__).resolve()
sys.path.insert(0, str(HERE.parents[2] / 'tools'))
import bench_stats  # noqa: E402


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


m38i = _load('m38_i_tables', HERE.parents[1] / '1573-m38-integration' / 'tables.py')

CONFIRM, GUARD = 'm40-i-confirm', 'm40-i-guard'
BABYBEAR = m38i.ROWS
Z0_SKIPS = ('eco-14', 'gen-chandrasekhar-h-14')
DEV = ('gen-chandrasekhar-h-11', 'gen-chandrasekhar-h-12', 'gen-chandrasekhar-h-13',
       'katsura-12', 'katsura-13', 'eco-12', 'eco-13', 'mq-full-11-s0', 'mq-full-12-s0',
       'noon-9', 'noon-10')
WORKERS, THREADS = (1, 4, 8, 16), (1, 4, 8)
SEED = 'm40-i'
# M39 §13.3 and §13.4 at `55320494`, as published: D31, E31 and X31.
M39 = {
    'eco-12': (2.053, 1.329, 2.26), 'eco-13': (2.253, 1.182, 2.62), 'eco-14': (1.798, 1.023, 2.71),
    'gen-chandrasekhar-h-11': (1.429, 1.410, 2.00), 'gen-chandrasekhar-h-12': (1.365, 1.379, 2.30),
    'gen-chandrasekhar-h-13': (1.252, 1.242, 2.34), 'gen-chandrasekhar-h-14': (1.022, 1.022, 2.15),
    'katsura-12': (1.401, 1.209, 2.28), 'katsura-13': (1.210, 1.058, 2.13),
    'mq-full-11-s0': (2.257, 1.501, 2.77), 'mq-full-12-s0': (2.720, 1.662, 3.00),
    'noon-10': (0.409, 0.327, 0.39), 'noon-9': (1.615, 1.616, 2.23)}
M39_REGIME = {'E31': (1.253, 1.151, 1.580, 0.727), 'D31': (1.257, 1.624, 2.478, 0.812),
              'X31': (2.19, 2.36, 2.88, None)}
show, span, ratio, best, geo, family = (m38i.show, m38i.span, m38i.ratio, m38i.best, m38i.geo,
                                        m38i.family)
GROBX_EXACT = {1: 'grobx-exact', 4: 'grobx-exact-t4', 8: 'grobx-exact-t8'}
GROBX_DEFAULT = {1: 'grobx', 4: 'grobx-t4', 8: 'grobx-t8'}
GUARD_GROBX = {1: 'grobx-exact-t1', 4: 'grobx-exact-t4', 8: 'grobx-exact-t8'}


def key(field, row):
    return f'{row}@{field}'


def load(path):
    records = [json.loads(line) for line in gzip.open(path, 'rt')]
    for r in records:
        r['row'] = key(r['field'], r['row'])
    return records


def interval(ci):
    return '–' if ci is None else f'{ci.lo:.3f}–{ci.hi:.3f}'


def paired(R, read, k, num, den, workers=1):
    """`num ÷ den` at one count over the repetitions both hold clean: `(interval, pairs)`."""
    a, b = (m38i.by_rep(R.of(read, k, arm, workers)) for arm in (num, den))
    common = sorted(set(a) & set(b))
    seed = f'{SEED}/{read}/{k}/{num}/{den}/{workers}'
    if len(common) >= 3:
        a, b = ({rep: side[rep] for rep in common} for side in (a, b))
        return bench_stats.paired_ratio(bench_stats.paired_ratios(a, b), seed=seed), len(common)
    if a and b:
        return bench_stats.independent_ratio(list(a.values()), list(b.values()), seed=seed), 0
    return None, 0


def regime_geo(R, rows, families, num, den, draws=bench_stats.DRAWS):
    rows = [row for row in rows if family(row) in families]
    rng = random.Random(f'{SEED}/{"+".join(rows)}/{num}/{den}')
    samplers = {}
    for row in rows:
        ci, draw = m38i.row_ratio(R, key('babybear', row), num, den, read=CONFIRM)
        if ci is None:
            return None
        samplers[row] = (ci.median, draw)

    def point(resample):
        by = collections.defaultdict(list)
        for row in rows:
            fixed, draw = samplers[row]
            by[family(row)].append(draw(rng) if resample else fixed)
        return geo([geo(v) for v in by.values()])

    boot = sorted(point(True) for _ in range(draws))
    return point(False), boot[int(0.025 * len(boot))], boot[int(0.975 * len(boot)) - 1]


def digests(R, out):
    by = collections.defaultdict(set)
    for k, rs in R.ok.items():
        by[k[1]].update(r['digest'] for r in rs)
    disagree = [f'{row}: {len(seen)}' for row, seen in sorted(by.items()) if len(seen) > 1]
    out.append('**Basis digests.** ' + (
        'Every completed attempt of every arm, in every job, returns one `reduced-basis-v1` '
        'digest per row.' if not disagree else 'Rows with more than one digest: '
        + ', '.join(disagree)) + '\n')


def rss(R, read, k, arm, workers=1):
    v = [r['call_peak_rss_bytes'] for r in R.of(read, k, arm, workers)
         if r.get('call_peak_rss_bytes')]
    return statistics.median(v) if v else None


def scoreboard(R, out):
    arms = ('zeebra-exact', 'grobx', 'grobx-exact')
    out.append('## 1. One worker: E31 and D31 on the untouched BabyBear rows\n')
    out.append('Median seconds over the clean repetitions (n, in the order Zeebra, grobx default, '
               'grobx exact), and Zeebra ÷ grobx with a 95% interval. *E31 at Z0* is the control '
               'arm over the same grobx arm. The M39 columns are its §13.3, at `55320494` against '
               'the same grobx.\n')
    out.append('| Row | n | F, 1 | grobx default | grobx exact | D31 | 95% | E31 | 95% | E31 at Z0 '
               '| M39 D31 | M39 E31 |')
    out.append('|---|---|--:|--:|--:|--:|---|--:|---|--:|--:|--:|')
    e_all, d_all, e_hi = {}, {}, {}
    for row in BABYBEAR:
        k = key('babybear', row)
        z, g, x = (R.seconds(CONFIRM, k, arm, 1) for arm in arms)
        n = '/'.join(str(len(R.of(CONFIRM, k, arm, 1))) for arm in arms)
        d, _ = m38i.row_ratio(R, k, 'zeebra-exact', 'grobx', read=CONFIRM)
        e, _ = m38i.row_ratio(R, k, 'zeebra-exact', 'grobx-exact', read=CONFIRM)
        e0, _ = m38i.row_ratio(R, k, 'zeebra-z0', 'grobx-exact', read=CONFIRM)
        if e is not None:
            e_all[row], e_hi[row] = e.median, e.hi
        if d is not None:
            d_all[row] = d.median
        out.append(f'| {k} | {n} | {show(z, 3)} | {show(g, 3)} | {show(x, 3)} | '
                   f'{show(d and d.median, 3)} | {interval(d)} | {show(e and e.median, 3)} | '
                   f'{interval(e)} | {show(e0 and e0.median, 3)} | {M39[row][0]:.3f} | '
                   f'{M39[row][1]:.3f} |')
    out.append('')
    for label, v in (('E31', e_all), ('D31', d_all)):
        aside = {r: x for r, x in v.items() if r != 'noon-10'}
        worst = sorted(aside, key=aside.get, reverse=True)[:4]
        out.append(f'- {label}, Noon-10 aside: {span(aside.values(), 3)}; highest '
                   + ', '.join(f'{r} {aside[r]:.3f}' for r in worst)
                   + f'; Noon-10 {show(v.get("noon-10"), 3)}.')
    over = sorted(r for r, x in e_all.items() if x > 1.10)
    out.append(f'- Rows above 1.10 on E31 (M36\'s row bound): {len(over)} of {len(e_all)}.')
    lower = sorted(r for r, x in e_all.items() if x < M39[r][1] - 0.005)
    higher = sorted(r for r, x in e_all.items() if x > M39[r][1] + 0.005)
    out.append(f'- E31 lower than M39 published on {len(lower)} of {len(e_all)} rows; higher on '
               f'{len(higher)}' + (f' ({", ".join(higher)}).' if higher else '.'))
    out.append('')
    out.append('## 2. One-worker regime means\n')
    out.append('| Score | Arms | ' + ' | '.join(name for name, _ in m38i.REGIMES) + ' |')
    out.append('|---|---|' + '---|' * len(m38i.REGIMES))
    for score, rows, num, den, text in (
            ('E31', BABYBEAR, 'zeebra-exact', 'grobx-exact', 'F, 1 ÷ grobx `exact_reduction`, 1'),
            ('E31, the 11 control rows', CONTROL, 'zeebra-exact', 'grobx-exact',
             'as E31, Eco-14 and Chandrasekhar-H 14 left out'),
            ('E31 at Z0, the 11 control rows', CONTROL, 'zeebra-z0', 'grobx-exact',
             'Z0, 1 ÷ grobx `exact_reduction`, 1'),
            ('D31', BABYBEAR, 'zeebra-exact', 'grobx', 'F, 1 ÷ grobx default, 1')):
        cells = []
        for name, families in m38i.REGIMES:
            g = regime_geo(R, rows, families, num, den)
            cells.append('–' if g is None else f'{g[0]:.3f} ({g[1]:.3f}–{g[2]:.3f})')
        out.append(f'| {score} | {text} | ' + ' | '.join(cells) + ' |')
        if score in M39_REGIME:
            out.append(f'| {score} at M39 | `55320494` | '
                       + ' | '.join(show(v, 3) for v in M39_REGIME[score]) + ' |')
    out.append('')


CONTROL = tuple(r for r in BABYBEAR if r not in Z0_SKIPS)


def control(R, out):
    out.append('## 3. F against Z0 on the untouched rows, at every count\n')
    out.append('`zeebra-z0` (`ddee8418`) over `zeebra-exact` (F), paired by repetition at each '
               'count; above 1, F is faster. Eco-14 and Chandrasekhar-H 14 have no Z0 arm. Peak '
               'RSS is the call\'s, F ÷ Z0, at 1 and 8 workers.\n')
    out.append('| Row | Z0 ÷ F @1 | 95% | @4 | @8 | 95% | @16 | pairs @1/4/8/16 | RSS F ÷ Z0 @1 '
               '| @8 |')
    out.append('|---|--:|---|--:|--:|---|--:|---|--:|--:|')
    by = {w: collections.defaultdict(list) for w in WORKERS}
    for row in CONTROL:
        k = key('babybear', row)
        cis = {w: paired(R, CONFIRM, k, 'zeebra-z0', 'zeebra-exact', w) for w in WORKERS}
        for w, (ci, _) in cis.items():
            if ci is not None:
                by[w][family(row)].append(ci.median)
        c = {w: cis[w][0] for w in WORKERS}
        out.append(f'| {k} | {show(c[1] and c[1].median, 3)} | {interval(c[1])} | '
                   f'{show(c[4] and c[4].median, 3)} | {show(c[8] and c[8].median, 3)} | '
                   f'{interval(c[8])} | {show(c[16] and c[16].median, 3)} | '
                   + '/'.join(str(cis[w][1]) for w in WORKERS) + ' | '
                   + ' | '.join(show(ratio(rss(R, CONFIRM, k, 'zeebra-exact', w),
                                           rss(R, CONFIRM, k, 'zeebra-z0', w)), 3)
                                for w in (1, 8)) + ' |')
    out.append('')
    for w in WORKERS:
        out.append(f'- Z0 ÷ F at {w}: by family '
                   + '; '.join(f'{f} {geo(v):.3f} (least {min(v):.3f})' for f, v in by[w].items())
                   + '.')
    out.append('')


def med(recs):
    return statistics.median(r['ns'] / 1e9 for r in recs) if recs else None


def best_ratio(num, den, seed):
    (ns, nc), (ds, dc) = (best((med(v), c) for c, v in side.items()) for side in (num, den))
    if ns is None or ds is None:
        return None, None, nc, dc
    a, b = ([r['ns'] / 1e9 for r in side] for side in (num[nc], den[dc]))
    ci = bench_stats.independent_ratio(a, b, seed=seed) if min(len(a), len(b)) >= 2 else None
    return ns / ds, ci, nc, dc


def grid(R, read, k, arm, counts):
    return {w: R.of(read, k, arm, w) for w in counts}


def grobx_grid(R, read, k, names):
    return {t: R.of(read, k, name, t) for t, name in names.items()}


def best_regime(t, rows, families, draws=bench_stats.DRAWS):
    """X31's regime mean with each row's two fastest cells resampled on their own."""
    rows = [r for r in rows if family(r) in families and r in t]
    if not rows:
        return None
    rng = random.Random(f'{SEED}/x31/{"+".join(rows)}')
    cells = {}
    for row in rows:
        z, x = t[row]
        _, _, zc, xc = best_ratio(z, x, 'pick')
        if zc is None or xc is None:
            return None
        cells[row] = ([r['ns'] / 1e9 for r in z[zc]], [r['ns'] / 1e9 for r in x[xc]])

    def point(resample):
        by = collections.defaultdict(list)
        for row, (a, b) in cells.items():
            if resample:
                a, b = rng.choices(a, k=len(a)), rng.choices(b, k=len(b))
            by[family(row)].append(statistics.median(a) / statistics.median(b))
        return geo([geo(v) for v in by.values()])

    boot = sorted(point(True) for _ in range(draws))
    return point(False), boot[int(0.025 * len(boot))], boot[int(0.975 * len(boot)) - 1]


def x31(R, out):
    out.append('## 4. X31: each engine at its fastest count\n')
    out.append('The same job. Median seconds over the clean repetitions; a cell with fewer clean '
               'repetitions than the job ran carries its n in brackets.\n')
    full = max(len(v) for k, v in R.ok.items() if k[0] == CONFIRM)

    def cell(recs):
        s = med(recs)
        return '–' if s is None else f'{s:.3f}' + ('' if len(recs) == full else f' [{len(recs)}]')

    out.append('| Row | F, 1 | 4 | 8 | 16 | Z0, 1 | 4 | 8 | 16 | grobx exact, 1 | 4 | 8 | '
               'grobx default, 1 | 4 | 8 |')
    out.append('|---|' + '--:|' * 14)
    tf, t0, td = {}, {}, {}
    for row in BABYBEAR:
        k = key('babybear', row)
        z = grid(R, CONFIRM, k, 'zeebra-exact', WORKERS)
        z0 = grid(R, CONFIRM, k, 'zeebra-z0', WORKERS)
        x = grobx_grid(R, CONFIRM, k, GROBX_EXACT)
        d = grobx_grid(R, CONFIRM, k, GROBX_DEFAULT)
        tf[row], td[row] = (z, x), (z, d)
        if row not in Z0_SKIPS:
            t0[row] = (z0, x)
        out.append(f'| {k} | ' + ' | '.join(cell(z[w]) for w in WORKERS) + ' | '
                   + ' | '.join(cell(z0[w]) for w in WORKERS) + ' | '
                   + ' | '.join(cell(x[n]) for n in THREADS) + ' | '
                   + ' | '.join(cell(d[n]) for n in THREADS) + ' |')
    out.append('')
    out.append('Zeebra at the fastest of 1, 4, 8 and 16 workers over grobx at the fastest of 1, 4 '
               'and 8 threads; the counts taken are in brackets, Zeebra\'s first. *One-worker gap* '
               'is the ratio of medians at one worker and one thread, and *scaling deficit* is X31 '
               'over it. *Workers pay* is F at 8 workers over F at 1 (the tier asks at most 1.02). '
               '*D31 best* is F at its fastest over grobx\'s default route at its fastest. *M39* '
               'is its §13.4 X31.\n')
    out.append('| Row | X31 at F | 95% | X31 at Z0 | One-worker gap | Scaling deficit | F@8 ÷ F@1 '
               '| Z0@8 ÷ Z0@1 | F best ÷ own 1 | grobx best ÷ own 1 | D31 best | M39 |')
    out.append('|---|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|')
    col, col0, pay = {}, {}, {}
    for row in BABYBEAR:
        z, x = tf[row]
        r, ci, zc, xc = best_ratio(z, x, f'{SEED}/x/{row}')
        r0, _, z0c, _ = best_ratio(*t0[row], f'{SEED}/x0/{row}') if row in t0 else (None,) * 4
        rd, _, _, dc = best_ratio(*td[row], f'{SEED}/d/{row}')
        one = ratio(med(z[1]), med(x[1]))
        col[row], col0[row] = r, r0
        pay[row] = ratio(med(z[8]), med(z[1]))
        p0 = ratio(med(t0[row][0][8]), med(t0[row][0][1])) if row in t0 else None
        out.append(f'| {key("babybear", row)} | {show(r)} ({zc}, {xc}) | {interval(ci)} | '
                   + (f'{show(r0)} ({z0c})' if r0 is not None else '–') + ' | '
                   f'{show(one)} | {show(ratio(r, one))} | {show(pay[row], 3)} | {show(p0, 3)} | '
                   f'{show(ratio(med(z[zc]) if zc else None, med(z[1])))} | '
                   f'{show(ratio(med(x[xc]) if xc else None, med(x[1])))} | '
                   f'{show(rd)} ({dc}) | {M39[row][2]:.2f} |')
    out.append('')
    v = {row: x for row, x in col.items() if x is not None}
    behind = [x for x in v.values() if x > 1]
    out.append(f'- X31 at F: behind on {len(behind)} of {len(v)} rows ({span(behind)}); ahead on '
               f'{len(v) - len(behind)} ({span([x for x in v.values() if x <= 1])}).')
    aside = {r: x for r, x in v.items() if not r.startswith('noon')}
    over = sorted(r for r, x in aside.items() if x > 2.00)
    out.append(f'- **X31 narrowed**, row clause (no row above 2.00, Noon aside): {len(over)} of '
               f'{len(aside)} above' + (f' ({", ".join(over)}).' if over else '.'))
    unpaid = sorted(r for r, x in pay.items() if x is not None and x > 1.02)
    out.append(f'- **Workers pay** (F at 8 at most 1.02× F at 1 on every row): {len(unpaid)} of '
               f'{len(pay)} rows above' + (f' ({", ".join(f"{r} {pay[r]:.3f}" for r in unpaid)}).'
                                           if unpaid else '.'))
    out.append('')
    out.append('**Regime means of X31**, a bootstrap over every row\'s two fastest cells at once:\n')
    out.append('| Arms | ' + ' | '.join(name for name, _ in m38i.REGIMES) + ' |')
    out.append('|---|' + '---|' * len(m38i.REGIMES))
    for label, t, rows in (('X31 at F, 13 rows', tf, BABYBEAR),
                           ('X31 at F, the 11 control rows', tf, CONTROL),
                           ('X31 at Z0, the 11 control rows', t0, CONTROL),
                           ('D31 at the fastest counts, F', td, BABYBEAR)):
        cells = []
        for _, families in m38i.REGIMES:
            g = best_regime(t, rows, families)
            cells.append('–' if g is None else f'{g[0]:.3f} ({g[1]:.3f}–{g[2]:.3f})')
        out.append(f'| {label} | ' + ' | '.join(cells) + ' |')
    out.append('| X31 at M39 | ' + ' | '.join(show(v) for v in M39_REGIME['X31']) + ' |')
    out.append('')


def guard(R, out):
    if not any(k[0] == GUARD for k in R.ok):
        return
    out.append('## 5. 2⁶⁴ − 59: the E64 guard, E64 and X64\n')
    out.append('One worker, paired by repetition; above 1 the denominator is faster. `F` is '
               '`zeebra-exact`; `off` is the same binary with `--no-parallel-symbolic '
               '--no-band-cascade --no-keep-cascade --no-interreduction-team`. The guard refuses a '
               'change that leaves a row slower than 1.02× of Z0, which is Z0 ÷ F below 0.980. '
               'E64 is F ÷ grobx `exact_reduction` at one thread.\n')
    out.append('| Row | pairs | Z0 (s) | F (s) | Z0 ÷ F | 95% | Z0 ÷ off | 95% | off ÷ F | 95% '
               '| RSS F ÷ Z0 | E64 | E64 at Z0 |')
    out.append('|---|--:|--:|--:|--:|---|--:|---|--:|---|--:|--:|--:|')
    seen, below, wholly, e64 = [], [], [], {}
    for row in DEV:
        k = key('w59', row)
        f, n = paired(R, GUARD, k, 'zeebra-z0', 'zeebra-exact')
        off, _ = paired(R, GUARD, k, 'zeebra-z0', 'zeebra-off')
        one, _ = paired(R, GUARD, k, 'zeebra-off', 'zeebra-exact')
        e, _ = m38i.row_ratio(R, k, 'zeebra-exact', 'grobx-exact-t1', read=GUARD)
        e0, _ = m38i.row_ratio(R, k, 'zeebra-z0', 'grobx-exact-t1', read=GUARD)
        if f is None:
            continue
        seen.append(f.median)
        if e is not None:
            e64[row] = e.median
        if f.median < 1 / 1.02:
            below.append(row)
        if f.hi < 1 / 1.02:
            wholly.append(row)
        out.append(f'| {k} | {n} | {show(R.seconds(GUARD, k, "zeebra-z0", 1), 3)} | '
                   f'{show(R.seconds(GUARD, k, "zeebra-exact", 1), 3)} | {f.median:.3f} | '
                   f'{interval(f)} | {show(off and off.median, 3)} | {interval(off)} | '
                   f'{show(one and one.median, 3)} | {interval(one)} | '
                   f'{show(ratio(rss(R, GUARD, k, "zeebra-exact"), rss(R, GUARD, k, "zeebra-z0")), 3)}'
                   f' | {show(e and e.median, 3)} | {show(e0 and e0.median, 3)} |')
    out.append('')
    out.append(f'- Z0 ÷ F: {span(seen, 3)}, geometric mean {show(geo(seen) if seen else None, 3)}.')
    out.append(f'- Rows with F slower than 1.02× of Z0 (median below 0.980): '
               f'{", ".join(below) or "none"}; interval wholly below 0.980: '
               f'{", ".join(wholly) or "none"}.')
    aside = {r: x for r, x in e64.items() if r != 'noon-10'}
    out.append(f'- E64, Noon-10 aside: {span(aside.values(), 3)}; Noon-10 '
               f'{show(e64.get("noon-10"), 3)}.')
    out.append('')
    full = max(len(v) for k, v in R.ok.items() if k[0] == GUARD)

    def cell(recs):
        s = med(recs)
        return '–' if s is None else f'{s:.3f}' + ('' if len(recs) == full else f' [{len(recs)}]')

    out.append('**X64**, the same job: F at 1, 4, 8 and 16 workers and grobx `exact_reduction` at '
               '1, 4 and 8 threads, each at its fastest.\n')
    out.append('| Row | F, 1 | 4 | 8 | 16 | grobx exact, 1 | 4 | 8 | X64 | 95% | F@8 ÷ F@1 |')
    out.append('|---|--:|--:|--:|--:|--:|--:|--:|--:|---|--:|')
    xs = {}
    for row in DEV:
        k = key('w59', row)
        z = grid(R, GUARD, k, 'zeebra-exact', WORKERS)
        x = grobx_grid(R, GUARD, k, GUARD_GROBX)
        r, ci, zc, xc = best_ratio(z, x, f'{SEED}/x64/{row}')
        xs[row] = r
        out.append(f'| {k} | ' + ' | '.join(cell(z[w]) for w in WORKERS) + ' | '
                   + ' | '.join(cell(x[n]) for n in THREADS)
                   + f' | {show(r)} ({zc}, {xc}) | {interval(ci)} | '
                   f'{show(ratio(med(z[8]), med(z[1])), 3)} |')
    v = [x for x in xs.values() if x is not None]
    behind = [x for x in v if x > 1]
    out.append('')
    out.append(f'- X64: behind on {len(behind)} of {len(v)} rows ({span(behind)}), ahead on '
               f'{len(v) - len(behind)} ({span([x for x in v if x <= 1])}).')
    out.append('')


def tables(path, flagged=False):
    records = load(path)
    R = m38i.Records(records, flagged)
    out = ['# M40 I: the untouched BabyBear rows and the 64-bit guard at F (#1657)\n',
           'Generated by `tables.py tables` from `records.jsonl.gz`'
           + (', **flagged attempts included**' if flagged else '') + '.\n']
    m38i.sessions(records, out)
    digests(R, out)
    if any(k[0] == CONFIRM for k in R.ok):
        scoreboard(R, out)
        control(R, out)
        x31(R, out)
    guard(R, out)
    print('\n'.join(out))


def msolve(path):
    records = [json.loads(line) for line in gzip.open(path, 'rt')]
    usable = [r for r in records if r['status'] == 'ok' and not r.get('contaminated')
              and r.get('digest') is not None]
    rows = list(dict.fromkeys(r['instance'] for r in records))
    arms = ('zeebra-adaptive', 'msolve-exact')
    out = ['# M40 I: msolve 0.11.0 against F, T1 at GF(65521) (#1657)\n',
           'Generated by `tables.py msolve` from `msolve-records.jsonl.gz` '
           '(`../1351-small-prime-panel/panel.py extract`). Reported, not scored.\n']
    flagged = sum(bool(r.get('contaminated')) for r in records)
    statuses = collections.Counter(r['status'] for r in records)
    out.append(f'{len(records)} attempts; {flagged} flagged; statuses: '
               + ', '.join(f'{k} {v}' for k, v in sorted(statuses.items())) + '.\n')
    answers = collections.defaultdict(set)
    for r in usable:
        answers[r['instance']].add(r['digest'])
    disagree = sorted(i for i, s in answers.items() if len(s) > 1)
    out.append('**Answers.** ' + ('Every usable answer of both arms has one `reduced-basis-v1` '
                                  'digest per row.' if not disagree else
                                  'Rows where answers differ (no ratio taken): ' + ', '.join(disagree))
               + '\n')
    cells = collections.defaultdict(list)
    for r in usable:
        cells[(r['instance'], r['arm'], r['workers'])].append(r)

    def m(inst, arm, w, stat):
        v = [r[stat] / 1e9 for r in cells.get((inst, arm, w), []) if r.get(stat) is not None]
        return (statistics.median(v), len(v)) if v else (None, 0)

    for stat, title in (('process_wall_ns', 'Process wall (the score statistic of #1351, '
                                             'one clock on both sides)'),
                        ('ns', 'Engine clock (`zeebra -v` total; msolve\'s F4 `overall(elapsed)`)')):
        out.append(f'## {title}\n')
        out.append('Median seconds, n in brackets where under the job\'s repetitions. Ratios are '
                   'Zeebra ÷ msolve, ratios of medians; below 1 Zeebra is faster.\n')
        out.append('| Row | Zeebra 1 | 4 | 8 | 16 | msolve 1 | 4 | 8 | 16 | @1 | best ÷ best | '
                   'counts |')
        out.append('|---|' + '--:|' * 10 + '---|')
        r1, rb = [], []
        for inst in rows:
            z = {w: m(inst, arms[0], w, stat) for w in WORKERS}
            s = {w: m(inst, arms[1], w, stat) for w in WORKERS}

            def c(x):
                return '–' if x[0] is None else f'{x[0]:.3f}' + ('' if x[1] >= 3 else f' [{x[1]}]')

            if inst in disagree:
                one = bb = None
                zc = sc = None
            else:
                one = ratio(z[1][0], s[1][0])
                zb, zc = best((z[w][0], w) for w in WORKERS)
                sb, sc = best((s[w][0], w) for w in WORKERS)
                bb = ratio(zb, sb)
            if one is not None:
                r1.append(one)
            if bb is not None:
                rb.append(bb)
            out.append(f'| {inst} | ' + ' | '.join(c(z[w]) for w in WORKERS) + ' | '
                       + ' | '.join(c(s[w]) for w in WORKERS)
                       + f' | {show(one)} | {show(bb)} | {zc}, {sc} |')
        out.append('')
        if r1:
            out.append(f'- One worker and one thread: {span(r1)}, geometric mean {geo(r1):.2f} '
                       f'over {len(r1)} rows.')
        if rb:
            out.append(f'- Each at its fastest count: {span(rb)}, geometric mean {geo(rb):.2f} '
                       f'over {len(rb)} rows.')
        out.append('')
    print('\n'.join(out))


def main():
    argv = sys.argv
    if len(argv) >= 4 and argv[1] == 'extract':
        m38i.extract(argv[2:-1], argv[-1])
    elif len(argv) >= 3 and argv[1] == 'tables':
        tables(argv[2], flagged='--flagged' in argv[3:])
    elif len(argv) == 4 and argv[1] == 'extract-stages':
        a40 = _load('m40_a_tables', HERE.parents[1] / '1651-m40-a' / 'tables.py')
        a40.extract_stages(argv[2], argv[3])
    elif len(argv) == 3 and argv[1] == 'stages':
        a40 = _load('m40_a_tables', HERE.parents[1] / '1651-m40-a' / 'tables.py')
        a40.stages(argv[2])
    elif len(argv) == 3 and argv[1] == 'msolve':
        msolve(argv[2])
    else:
        raise SystemExit(__doc__)


if __name__ == '__main__':
    main()
