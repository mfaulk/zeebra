#!/usr/bin/env python3
"""Tables for M39's confirmation read on the untouched BabyBear rows (#1610).

    tables.py extract JOB_DIR... records.jsonl.gz    one line per attempt, from the jobs' journals
    tables.py tables records.jsonl.gz [--flagged]    the tables in tables.md

Records and samples are #1573's (`research/1573-m38-integration/tables.py`): a sample is an
attempt that completed and was not flagged, and a time is the in-process call. A one-worker ratio
against grobx is #1573's `row_ratio`: the median of per-repetition ratios with a paired bootstrap
where both arms hold the same clean repetitions, a ratio of medians otherwise. A Zeebra ÷ Zeebra
ratio is paired over the repetitions both arms hold clean, when there are three or more. A regime
mean is the geometric mean within a family, then across the regime's families. An X31 ratio is a
ratio of medians at each side's fastest count, each side resampled on its own.
"""
import collections
import gzip
import json
import pathlib
import random
import statistics
import sys

HERE = pathlib.Path(__file__).resolve()
sys.path.insert(0, str(HERE.parents[2] / 'tools'))
sys.path.insert(0, str(HERE.parents[1] / '1573-m38-integration'))
import bench_stats  # noqa: E402
import tables as m38i  # noqa: E402

CONFIRM, GUARD = 'm39-i-confirm', 'm39-i-guard'
BABYBEAR = m38i.ROWS
Z0_SKIPS = ('eco-14', 'gen-chandrasekhar-h-14')
DEV = ('gen-chandrasekhar-h-11', 'gen-chandrasekhar-h-12', 'gen-chandrasekhar-h-13',
       'katsura-12', 'katsura-13', 'eco-12', 'eco-13', 'mq-full-11-s0', 'mq-full-12-s0',
       'noon-9', 'noon-10')
OPEN_M31 = ('mq-full-11-s0', 'mq-full-12-s0', 'noon-9')
WORKERS, THREADS = (1, 4, 8, 16), (1, 4, 8)
SEED = 'm39-i'
# M38 §13.3 and §13.4 at `a12af7bd`, as published: D31, E31, and exact ÷ grobx `exact_reduction`
# with each side at its fastest of the counts M38 read (Zeebra 1, 4, 8, 16; grobx 1, 8, 16).
M38 = {
    'eco-12': (2.91, 1.89, 2.40), 'eco-13': (3.70, 1.95, 3.30), 'eco-14': (3.56, 2.02, 3.46),
    'gen-chandrasekhar-h-11': (1.72, 1.72, 2.06), 'gen-chandrasekhar-h-12': (1.77, 1.78, 2.36),
    'gen-chandrasekhar-h-13': (1.68, 1.67, 2.40), 'gen-chandrasekhar-h-14': (1.43, 1.43, 2.25),
    'katsura-12': (2.18, 1.89, 2.35), 'katsura-13': (2.49, 2.16, 2.21),
    'mq-full-11-s0': (2.35, 1.51, 2.82), 'mq-full-12-s0': (2.71, 1.65, 3.09),
    'noon-10': (0.42, 0.34, 0.40), 'noon-9': (1.64, 1.66, 2.25)}
M38_REGIME = {'E31': (1.641, 1.987, 1.578, 0.751), 'D31': (1.644, 2.804, 2.521, 0.833)}
show, span, ratio, best, geo, family = (m38i.show, m38i.span, m38i.ratio, m38i.best, m38i.geo,
                                        m38i.family)


def key(field, row):
    return f'{row}@{field}'


def load(path):
    records = [json.loads(line) for line in gzip.open(path, 'rt')]
    for r in records:
        r['row'] = key(r['field'], r['row'])
    return records


def interval(ci):
    return '–' if ci is None else f'{ci.lo:.3f}–{ci.hi:.3f}'


def paired(R, read, k, num, den):
    """`num ÷ den` at one worker over the repetitions both hold clean: `(interval, pairs)`."""
    a, b = (m38i.by_rep(R.of(read, k, arm, 1)) for arm in (num, den))
    common = sorted(set(a) & set(b))
    seed = f'{SEED}/{read}/{k}/{num}/{den}'
    if len(common) >= 3:
        a, b = ({rep: side[rep] for rep in common} for side in (a, b))
        return bench_stats.paired_ratio(bench_stats.paired_ratios(a, b), seed=seed), len(common)
    if a and b:
        return bench_stats.independent_ratio(list(a.values()), list(b.values()), seed=seed), 0
    return None, 0


def regime_geo(R, families, num, den, draws=bench_stats.DRAWS):
    rows = [row for row in BABYBEAR if family(row) in families]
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


def rss(R, read, k, arm):
    v = [r['call_peak_rss_bytes'] for r in R.of(read, k, arm, 1) if r.get('call_peak_rss_bytes')]
    return statistics.median(v) if v else None


def scoreboard(R, out):
    arms = ('zeebra-exact', 'grobx', 'grobx-exact')
    out.append('## 1. One worker: E31 and D31 on the untouched BabyBear rows\n')
    out.append('Median seconds over the clean repetitions (n, in the order Zeebra, grobx default, '
               'grobx exact), and Zeebra ÷ grobx with a 95% interval. The M38 columns are its '
               '§13.3, at `a12af7bd` against the same grobx.\n')
    out.append('| Row | n | Exact, 1 | grobx default | grobx exact | D31 | 95% | E31 | 95% | '
               'M38 D31 | M38 E31 |')
    out.append('|---|---|--:|--:|--:|--:|---|--:|---|--:|--:|')
    e_all, d_all, e_hi = {}, {}, {}
    for row in BABYBEAR:
        k = key('babybear', row)
        z, g, x = (R.seconds(CONFIRM, k, arm, 1) for arm in arms)
        n = '/'.join(str(len(R.of(CONFIRM, k, arm, 1))) for arm in arms)
        d, _ = m38i.row_ratio(R, k, 'zeebra-exact', 'grobx', read=CONFIRM)
        e, _ = m38i.row_ratio(R, k, 'zeebra-exact', 'grobx-exact', read=CONFIRM)
        if e is not None:
            e_all[row], e_hi[row] = e.median, e.hi
        if d is not None:
            d_all[row] = d.median
        out.append(f'| {k} | {n} | {show(z, 3)} | {show(g, 3)} | {show(x, 3)} | '
                   f'{show(d and d.median, 3)} | {interval(d)} | {show(e and e.median, 3)} | '
                   f'{interval(e)} | {M38[row][0]:.2f} | {M38[row][1]:.2f} |')
    out.append('')
    for label, v in (('E31', e_all), ('D31', d_all)):
        aside = {r: x for r, x in v.items() if r != 'noon-10'}
        worst = sorted(aside, key=aside.get, reverse=True)[:4]
        out.append(f'- {label}, Noon-10 aside: {span(aside.values(), 3)}; highest '
                   + ', '.join(f'{r} {aside[r]:.3f}' for r in worst)
                   + f'; Noon-10 {show(v.get("noon-10"), 3)}.')
    scored = {r: x for r, x in e_all.items() if r != 'noon-9'}
    over = sorted(r for r, x in scored.items() if x > 1.50)
    out.append(f'- **E31 narrowed** (no row above 1.50, Noon-9 aside): {len(over)} of '
               f'{len(scored)} rows above 1.50' + (f' ({", ".join(over)}).' if over else '.'))
    line = sorted(r for r, x in scored.items() if x <= 1.50 < e_hi[r])
    out.append('- Rows at or under 1.50 whose interval reaches above it: '
               + (', '.join(line) if line else 'none') + '.')
    over = sorted(r for r, x in e_all.items() if x > 1.10)
    out.append(f'- Rows above 1.10 on E31 (M36\'s row bound): {len(over)} of {len(e_all)}.')
    lower = sorted(r for r, x in e_all.items() if x < M38[r][1] - 0.005)
    out.append(f'- E31 lower than M38 published on {len(lower)} of {len(e_all)} rows.')
    out.append('')
    out.append('## 2. Regime means\n')
    out.append('| Score | Arms | ' + ' | '.join(name for name, _ in m38i.REGIMES) + ' |')
    out.append('|---|---|' + '---|' * len(m38i.REGIMES))
    met = {}
    for score, num, den, text in (
            ('E31', 'zeebra-exact', 'grobx-exact', 'exact, 1 ÷ grobx `exact_reduction`, 1'),
            ('E31, the 11 control rows', 'zeebra-exact', 'grobx-exact', 'as E31, Eco-14 and '
             'Chandrasekhar-H 14 left out'),
            ('E31 at Z0, the 11 control rows', 'zeebra-z0', 'grobx-exact',
             'Z0, 1 ÷ grobx `exact_reduction`, 1'),
            ('D31', 'zeebra-exact', 'grobx', 'exact, 1 ÷ grobx default, 1')):
        cells = []
        for name, families in m38i.REGIMES:
            if 'control' in score:
                g = control_regime(R, families, num, den)
            else:
                g = regime_geo(R, families, num, den)
            cells.append('–' if g is None else f'{g[0]:.3f} ({g[1]:.3f}–{g[2]:.3f})')
            if score == 'E31' and g is not None:
                rows = [r for r in BABYBEAR if family(r) in families]
                met[name] = (g[0] <= 1.00 and g[2] <= 1.05
                             and all(e_all[r] <= 1.10 for r in rows))
        out.append(f'| {score} | {text} | ' + ' | '.join(cells) + ' |')
        if score in M38_REGIME:
            out.append(f'| {score} at M38 | `a12af7bd` | '
                       + ' | '.join(f'{v:.3f}' for v in M38_REGIME[score]) + ' |')
    out.append('')
    out.append('The two control-row lines carry the geometric mean of their rows\' bounds, not a '
               'bootstrap of the regime.\n')
    out.append('**E31 under M36\'s rule** (regime mean at most 1.00, upper bound at most 1.05, no '
               'row above 1.10): ' + '; '.join(f'{n} {"met" if ok else "missed"}'
                                               for n, ok in met.items()) + '.\n')


def control_regime(R, families, num, den):
    """A regime mean over the rows the control read, from each row's median and bounds."""
    by = collections.defaultdict(list)
    for row in BABYBEAR:
        if family(row) in families and row not in Z0_SKIPS:
            ci, _ = m38i.row_ratio(R, key('babybear', row), num, den, read=CONFIRM)
            if ci is None:
                return None
            by[family(row)].append((ci.median, ci.lo, ci.hi))
    if not by:
        return None
    return tuple(geo([geo([v[i] for v in vs]) for vs in by.values()]) for i in range(3))


def control(R, out):
    out.append('## 3. The band on the untouched rows: Z0 ÷ F\n')
    out.append('`zeebra-z0` (`6cf14a21`) over `zeebra-exact` (F), one worker, paired by '
               'repetition; above 1, F is faster. Eco-14 and Chandrasekhar-H 14 have no Z0 arm. '
               'Peak RSS is the call\'s, F ÷ Z0.\n')
    out.append('| Row | pairs | Z0 (s) | F (s) | Z0 ÷ F | 95% | E31 at F | E31 at Z0 | '
               'Peak RSS, F ÷ Z0 |')
    out.append('|---|--:|--:|--:|--:|---|--:|--:|--:|')
    by = collections.defaultdict(list)
    for row in BABYBEAR:
        if row in Z0_SKIPS:
            continue
        k = key('babybear', row)
        ci, n = paired(R, CONFIRM, k, 'zeebra-z0', 'zeebra-exact')
        if ci is None:
            continue
        e, _ = m38i.row_ratio(R, k, 'zeebra-exact', 'grobx-exact', read=CONFIRM)
        e0, _ = m38i.row_ratio(R, k, 'zeebra-z0', 'grobx-exact', read=CONFIRM)
        by[family(row)].append(ci.median)
        out.append(f'| {k} | {n} | {show(R.seconds(CONFIRM, k, "zeebra-z0", 1), 3)} | '
                   f'{show(R.seconds(CONFIRM, k, "zeebra-exact", 1), 3)} | {ci.median:.3f} | '
                   f'{interval(ci)} | {show(e and e.median, 3)} | {show(e0 and e0.median, 3)} | '
                   f'{show(ratio(rss(R, CONFIRM, k, "zeebra-exact"), rss(R, CONFIRM, k, "zeebra-z0")), 3)} |')
    out.append('')
    out.append('Family geometric means of Z0 ÷ F over the rows read: '
               + '; '.join(f'{f} {geo(v):.3f} ({len(v)} rows, least {min(v):.3f})'
                           for f, v in by.items()) + '.\n')


def med(recs):
    return statistics.median(r['ns'] / 1e9 for r in recs) if recs else None


def best_ratio(num, den, seed):
    (ns, nc), (ds, dc) = (best((med(v), c) for c, v in side.items()) for side in (num, den))
    if ns is None or ds is None:
        return None, None, nc, dc
    a, b = ([r['ns'] / 1e9 for r in side] for side in (num[nc], den[dc]))
    ci = bench_stats.independent_ratio(a, b, seed=seed) if min(len(a), len(b)) >= 2 else None
    return ns / ds, ci, nc, dc


def x31(R, out):
    out.append('## 4. X31: each engine at its fastest count\n')
    out.append('The same job. Median seconds over the clean repetitions; a cell with fewer clean '
               'repetitions than the job ran carries its n in brackets.\n')
    full = max(len(v) for k, v in R.ok.items() if k[0] == CONFIRM)

    def cell(recs):
        s = med(recs)
        return '–' if s is None else f'{s:.3f}' + ('' if len(recs) == full else f' [{len(recs)}]')

    out.append('| Row | Exact, 1 | 4 | 8 | 16 | grobx exact, 1 | 4 | 8 |')
    out.append('|---|--:|--:|--:|--:|--:|--:|--:|')
    t = {}
    for row in BABYBEAR:
        k = key('babybear', row)
        z = {w: R.of(CONFIRM, k, 'zeebra-exact', w) for w in WORKERS}
        x = {1: R.of(CONFIRM, k, 'grobx-exact', 1)}
        x.update({n: R.of(CONFIRM, k, f'grobx-exact-t{n}', n) for n in THREADS[1:]})
        t[row] = (z, x)
        out.append(f'| {k} | ' + ' | '.join(cell(z[w]) for w in WORKERS) + ' | '
                   + ' | '.join(cell(x[n]) for n in THREADS) + ' |')
    out.append('')
    out.append('Zeebra at the fastest of 1, 4, 8 and 16 workers over grobx `exact_reduction` at '
               'the fastest of 1, 4 and 8 threads; the counts taken are in brackets, Zeebra\'s '
               'first. *One-worker gap* is the ratio of medians at one worker and one thread, and '
               '*scaling deficit* is X31 over it. *M38* is its §13.4 "all counts read" column, '
               'which had grobx at 1, 8 and 16 threads and crossed two sessions.\n')
    out.append('| Row | X31 | 95% | One-worker gap | Scaling deficit | Exact@8 ÷ grobx@8 | '
               'Zeebra best ÷ own 1 | grobx best ÷ own 1 | M38 |')
    out.append('|---|--:|---|--:|--:|--:|--:|--:|--:|')
    col, by_family = {}, collections.defaultdict(list)
    for row in BABYBEAR:
        z, x = t[row]
        r, ci, zc, xc = best_ratio(z, x, f'{SEED}/x/{row}')
        one = ratio(med(z[1]), med(x[1]))
        col[row] = r
        if r is not None:
            by_family[family(row)].append(r)
        out.append(f'| {key("babybear", row)} | {show(r)} ({zc}, {xc}) | {interval(ci)} | '
                   f'{show(one)} | {show(ratio(r, one))} | {show(ratio(med(z[8]), med(x[8])))} | '
                   f'{show(ratio(med(z[zc]) if zc else None, med(z[1])))} | '
                   f'{show(ratio(med(x[xc]) if xc else None, med(x[1])))} | {M38[row][2]:.2f} |')
    v = {row: x for row, x in col.items() if x is not None}
    behind = [x for x in v.values() if x > 1]
    regimes = []
    for regime, families in m38i.REGIMES:
        fams = [geo(by_family[f]) for f in families if by_family.get(f)]
        regimes.append(f'{regime} {show(geo(fams) if fams else None)}')
    out.append('')
    out.append(f'- Behind on {len(behind)} of {len(v)} rows ({span(behind)}); ahead on '
               f'{len(v) - len(behind)} ({span([x for x in v.values() if x <= 1])}).')
    out.append(f'- Regime means: {"; ".join(regimes)}.')
    lower = sorted(r for r, x in v.items() if x < M38[r][2] - 0.005)
    out.append(f'- Lower than M38\'s column on {len(lower)} of {len(v)} rows.')
    out.append('')


def guard(R, out):
    if not any(k[0] == GUARD for k in R.ok):
        return
    out.append('## 5. The 64-bit guard and the open rows at 2³¹ − 1\n')
    out.append('One worker, paired by repetition; above 1 the denominator is faster. `F` is '
               '`zeebra-exact`, `off` is the same binary with `--no-band`. The guard refuses a '
               'change that leaves a row slower than 1.02× of Z0, which is Z0 ÷ F below 0.980.\n')
    for field, name, rows in (('w59', '2⁶⁴ − 59', DEV), ('m31', '2³¹ − 1', OPEN_M31)):
        out.append(f'### {name}\n')
        out.append('| Row | pairs | Z0 (s) | F (s) | Z0 ÷ F | 95% | Z0 ÷ off | 95% | off ÷ F | 95% '
                   '| Peak RSS, F ÷ Z0 |')
        out.append('|---|--:|--:|--:|--:|---|--:|---|--:|---|--:|')
        seen, below, wholly = [], [], []
        for row in rows:
            k = key(field, row)
            f, n = paired(R, GUARD, k, 'zeebra-z0', 'zeebra-exact')
            off, _ = paired(R, GUARD, k, 'zeebra-z0', 'zeebra-noband')
            one, _ = paired(R, GUARD, k, 'zeebra-noband', 'zeebra-exact')
            if f is None:
                continue
            seen.append(f.median)
            if f.median < 1 / 1.02:
                below.append(row)
            if f.hi < 1 / 1.02:
                wholly.append(row)
            out.append(f'| {k} | {n} | {show(R.seconds(GUARD, k, "zeebra-z0", 1), 3)} | '
                       f'{show(R.seconds(GUARD, k, "zeebra-exact", 1), 3)} | {f.median:.3f} | '
                       f'{interval(f)} | {show(off and off.median, 3)} | {interval(off)} | '
                       f'{show(one and one.median, 3)} | {interval(one)} | '
                       f'{show(ratio(rss(R, GUARD, k, "zeebra-exact"), rss(R, GUARD, k, "zeebra-z0")), 3)} |')
        out.append('')
        out.append(f'- Z0 ÷ F: {span(seen, 3)}, geometric mean {show(geo(seen) if seen else None, 3)}.')
        out.append(f'- Rows with F slower than 1.02× of Z0 (median below 0.980): '
                   f'{", ".join(below) or "none"}; interval wholly below 0.980: '
                   f'{", ".join(wholly) or "none"}.')
        out.append('')


def tables(path, flagged=False):
    records = load(path)
    R = m38i.Records(records, flagged)
    out = ['# M39 I: the untouched BabyBear rows at F (#1610)\n',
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


def main():
    if len(sys.argv) >= 4 and sys.argv[1] == 'extract':
        m38i.extract(sys.argv[2:-1], sys.argv[-1])
    elif len(sys.argv) >= 3 and sys.argv[1] == 'tables':
        tables(sys.argv[2], flagged='--flagged' in sys.argv[3:])
    else:
        raise SystemExit(__doc__)


if __name__ == '__main__':
    main()
