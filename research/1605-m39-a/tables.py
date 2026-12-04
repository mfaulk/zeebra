#!/usr/bin/env python3
"""Tables for M39 package A: Z0's scores and X31's baseline (#1605, #1599).

    tables.py extract JOB_DIR... records.jsonl.gz    one line per attempt, from the jobs' journals
    tables.py tables records.jsonl.gz [--flagged]    the tables in tables.md

Records, samples and the one-worker ratios are #1573's (`research/1573-m38-integration/tables.py`):
a sample is an attempt that completed and was not flagged, a time is the in-process call, and a
ratio inside the one-worker job is the median of per-repetition ratios with a paired bootstrap. A
regime mean is the geometric mean within a family, then across the regime's families. Every ratio
of the counts job is a ratio of medians with each side resampled on its own.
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

FIELDS = (('m31', '2³¹ − 1', 'E31', 'D31'), ('w59', '2⁶⁴ − 59', 'E64', 'D64'))
ROWS = ('gen-chandrasekhar-h-11', 'gen-chandrasekhar-h-12', 'gen-chandrasekhar-h-13',
        'katsura-12', 'katsura-13', 'eco-12', 'eco-13', 'mq-full-11-s0', 'mq-full-12-s0',
        'noon-9', 'noon-10')
ONE, COUNTS = 'm39-a-one-worker', 'm39-a-counts'
WORKERS, THREADS = (1, 4, 8, 16), (1, 4, 8)
SEED = 'm39-a'
show, span, ratio, best, geo, family = (m38i.show, m38i.span, m38i.ratio, m38i.best, m38i.geo,
                                        m38i.family)


def key(field, row):
    return f'{row}@{field}'


def load(path):
    """The records with `row` made `<row>@<field>`, which is what #1573's `Records` keys on."""
    records = [json.loads(line) for line in gzip.open(path, 'rt')]
    for r in records:
        r['row'] = key(r['field'], r['row'])
    return records


def interval(ci):
    return '–' if ci is None else f'{ci.lo:.3f}–{ci.hi:.3f}'


def regime_geo(R, field, families, num, den, draws=bench_stats.DRAWS):
    rows = [row for row in ROWS if family(row) in families]
    rng = random.Random(f'{SEED}/{field}/{"+".join(rows)}/{num}/{den}')
    samplers = {}
    for row in rows:
        ci, draw = m38i.row_ratio(R, key(field, row), num, den, read=ONE)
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
    disagree = []
    for field, *_ in FIELDS:
        for row in ROWS:
            seen = {r['digest'] for k, rs in R.ok.items() if k[1] == key(field, row) for r in rs}
            if len(seen) > 1:
                disagree.append(f'{key(field, row)}: {len(seen)}')
    out.append('**Basis digests.** ' + (
        'Every completed attempt of every arm, in every job, returns one `reduced-basis-v1` '
        'digest per row.' if not disagree else 'Rows with more than one digest: '
        + ', '.join(disagree)) + '\n')


def one_worker(R, out):
    arms = ('zeebra-exact', 'grobx', 'grobx-exact')
    out.append('## 1. One worker: Z0 against grobx 0.202.1\n')
    out.append('Median seconds over the clean repetitions (n, in the order Zeebra, grobx default, '
               'grobx exact), and Zeebra ÷ grobx with a 95% interval. *At M38\'s Z0* is the same '
               'ratio with `zeebra-m38-z0` as the numerator.\n')
    scores = {}
    for field, name, exact, default in FIELDS:
        out.append(f'### {name}: {exact} and {default}\n')
        out.append(f'| Row | n | Zeebra exact, 1 | grobx default | grobx exact | {default} | 95% | '
                   f'{exact} | 95% | {exact} at M38\'s Z0 |')
        out.append('|---|---|--:|--:|--:|--:|---|--:|---|--:|')
        e_all, d_all = {}, {}
        for row in ROWS:
            k = key(field, row)
            z, g, x = (R.seconds(ONE, k, arm, 1) for arm in arms)
            n = '/'.join(str(len(R.of(ONE, k, arm, 1))) for arm in arms)
            d, _ = m38i.row_ratio(R, k, 'zeebra-exact', 'grobx', read=ONE)
            e, _ = m38i.row_ratio(R, k, 'zeebra-exact', 'grobx-exact', read=ONE)
            old, _ = m38i.row_ratio(R, k, 'zeebra-m38-z0', 'grobx-exact', read=ONE)
            if e is not None:
                e_all[row] = e.median
            if d is not None:
                d_all[row] = d.median
            out.append(f'| {k} | {n} | {show(z, 3)} | {show(g, 3)} | {show(x, 3)} | '
                       f'{show(d and d.median, 3)} | {interval(d)} | {show(e and e.median, 3)} | '
                       f'{interval(e)} | {show(old and old.median, 3)} |')
        out.append('')
        scores[field] = (e_all, d_all)
        for label, v in ((exact, e_all), (default, d_all)):
            aside = {r: x for r, x in v.items() if r != 'noon-10'}
            worst = max(aside, key=aside.get) if aside else None
            out.append(f'- {label}, Noon-10 aside: {span(aside.values())}, worst '
                       f'{worst} ({show(aside.get(worst))}); Noon-10 {show(v.get("noon-10"))}.')
        scored = {r: x for r, x in e_all.items() if r != 'noon-9'}
        over = sorted(r for r, x in scored.items() if x > 1.50)
        out.append(f'- Rows above 1.50 on {exact}, Noon-9 aside: {len(over)} of {len(scored)}'
                   + (f' ({", ".join(over)}).' if over else '.'))
        over = sorted(r for r, x in e_all.items() if x > 1.10)
        out.append(f'- Rows above 1.10 on {exact} (M36\'s row bound): {len(over)} of {len(e_all)}'
                   + (f' ({", ".join(over)}).' if over else '.'))
        out.append('')
    out.append('## 2. Regime means\n')
    out.append('| Score | Arms | ' + ' | '.join(name for name, _ in m38i.REGIMES) + ' |')
    out.append('|---|---|' + '---|' * len(m38i.REGIMES))
    for field, name, exact, default in FIELDS:
        for score, den, text in ((exact, 'grobx-exact', 'grobx `exact_reduction`, 1'),
                                 (default, 'grobx', 'grobx default, 1')):
            for num, tag in (('zeebra-exact', ''), ('zeebra-m38-z0', ', M38\'s Z0')):
                if tag and score != exact:
                    continue
                cells = []
                for _, families in m38i.REGIMES:
                    g = regime_geo(R, field, families, num, den)
                    cells.append('–' if g is None else f'{g[0]:.3f} ({g[1]:.3f}–{g[2]:.3f})')
                out.append(f'| {score}{tag} | exact, 1 ÷ {text}, at {name} | '
                           + ' | '.join(cells) + ' |')
    out.append('')


def control(R, out):
    out.append('## 3. Z0 ÷ M38\'s Z0\n')
    out.append('`zeebra-exact` (`6cf14a21`) over `zeebra-m38-z0` (`a70aa22a`, #1568\'s binary), '
               'one worker, paired by repetition.\n')
    out.append('| Row | n | Z0 (s) | M38\'s Z0 (s) | Z0 ÷ M38\'s Z0 | 95% |')
    out.append('|---|--:|--:|--:|--:|---|')
    for field, name, *_ in FIELDS:
        seen, above, below = [], [], []
        for row in ROWS:
            k = key(field, row)
            ci, _ = m38i.row_ratio(R, k, 'zeebra-exact', 'zeebra-m38-z0', read=ONE)
            if ci is None:
                continue
            seen.append(ci.median)
            if ci.lo > 1.01:
                above.append(row)
            if ci.hi < 0.99:
                below.append(row)
            out.append(f'| {k} | {len(R.of(ONE, k, "zeebra-m38-z0", 1))} | '
                       f'{show(R.seconds(ONE, k, "zeebra-exact", 1), 3)} | '
                       f'{show(R.seconds(ONE, k, "zeebra-m38-z0", 1), 3)} | {ci.median:.3f} | '
                       f'{interval(ci)} |')
        out.append(f'| **{name}** | | | | **{span(seen, 3)}**, geometric mean '
                   f'{show(geo(seen) if seen else None, 3)} | wholly above 1.01: '
                   f'{", ".join(above) or "none"}; wholly below 0.99: {", ".join(below) or "none"} |')
    out.append('')


def count_times(R, k):
    z = {w: R.of(COUNTS, k, 'zeebra-exact', w) for w in WORKERS}
    x = {n: R.of(COUNTS, k, f'grobx-exact-t{n}', n) for n in THREADS}
    g = {n: R.of(COUNTS, k, f'grobx-t{n}', n) for n in THREADS}
    return z, x, g


def med(recs):
    return statistics.median(r['ns'] / 1e9 for r in recs) if recs else None


def best_ratio(num, den, seed):
    """Fastest count of each side, their ratio of medians, and its interval."""
    (ns, nc), (ds, dc) = (best((med(v), c) for c, v in side.items()) for side in (num, den))
    if ns is None or ds is None:
        return None, None, nc, dc
    a, b = ([r['ns'] / 1e9 for r in side] for side in (num[nc], den[dc]))
    ci = bench_stats.independent_ratio(a, b, seed=seed) if min(len(a), len(b)) >= 2 else None
    return ns / ds, ci, nc, dc


def counts(R, out):
    if not any(k[0] == COUNTS for k in R.ok):
        return
    out.append('## 4. The counts grid (#1599): X31\'s baseline\n')
    out.append('One job. Median seconds over the clean repetitions; a cell with fewer clean '
               'repetitions than the job ran carries its n in brackets.\n')
    full = max(len(v) for k, v in R.ok.items() if k[0] == COUNTS)

    def cell(recs):
        s = med(recs)
        return '–' if s is None else f'{s:.3f}' + ('' if len(recs) == full else f' [{len(recs)}]')

    t = {}
    for field, name, exact, default in FIELDS:
        out.append(f'### {name}\n')
        out.append('| Row | Zeebra 1 | 4 | 8 | 16 | grobx exact 1 | 4 | 8 | grobx default 1 | 4 | 8 |')
        out.append('|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|')
        for row in ROWS:
            k = key(field, row)
            z, x, g = t[k] = count_times(R, k)
            out.append(f'| {k} | ' + ' | '.join(cell(z[w]) for w in WORKERS) + ' | '
                       + ' | '.join(cell(x[n]) for n in THREADS) + ' | '
                       + ' | '.join(cell(g[n]) for n in THREADS) + ' |')
        out.append('')
    for den_name, pick, label in (('exact', 1, 'X'), ('default', 2, 'default-route best against best')):
        out.append(f'### 4{"a" if pick == 1 else "b"}. Each engine at its fastest count: Zeebra ÷ '
                   f'grobx {den_name}\n')
        out.append('Zeebra at the fastest of 1, 4, 8 and 16 workers over grobx at the fastest of '
                   '1, 4 and 8 threads; the counts taken are in brackets. *One-worker gap* is the '
                   'ratio at one worker and one thread in this job, and *scaling deficit* is the '
                   'fastest-count ratio over it.\n')
        out.append('| Row | Zeebra ÷ grobx, fastest counts | 95% | One-worker gap | Scaling deficit '
                   '| Zeebra 8 ÷ grobx 8 | Zeebra best ÷ own 1 | grobx best ÷ own 1 |')
        out.append('|---|--:|---|--:|--:|--:|--:|--:|')
        for field, name, exact, default in FIELDS:
            col, by_family = {}, collections.defaultdict(list)
            for row in ROWS:
                k = key(field, row)
                z, den = t[k][0], t[k][pick]
                r, ci, zc, dc = best_ratio(z, den, f'{SEED}/x/{k}/{den_name}')
                one = ratio(med(z[1]), med(den[1]))
                col[row] = r
                if r is not None:
                    by_family[family(row)].append(r)
                out.append(f'| {k} | {show(r)} ({zc}, {dc}) | {interval(ci)} | {show(one)} | '
                           f'{show(ratio(r, one))} | {show(ratio(med(z[8]), med(den[8])))} | '
                           f'{show(ratio(med(z[zc]) if zc else None, med(z[1])))} | '
                           f'{show(ratio(med(den[dc]) if dc else None, med(den[1])))} |')
            v = {row: x for row, x in col.items() if x is not None}
            behind = [x for x in v.values() if x > 1]
            regimes = []
            for regime, families in m38i.REGIMES:
                fams = [geo(by_family[f]) for f in families if by_family.get(f)]
                regimes.append(f'{regime} {show(geo(fams) if fams else None)}')
            out.append(f'| **{name}** | behind on {len(behind)} of {len(v)} ({span(behind)}), '
                       f'ahead on {len(v) - len(behind)} '
                       f'({span([x for x in v.values() if x <= 1])}) | | | | | | |')
            out.append(f'| **{name}, regime means** | {"; ".join(regimes)} | | | | | | |')
        out.append('')
    out.append('### 4c. What a count buys each engine\n')
    out.append('An arm\'s median at a count over its own median at one, inside this job.\n')
    out.append('| Row | Zeebra 4 ÷ 1 | 8 ÷ 1 | 16 ÷ 1 | grobx exact 4 ÷ 1 | 8 ÷ 1 | grobx default 4 ÷ 1 | 8 ÷ 1 |')
    out.append('|---|--:|--:|--:|--:|--:|--:|--:|')
    for field, *_ in FIELDS:
        for row in ROWS:
            k = key(field, row)
            z, x, g = t[k]
            out.append(f'| {k} | ' + ' | '.join(show(ratio(med(z[w]), med(z[1]))) for w in WORKERS[1:])
                       + ' | ' + ' | '.join(show(ratio(med(x[n]), med(x[1]))) for n in THREADS[1:])
                       + ' | ' + ' | '.join(show(ratio(med(g[n]), med(g[1]))) for n in THREADS[1:])
                       + ' |')
    out.append('')
    out.append('### 4d. The one-worker cells of the two jobs\n')
    out.append('The counts job\'s one-worker median over the one-worker job\'s, same binary and '
               'request: what moving between two jobs of one session does to a time.\n')
    out.append('| Row | Zeebra | grobx exact | grobx default |')
    out.append('|---|--:|--:|--:|')
    cols = collections.defaultdict(list)
    for field, *_ in FIELDS:
        for row in ROWS:
            k = key(field, row)
            z, x, g = t[k]
            cells = (ratio(med(z[1]), R.seconds(ONE, k, 'zeebra-exact', 1)),
                     ratio(med(x[1]), R.seconds(ONE, k, 'grobx-exact', 1)),
                     ratio(med(g[1]), R.seconds(ONE, k, 'grobx', 1)))
            for i, c in enumerate(cells):
                cols[i].append(c)
            out.append(f'| {k} | ' + ' | '.join(show(c, 3) for c in cells) + ' |')
    out.append('| **range** | ' + ' | '.join(span(cols[i], 3) for i in range(3)) + ' |')
    out.append('')


def tables(path, flagged=False):
    records = load(path)
    R = m38i.Records(records, flagged)
    out = ['# M39 A: Z0\'s scores and X31\'s baseline (#1605, #1599)\n',
           'Generated by `tables.py tables` from `records.jsonl.gz`'
           + (', **flagged attempts included**' if flagged else '') + '.\n']
    m38i.sessions(records, out)
    digests(R, out)
    if any(k[0] == ONE for k in R.ok):
        one_worker(R, out)
        control(R, out)
    counts(R, out)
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
