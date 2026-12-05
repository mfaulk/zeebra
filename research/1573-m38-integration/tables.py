#!/usr/bin/env python3
"""Tables for M38's confirmation read on the untouched BabyBear rows (#1573).

    tables.py extract JOB_DIR... records.jsonl.gz    one line per attempt, from the jobs' journals
    tables.py tables records.jsonl.gz                the tables in tables.md

A sample is an attempt that completed and was not flagged contaminated. A time is the in-process
call: `call_ns` for Zeebra, `solve_ns` for grobx. Inside the one-worker job a row's ratio is the
median of per-repetition ratios with a paired bootstrap where both arms hold the same clean
repetitions, and a ratio of medians with each side resampled otherwise
(`research/m36-scoreboard/scoreboard.py`'s rule, as #1568 applied it). A regime mean is the
geometric mean within a family, then across the regime's families. Every multicore ratio is a
ratio of medians, and one that reads a one-thread time crosses the two jobs.
"""
import collections
import gzip
import json
import math
import os
import pathlib
import random
import statistics
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / 'tools'))
import bench_stats  # noqa: E402

FIELD = 'babybear'
ROWS = ('eco-12', 'eco-13', 'eco-14', 'gen-chandrasekhar-h-11', 'gen-chandrasekhar-h-12',
        'gen-chandrasekhar-h-13', 'gen-chandrasekhar-h-14', 'katsura-12', 'katsura-13',
        'mq-full-11-s0', 'mq-full-12-s0', 'noon-10', 'noon-9')
FAMILY = {'gen-chandrasekhar-h': 'Chandrasekhar-H', 'katsura': 'Katsura', 'eco': 'Eco',
          'mq-full': 'MQ', 'noon': 'Noon'}
REGIMES = (('R1 Chandrasekhar-H', ('Chandrasekhar-H',)), ('R2 Katsura, Eco', ('Katsura', 'Eco')),
           ('R3 dense MQ', ('MQ',)), ('R4 Noon', ('Noon',)))
SEED = 'm38-i'
# M37 §13.3 at `66549b26` against grobx 0.155.1, as published: median seconds of Zeebra exact at 1
# and 16 workers, grobx's default and its gated build at one thread; then exact ÷ default,
# exact ÷ gated and exact@16 ÷ gated.
M37 = {
    'eco-12': (0.99, 0.90, 0.35, 0.52, 2.82, 1.89, 1.72),
    'eco-13': (6.11, 4.63, 1.71, 3.16, 3.58, 1.93, 1.46),
    'eco-14': (48.76, 31.66, 15.35, 25.75, 3.18, 1.89, 1.23),
    'gen-chandrasekhar-h-11': (0.70, 0.59, 0.38, 0.38, 1.83, 1.83, 1.52),
    'gen-chandrasekhar-h-12': (3.15, 2.18, 1.81, 1.82, 1.74, 1.73, 1.20),
    'gen-chandrasekhar-h-13': (15.61, 9.43, 9.97, 10.05, 1.57, 1.55, 0.94),
    'gen-chandrasekhar-h-14': (81.59, 45.84, 62.04, 63.03, 1.32, 1.29, 0.73),
    'katsura-12': (1.49, 0.73, 0.71, 0.82, 2.11, 1.82, 0.89),
    'katsura-13': (11.77, 3.37, 4.86, 5.69, 2.42, 2.07, 0.59),
    'mq-full-11-s0': (0.95, 0.63, 0.40, 0.61, 2.39, 1.55, 1.03),
    'mq-full-12-s0': (6.35, 2.70, 2.37, 3.96, 2.68, 1.60, 0.68),
    'noon-10': (7.71, 7.56, 16.12, 20.26, 0.48, 0.38, 0.37),
    'noon-9': (0.94, 1.00, 0.55, 0.56, 1.71, 1.70, 1.80)}
# M37's regime means for E31 and D31 (its score.md).
M37_REGIME = {'E31': (1.592, 1.921, 1.577, 0.803), 'D31': (1.604, 2.681, 2.531, 0.906)}


def family(row):
    return next(v for k, v in FAMILY.items() if row.startswith(k))


def extract(jobs, out):
    # Checked before `out` is opened: with one path the caller's job would be the output, and a
    # journal named as `out` is truncated (#1630's first off-arm read lost its record this way).
    jobs = [job.rstrip('/') for job in jobs]
    if not jobs:
        sys.exit('extract: give at least one job directory, then the output path')
    for job in jobs:
        if not os.path.isfile(f'{job}/manifest.json'):
            sys.exit(f'extract: {job} is not a job directory (no manifest.json)')
    if os.path.exists(out) and any(os.path.commonpath([os.path.realpath(job), os.path.realpath(out)])
                                   == os.path.realpath(job) for job in jobs):
        sys.exit(f'extract: output {out} is inside a job directory')
    with gzip.open(out, 'wt') as sink:
        for job in jobs:
            extract_job(job.rstrip('/'), sink)


def extract_job(job, sink):
    rows = [json.loads(line) for line in open(f'{job}/journal/journal.jsonl')]
    name = pathlib.Path(job).name
    label = json.load(open(f'{job}/manifest.json'))['context']['job']
    flagged, void = {}, None
    for r in rows:
        if r['kind'] == 'stop':
            verdict = r['values'].get('contamination', {})
            flagged.update(verdict.get('flagged', {}))
            void = verdict.get('void', void)
    verdict = {r['exit_digest']: (r['details']['attempt_id'], r['status'])
               for r in rows if r['kind'] == 'verdict'}
    for e in (r for r in rows if r['kind'] == 'exit'):
        c = e['cell']
        attempt, status = verdict.get(e['digest'], (None, None))
        field, row = c['instance'].split('/')
        record = dict(job=name, read=label, session_void=void, field=field, row=row, arm=c['arm'],
                      workers=c['workers'], rep=c['rep'], attempt=attempt, harness=status,
                      flagged=attempt in flagged,
                      flags=[' '.join(w for w in reason.split() if not w[0].isdigit())
                             for reason in flagged.get(attempt, [])],
                      khz=(e['metadata'].get('perf') or {}).get('effective_khz'))
        try:
            text = gzip.open(f"{job}/journal/blobs/{e['stdout']}.gz", 'rt').read().strip()
            rec = json.loads(text.splitlines()[-1])
        except (OSError, ValueError, IndexError):
            rec = {}
        if c['arm'].startswith('grobx'):
            done = rec.get('basis_reduced_v1') is not None and not rec.get('stopped')
            record.update(ns=rec.get('solve_ns'), digest=rec.get('basis_reduced_v1'), complete=done,
                          version=rec.get('version'), threads=rec.get('threads'),
                          exact_reduction=rec.get('exact_reduction'))
        else:
            record.update(ns=rec.get('call_ns'), digest=rec.get('basis_sha256'),
                          complete=rec.get('status') == 'complete', route=rec.get('route'))
        record['call_peak_rss_bytes'] = rec.get('call_peak_rss_bytes')
        sink.write(json.dumps(record, sort_keys=True) + '\n')


class Records:
    def __init__(self, records, flagged=False):
        self.all = records
        self.ok = collections.defaultdict(list)
        for r in records:
            if (flagged or not r['flagged']) and r['complete'] and r['ns'] is not None:
                self.ok[(r['read'], r['row'], r['arm'], r['workers'])].append(r)

    def of(self, read, row, arm, workers):
        return self.ok.get((read, row, arm, workers), [])

    def seconds(self, read, row, arm, workers):
        v = [r['ns'] / 1e9 for r in self.of(read, row, arm, workers)]
        return statistics.median(v) if v else None


def by_rep(recs):
    return {r['rep']: r['ns'] / 1e9 for r in recs}


def row_ratio(R, row, num, den, read='m38-i-confirm'):
    """`(interval, resampler)` for one row's ratio of two one-worker arms of one job."""
    a, b = by_rep(R.of(read, row, num, 1)), by_rep(R.of(read, row, den, 1))
    if not (a and b):
        return None, None
    seed = f'{SEED}/{row}/{num}/{den}'
    common = sorted(set(a) & set(b))
    if len(common) >= 3 and len(common) == len(a) == len(b):
        ratios = [a[k] / b[k] for k in common]
        ci = bench_stats.paired_ratio(bench_stats.paired_ratios(a, b), seed=seed)
        return ci, lambda rng: statistics.median(rng.choices(ratios, k=len(ratios)))
    av, bv = list(a.values()), list(b.values())
    ci = bench_stats.independent_ratio(av, bv, seed=seed)
    return ci, lambda rng: (statistics.median(rng.choices(av, k=len(av)))
                            / statistics.median(rng.choices(bv, k=len(bv))))


def geo(values):
    return math.exp(statistics.mean(math.log(v) for v in values))


def regime_geo(R, families, num, den, draws=bench_stats.DRAWS):
    rows = [row for row in ROWS if family(row) in families]
    rng = random.Random(f'{SEED}/{"+".join(rows)}/{num}/{den}')
    samplers = {}
    for row in rows:
        ci, draw = row_ratio(R, row, num, den)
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


def show(x, digits=2):
    return '–' if x is None else f'{x:.{digits}f}'


def span(values, digits=2):
    values = [v for v in values if v is not None]
    return '–' if not values else f'{min(values):.{digits}f}–{max(values):.{digits}f}'


def ratio(a, b):
    return None if a is None or b is None else a / b


def best(pairs):
    """The fastest `(seconds, count)` of those read."""
    pairs = [(s, n) for s, n in pairs if s is not None]
    return min(pairs) if pairs else (None, None)


def sessions(records, out):
    out.append('## 0. Sessions\n')
    out.append('| Job | Read | Attempts | Flagged | By the clock rule | Void | Incomplete |')
    out.append('|---|---|--:|--:|--:|---|--:|')
    by = collections.defaultdict(list)
    for r in records:
        by[(r['job'], r['read'])].append(r)
    for (job, read), rs in by.items():
        flagged = [r for r in rs if r['flagged']]
        clock = sum(any('clock' in f for f in r['flags']) for r in flagged)
        incomplete = sum(not r['complete'] for r in rs)
        out.append(f'| `{job}` | {read} | {len(rs)} | {len(flagged)} '
                   f'({100 * len(flagged) / len(rs):.1f}%) | {clock} | '
                   f"{'**void**' if rs[0]['session_void'] else 'no'} | {incomplete} |")
    out.append('')
    for (job, read), rs in by.items():
        reasons = collections.Counter(f for r in rs if r['flagged'] for f in r['flags'])
        if reasons:
            out.append(f'`{job}` flags: ' + '; '.join(f'{n} × {k}' for k, n in reasons.most_common()))
    khz = collections.defaultdict(list)
    for r in records:
        if r['khz']:
            khz[(r['job'], r['arm'].startswith('grobx'), r['rep'])].append(r['khz'])
    out.append('\nMedian cycle-counted clock by repetition, GHz (Zeebra arms / grobx arms):\n')
    for job in dict.fromkeys(r['job'] for r in records):
        reps = sorted({k[2] for k in khz if k[0] == job})
        cells = [f"{statistics.median(khz[(job, False, rep)]) / 1e6:.2f} / "
                 f"{statistics.median(khz[(job, True, rep)]) / 1e6:.2f}"
                 for rep in reps if khz.get((job, False, rep)) and khz.get((job, True, rep))]
        out.append(f'- `{job}`: ' + ', '.join(cells))
    out.append('')


def digests(R, out):
    disagree = []
    for row in ROWS:
        seen = {r['digest'] for key, rs in R.ok.items() if key[1] == row for r in rs}
        if len(seen) > 1:
            disagree.append(f'{row}: {len(seen)}')
    out.append('**Basis digests.** ' + (
        'Every completed attempt of every arm, in both jobs, returns one `reduced-basis-v1` digest '
        'per row.' if not disagree else 'Rows with more than one digest: ' + ', '.join(disagree))
        + '\n')


def scoreboard(R, out):
    c = 'm38-i-confirm'
    out.append('## 1. One worker: E31 and D31 on the untouched BabyBear rows\n')
    out.append('Median seconds over the clean repetitions (n, in the order Zeebra, grobx default, '
               'grobx exact), and Zeebra ÷ grobx with a 95% interval. M37 is its §13.3 at '
               '`66549b26` against grobx 0.155.1, whose exact arm was the modified gated build.\n')
    out.append('| Row | n | Zeebra exact, 1 | grobx default | grobx exact | D31 | 95% | E31 | 95% '
               '| M37 D31 | M37 E31 | Zeebra ÷ M37 | grobx default ÷ M37 | grobx exact ÷ M37 gated |')
    out.append('|---|---|--:|--:|--:|--:|---|--:|---|--:|--:|--:|--:|--:|')
    e31, d31, zr, gr, xr = {}, {}, [], [], []
    for row in ROWS:
        z, g, x = (R.seconds(c, row, arm, 1) for arm in ('zeebra-exact', 'grobx', 'grobx-exact'))
        n = '/'.join(str(len(R.of(c, row, arm, 1))) for arm in ('zeebra-exact', 'grobx', 'grobx-exact'))
        d, _ = row_ratio(R, row, 'zeebra-exact', 'grobx')
        e, _ = row_ratio(R, row, 'zeebra-exact', 'grobx-exact')
        mz, _, mg, mx, md, me, _ = M37[row]
        if e is not None:
            e31[row] = e.median
        if d is not None:
            d31[row] = d.median
        zr.append(ratio(z, mz)), gr.append(ratio(g, mg)), xr.append(ratio(x, mx))
        ci = lambda v: '–' if v is None else f'{v.lo:.3f}–{v.hi:.3f}'  # noqa: E731
        out.append(f'| {row}@{FIELD} | {n} | {show(z)} | {show(g)} | {show(x)} | '
                   f'{show(d and d.median, 3)} | {ci(d)} | {show(e and e.median, 3)} | {ci(e)} | '
                   f'{md:.2f} | {me:.2f} | {show(zr[-1], 3)} | {show(gr[-1], 3)} | '
                   f'{show(xr[-1], 3)} |')
    out.append('')
    aside = [v for row, v in e31.items() if row != 'noon-10']
    out.append(f'- E31, Noon-10 aside: {span(aside)}; Noon-10 {show(e31.get("noon-10"))}. '
               f'M37: 1.29–2.07 and 0.38.')
    out.append(f'- D31, Noon-10 aside: {span([v for r, v in d31.items() if r != "noon-10"])}; '
               f'Noon-10 {show(d31.get("noon-10"))}. M37: 1.32–3.58 and 0.48.')
    scored = {row: v for row, v in e31.items() if row != 'noon-9'}
    over = sorted(row for row, v in scored.items() if v > 1.50)
    out.append(f'- Rows above 1.50 on E31, Noon-9 aside: {len(over)} of {len(scored)} '
               f'({", ".join(over)}).')
    out.append(f'- Against M37\'s seconds on the same rows: Zeebra {span(zr, 3)}, grobx default '
               f'{span(gr, 3)}, grobx `exact_reduction` over the gated build {span(xr, 3)}.')
    out.append('\n## 2. Regime means\n')
    out.append('| Score | Arms | ' + ' | '.join(name for name, _ in REGIMES) + ' |')
    out.append('|---|---|' + '---|' * len(REGIMES))
    for score, den, arms in (('E31', 'grobx-exact', 'exact, 1 ÷ grobx `exact_reduction`, 1'),
                             ('D31', 'grobx', 'exact, 1 ÷ grobx default, 1')):
        cells = []
        for _, families in REGIMES:
            g = regime_geo(R, families, 'zeebra-exact', den)
            cells.append('–' if g is None else f'{g[0]:.3f} ({g[1]:.3f}–{g[2]:.3f})')
        out.append(f'| {score} | {arms} | ' + ' | '.join(cells) + ' |')
        out.append(f'| {score}, M37 | against 0.155.1 | '
                   + ' | '.join(f'{v:.3f}' for v in M37_REGIME[score]) + ' |')
    out.append('')


def control(R, out):
    c = 'm38-i-confirm'
    out.append('## 3. The control: `main` ÷ Z0\n')
    out.append('`zeebra-exact` (`a12af7bd`) over `zeebra-z0` (`a70aa22a`, #1568\'s binary), one '
               'worker, paired by repetition.\n')
    out.append('| Row | n | `main` (s) | Z0 (s) | `main` ÷ Z0 | 95% | E31 at `main` | E31 at Z0 | 95% |')
    out.append('|---|--:|--:|--:|--:|---|--:|--:|---|')
    seen, at_z0 = [], {}
    for row in ROWS:
        ci, _ = row_ratio(R, row, 'zeebra-exact', 'zeebra-z0')
        if ci is None:
            continue
        seen.append(ci.median)
        e, _ = row_ratio(R, row, 'zeebra-exact', 'grobx-exact')
        z, _ = row_ratio(R, row, 'zeebra-z0', 'grobx-exact')
        at_z0[row] = z.median
        out.append(f'| {row}@{FIELD} | {len(R.of(c, row, "zeebra-z0", 1))} | '
                   f'{show(R.seconds(c, row, "zeebra-exact", 1), 3)} | '
                   f'{show(R.seconds(c, row, "zeebra-z0", 1), 3)} | {ci.median:.3f} | '
                   f'{ci.lo:.3f}–{ci.hi:.3f} | {e.median:.3f} | {z.median:.3f} | '
                   f'{z.lo:.3f}–{z.hi:.3f} |')
    out.append(f'\n`main` ÷ Z0 is {span(seen, 3)} over {len(seen)} rows.')
    over = sorted(row for row, v in at_z0.items() if v > 1.50 and row != 'noon-9')
    out.append(f'With Z0 as the numerator, rows above 1.50 on E31, Noon-9 aside: {len(over)} of '
               f'{len([r for r in at_z0 if r != "noon-9"])} read ({", ".join(over)}).\n')


def multicore(R, out):
    c, m = 'm38-i-confirm', 'm38-i-multicore'
    if not any(key[0] == m for key in R.ok):
        return
    out.append('## 4. Multicore (reported)\n')
    out.append('Median seconds. The one-worker and one-thread columns are the one-worker job\'s; '
               'every other column is the multicore job\'s.\n')
    out.append('| Row | Zeebra 1 | 4 | 8 | 16 | grobx exact 1 | 8 | 16 | grobx default 1 | 8 | 16 |')
    out.append('|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|')
    t = {}
    for row in ROWS:
        z = {1: R.seconds(c, row, 'zeebra-exact', 1)}
        z.update({w: R.seconds(m, row, 'zeebra-exact', w) for w in (4, 8, 16)})
        x = {1: R.seconds(c, row, 'grobx-exact', 1)}
        x.update({n: R.seconds(m, row, f'grobx-exact-t{n}', n) for n in (8, 16)})
        g = {1: R.seconds(c, row, 'grobx', 1)}
        g.update({n: R.seconds(m, row, f'grobx-t{n}', n) for n in (8, 16)})
        t[row] = (z, x, g)
        out.append(f'| {row}@{FIELD} | ' + ' | '.join(show(z[w]) for w in (1, 4, 8, 16)) + ' | '
                   + ' | '.join(show(x[n]) for n in (1, 8, 16)) + ' | '
                   + ' | '.join(show(g[n]) for n in (1, 8, 16)) + ' |')
    out.append('\n### 4a. Two definitions of best against best, exact arm\n')
    out.append('*Plan §2b*: each engine at the faster of 1 and 16. *All counts read*: Zeebra at '
               'the fastest of 1, 4, 8 and 16 workers, grobx at the fastest of 1, 8 and 16 threads. '
               'The count taken is in brackets.\n')
    out.append('| Row | Plan §2b: Zeebra ÷ grobx exact | All counts: Zeebra ÷ grobx exact | '
               'Zeebra 4 ÷ grobx 8 | Zeebra 8 ÷ grobx 8 | Zeebra 16 ÷ grobx 8 | M37: exact@16 ÷ gated@1 |')
    out.append('|---|--:|--:|--:|--:|--:|--:|')
    cols = collections.defaultdict(dict)
    for row in ROWS:
        z, x, _ = t[row]
        pz, px = best((z[w], w) for w in (1, 16)), best((x[n], n) for n in (1, 16))
        az, ax = best((z[w], w) for w in (1, 4, 8, 16)), best((x[n], n) for n in (1, 8, 16))
        cols['plan'][row], cols['all'][row] = ratio(pz[0], px[0]), ratio(az[0], ax[0])
        for w in (4, 8, 16):
            cols[w][row] = ratio(z[w], x[8])
        out.append(f'| {row}@{FIELD} | {show(cols["plan"][row])} ({pz[1]}, {px[1]}) | '
                   f'{show(cols["all"][row])} ({az[1]}, {ax[1]}) | '
                   + ' | '.join(show(cols[w][row]) for w in (4, 8, 16))
                   + f' | {M37[row][6]:.2f} |')
    out.append('')
    for key, name in (('plan', 'Plan §2b'), ('all', 'All counts read'), (4, 'Zeebra 4 ÷ grobx 8'),
                      (8, 'Zeebra 8 ÷ grobx 8'), (16, 'Zeebra 16 ÷ grobx 8')):
        v = {row: x for row, x in cols[key].items() if x is not None}
        behind = [x for x in v.values() if x > 1]
        out.append(f'- {name}: behind on {len(behind)} of {len(v)} rows ({span(behind)}), '
                   f'ahead on {len(v) - len(behind)} ({span([x for x in v.values() if x <= 1])}).')
    out.append('\n### 4b. The same against grobx\'s default\n')
    out.append('| Row | Plan §2b: Zeebra ÷ grobx default | All counts: Zeebra ÷ grobx default | '
               'Zeebra 8 ÷ grobx default 8 |')
    out.append('|---|--:|--:|--:|')
    cols = collections.defaultdict(dict)
    for row in ROWS:
        z, _, g = t[row]
        pz, pg = best((z[w], w) for w in (1, 16)), best((g[n], n) for n in (1, 16))
        az, ag = best((z[w], w) for w in (1, 4, 8, 16)), best((g[n], n) for n in (1, 8, 16))
        cols['plan'][row], cols['all'][row] = ratio(pz[0], pg[0]), ratio(az[0], ag[0])
        cols[8][row] = ratio(z[8], g[8])
        out.append(f'| {row}@{FIELD} | {show(cols["plan"][row])} ({pz[1]}, {pg[1]}) | '
                   f'{show(cols["all"][row])} ({az[1]}, {ag[1]}) | {show(cols[8][row])} |')
    out.append('')
    for key, name in (('plan', 'Plan §2b'), ('all', 'All counts read'), (8, 'Zeebra 8 ÷ grobx 8')):
        v = {row: x for row, x in cols[key].items() if x is not None}
        behind = [x for x in v.values() if x > 1]
        out.append(f'- {name}: behind on {len(behind)} of {len(v)} rows ({span(behind)}), '
                   f'ahead on {len(v) - len(behind)} ({span([x for x in v.values() if x <= 1])}).')
    out.append('\n### 4c. What threads buy each engine\n')
    out.append('An arm\'s time at a count over its own time at one, the denominator from the '
               'one-worker job.\n')
    out.append('| Row | Zeebra 4 ÷ 1 | 8 ÷ 1 | 16 ÷ 1 | grobx exact 8 ÷ 1 | 16 ÷ 1 | grobx default 8 ÷ 1 | 16 ÷ 1 |')
    out.append('|---|--:|--:|--:|--:|--:|--:|--:|')
    for row in ROWS:
        z, x, g = t[row]
        out.append(f'| {row}@{FIELD} | ' + ' | '.join(show(ratio(z[w], z[1])) for w in (4, 8, 16))
                   + ' | ' + ' | '.join(show(ratio(x[n], x[1])) for n in (8, 16))
                   + ' | ' + ' | '.join(show(ratio(g[n], g[1])) for n in (8, 16)) + ' |')
    out.append('')


def tables(path, flagged=False):
    records = [json.loads(line) for line in gzip.open(path, 'rt')]
    R = Records(records, flagged)
    out = ['# M38 I: the untouched BabyBear rows (#1573)\n',
           'Generated by `tables.py tables` from `records.jsonl.gz`'
           + (', **flagged attempts included**' if flagged else '') + '.\n']
    sessions(records, out)
    digests(R, out)
    scoreboard(R, out)
    control(R, out)
    multicore(R, out)
    print('\n'.join(out))


def main():
    if len(sys.argv) >= 4 and sys.argv[1] == 'extract':
        extract(sys.argv[2:-1], sys.argv[-1])
    elif len(sys.argv) >= 3 and sys.argv[1] == 'tables':
        tables(sys.argv[2], flagged='--flagged' in sys.argv[3:])
    else:
        raise SystemExit(__doc__)


if __name__ == '__main__':
    main()
