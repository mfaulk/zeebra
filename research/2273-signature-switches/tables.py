#!/usr/bin/env python3
"""M45 S, signature F4 (#2273): records, ledger and tables of the five jobs `plan.py` declares.

    tables.py extract JOB_DIR... --out records.jsonl.gz
    tables.py ledger JOB_DIR...            # child wall spent, in seconds, against the 18,000 s budget
    tables.py tables records.jsonl.gz > tables.md

`extract` is #2018's, through #2242's module. Arms pair per repetition inside one job on the
engine's `call_ns` and on the solver's peak resident size (`tools/bench_stats.py`). The gates are
plan section 4's, declared in the README before any attempt: a guard cell passes when the median
paired call ratio is at most 1.02 against `off` and against `z0`, the median paired peak ratio is
at most 1.10 and no pair's is above 1.25; a claimed row gains when on / off is at most 1 / 1.05.
"""
import argparse
import collections
import gzip
import importlib.util
import json
import pathlib
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / 'tools'))

spec = importlib.util.spec_from_file_location('t2242', HERE.parent / '2242-default-flips' / 'tables.py')
t2242 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t2242)
BUDGET = 18000
TIME_BOUND, PEAK_BOUND, PEAK_WORST, GAIN = 1.02, 1.10, 1.25, 1 / 1.05
GUARD_ARMS = ['ranked', 'ranked-band8', 'ir0', 'ir512', 'coprime', 'shared-narrow']
SWITCH = {'ranked': 'S1 `ranked_cascade`', 'ranked-band8': 'S4 `band_width = 8`, on S1',
          'ir0': 'S2 `interreduction_lane`, gate 0', 'ir512': 'S2 `interreduction_lane`, gate 512',
          'coprime': 'S3 `coprime_stop`', 'shared-narrow': 'S5 + S6 `shared_lane_reducers`, `narrow_columns`',
          'shared': 'S5 `shared_lane_reducers` alone', 'narrow': 'S6 `narrow_columns` alone'}
# (title, rows, [(numerator, denominator)]): the claimed-row tables, by a word of the row's name
CLAIMS = [
    ('S1 and S4: bilinear 4×12', ('bilinear-4x12',),
     [('ranked', 'off'), ('ranked', 'z0'), ('ranked-band8', 'ranked'), ('ranked-band8', 'off'), ('ranked-band8', 'z0'),
      ('off', 'z0')]),
    ('S4: bilinear 8×8 at BabyBear, one pair', ('bilinear-8x8',), [('ranked-band8', 'ranked')]),
    ('S2: MinRank, Noon at small primes, dense MQ at 2³¹ − 1', ('minrank', 'gf32003/noon', 'gf7681/noon', 'm31/mq-full'),
     [('ir0', 'off'), ('ir0', 'z0'), ('ir512', 'off'), ('ir512', 'z0'), ('off', 'z0')]),
    ('S3, S5, S6: planted overdetermined rows and Eco-13', ('planted', 'eco-13'),
     [('coprime', 'off'), ('coprime', 'z0'), ('shared-narrow', 'off'), ('shared-narrow', 'z0'), ('shared', 'off'),
      ('narrow', 'off'), ('off', 'z0')]),
]


def load(path):
    records = [json.loads(line) for line in gzip.open(path, 'rt')]
    for r in records:
        r['rep'] = f"{r['job']}:{r['rep']}"
        r['arm'] = r['arm'].removeprefix('wide-')  # the bilinear arms of the `claims` job (plan.py)
    return records


def spent(job_dirs):
    with tempfile.TemporaryDirectory() as d:
        out = pathlib.Path(d) / 'r.jsonl.gz'
        stderr, sys.stderr = sys.stderr, open('/dev/null', 'w')
        try:
            t2242.t2018.extract(argparse.Namespace(job_dirs=job_dirs, out=str(out)))
        finally:
            sys.stderr = stderr
        by = collections.Counter()
        for line in gzip.open(out, 'rt'):
            r = json.loads(line)
            by[r['job']] += (r['process_wall_ns'] or 0) / 1e9
    return by


GUARDS = 'm45-s-signature-guards'


def cells_of(records, words=None):
    """Clean attempts by (row, workers) and arm: the guards job's, or the claimed rows named by `words`."""
    by = collections.defaultdict(lambda: collections.defaultdict(list))
    for r in records:
        mine = r['label'] == GUARDS if words is None else \
            r['label'] != GUARDS and any(w in r['instance'] for w in words)
        if mine and r['complete'] and not r['flagged']:
            by[(r['instance'], r['workers'])][r['arm']].append(r)
    return by


def pair(cells, num, den, label):
    t = t2242.ratio(cells, t2242.call, num, den, label)
    p = t2242.ratio(cells, t2242.peak, num, den, label + ' peak')
    return t, p


def guards(records):
    by = cells_of(records)
    print('## 1. Guards: M40\'s 24 rows at 1 and 8 workers\n')
    print('Call ratio is the median of the paired `call_ns` ratios; peak is the solver\'s peak RSS. '
          f'A cell fails above {TIME_BOUND} on the call, {PEAK_BOUND} on the median peak or {PEAK_WORST} on any pair\'s peak.\n')
    print('| Arm | Cells | Worst on ÷ off (cell) | Cells > 1.02 | Worst on ÷ Z0 (cell) | Cells > 1.02 | '
          'Worst median peak ÷ off | Worst pair peak ÷ off | Worst median peak ÷ Z0 | Gate |')
    print('|---|--:|---|--:|---|--:|--:|--:|--:|---|')
    detail = {}
    for arm in ['off'] + GUARD_ARMS:
        rows, fails = [], []
        for (inst, w), cells in sorted(by.items()):
            off = pair(cells, arm, 'off', f'{inst} {w} {arm} off') if arm != 'off' else (None, None)
            z0 = pair(cells, arm, 'z0', f'{inst} {w} {arm} z0')
            if z0[0] is None:
                continue
            rows.append((inst, w, off, z0))
            bad = [t for t, _ in (off, z0) if t and t['ci'].median > TIME_BOUND]
            badp = [p for _, p in (off, z0) if p and (p['ci'].median > PEAK_BOUND or p['worst'] > PEAK_WORST)]
            if bad or badp:
                fails.append(f'`{inst}` at {w}')
        detail[arm] = rows

        def worst(i, key):
            got = [(key(r[i]), r[0], r[1]) for r in rows if r[i][0] is not None and key(r[i]) is not None]
            return max(got) if got else None
        t_off, t_z0 = worst(2, lambda x: x[0]['ci'].median), worst(3, lambda x: x[0]['ci'].median)
        p_off = worst(2, lambda x: x[1] and x[1]['ci'].median)
        pw_off = worst(2, lambda x: x[1] and x[1]['worst'])
        p_z0 = worst(3, lambda x: x[1] and x[1]['ci'].median)
        over = lambda i: sum(1 for r in rows if r[i][0] is not None and r[i][0]['ci'].median > TIME_BOUND)  # noqa: E731
        cell = lambda x: f'{x[0]:.3f} (`{x[1]}` at {x[2]})' if x else '-'  # noqa: E731
        num = lambda x: f'{x[0]:.3f}' if x else '-'  # noqa: E731
        print(f'| `{arm}` | {len(rows)} | {cell(t_off)} | {over(2) if arm != "off" else "-"} | {cell(t_z0)} | {over(3)} | '
              f'{num(p_off)} | {num(pw_off)} | {num(p_z0)} | {"PASS" if not fails else "FAIL: " + ", ".join(fails)} |')
    print('\n### Every cell over a bound\n')
    print('| Arm | Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | '
          'Peak ratio (median / worst) |')
    print('|---|---|--:|---|--:|--:|--:|--:|--:|--:|')
    for arm in ['off'] + GUARD_ARMS:
        for inst, w, off, z0 in detail[arm]:
            for den, (t, p) in (('off', off), ('z0', z0)):
                if t is None:
                    continue
                if t['ci'].median > TIME_BOUND or (p and (p['ci'].median > PEAK_BOUND or p['worst'] > PEAK_WORST)):
                    pm = f'{p["ci"].median:.3f} / {p["worst"]:.3f}' if p else '-'
                    print(f'| `{arm}` | `{inst}` | {w} | ÷ `{den}` | {t["n"]} | {t["den"] / 1e9:.3f} | {t["num"] / 1e9:.3f} | '
                          f'{t2242.fmt(t["ci"])} | {t["worst"]:.3f} | {pm} |')
    print('\n### S4 alone on the guards: `ranked-band8` ÷ `ranked`\n')
    print('| Row | Workers | Pairs | `ranked` (s) | `ranked-band8` (s) | Call ratio [95%] | Peak ratio (median / worst) |')
    print('|---|--:|--:|--:|--:|--:|--:|')
    for (inst, w), cells in sorted(by.items()):
        t, p = pair(cells, 'ranked-band8', 'ranked', f'{inst} {w} ranked-band8 ranked')
        if t is None or (0.98 <= t['ci'].median <= TIME_BOUND):
            continue
        pm = f'{p["ci"].median:.3f} / {p["worst"]:.3f}' if p else '-'
        print(f'| `{inst}` | {w} | {t["n"]} | {t["den"] / 1e9:.3f} | {t["num"] / 1e9:.3f} | {t2242.fmt(t["ci"])} | {pm} |')
    print('\nCells between 0.98 and 1.02 are left out.')
    for den, i in (('off', 2), ('Z0', 3)):
        arms = GUARD_ARMS if den == 'off' else ['off'] + GUARD_ARMS
        print(f'\n### Call ratio, every cell, on ÷ {den} (pairs)\n')
        print('| Row | Workers | ' + ' | '.join(f'`{x}`' for x in arms) + ' |')
        print('|---|--:|' + '--:|' * len(arms))
        index = {arm: {(r[0], r[1]): r[i][0] for r in detail[arm]} for arm in arms}
        for key in sorted(by):
            vals = [index[arm].get(key) for arm in arms]
            print(f'| `{key[0]}` | {key[1]} | '
                  + ' | '.join(f'{v["ci"].median:.3f} ({v["n"]})' if v else '-' for v in vals) + ' |')
    print('\n### Peak ratio, every cell, on ÷ off: median / worst pair\n')
    print('| Row | Workers | ' + ' | '.join(f'`{x}`' for x in GUARD_ARMS) + ' |')
    print('|---|--:|' + '--:|' * len(GUARD_ARMS))
    index = {arm: {(r[0], r[1]): r[2][1] for r in detail[arm]} for arm in GUARD_ARMS}
    for key in sorted(by):
        vals = [index[arm].get(key) for arm in GUARD_ARMS]
        print(f'| `{key[0]}` | {key[1]} | '
              + ' | '.join(f'{v["ci"].median:.3f} / {v["worst"]:.3f}' if v else '-' for v in vals) + ' |')
    print()


def claims(records):
    print('## 2. Claimed rows\n')
    print('A row gains when the call ratio (or, for S5 and S6, the peak ratio) is at most '
          f'{GAIN:.3f}, which is 1.05× the other way. Three pairs are descriptive: a speed claim needs nine.\n')
    for title, words, gates in CLAIMS:
        by = cells_of(records, words)
        if not by:
            print(f'### {title}\n\nNot read.\n')
            continue
        print(f'### {title}\n')
        print('| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | '
              'Peak ratio (median / worst) | Denominator peak (MiB) |')
        print('|---|--:|---|--:|--:|--:|--:|--:|--:|--:|')
        for (inst, w), cells in sorted(by.items()):
            for num, den in gates:
                t, p = pair(cells, num, den, f'{inst} {w} {num} {den}')
                if t is None:
                    continue
                pm = f'{p["ci"].median:.3f} / {p["worst"]:.3f}' if p else '-'
                pd = f'{p["den"] / 2 ** 20:.1f}' if p else '-'
                print(f'| `{inst}` | {w} | `{num}` ÷ `{den}` | {t["n"]} | {t["den"] / 1e9:.3f} | {t["num"] / 1e9:.3f} | '
                      f'{t2242.fmt(t["ci"])} | {t["worst"]:.3f} | {pm} | {pd} |')
        print()


def tables(a):
    records = load(a.records)
    clean = [r for r in records if r['complete'] and not r['flagged']]
    print('# M45 S, signature F4: tables (#2273)\n')
    total = sum((r['process_wall_ns'] or 0) for r in records) / 1e9
    print(f'{len(records)} attempts, {len(clean)} complete and unflagged, '
          f'{sum(r["flagged"] for r in records)} flagged, {total:.0f} s ({total / 3600:.2f} h) of child wall '
          f'against a budget of {BUDGET} s.\n')
    print('## 0. Ledger\n\n| Job | Id | Mode | Attempts | Complete and unflagged | Child wall (s) | Hours |\n|---|---|---|--:|--:|--:|--:|')
    jobs = collections.defaultdict(list)
    for r in records:
        jobs[(r['label'], r['job'], r['mode'])].append(r)
    for (label, job, mode), rs in jobs.items():
        wall = sum((r['process_wall_ns'] or 0) for r in rs) / 1e9
        print(f'| {label} | `{job}` | {mode} | {len(rs)} | {sum(r["complete"] and not r["flagged"] for r in rs)} | '
              f'{wall:.0f} | {wall / 3600:.2f} |')
    print(f'| **total** | | | {len(records)} | {len(clean)} | {total:.0f} | {total / 3600:.2f} |\n')
    guards(records)
    claims(records)
    print('## 3. Verification\n')
    digests = collections.defaultdict(lambda: collections.defaultdict(set))
    for r in clean:
        digests[r['instance']][r['arm']].add(r.get('digest'))
    print('| Row | Basis digests across arms and clean attempts |\n|---|---|')
    for inst, arms in sorted(digests.items()):
        every = set().union(*arms.values())
        print(f'| `{inst}` | {"one digest" if len(every) == 1 and None not in every else "DIVERGENT " + str(len(every))} '
              f'({len(arms)} arms) |')
    bad = [r for r in records if not r['complete'] or r['flagged']]
    print('\n## 4. Not timed\n')
    if not bad:
        print('Every attempt completed unflagged.')
    for r in bad:
        print(f'- {r["instance"]} `{r["arm"]}` w{r["workers"]} rep {r["rep"]}: '
              f'{r["status"]}{", flagged " + str(r["reasons"]) if r["flagged"] else ""}')


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='cmd', required=True)
    e = sub.add_parser('extract')
    e.add_argument('job_dirs', nargs='+', type=pathlib.Path)
    e.add_argument('--out', required=True)
    led = sub.add_parser('ledger')
    led.add_argument('job_dirs', nargs='*', type=pathlib.Path)
    t = sub.add_parser('tables')
    t.add_argument('records')
    a = p.parse_args()
    if a.cmd == 'extract':
        t2242.t2018.extract(a)
    elif a.cmd == 'ledger':
        by = spent(a.job_dirs) if a.job_dirs else {}
        for job, s in by.items():
            print(f'{job} {s:.0f}', file=sys.stderr)
        print(f'{sum(by.values()):.0f}')
    else:
        tables(a)


if __name__ == '__main__':
    main()
