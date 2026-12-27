#!/usr/bin/env python3
"""M46 R, the combined read of the shape rules (#2459): records, ledger and tables.

    tables.py extract JOB_DIR... --out records.jsonl.gz
    tables.py ledger JOB_DIR...            # child wall spent, in seconds
    tables.py tables records.jsonl.gz > tables.md

`extract` and the pairing are #2277's (`research/2277-combined/tables.py`): arms pair per
repetition inside one job on the engine's `call_ns` and the solver's peak resident size. Gates are
plan section 4's: a cell is *over* when its median paired call ratio is above 1.02 and *fails* when
the whole 95% interval is; the median paired peak ratio is at most 1.10 and no pair's above 1.25.
"""
import argparse
import collections
import importlib.util
import json
import gzip
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('t2277', HERE.parent / '2277-combined' / 'tables.py')
t2277 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t2277)
t2242, t2273 = t2277.t2242, t2277.t2273
BUDGET = 25200
TIME_BOUND = t2277.TIME_BOUND
PREFIX = 'm46-r-rules-'
TITLES = dict(
    guard="Guards: M40's 24 rows against Z0", gmq='Lane rule alone on the dense MQ guards',
    pl='Coprime rule: planted rows', mr='Coprime and lane rules: MinRank',
    mq20='Coprime rule: the panel\'s dense MQ-20 rows (held out)', ks='Promotion rule: held-out Kipnis–Shamir rows',
    mqr='`mq-random-10`', sp='Sparse bilinear rows: which rule holds them', rp3='Poseidon2 R_P = 3 basis (#2325)',
    air='AIR chain heights 1–4', serial="#2018's serial rows, forced conventional", named="#2018's conventional guards, forced",
    ctl="#2276's six point controls", wide='Bilinear 4×12 (no rule fires)', kb='Dependence rule: the rows that blocked P5',
    narrow='Dependence rule: forced walks over BabyBear', k13walk='Dependence rule: Katsura-13 forced walk',
    k13='Dependence rule: Katsura-13 default route')
# The numerator's denominators, in the order printed.
DENOMINATORS = ('z0', 'off')


def load(path):
    records = [json.loads(line) for line in gzip.open(path, 'rt')]
    excluded = json.loads((HERE / 'excluded.json').read_text()) if (HERE / 'excluded.json').exists() else {}
    for r in records:
        if r['attempt'] in excluded:
            r['flagged'], r['reasons'] = True, (r.get('reasons') or []) + [excluded[r['attempt']]]
        r['pair'] = r['rep']
        r['rep'] = f"{r['job']}:{r['rep']}"
        r['group'], _, r['arm'] = r['arm'].partition('-')
        r['short'] = r['label'].removeprefix(PREFIX)
        if r['short'] in ('dep', 'depkb') and r['group'] == 'wide':
            r['group'] = 'dwide'
    return records


TITLES['dwide'] = 'Dependence rule: forced walks over a 64-bit prime'
clean = t2277.clean


def block(records, group, out):
    by = t2277.cells_of(records, group)
    if not by:
        return
    print(f'### {TITLES.get(group, group)} (`{group}`)\n')
    print('| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | '
          'Peak ratio (median / worst) | Gate |')
    print('|---|--:|---|--:|--:|--:|--:|--:|--:|---|')
    summary = collections.defaultdict(list)
    for (inst, w), cells in sorted(by.items()):
        done = False
        arms = [a for a in ('off', 'rules') if a in cells] + sorted(set(cells) - {'z0', 'off', 'rules'})
        for num in arms:
            for den in DENOMINATORS:
                if num == den or (den == 'z0' and num not in ('off', 'rules')):
                    continue
                t, p = t2277.pair(cells, num, den, f'{group} {inst} {w} {num} {den}')
                if t is None:
                    continue
                done = True
                pm = f'{p["ci"].median:.3f} / {p["worst"]:.3f}' if p else '-'
                print(f'| `{inst}` | {w} | `{num}` ÷ `{den}` | {t["n"]} | {t["den"] / 1e9:.3f} | {t["num"] / 1e9:.3f} | '
                      f'{t2242.fmt(t["ci"])} | {t["worst"]:.3f} | {pm} | {t2277.verdict(t, p)} |')
                summary[(num, den)].append((t['ci'].median, inst, w, t, p))
                out.append(dict(group=group, instance=inst, workers=w, num=num, den=den, n=t['n'],
                                median=t['ci'].median, lo=t['ci'].lo, hi=t['ci'].hi, worst=t['worst'],
                                den_s=t['den'] / 1e9, num_s=t['num'] / 1e9,
                                peak=p['ci'].median if p else None, peak_worst=p['worst'] if p else None))
        if not done:
            for arm, rs in sorted(cells.items()):
                clocks = [t2242.call(r) for r in rs]
                print(f'| `{inst}` | {w} | `{arm}` alone | {len(rs)} | - | {statistics.median(clocks) / 1e9:.3f} | - | - | - | - |')
    print()
    for (num, den), got in summary.items():
        worst, best = max(got), min(got)
        over = [g for g in got if g[0] > TIME_BOUND]
        fail = [g for g in got if g[3]['ci'].lo > TIME_BOUND]
        peaks = [g[4] for g in got if g[4]]
        print(f'- `{num}` ÷ `{den}`: {len(got)} cells; median of medians {statistics.median(g[0] for g in got):.3f}; '
              f'best {best[0]:.3f} (`{best[1]}` at {best[2]}); worst {worst[0]:.3f} (`{worst[1]}` at {worst[2]}); '
              f'{len(over)} over {TIME_BOUND}, {len(fail)} with the interval above it; '
              + (f'worst median peak {max(p["ci"].median for p in peaks):.3f}, worst pair peak '
                 f'{max(p["worst"] for p in peaks):.3f}.' if peaks else 'no peak.'))
    print()


def tables(a):
    records = load(a.records)
    good = [r for r in records if clean(r)]
    total = sum((r['process_wall_ns'] or 0) for r in records) / 1e9
    print('# M46 R, the combined read of the shape rules: tables (#2459)\n')
    print(f'{len(records)} attempts, {len(good)} complete and unflagged, {sum(r["flagged"] for r in records)} flagged, '
          f'{total:.0f} s ({total / 3600:.2f} h) of child wall against a budget of {BUDGET} s.\n')
    print('## 0. Ledger\n\n| Job | Id | Mode | Attempts | Complete and unflagged | Child wall (s) | Hours |\n|---|---|---|--:|--:|--:|--:|')
    jobs = collections.defaultdict(list)
    for r in records:
        jobs[(r['short'], r['job'], r['mode'])].append(r)
    for (label, job, mode), rs in jobs.items():
        wall = sum((r['process_wall_ns'] or 0) for r in rs) / 1e9
        print(f'| `{label}` | `{job}` | {mode} | {len(rs)} | {sum(map(clean, rs))} | {wall:.0f} | {wall / 3600:.2f} |')
    print(f'| **total** | | | {len(records)} | {len(good)} | {total:.0f} | {total / 3600:.2f} |\n')
    print('## 1. Ratios\n')
    print('`off` is the read\'s binary with no flag, `rules` the same binary under `--m46-rules`, `z0` v0.11.0; every '
          'other arm is the read\'s binary under one rule\'s flag. Seconds are medians of the engine\'s `call_ns`. '
          f'Gate: *over* is a median above {TIME_BOUND}; **FAIL** is an interval wholly above it; **PEAK** is a median '
          'peak ratio above 1.10 or a pair above 1.25.\n')
    groups = list(dict.fromkeys(g for g in TITLES if any(r['group'] == g for r in records)))
    groups += sorted({r['group'] for r in records} - set(groups))
    cells = []
    for group in groups:
        block(records, group, cells)
    if a.cells:
        pathlib.Path(a.cells).write_text(''.join(json.dumps(c, sort_keys=True) + '\n' for c in cells))
    print('## 2. Verification\n')
    digests = collections.defaultdict(lambda: collections.defaultdict(set))
    points = collections.defaultdict(lambda: collections.defaultdict(set))
    statuses = collections.defaultdict(lambda: collections.defaultdict(collections.Counter))
    for r in records:
        if not r['flagged']:
            statuses[(r['group'], r['instance'], r['workers'])][r['arm']][r['status']] += 1
    for r in good:
        digests[(r['group'], r['instance'])][r['arm']].add(r.get('digest'))
        answer = (r.get('point_outcome') or r.get('point'), r.get('coordinates_sha256'), r.get('point_verified'))
        if answer[0] is not None:
            points[(r['group'], r['instance'])][r['arm']].add(answer)
    divergent = 0
    print('| Group | Row | Basis or lex digest across arms and clean attempts | Point |\n|---|---|---|---|')
    for key, arms in sorted(digests.items()):
        every = set().union(*arms.values())
        pts = set().union(*points[key].values()) if key in points else set()
        if every == {None}:
            basis = 'none returned'
        elif len(every - {None}) == 1:
            basis = 'one digest' + (' (arms that return one)' if None in every else '')
        else:
            basis, divergent = f'**DIVERGENT** {len(every - {None})}', divergent + 1
        if pts:
            answers = {(o, c) for o, c, _ in pts}
            unverified = [p for p in pts if p[0] == 'found' and p[2] is False]
            point = (f'{", ".join(sorted({str(o) for o, _ in answers}))}; '
                     + ('one point' if len({c for _, c in answers if c}) <= 1 else '**DIVERGENT points**')
                     + ('; **UNVERIFIED**' if unverified else ''))
        else:
            point = '-'
        print(f'| `{key[0]}` | `{key[1]}` | {basis} ({len(arms)} arms) | {point} |')
    print(f'\n{divergent} rows with more than one digest.\n')
    print('### Completion: a cell an arm stops on where another arm completes\n')
    stops = 0
    for (group, inst, w), arms in sorted(statuses.items()):
        done = {arm for arm, c in arms.items() if c.get('complete')}
        for arm, c in sorted(arms.items()):
            if done and set(c) - {'complete'}:
                stops += 1
                print(f'- `{group}` `{inst}` at {w}: `{arm}` {dict(c)}; complete on {sorted(done)}')
    if not stops:
        print('None: every unflagged attempt of every arm completed wherever any arm did.')
    bad = [r for r in records if not clean(r)]
    print('\n## 3. Not timed\n')
    if not bad:
        print('Every attempt completed unflagged.')
    for r in bad:
        print(f'- {r["instance"]} `{r["group"]}-{r["arm"]}` w{r["workers"]} rep {r["rep"]}: '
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
    t.add_argument('--cells', help='also write one JSON line a ratio here')
    a = p.parse_args()
    if a.cmd == 'extract':
        t2277.extract(a)
    elif a.cmd == 'ledger':
        by = t2273.spent(a.job_dirs) if a.job_dirs else {}
        for job, s in by.items():
            print(f'{job} {s:.0f}', file=sys.stderr)
        print(f'{sum(by.values()):.0f}')
    else:
        tables(a)


if __name__ == '__main__':
    main()
