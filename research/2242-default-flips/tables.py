#!/usr/bin/env python3
"""#2242 and #2244's records and gate tables from job 30505cd9c6ed.

    tables.py extract /buildcache/bench-jobs/30505cd9c6ed --out records.jsonl.gz
    tables.py tables records.jsonl.gz > tables.md

`extract` is #2018's. `tables` pairs arms per repetition on the engine's `call_ns` and on the solver's
peak resident size, through `tools/bench_stats.py`. A gate passes when the median paired ratio is at
most 1.02 (time) and 1.10 (peak, plan §4); the bootstrap interval is printed beside it, and with
three repetitions `bench_stats` reads every cell as `stopped` (n < 9), so its verdict is not used.
"""
import argparse
import collections
import gzip
import importlib.util
import json
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / 'tools'))
import bench_stats as bs  # noqa: E402

spec = importlib.util.spec_from_file_location('t2018', HERE.parent / '2018-pair-update-guards' / 'tables.py')
t2018 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t2018)
TIME_BOUND, PEAK_BOUND = 1.02, 1.10

# (table, numerator arm, denominator arm, rows): the gates the job was declared for.
GATES = [
    ('#2242: ranked cascade and all flips ÷ Z0 (guards)', 'guard-on', 'guard-z0'),
    ('#2242: ranked cascade on ÷ off, same tree (guards)', 'guard-on', 'guard-on-noranked'),
    ('#2244: package D on ÷ main-off, ranked off (guards)', 'guard-on-noranked', 'guard-off'),
    ('#2244: package D on ÷ main-off, ranked off (MQ-20)', 'wide-on-noranked', 'wide-off'),
    ('#2242+#2244: all flips ÷ main-off (MQ-20, Poseidon2)', 'wide-on', 'wide-off'),
]


def call(r):
    return r.get('clock_ns')


def peak(r):
    return r.get('solver_peak_rss_bytes') or r.get('peak_rss_bytes')


def ratio(cells, metric, num, den, label):
    a = {r['rep']: metric(r) for r in cells.get(num, [])}
    b = {r['rep']: metric(r) for r in cells.get(den, [])}
    reps = sorted(k for k in a if k in b and a[k] and b[k])
    if not reps:
        return None
    rs = bs.paired_ratios({k: a[k] for k in reps}, {k: b[k] for k in reps})
    ci = bs.paired_ratio(rs, seed=label)
    return dict(n=len(reps), num=statistics.median(a[k] for k in reps),
                den=statistics.median(b[k] for k in reps), ci=ci, worst=max(rs))


def fmt(ci):
    return f'{ci.median:.3f} [{ci.lo:.3f}, {ci.hi:.3f}]'


def tables(a):
    records = [json.loads(line) for line in gzip.open(a.records, 'rt')]
    clean = [r for r in records if r['complete'] and not r['flagged']]
    print('# #2242 / #2244 tables\n')
    print(f'{len(records)} attempts, {len(clean)} complete and unflagged, '
          f'{sum(r["flagged"] for r in records)} flagged, '
          f'{sum((r["process_wall_ns"] or 0) for r in records) / 3.6e12:.2f} h of child wall.\n')
    by = collections.defaultdict(lambda: collections.defaultdict(list))
    digests = collections.defaultdict(lambda: collections.defaultdict(set))
    routes = collections.defaultdict(set)
    for r in clean:
        by[(r['instance'], r['workers'])][r['arm']].append(r)
        digests[r['instance']][r['arm']].add(r.get('digest'))
        routes[(r['instance'], r['arm'])].add(r.get('route'))
    summary = []
    for title, num, den in GATES:
        print(f'## {title}\n')
        print('| Row | Workers | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Peak ratio (median / worst) |')
        print('|---|--:|--:|--:|--:|--:|--:|')
        worst_t, worst_p, fails = [], [], []
        for (inst, w), cells in sorted(by.items()):
            t = ratio(cells, call, num, den, f'{inst} {w} {num} {den}')
            if t is None:
                continue
            p = ratio(cells, peak, num, den, f'{inst} {w} {num} {den} peak')
            pm = f'{p["ci"].median:.3f} / {p["worst"]:.3f}' if p else '-'
            print(f'| `{inst}` | {w} | {t["n"]} | {t["den"] / 1e9:.3f} | {t["num"] / 1e9:.3f} | {fmt(t["ci"])} | {pm} |')
            worst_t.append((t['ci'].median, inst, w))
            if p:
                worst_p.append((p['ci'].median, inst, w))
            if t['ci'].median > TIME_BOUND or (p and p['ci'].median > PEAK_BOUND):
                fails.append(f'`{inst}` at {w}')
        top = sorted(worst_t, reverse=True)[:3]
        print('\nWorst call medians: ' + '; '.join(f'`{i}` at {w} workers {m:.3f}' for m, i, w in top) + '.')
        if worst_p:
            m, i, w = max(worst_p)
            print(f'Worst peak median: `{i}` at {w} workers {m:.3f}.')
        print(f'\n**Gate (call ≤ {TIME_BOUND}, peak ≤ {PEAK_BOUND}):** '
              f'{"PASS" if not fails else "FAIL: " + ", ".join(fails)}\n')
        summary.append((title, not fails, top[0] if top else None))
    print('## Summary\n')
    for title, ok, top in summary:
        print(f'- {title}: {"pass" if ok else "FAIL"}' + (f', worst `{top[1]}` at {top[2]} {top[0]:.3f}' if top else ''))
    print('\n## Verification\n')
    print('| Row | Basis digests across arms and clean attempts | Routes |\n|---|---|---|')
    for inst, arms in sorted(digests.items()):
        every = set().union(*arms.values())
        rs = sorted({x for (i, _), v in routes.items() if i == inst for x in v if x})
        print(f'| `{inst}` | {"one digest" if len(every) == 1 else "DIVERGENT " + str(len(every))} '
              f'({len(arms)} arms) | {", ".join(rs)} |')
    bad = [r for r in records if not r['complete'] or r['flagged']]
    if bad:
        print('\n**Not timed:**\n')
        for r in bad:
            print(f'- {r["instance"]} {r["arm"]} w{r["workers"]} rep {r["rep"]}: '
                  f'{r["status"]}{", flagged " + str(r["reasons"]) if r["flagged"] else ""}')


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='cmd', required=True)
    e = sub.add_parser('extract')
    e.add_argument('job_dirs', nargs='+', type=pathlib.Path)
    e.add_argument('--out', required=True)
    t = sub.add_parser('tables')
    t.add_argument('records')
    a = p.parse_args()
    t2018.extract(a) if a.cmd == 'extract' else tables(a)


if __name__ == '__main__':
    main()
