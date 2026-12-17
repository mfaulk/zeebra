#!/usr/bin/env python3
"""#2201's records and tables.

    tables.py extract JOB_DIR [JOB_DIR ...] --out records.jsonl.gz
    tables.py tables records.jsonl.gz > tables.md

`extract` is #2018's. `tables` pairs `fix` and `after` each with `before` per repetition, on the
engine's `call_ns` and, for the staged arms, the pair update's `pairs_ns`, through
`tools/bench_stats.py`, bound 1.02.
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
BOUND = 1.02


def ratio(cells, metric, num, den, label):
    a = {r['rep']: metric(r) for r in cells.get(num, [])}
    b = {r['rep']: metric(r) for r in cells.get(den, [])}
    reps = sorted(k for k in a if k in b and a[k] and b[k])
    if not reps:
        return None
    ci = bs.paired_ratio(bs.paired_ratios({k: a[k] for k in reps}, {k: b[k] for k in reps}), seed=label)
    med = lambda xs: statistics.median(xs) / 1e9  # noqa: E731
    return dict(n=len(reps), num=med([a[k] for k in reps]), den=med([b[k] for k in reps]), ci=ci,
                verdict=bs.regression_verdict(ci, BOUND).outcome)


def fmt(ci):
    return f'{ci.median:.3f} [{ci.lo:.3f}, {ci.hi:.3f}]'


def tables(a):
    records = [json.loads(line) for line in gzip.open(a.records, 'rt')]
    clean = [r for r in records if r['complete'] and not r['flagged']]
    print('# #2201 tables\n')
    print(f'{len(records)} attempts, {len(clean)} complete and unflagged, '
          f'{sum(r["flagged"] for r in records)} flagged, '
          f'{sum((r["process_wall_ns"] or 0) for r in records) / 3.6e12:.2f} h of child wall.\n')
    by = collections.defaultdict(lambda: collections.defaultdict(list))
    digests = collections.defaultdict(set)
    for r in clean:
        by[(r['instance'], r['workers'], r['arm'].endswith('-stages'))][r['arm'].removesuffix('-stages')].append(r)
        digests[r['instance']].add(r.get('digest'))

    call = lambda r: r['clock_ns']  # noqa: E731
    print('## Call, paired per repetition (engine `call_ns`, unstaged arms)\n')
    print('| Row | Workers | Pairs | Before (s) | Fix (s) | Fix ÷ before [95%] | Verdict at 1.02 | #1936 ÷ before |')
    print('|---|--:|--:|--:|--:|--:|---|--:|')
    rows = []
    for (inst, w, staged), cells in sorted(by.items()):
        if staged:
            continue
        f = ratio(cells, call, 'fix', 'before', f'{inst} {w} fix')
        o = ratio(cells, call, 'after', 'before', f'{inst} {w} after')
        if f is None:
            continue
        rows.append((f['ci'].median, inst, w, f['ci'].hi))
        print(f'| `{inst}` | {w} | {f["n"]} | {f["den"]:.3f} | {f["num"]:.3f} | {fmt(f["ci"])} | {f["verdict"]} | '
              f'{fmt(o["ci"]) if o else "-"} |')
    print('\nWorst fix ÷ before medians: ' + '; '.join(
        f'`{i}` at {w} workers {m:.3f} (upper {h:.3f})' for m, i, w, h in sorted(rows, reverse=True)[:3]) + '.')

    print('\n## Staged arms: the pair update (`pairs_ns`) and the staged call\n')
    print('| Row | Workers | Pairs | Pair update before / #1936 / fix (s) | Fix ÷ before [95%] | Fix ÷ #1936 [95%] | '
          'Staged call fix ÷ before [95%] |')
    print('|---|--:|--:|--:|--:|--:|--:|')
    for (inst, w, staged), cells in sorted(by.items()):
        if not staged:
            continue
        p = ratio(cells, t2018.pairs_ns, 'fix', 'before', f'{inst} {w} pairs')
        q = ratio(cells, t2018.pairs_ns, 'fix', 'after', f'{inst} {w} pairs after')
        c = ratio(cells, call, 'fix', 'before', f'{inst} {w} staged call')
        if p is None or q is None or c is None:
            continue
        print(f'| `{inst}` | {w} | {p["n"]} | {p["den"]:.3f} / {q["den"]:.3f} / {p["num"]:.3f} | {fmt(p["ci"])} | '
              f'{fmt(q["ci"])} | {fmt(c["ci"])} |')

    print('\n## Verification\n')
    print('| Row | Basis digests over clean attempts |\n|---|---|')
    for inst, ds in sorted(digests.items()):
        print(f'| `{inst}` | {"consistent" if len(ds) == 1 else "DIVERGENT"} ({len(ds)}) |')
    bad = [r for r in records if not r['complete'] or r['flagged']]
    if bad:
        print('\n**Not timed:**\n')
        for r in bad:
            print(f'- `{r["job"]}` {r["instance"]} {r["arm"]} w{r["workers"]} rep {r["rep"]}: '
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
