#!/usr/bin/env python3
"""#2018's records and tables.

    tables.py extract JOB_DIR [JOB_DIR ...] --out records.jsonl.gz
    tables.py tables records.jsonl.gz > tables.md

`extract` is `research/1908-z0/tables.py`'s `attempt`, one line an attempt; this study's arms are
named `after`, `before` and their `-stages` twins, so each is read as `zeebra-<name>` and its own
name put back. `tables` pairs `after` with `before` per repetition on the engine's `call_ns` (and,
for the staged arms, the pair update's `pairs_ns`) through `tools/bench_stats.py`, bound 1.02.
"""
import argparse
import collections
import copy
import gzip
import importlib.util
import json
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / 'tools'))
import bench_stats as bs  # noqa: E402

spec = importlib.util.spec_from_file_location('z0_tables', HERE.parent / '1908-z0' / 'tables.py')
z0 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(z0)
BOUND = 1.02


def extract(a):
    records = []
    for job_dir in a.job_dirs:
        manifest = json.loads((job_dir / 'manifest.json').read_text())
        lines = [json.loads(t) for t in (job_dir / 'journal' / 'journal.jsonl').read_text().splitlines()]
        # The session verdict's clock rule flags attempts the per-attempt record does not (#996).
        session = {}
        for line in lines:
            if line.get('kind') == 'stop':
                session = ((line.get('values') or {}).get('contamination') or {}).get('flagged') or session
        tries = collections.Counter()
        for line in lines:
            if line.get('kind') != 'exit':
                continue
            attempt_id = f"{job_dir.name}:{line['index']}:{tries[line['index']]}"
            tries[line['index']] += 1
            name = line['cell']['arm']
            line = copy.deepcopy(line)
            line['cell']['arm'] = f'zeebra-{name}'
            record = z0.attempt(job_dir, manifest['context'].get('job'), line)
            if attempt_id in session:
                record.update(flagged=True, reasons=session[attempt_id])
            records.append(dict(record, arm=name, attempt=attempt_id))
    with gzip.open(a.out, 'wt') as f:
        for r in records:
            f.write(json.dumps(r, sort_keys=True) + '\n')
    wall = sum(r['process_wall_ns'] or 0 for r in records) / 3.6e12
    print(f'{len(records)} attempts, {sum(r["complete"] for r in records)} complete, '
          f'{sum(r["flagged"] for r in records)} flagged, {wall:.2f} h of child wall', file=sys.stderr)


def pairs_ns(r):
    return (r.get('remainder_stages') or {}).get('pairs_ns')


def ratio_row(cells, metric, label):
    after = {r['rep']: metric(r) for r in cells.get('after', [])}
    before = {r['rep']: metric(r) for r in cells.get('before', [])}
    reps = sorted(k for k in after if k in before and after[k] and before[k])
    if not reps:
        return None
    ci = bs.paired_ratio(bs.paired_ratios({k: after[k] for k in reps}, {k: before[k] for k in reps}), seed=label)
    verdict = bs.regression_verdict(ci, BOUND)
    med = lambda xs: statistics.median(xs) / 1e9  # noqa: E731
    return dict(n=len(reps), before=med([before[k] for k in reps]), after=med([after[k] for k in reps]),
                ci=ci, verdict=verdict.outcome)


def fmt_ci(ci):
    return f'{ci.median:.3f} [{ci.lo:.3f}, {ci.hi:.3f}]'


def tables(a):
    records = [json.loads(line) for line in gzip.open(a.records, 'rt')]
    clean = [r for r in records if r['complete'] and not r['flagged']]
    print('# #2018 tables\n')
    print(f'{len(records)} attempts, {len(clean)} complete and unflagged, '
          f'{sum(r["flagged"] for r in records)} flagged, '
          f'{sum((r["process_wall_ns"] or 0) for r in records) / 3.6e12:.2f} h of child wall.\n')
    jobs = collections.Counter((r['label'], r['job']) for r in records)
    print('| Job | Id | Attempts |\n|---|---|--:|')
    for (label, job), n in sorted(jobs.items()):
        print(f'| `{label}` | `{job}` | {n} |')
    by = collections.defaultdict(lambda: collections.defaultdict(list))
    for r in clean:
        base = r['arm'].removesuffix('-stages')
        staged = r['arm'].endswith('-stages')
        by[(r['instance'], r['workers'], staged)][base].append(r)
    digests = collections.defaultdict(set)
    for r in clean:
        digests[r['instance']].add(r.get('digest'))

    print('\n## Call: after ÷ before, paired per repetition (engine `call_ns`, unstaged arms)\n')
    print('| Row | Workers | Pairs | Before (s) | After (s) | Ratio [95%] | Verdict at 1.02 | Route |')
    print('|---|--:|--:|--:|--:|--:|---|---|')
    worst = None
    for (inst, w, staged), cells in sorted(by.items()):
        if staged:
            continue
        row = ratio_row(cells, lambda r: r['clock_ns'], f'{inst} {w} call')
        if row is None:
            continue
        routes = sorted({str(r.get('route')) for arm in cells.values() for r in arm})
        print(f'| `{inst}` | {w} | {row["n"]} | {row["before"]:.3f} | {row["after"]:.3f} | '
              f'{fmt_ci(row["ci"])} | {row["verdict"]} | {", ".join(routes)} |')
        if worst is None or row['ci'].median > worst[0]:
            worst = (row['ci'].median, inst, w, row['ci'].hi)
    if worst:
        print(f'\nWorst median: `{worst[1]}` at {worst[2]} workers, {worst[0]:.3f} (upper {worst[3]:.3f}).')

    print('\n## Staged arms: the pair update and the staged call\n')
    print('| Row | Workers | Pairs | Pair update before → after (s) | Ratio [95%] | '
          'Staged call before → after (s) | Ratio [95%] |')
    print('|---|--:|--:|--:|--:|--:|--:|')
    for (inst, w, staged), cells in sorted(by.items()):
        if not staged:
            continue
        p = ratio_row(cells, pairs_ns, f'{inst} {w} pairs')
        c = ratio_row(cells, lambda r: r['clock_ns'], f'{inst} {w} staged call')
        if p is None or c is None:
            continue
        print(f'| `{inst}` | {w} | {c["n"]} | {p["before"]:.3f} → {p["after"]:.3f} | {fmt_ci(p["ci"])} | '
              f'{c["before"]:.3f} → {c["after"]:.3f} | {fmt_ci(c["ci"])} |')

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
    extract(a) if a.cmd == 'extract' else tables(a)


if __name__ == '__main__':
    main()
