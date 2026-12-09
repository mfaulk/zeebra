#!/usr/bin/env python3
"""Extract and tabulate M41's integration read: the final tree beside Z0 (#1737).

    tables.py extract JOB_DIR... --out records.jsonl.gz
    tables.py tables records.jsonl.gz > tables.md

`extract` keeps one line per attempt of a `bench-job` directory: the cell, the runner's verdict
and the reply less its coordinates. `tables` pairs the two arms by repetition and prints, per
job, row and worker count: each arm's median call, the median paired ratio Z0 / final with its
bootstrap 95% interval (above 1.00 the final tree is faster), peak RSS, and whether both arms
returned one basis digest. A flagged attempt enters no ratio unless the job ran in dev mode,
where every pair is used and the line is marked.
"""
import argparse
import collections
import gzip
import json
import pathlib
import statistics
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / 'tools'))
import bench_stats  # noqa: E402

GIB = 2 ** 30
ARMS = ('zeebra-z0', 'zeebra-final')


def blob(journal, digest):
    path = journal / 'blobs' / f'{digest}.gz'
    return gzip.open(path, 'rt', errors='replace').read() if path.exists() else ''


def extract(a):
    records = []
    for job_dir in map(pathlib.Path, a.job_dirs):
        journal = job_dir / 'journal'
        manifest = json.loads((job_dir / 'manifest.json').read_text())
        label = manifest['context']['job']
        for text in (journal / 'journal.jsonl').read_text().splitlines():
            line = json.loads(text)
            if line.get('kind') != 'exit':
                continue
            cell, meta = line['cell'], line['metadata']
            try:
                reply = json.loads(blob(journal, line['stdout']))
            except ValueError:
                reply = {}
            reply.pop('coordinates', None)
            records.append(dict(
                job=job_dir.name, label=label, instance=cell['instance'], arm=cell['arm'],
                workers=cell['workers'], rep=cell['rep'], exit=meta['exit'],
                stop=meta.get('stop'), mode=meta['contamination']['mode'],
                flagged=meta['contamination']['verdict']['contaminated'],
                reasons=meta['contamination']['verdict']['reasons'], reply=reply,
                complete=reply.get('status') == 'complete' and reply.get('call_ns') is not None))
    with gzip.open(a.out, 'wt', compresslevel=9) as f:
        for r in records:
            f.write(json.dumps(r, sort_keys=True) + '\n')
    print(f'{len(records)} attempts, {sum(r["complete"] for r in records)} complete, '
          f'{sum(r["flagged"] for r in records)} flagged', file=sys.stderr)
    return 0


def tables(a):
    cells = collections.defaultdict(lambda: collections.defaultdict(dict))
    asked = collections.Counter()
    with gzip.open(a.records, 'rt') as f:
        for text in f:
            r = json.loads(text)
            key = (r['label'], r['instance'], r['workers'])
            asked[key] += r['arm'] == ARMS[0]
            if r['complete'] and (r['mode'] == 'dev' or not r['flagged']):
                cells[key][r['arm']][r['rep']] = r
    if not cells:
        return 1
    label = None
    lowest = collections.defaultdict(lambda: (9.0, ''))
    for key in sorted(cells):
        if key[0] != label:
            label = key[0]
            print(f'\n## {label}\n')
            print('| Row | Workers | Pairs | Z0 (s) | Final (s) | Z0 ÷ final | 95% interval '
                  '| Peak RSS Z0 → final (GiB) | Route | Same basis |')
            print('|---|--:|--:|--:|--:|--:|---|---|---|---|')
        z0, final = cells[key][ARMS[0]], cells[key][ARMS[1]]
        reps = sorted(set(z0) & set(final))
        if not reps:
            print(f'| {key[1]} | {key[2]} | 0 of {asked[key]} | | | | | | | |')
            continue
        call = [{rep: arm[rep]['reply']['call_ns'] / 1e9 for rep in reps} for arm in (z0, final)]
        ci = bench_stats.paired_ratio(bench_stats.paired_ratios(call[0], call[1]),
                                      seed=f'{key[1]}/{key[2]}')
        rss = [statistics.median(arm[rep]['reply']['call_peak_rss_bytes'] for rep in reps) / GIB
               for arm in (z0, final)]
        digests = {arm[rep]['reply']['basis_sha256'] for arm in (z0, final) for rep in reps}
        routes = sorted({str(arm[rep]['reply'].get('route')) for arm in (z0, final) for rep in reps})
        flagged = any(arm[rep]['flagged'] for arm in (z0, final) for rep in reps)
        mark = '¹' if flagged else ''
        if ci.median < lowest[label][0]:
            lowest[label] = (ci.median, f'{key[1]} at {key[2]}')
        print(f"| {key[1]}{mark} | {key[2]} | {len(reps)} of {asked[key]} "
              f"| {statistics.median(call[0].values()):.2f} "
              f"| {statistics.median(call[1].values()):.2f} | {ci.median:.3f} "
              f"| {ci.lo:.3f}–{ci.hi:.3f} | {rss[0]:.2f} → {rss[1]:.2f} "
              f"| {', '.join(routes)[:40]} | {'yes' if len(digests) == 1 else 'NO'} |")
    print('\n¹ a dev-mode cell with a flagged attempt in it.\n')
    print('## Lowest ratio per job\n')
    for label, (ratio, where) in sorted(lowest.items()):
        print(f'- {label}: {ratio:.3f} ({where})')
    return 0


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='verb', required=True)
    e = sub.add_parser('extract')
    e.add_argument('job_dirs', nargs='+')
    e.add_argument('--out', required=True)
    t = sub.add_parser('tables')
    t.add_argument('records')
    a = p.parse_args()
    return extract(a) if a.verb == 'extract' else tables(a)


if __name__ == '__main__':
    sys.exit(main())
