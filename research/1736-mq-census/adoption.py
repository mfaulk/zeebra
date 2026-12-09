#!/usr/bin/env python3
"""Extract and tabulate the interreduction lane's paired read (#1736).

    adoption.py extract JOB_DIR... --out adoption.jsonl.gz
    adoption.py table adoption.jsonl.gz

`extract` keeps one line per attempt of a `bench-job` directory: the cell, the runner's verdict
and the whole reply. `table` pairs the two arms by repetition and prints, per row and worker
count, the median call of each arm, the median paired ratio (lane off / lane on) with its
bootstrap 95% interval, the stage's seconds and peak RSS.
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


def blob(journal, digest):
    path = journal / 'blobs' / f'{digest}.gz'
    return gzip.open(path, 'rt', errors='replace').read() if path.exists() else ''


def extract(a):
    records = []
    for job_dir in map(pathlib.Path, a.job_dirs):
        journal = job_dir / 'journal'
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
                job=job_dir.name, instance=cell['instance'], arm=cell['arm'],
                workers=cell['workers'], rep=cell['rep'], exit=meta['exit'],
                mode=meta['contamination']['mode'],
                flagged=meta['contamination']['verdict']['contaminated'],
                reasons=meta['contamination']['verdict']['reasons'], reply=reply,
                complete=reply.get('status') == 'complete' and reply.get('call_ns') is not None))
    with gzip.open(a.out, 'wt', compresslevel=9) as f:
        for r in records:
            f.write(json.dumps(r, sort_keys=True) + '\n')
    print(f'{len(records)} attempts, {sum(r["complete"] for r in records)} complete, '
          f'{sum(r["flagged"] for r in records)} flagged', file=sys.stderr)
    return 0


def table(a):
    cells = collections.defaultdict(lambda: collections.defaultdict(dict))
    with gzip.open(a.records, 'rt') as f:
        for text in f:
            r = json.loads(text)
            if r['complete'] and not r['flagged']:
                cells[(r['instance'], r['workers'])][r['arm']][r['rep']] = r['reply']
    if not cells:
        return 1
    print('| Row | Workers | Clean pairs | Lane off (s) | Lane on (s) | Off ÷ on | 95% interval '
          '| Interreduction off → on (s) | Peak RSS off → on (GiB) | Same basis |')
    print('|---|--:|--:|--:|--:|--:|---|---|---|---|')
    for (instance, workers), arms in sorted(cells.items()):
        off, on = arms['lane-off'], arms['lane-on']
        reps = sorted(set(off) & set(on))
        call = {k: {rep: v[rep]['call_ns'] / 1e9 for rep in reps} for k, v in arms.items()}
        ci = bench_stats.paired_ratio(
            bench_stats.paired_ratios(call['lane-off'], call['lane-on']),
            seed=f'{instance}/{workers}')

        def median(arm, key):
            return statistics.median(key(arm[rep]) for rep in reps)

        stage = [median(x, lambda r: r['counters']['interreduction_ns'] / 1e9) for x in (off, on)]
        rss = [median(x, lambda r: r['call_peak_rss_bytes'] / GIB) for x in (off, on)]
        same = len({v[rep]['basis_sha256'] for v in (off, on) for rep in reps}) == 1
        print(f"| {instance} | {workers} | {len(reps)} "
              f"| {statistics.median(call['lane-off'].values()):.2f} "
              f"| {statistics.median(call['lane-on'].values()):.2f} | {ci.median:.3f} "
              f"| {ci.lo:.3f}–{ci.hi:.3f} | {stage[0]:.2f} → {stage[1]:.2f} "
              f"| {rss[0]:.2f} → {rss[1]:.2f} | {'yes' if same else 'NO'} |")
    return 0


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='verb', required=True)
    e = sub.add_parser('extract')
    e.add_argument('job_dirs', nargs='+')
    e.add_argument('--out', required=True)
    t = sub.add_parser('table')
    t.add_argument('records')
    a = p.parse_args()
    return extract(a) if a.verb == 'extract' else table(a)


if __name__ == '__main__':
    sys.exit(main())
