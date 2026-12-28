#!/usr/bin/env python3
"""#2555: records and tables of the study's publication jobs.

    tables.py extract JOB_DIR... --out records.jsonl.gz
    tables.py tables records.jsonl.gz > tables.md

A row is an arm beside the `z0` arm of the same job, paired per repetition on the engine's
`call_ns` and on the solver's peak resident size, over the pairs whose two attempts are complete
and unflagged. The
second table divides each arm of a job with more than two by the arm before it in the manifest.
"""
import argparse
import collections
import gzip
import json
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / 'tools'))
import bench_stats as bs  # noqa: E402

GIB = 1 << 30


def extract(a):
    records = []
    for job_dir in a.job_dirs:
        manifest = json.loads((job_dir / 'manifest.json').read_text())
        label = manifest['context']['job']
        order = [arm['name'] for arm in manifest['arms']]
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
            attempt = f"{job_dir.name}:{line['index']}:{tries[line['index']]}"
            tries[line['index']] += 1
            cell, meta = line['cell'], line['metadata']
            verdict = (meta.get('contamination') or {}).get('verdict') or {}
            blob = job_dir / 'journal' / 'blobs' / f"{line['stdout']}.gz"
            text = gzip.open(blob).read().decode().strip()
            try:
                reply = json.loads(text.splitlines()[-1]) if text else {}
            except ValueError:
                reply = {}
            reasons = session.get(attempt) or (verdict.get('reasons') if verdict.get('contaminated') else None)
            records.append(dict(
                job=job_dir.name, label=label, attempt=attempt, instance=cell['instance'],
                arm=cell['arm'], arm_index=order.index(cell['arm']), workers=cell['workers'],
                rep=cell['rep'],
                process_wall_ns=meta.get('process_wall_ns'),
                peak_bytes=meta.get('solver_peak_rss_bytes'), call_ns=reply.get('call_ns'),
                digest=reply.get('basis_sha256'), route=reply.get('route'),
                complete=reply.get('status') == 'complete' and reply.get('call_ns') is not None,
                flagged=bool(reasons), reasons=reasons))
    with gzip.open(a.out, 'wt') as f:
        for r in records:
            f.write(json.dumps(r, sort_keys=True) + '\n')
    wall = sum(r['process_wall_ns'] or 0 for r in records) / 1e9
    print(f'{len(records)} attempts, {sum(r["complete"] for r in records)} complete, '
          f'{sum(r["flagged"] for r in records)} flagged, {wall:.0f} s of child wall', file=sys.stderr)


def show(ci):
    return f'{ci.median:.3f} [{ci.lo:.3f}, {ci.hi:.3f}]'


def tables(a):
    records = [json.loads(line) for line in gzip.open(a.records, 'rt')]
    cells = collections.defaultdict(lambda: collections.defaultdict(dict))
    for r in records:
        if r['complete'] and not r['flagged']:
            cells[(r['label'], r['instance'], r['workers'])][r['arm']][r['rep']] = r
    flagged = sum(r['flagged'] for r in records)
    wall = sum(r['process_wall_ns'] or 0 for r in records) / 1e9
    print(f'{len(records)} attempts, {flagged} flagged, {wall:.0f} s of child wall.\n')
    print('| Job | Row | Arm | Pairs | Z0 (s) | Arm (s) | Arm ÷ Z0 [95%] | Worst pair | '
          'Peak, Z0 / arm (GiB) | Peak ratio, median / worst | One digest |')
    print('|---|---|---|--:|--:|--:|--:|--:|--:|--:|---|')
    for (label, instance, workers), arms in sorted(cells.items()):
        z0 = arms.get('z0', {})
        for name, reps in arms.items():
            if name == 'z0':
                continue
            shared = sorted(set(reps) & set(z0))
            if not shared:
                continue
            clock = [reps[k]['call_ns'] / z0[k]['call_ns'] for k in shared]
            peak = [reps[k]['peak_bytes'] / z0[k]['peak_bytes'] for k in shared]
            ci = bs.paired_ratio(clock, seed=f'{label} {instance} {name}')
            digests = {r['digest'] for k in shared for r in (reps[k], z0[k])}
            med = lambda rows, key: statistics.median(r[key] for r in rows)  # noqa: E731
            print(f"| `{label}` | `{instance}` | `{name}` | {len(shared)} | "
                  f"{med([z0[k] for k in shared], 'call_ns') / 1e9:.3f} | "
                  f"{med([reps[k] for k in shared], 'call_ns') / 1e9:.3f} | {show(ci)} | {max(clock):.3f} | "
                  f"{med([z0[k] for k in shared], 'peak_bytes') / GIB:.2f} / "
                  f"{med([reps[k] for k in shared], 'peak_bytes') / GIB:.2f} | "
                  f"{statistics.median(peak):.3f} / {max(peak):.3f} | "
                  f"{'yes' if len(digests) == 1 else 'no: ' + str(len(digests))} |")

    print('\n| Job | Row | Arm | ÷ the arm before | Pairs | Ratio [95%] |')
    print('|---|---|---|---|--:|--:|')
    for (label, instance, workers), arms in sorted(cells.items()):
        names = sorted(arms, key=lambda name: next(iter(arms[name].values()))['arm_index'])
        if len(names) < 3:
            continue
        for before, name in zip(names, names[1:]):
            shared = sorted(set(arms[name]) & set(arms[before]))
            if not shared:
                continue
            step = [arms[name][k]['call_ns'] / arms[before][k]['call_ns'] for k in shared]
            ci = bs.paired_ratio(step, seed=f'{label} {instance} {name} {before}')
            print(f'| `{label}` | `{instance}` | `{name}` | `{before}` | {len(shared)} | {show(ci)} |')


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest='command', required=True)
    e = sub.add_parser('extract')
    e.add_argument('job_dirs', nargs='+', type=pathlib.Path)
    e.add_argument('--out', required=True)
    e.set_defaults(run=extract)
    t = sub.add_parser('tables')
    t.add_argument('records')
    t.set_defaults(run=tables)
    a = parser.parse_args()
    a.run(a)


if __name__ == '__main__':
    main()
