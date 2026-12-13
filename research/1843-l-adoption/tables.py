#!/usr/bin/env python3
"""Records and tables of M43's adoption reads of packages L (#1843, #1840) and K (#1874).

    tables.py extract JOB_DIR [JOB_DIR ...] --out records.jsonl.gz    one line per attempt
    tables.py tables records.jsonl.gz --pair ARM=BASELINE [--pair ...] [--label L ...]

Every arm is Z0's binary with other flags, so a ratio is one binary, two arms, paired by
repetition inside one job (`tools/bench_stats.py`). A sample is an attempt whose reply is
`complete` and that the job's mode did not flag. The clock is `call_ns`, the library call. Peak
memory is the attempt cgroup's, as package A read the memory gate's denominator. A `stages` arm
attributes time (`remainder_stages`) and is paired only with the other `stages` arm.
"""
import argparse
import collections
import gzip
import json
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'tools'))
import bench_stats as bs  # noqa: E402

GIB = 2 ** 30
KEEP = ('route', 'team', 'call_peak_rss_bytes', 'basis_elements', 'stages', 'remainder_stages',
        'counters', 'lane_batches', 'batches', 'error')


def blob(journal, digest):
    path = journal / 'blobs' / f'{digest}.gz'
    return gzip.open(path, 'rt', errors='replace').read() if path.exists() else ''


def attempt(job_dir, manifest, line):
    cell, meta = line['cell'], line['metadata']
    contamination = meta.get('contamination') or {}
    verdict, metrics = contamination.get('verdict') or {}, contamination.get('metrics') or {}
    arm = next(a for a in manifest['arms'] if a['name'] == cell['arm'])
    text = blob(job_dir / 'journal', line['stdout']).strip()
    try:
        reply = json.loads(text.splitlines()[-1]) if text else {}
    except ValueError:
        reply = {}
    lane = job_dir / 'lane'
    out = dict(
        job=job_dir.name, label=manifest['context'].get('job'), issue=manifest['context'].get('issue'),
        instance=cell['instance'], arm=cell['arm'], workers=cell['workers'], rep=cell['rep'],
        commit=arm['commit'], binary_sha256=arm['sha256'], argv=arm['argv'],
        cpus=lane.read_text().strip() if lane.is_file() else manifest['run']['cpus'],
        exit=meta.get('exit'), stop=meta.get('stop'), process_wall_ns=meta.get('process_wall_ns'),
        peak_bytes=(meta.get('cgroup') or {}).get('memory_peak_bytes') or meta.get('solver_peak_rss_bytes'),
        solver_peak_rss_bytes=meta.get('solver_peak_rss_bytes'),
        mode=contamination.get('mode') or manifest.get('mode'), flagged=bool(verdict.get('contaminated')),
        reasons=verdict.get('reasons'), rest_load=metrics.get('rest_load'), load1=metrics.get('load1'),
        compilers=metrics.get('compilers'), median_khz=(meta.get('freq') or {}).get('median_khz'),
        clock_ns=reply.get('call_ns'), status=reply.get('status') or 'no-reply',
        digest=reply.get('basis_sha256'))
    out.update({k: reply[k] for k in KEEP if reply.get(k) is not None})
    out['complete'] = out['status'] == 'complete' and out['clock_ns'] is not None
    return out


def extract(a):
    records = []
    for job_dir in map(pathlib.Path, a.job_dirs):
        manifest = json.loads((job_dir / 'manifest.json').read_text())
        for text in (job_dir / 'journal' / 'journal.jsonl').read_text().splitlines():
            line = json.loads(text)
            if line.get('kind') == 'exit':
                records.append(attempt(job_dir, manifest, line))
    with gzip.open(a.out, 'wt') as f:
        for r in records:
            f.write(json.dumps(r, sort_keys=True) + '\n')
    wall = sum(r['process_wall_ns'] or 0 for r in records) / 3.6e12
    print(f'{len(records)} attempts, {sum(r["complete"] for r in records)} complete, '
          f'{sum(r["flagged"] for r in records)} flagged, {wall:.3f} h of child wall', file=sys.stderr)


def value(record, key):
    for part in key.split('.'):
        record = (record or {}).get(part)
    return record


def median(values, scale=1e9, digits=3):
    values = [v for v in values if v is not None]
    return f'{statistics.median(values) / scale:.{digits}f}' if values else '–'


def ratio_cell(cand, base, seed):
    ratios = bs.paired_ratios(cand, base)
    if not ratios:
        return 0, '–', '–'
    ci = bs.paired_ratio(ratios, seed=seed)
    text = f'{ci.median:.3f} [{ci.lo:.3f}, {ci.hi:.3f}]' if len(ratios) > 1 else f'{ci.median:.3f}'
    return len(ratios), text, f'{min(ratios):.3f}–{max(ratios):.3f}'


def jobs_table(records):
    print('## 0. Jobs\n')
    print('| Job | Label | Mode | CPUs | Attempts | Complete | Flagged | Child wall (min) | Load on the other CPUs |')
    print('|---|---|---|---|--:|--:|--:|--:|---|')
    by_job = collections.defaultdict(list)
    for r in records:
        by_job[r['job']].append(r)
    total = 0
    for job, rs in by_job.items():
        wall = sum(r['process_wall_ns'] or 0 for r in rs) / 6e10
        total += wall
        loads = [r['rest_load'] for r in rs if r.get('rest_load') is not None]
        span = f'{min(loads):.0f}–{max(loads):.0f}' if loads else '–'
        print(f"| `{job}` | {rs[0]['label']} | {rs[0]['mode']} | {rs[0]['cpus']} | {len(rs)} | "
              f"{sum(r['complete'] for r in rs)} | {sum(r['flagged'] for r in rs)} | {wall:.1f} | {span} |")
    print(f'\nChild wall in all: {total / 60:.2f} hours.\n')


def tables(a):
    records = [json.loads(line) for line in gzip.open(a.records, 'rt')]
    if a.label:
        records = [r for r in records if any(label in (r.get('label') or '') for label in a.label)]
    jobs_table(records)
    cells = collections.defaultdict(list)
    for r in records:
        cells[(r['instance'], r['workers'], r['arm'])].append(r)
    kept = {k: [r for r in rs if r['complete'] and not r['flagged']] for k, rs in cells.items()}
    print('## 1. Cells\n')
    print('| Row | Workers | Arm | Kept / run | Call (s) | Remainder (s) | Criteria (s) | Pairs (s) | '
          'Team (s) | Peak GiB | Route | Digests |')
    print('|---|--:|---|--:|--:|--:|--:|--:|--:|--:|---|---|')
    for (instance, workers, arm), rs in sorted(cells.items()):
        k = kept[(instance, workers, arm)]
        peak = [r['peak_bytes'] for r in k if r.get('peak_bytes')]
        stage = lambda key: median([value(r, f'remainder_stages.{key}') for r in k], digits=2)  # noqa: E731
        print(f"| `{instance}` | {workers} | {arm} | {len(k)} / {len(rs)} | "
              f"{median([r['clock_ns'] for r in k], digits=4 if workers == 1 else 3)} | "
              f"{stage('remainder_ns')} | {stage('criteria_ns')} | {stage('pairs_ns')} | {stage('pairs_team_ns')} | "
              f"{f'{max(peak) / GIB:.2f}' if peak else '–'} | "
              f"{', '.join(sorted({str(r.get('route')) for r in rs}))} | "
              f"{', '.join(sorted({(r.get('digest') or '–')[:12] for r in k}))} |")
    print('\n## 2. Ratios, paired by repetition inside a job\n')
    print('| Row | Workers | Arm ÷ baseline | Pairs | Call: median [95% interval] | min–max | '
          'Peak memory: median ratio | Remainder: median ratio |')
    print('|---|--:|---|--:|---|---|--:|--:|')
    key = lambda r: f"{r['job']}:{r['rep']}"  # noqa: E731
    pick = lambda rs, field: {key(r): value(r, field) for r in rs if value(r, field)}  # noqa: E731
    wanted = [tuple(item.split('=')) for item in a.pair]
    for (instance, workers, arm), k in sorted(kept.items()):
        for baseline in [b for c, b in wanted if c == arm and kept.get((instance, workers, b))]:
            base = kept[(instance, workers, baseline)]
            n, text, span = ratio_cell(pick(k, 'clock_ns'), pick(base, 'clock_ns'),
                                       f'{instance} {workers} {arm} {baseline}')
            peaks = bs.paired_ratios(pick(k, 'peak_bytes'), pick(base, 'peak_bytes'))
            rest = bs.paired_ratios(pick(k, 'remainder_stages.remainder_ns'),
                                    pick(base, 'remainder_stages.remainder_ns'))
            print(f"| `{instance}` | {workers} | {arm} ÷ {baseline} | {n} | {text} | {span} | "
                  f"{f'{statistics.median(peaks):.3f}' if peaks else '–'} | "
                  f"{f'{statistics.median(rest):.3f}' if rest else '–'} |")
    print('\n## 3. Digests\n')
    rows = collections.defaultdict(set)
    for r in records:
        if r['complete']:
            rows[r['instance']].add(r['digest'])
    one = sum(len(v) == 1 for v in rows.values())
    print(f'{len(rows)} rows completed an attempt; {one} returned one basis digest from every arm and count.')
    for instance, digests in sorted(rows.items()):
        if len(digests) != 1:
            print(f'- `{instance}`: {sorted(digests)}')


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    e = sub.add_parser('extract')
    e.add_argument('job_dirs', nargs='+')
    e.add_argument('--out', required=True)
    t = sub.add_parser('tables')
    t.add_argument('records')
    t.add_argument('--pair', action='append', required=True, metavar='ARM=BASELINE',
                   help='a ratio to print: ARM over BASELINE, wherever a cell holds both')
    t.add_argument('--label', action='append', default=[], help='keep jobs whose label contains this')
    a = p.parse_args()
    (extract if a.command == 'extract' else tables)(a)


if __name__ == '__main__':
    main()
