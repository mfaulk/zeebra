#!/usr/bin/env python3
"""Records and tables of an M42 adoption read.

    adoption_tables.py extract JOB_DIR [JOB_DIR ...] --out records.jsonl.gz    one line per attempt
    adoption_tables.py tables records.jsonl.gz [--baseline ARM] [--clock KEY] [--label L ...]

`extract` keeps, per attempt, the cell, the harness's verdict and the reply of `m34_matrix`:
the call, the route, the digest, the conversion's stages and the point task's. A sample is an
attempt whose reply is `complete` and that the job's mode did not flag; an attempt the job's wall
ended is `timeout`, with the wall it was given.

`tables` prints one line per cell (row, workers, arm): samples kept, the median of `--clock` in
seconds (`clock_ns` is the library call; `conversion_ns`; `fglm.<stage>_ns`; `point.<stage>_ns`),
the conversion's stages, peak RSS, peak RSS over the operators' bytes, the route, the outcomes and
the digests. With `--baseline`, each arm over that arm, paired by repetition inside one job
(`tools/bench_stats.py`): fewer than nine pairs is a single read and carries no verdict.
"""
import argparse
import collections
import gzip
import json
import pathlib
import statistics
import sys

for parent in pathlib.Path(__file__).resolve().parents:
    if (parent / 'tools' / 'bench_stats.py').is_file():
        sys.path.insert(0, str(parent / 'tools'))
        break
import bench_stats as bs  # noqa: E402

GIB = 2 ** 30


def blob(journal, digest):
    path = journal / 'blobs' / f'{digest}.gz'
    return gzip.open(path, 'rt', errors='replace').read() if path.exists() else ''


def reply_of(text):
    """The reply: the whole of stdout when it is one document, else its last line."""
    text = text.strip()
    for candidate in (text, text.splitlines()[-1] if text else ''):
        try:
            value = json.loads(candidate)
        except ValueError:
            continue
        if isinstance(value, dict):
            return value
    return {}


def attempt(job_dir, manifest, line):
    cell, meta = line['cell'], line['metadata']
    contamination = meta.get('contamination') or {}
    verdict, metrics = contamination.get('verdict') or {}, contamination.get('metrics') or {}
    reply = reply_of(blob(job_dir / 'journal', line['stdout']))
    arm = next(a for a in manifest['arms'] if a['name'] == cell['arm'])
    limits = manifest['run']['limits']
    out = dict(
        job=job_dir.name, label=manifest['context'].get('job'), issue=manifest['context'].get('issue'),
        instance=cell['instance'], arm=cell['arm'], workers=cell['workers'], rep=cell['rep'],
        commit=arm['commit'], binary_sha256=arm['sha256'], argv=arm['argv'],
        lane=(job_dir / 'lane').read_text().strip() if (job_dir / 'lane').is_file() else manifest['run']['cpus'],
        job_wall_seconds=limits.get('wall_seconds'), harness_status=meta.get('status'),
        exit=meta.get('exit'), stop=meta.get('stop'), process_wall_ns=meta.get('process_wall_ns'),
        solver_peak_rss_bytes=meta.get('solver_peak_rss_bytes'), mode=contamination.get('mode'),
        flagged=bool(verdict.get('contaminated')), reasons=verdict.get('reasons'),
        rest_load=metrics.get('rest_load'), load1=metrics.get('load1'), compilers=metrics.get('compilers'),
        benchlock_owners=metrics.get('benchlock_owners'),
        clock_ns=reply.get('call_ns'), status=reply.get('status'), error=reply.get('error'),
        digest=reply.get('lex_sha256') or reply.get('basis_sha256'), route=reply.get('route'),
        team=reply.get('team'), basis_ns=reply.get('grevlex_ns'), conversion_ns=reply.get('fglm_ns'),
        fglm=reply.get('fglm'), point_stages=reply.get('point_stages'), point=reply.get('point'),
        peak_rss_bytes=reply.get('peak_rss_bytes'), basis_elements=reply.get('basis_elements'))
    if out['status'] is None:
        timed_out = (out['process_wall_ns'] or 0) >= (limits.get('wall_seconds') or 1e18) * 1e9
        out['status'] = 'timeout' if timed_out else 'no-reply'
    out['complete'] = out['status'] == 'complete' and (out['clock_ns'] is not None or out['point'] is not None)
    if out['point_stages'] and out['clock_ns'] is None:
        out['clock_ns'] = reply.get('main_ns')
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
    print(f'{len(records)} attempts, {sum(r["complete"] for r in records)} complete, '
          f'{sum(r["flagged"] for r in records)} flagged', file=sys.stderr)


def value(record, clock):
    if clock.startswith('fglm.'):
        return (record.get('fglm') or {}).get(clock[5:])
    if clock.startswith('point.'):
        return (record.get('point_stages') or {}).get(clock[6:])
    return record.get(clock)


def seconds(values):
    values = [v for v in values if v]
    return f'{statistics.median(values) / 1e9:.2f}' if values else '–'


def stage(kept, key):
    return seconds([(r.get('fglm') or {}).get(key) for r in kept])


def tables(a):
    records = [json.loads(line) for line in gzip.open(a.records, 'rt')]
    if a.label:
        records = [r for r in records if any(label in (r.get('label') or '') for label in a.label)]
    cells = collections.defaultdict(list)
    for r in records:
        cells[(r['instance'], r['workers'], r['arm'])].append(r)
    print(f'| Row | Workers | Arm | Kept / run | {a.clock} (s) | Call (s) | Operators (s) | Dependence (s) | '
          'Sequence (s) | Certificate (s) | Peak GiB | Peak ÷ operators | Route | Outcomes | Digests |')
    print('|---|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|---|---|---|')
    for (instance, workers, arm), rs in sorted(cells.items()):
        kept = [r for r in rs if r['complete'] and not r['flagged']]
        peak = [r['solver_peak_rss_bytes'] for r in rs if r.get('solver_peak_rss_bytes')]
        ratio = [r['solver_peak_rss_bytes'] / r['fglm']['operator_bytes'] for r in kept
                 if (r.get('fglm') or {}).get('operator_bytes') and r.get('solver_peak_rss_bytes')]
        outcomes = collections.Counter(
            r['status'] + (f" at {r['job_wall_seconds']} s" if r['status'] == 'timeout' else '')
            + (' flagged' if r['flagged'] else '') for r in rs)
        routes = sorted({str((r.get('fglm') or {}).get('route') or r.get('route'))[:48] for r in rs})
        print(f"| `{instance}` | {workers} | {arm} | {len(kept)} / {len(rs)} | "
              f"{seconds([value(r, a.clock) for r in kept])} | {seconds([r['clock_ns'] for r in kept])} | "
              f"{stage(kept, 'operator_construction_ns')} | {stage(kept, 'dependence_ns')} | "
              f"{stage(kept, 'scalar_sequence_ns')} | {stage(kept, 'scalar_certificate_ns')} | "
              f"{max(peak) / GIB:.2f} | " if peak else '– | ', end='')
        print(f"{statistics.median(ratio):.2f} | " if ratio else '– | ', end='')
        print(f"{', '.join(routes)} | {', '.join(f'{k} ×{v}' for k, v in sorted(outcomes.items()))} | "
              f"{', '.join(sorted({(r.get('digest') or '–')[:12] for r in kept}))} |")
    if not a.baseline:
        return
    print()
    print(f'| Row | Workers | Arm ÷ {a.baseline} | Pairs | Median ratio [95% interval] | Per-pair ratios |')
    print('|---|--:|---|--:|---|---|')
    for (instance, workers, arm), rs in sorted(cells.items()):
        if arm == a.baseline:
            continue
        key = lambda r: f"{r['job']}:{r['rep']}"  # noqa: E731
        base = {key(r): value(r, a.clock) for r in cells.get((instance, workers, a.baseline), ())
                if r['complete'] and not r['flagged'] and value(r, a.clock)}
        cand = {key(r): value(r, a.clock) for r in rs
                if r['complete'] and not r['flagged'] and value(r, a.clock)}
        ratios = bs.paired_ratios(cand, base)
        if not ratios:
            print(f'| `{instance}` | {workers} | {arm} | 0 | – | – |')
            continue
        ci = bs.paired_ratio(ratios, seed=f'{instance} {workers} {arm} {a.baseline}')
        text = f'{ci.median:.3f} [{ci.lo:.3f}, {ci.hi:.3f}]' if len(ratios) > 1 else f'{ci.median:.3f}'
        print(f"| `{instance}` | {workers} | {arm} | {len(ratios)} | {text} | "
              f"{', '.join(f'{x:.3f}' for x in ratios)} |")


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    e = sub.add_parser('extract')
    e.add_argument('job_dirs', nargs='+')
    e.add_argument('--out', required=True)
    t = sub.add_parser('tables')
    t.add_argument('records')
    t.add_argument('--baseline')
    t.add_argument('--clock', default='clock_ns')
    t.add_argument('--label', action='append', default=[], help='keep jobs whose label contains this')
    a = p.parse_args()
    (extract if a.command == 'extract' else tables)(a)


if __name__ == '__main__':
    main()
