#!/usr/bin/env python3
"""Records and tables of Z0's confirmation read (#1732).

    tables.py extract JOB_DIR [JOB_DIR ...] --out records.jsonl.gz   one line per attempt
    tables.py tables records.jsonl.gz > tables.md

A record's clock is the library call (plan §1): Zeebra's `call_ns`, grobx's `solve_ns`, msolve's
F4 `overall(elapsed)`. The process wall and the attempt's peak memory (its cgroup's) are kept
beside it. A sample is an attempt that completed and was not flagged. A cell's time is the median
of at least two samples; a cell read once is printed with `¹`. The answer digest is
`reduced-basis-v1` for every engine, so one row has one digest when the engines agree.
"""
import argparse
import collections
import concurrent.futures
import gzip
import importlib.util
import json
import math
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
COUNTS = (1, 8, 16, 32, 64)
SCORES = (('W31', ('m31', 'babybear'), 'grobx'), ('W64', ('w59', 'goldilocks'), 'grobx'),
          ('WS, against msolve', ('gf31', 'gf2', 'gamba'), 'msolve'),
          ('WS, against grobx', ('gf31', 'gf2', 'gamba'), 'grobx'))


def panel():
    spec = importlib.util.spec_from_file_location(
        'panel', HERE.parent / '1351-small-prime-panel' / 'panel.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def blob(journal, digest):
    path = journal / 'blobs' / f'{digest}.gz'
    return gzip.open(path, 'rt', errors='replace').read() if path.exists() else ''


def attempt(args):
    job_dir, line, record_path = args
    journal = pathlib.Path(job_dir) / 'journal'
    cell, meta = line['cell'], line['metadata']
    library = cell['arm'].split('-')[0]
    out = dict(job=pathlib.Path(job_dir).name, instance=cell['instance'], arm=cell['arm'],
               library=library, workers=cell['workers'], rep=cell['rep'], exit=meta['exit'],
               stop=meta.get('stop'), process_wall_ns=meta.get('process_wall_ns'),
               peak_bytes=(meta.get('cgroup') or {}).get('memory_peak_bytes'),
               peak_rss_bytes=meta.get('observed_peak_rss_bytes'),
               mode=meta['contamination']['mode'],
               flagged=meta['contamination']['verdict']['contaminated'],
               reasons=meta['contamination']['verdict']['reasons'],
               median_khz=(meta.get('freq') or {}).get('median_khz'),
               placement=(meta.get('session') or {}).get('placement'),
               call_ns=None, digest=None, route=None, status=None)
    stdout = blob(journal, line['stdout'])
    if library == 'msolve':
        p = panel()
        out['call_ns'] = p.engine_clock('msolve-exact', 'T1', '', blob(journal, line['stderr']))
        if meta['exit'] == 0:
            record = json.loads(pathlib.Path(record_path).read_text())[0]
            try:
                out['digest'] = p.text_answer('T1', stdout, record)
            except Exception as error:  # a truncated basis is no answer, and is recorded as none
                out['status'] = f'unparsed: {type(error).__name__}'
        out['status'] = out['status'] or ('complete' if out['digest'] else 'no-answer')
    else:
        try:
            reply = json.loads(stdout)
        except ValueError:
            reply = {}
        if library == 'zeebra':
            out.update(call_ns=reply.get('call_ns'), digest=reply.get('basis_sha256'),
                       route=reply.get('route'), status=reply.get('status'),
                       error=reply.get('error'), basis_elements=reply.get('basis_elements'),
                       peak_live_entries=reply.get('peak_live_entries'))
        else:
            out.update(call_ns=reply.get('solve_ns'), digest=reply.get('basis_reduced_v1'),
                       status='complete' if reply.get('basis_reduced_v1') else
                       (reply.get('stopped') or 'no-answer'))
    out['complete'] = out['status'] == 'complete' and out['call_ns'] is not None
    return out


def extract(a):
    work = []
    for job_dir in a.job_dirs:
        job_dir = pathlib.Path(job_dir)
        manifest = json.loads((job_dir / 'manifest.json').read_text())
        records = {i['name']: i['inputs']['record']['path'] for i in manifest['instances']}
        for text in (job_dir / 'journal' / 'journal.jsonl').read_text().splitlines():
            line = json.loads(text)
            if line.get('kind') == 'exit':
                work.append((str(job_dir), line, records[line['cell']['instance']]))
    with concurrent.futures.ProcessPoolExecutor(max_workers=a.jobs) as pool:
        records = list(pool.map(attempt, work))
    with gzip.open(a.out, 'wt') as f:
        for r in records:
            f.write(json.dumps(r, sort_keys=True) + '\n')
    print(f'{len(records)} attempts, {sum(r["complete"] for r in records)} complete, '
          f'{sum(r["flagged"] for r in records)} flagged', file=sys.stderr)


def cells(records):
    """{(instance, library, workers): (seconds, samples, peak bytes)}."""
    samples = collections.defaultdict(list)
    for r in records:
        if r['complete'] and not r['flagged']:
            samples[(r['instance'], r['library'], r['workers'])].append(r)
    return {k: (statistics.median(x['call_ns'] for x in v) / 1e9, len(v),
                max(x['peak_bytes'] or x['peak_rss_bytes'] or 0 for x in v))
            for k, v in samples.items()}


def show(cell):
    return '–' if cell is None else f'{cell[0]:.1f}' + ('¹' if cell[1] < 2 else '')


def fastest(t, instance, library):
    hits = [(t[(instance, library, w)][0], w) for w in COUNTS if (instance, library, w) in t]
    return min(hits) if hits else (None, None)


def tables(path):
    records = [json.loads(line) for line in gzip.open(path, 'rt')]
    t = cells(records)
    instances = sorted({r['instance'] for r in records})
    out = ['# #1732: Z0 confirmation read', '',
           'Generated by `tables.py tables` from `records.jsonl.gz`. Zeebra `8acc419b`, '
           '`m34_matrix --engine adaptive --memory-ceiling`; grobx 0.202.1 `exact_reduction`; '
           'msolve 0.11.0 `-g 2 -l 2`. Times are the library call, seconds, median of the clean '
           'repetitions; `¹` marks a cell read once; `–` is no completed clean attempt.', '',
           '## 0. Sessions', '']
    by_job = collections.defaultdict(list)
    for r in records:
        by_job[r['job']].append(r)
    out += ['| Job | Mode | Attempts | Complete | Flagged |', '|---|---|--:|--:|--:|']
    for job, rs in sorted(by_job.items()):
        out.append(f"| `{job}` | {rs[0]['mode']} | {len(rs)} | {sum(r['complete'] for r in rs)} "
                   f"| {sum(r['flagged'] for r in rs)} |")
    digests = collections.defaultdict(set)
    for r in records:
        if r['digest']:
            digests[r['instance']].add(r['digest'])
    split = sorted(i for i, d in digests.items() if len(d) > 1)
    out += ['', f'**Answers.** {len(digests)} rows answered; rows with more than one digest: '
            f'{", ".join(split) or "none"}.', '']
    stops = collections.Counter((r['instance'], r['arm'], r['workers'], r['stop'] or r['status'])
                                for r in records if not r['complete'])
    if stops:
        out += ['**Attempts that did not complete:**', '']
        out += [f'- {i}, {arm} at {w}: {why} × {n}' for (i, arm, w, why), n in sorted(stops.items())]
        out.append('')
    for n, (title, library) in enumerate((('Zeebra', 'zeebra'), ('grobx', 'grobx'),
                                          ('msolve', 'msolve')), 1):
        out += [f'## {n}. {title}: library call, seconds', '',
                '| Row | ' + ' | '.join(str(w) for w in COUNTS) + ' | Peak GiB |',
                '|---|' + '--:|' * (len(COUNTS) + 1)]
        for i in instances:
            row = [t.get((i, library, w)) for w in COUNTS]
            if not any(row):
                continue
            peak = max(c[2] for c in row if c) / 2**30
            out.append(f'| {i} | ' + ' | '.join(show(c) for c in row) + f' | {peak:.1f} |')
        out.append('')
    out += ['## 4. Zeebra ÷ comparand at the same count, and each at its fastest', '',
            '| Row | Comparand | ' + ' | '.join(str(w) for w in COUNTS)
            + ' | Fastest ÷ fastest | Zeebra at | Comparand at |', '|---|---|' + '--:|' * (len(COUNTS) + 3)]
    best = {}
    for i in instances:
        for library in ('grobx', 'msolve'):
            ratios = [(t[(i, 'zeebra', w)][0] / t[(i, library, w)][0])
                      if (i, 'zeebra', w) in t and (i, library, w) in t else None for w in COUNTS]
            (z, zw), (c, cw) = fastest(t, i, 'zeebra'), fastest(t, i, library)
            if not z or not c:
                continue
            best[(i, library)] = z / c
            out.append(f'| {i} | {library} | ' + ' | '.join('–' if r is None else f'{r:.2f}' for r in ratios)
                       + f' | {z / c:.2f} | {zw} | {cw} |')
    out += ['', '## 5. Scores', '',
            'A score is the geometric mean over its rows of Zeebra ÷ comparand, each at its fastest '
            'count read. Under 1.00 Zeebra leads.', '', '| Score | Rows | Geometric mean | Worst row |',
            '|---|--:|--:|---|']
    for title, fields, library in SCORES:
        rows = {i: v for (i, lib), v in best.items() if lib == library and i.split('/')[0] in fields}
        if rows:
            worst = max(rows, key=rows.get)
            mean = math.exp(sum(math.log(v) for v in rows.values()) / len(rows))
            out.append(f'| {title} | {len(rows)} | {mean:.2f} | {worst} {rows[worst]:.2f} |')
    out += ['', '## 6. Zeebra scaling', '',
            '| Row | 8 ÷ 1 | 16 ÷ 8 | 32 ÷ 8 | 64 ÷ 8 | Fastest count |', '|---|--:|--:|--:|--:|--:|']
    for i in instances:
        def ratio(a, b):
            if (i, 'zeebra', a) in t and (i, 'zeebra', b) in t:
                return f"{t[(i, 'zeebra', a)][0] / t[(i, 'zeebra', b)][0]:.2f}"
            return '–'
        out.append(f'| {i} | {ratio(8, 1)} | {ratio(16, 8)} | {ratio(32, 8)} | {ratio(64, 8)} '
                   f"| {fastest(t, i, 'zeebra')[1]} |")
    print('\n'.join(out))


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    e = sub.add_parser('extract')
    e.add_argument('job_dirs', nargs='+')
    e.add_argument('--out', required=True)
    e.add_argument('--jobs', type=int, default=16)
    sub.add_parser('tables').add_argument('records')
    a = p.parse_args()
    extract(a) if a.command == 'extract' else tables(a.records)


if __name__ == '__main__':
    main()
