#!/usr/bin/env python3
"""Extract and tabulate the conversion ladder and the point rows (#1452).

    tables.py extract JOB_DIR... --out records.jsonl.gz
    tables.py table records.jsonl.gz

`extract` keeps one line per attempt of a `bench-job` directory: the cell, the runner's verdict
and the whole reply. `table` prints one line per attempt: the outcome, the route, the seconds in
the grevlex basis, the conversion and the root search, the conversion's own stages, and peak
RSS. A returned point is checked against the original statement by `tools/permutation_models.py`,
which shares no evaluation code with the equations, and so is each one-coordinate mutation of it.
"""
import argparse
import gzip
import json
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / 'tools'))
import permutation_corpus  # noqa: E402
import permutation_models  # noqa: E402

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
            records.append(dict(
                job=job_dir.name, instance=cell['instance'], arm=cell['arm'],
                workers=cell['workers'], rep=cell['rep'], exit=meta['exit'],
                stop=meta.get('stop'), process_wall_ns=meta.get('process_wall_ns'),
                cgroup_peak_bytes=(meta.get('cgroup') or {}).get('memory_peak_bytes'),
                mode=meta['contamination']['mode'],
                flagged=meta['contamination']['verdict']['contaminated'],
                reasons=meta['contamination']['verdict']['reasons'], reply=reply))
    with gzip.open(a.out, 'wt', compresslevel=9) as f:
        for r in records:
            f.write(json.dumps(r, sort_keys=True) + '\n')
    print(f'{len(records)} attempts, {sum(r["flagged"] for r in records)} flagged',
          file=sys.stderr)
    return 0


def seconds(value):
    return '' if value is None else f'{value / 1e9:.1f}'


def point(instance, reply):
    """The `Point` cell: what the search returned, and the independent verifier's answer."""
    if reply.get('point') != 'found':
        return reply.get('point') or ''
    field, _, name = instance.partition('/')
    name = name.removeprefix('pt-')
    statement = permutation_corpus.statement(name, field)
    x = permutation_corpus.point(name, field, [int(c) for c in reply['coordinates']])
    p = int(permutation_models.parse(statement)[1])
    mutated = any(permutation_models.accepts(statement, x[:i] + [(x[i] + 1) % p] + x[i + 1:])
                  for i in range(len(x)))
    if permutation_models.accepts(statement, x) and not mutated:
        return 'found, verified'
    return 'found, NOT VERIFIED'


def table(a):
    with gzip.open(a.records, 'rt') as f:
        records = [json.loads(text) for text in f]
    if not records:
        return 1
    print('| Row | Job | Workers | Outcome | Basis route | D | Call (s) | Basis (s) | Conversion (s) '
          '| Search (s) | Conversion route | Operators (s) | Dependence (s) | Sequence (s) '
          '| Reconstruction (s) | Operator GiB | Peak RSS (GiB) | Point |')
    print('|---|---|--:|---|---|--:|--:|--:|--:|--:|---|--:|--:|--:|--:|--:|--:|---|')
    for r in sorted(records, key=lambda r: (r['instance'], r['workers'], r['job'])):
        y = r['reply']
        g = y.get('fglm') or {}
        outcome = y.get('status') or f"no reply ({r.get('stop') or r['exit']})"
        if y.get('error'):
            outcome += f": {y['error']}"
        if g.get('stopped_at'):
            outcome += f" at {g['stopped_at']}"
        route = g.get('route') or ''
        if g.get('wiedemann_fallback'):
            route += f" (Wiedemann declined: {g['wiedemann_fallback']})"
        peak = y.get('call_peak_rss_bytes') or r.get('cgroup_peak_bytes')
        flag = '¹' if r['flagged'] else ''
        print(f"| {r['instance']}{flag} | {r['job']} | {r['workers']} | {outcome} | {y.get('route', '')} "
              f"| {g.get('quotient_dimension', '')} | {seconds(y.get('call_ns'))} "
              f"| {seconds(y.get('grevlex_ns'))} | {seconds(y.get('fglm_ns'))} "
              f"| {seconds(y.get('search_ns'))} | {route} "
              f"| {seconds(g.get('operator_construction_ns'))} | {seconds(g.get('dependence_ns'))} "
              f"| {seconds(g.get('scalar_sequence_ns'))} "
              f"| {seconds(g.get('scalar_reconstruction_ns'))} "
              f"| {g.get('operator_bytes', 0) / GIB:.2f} | {(peak or 0) / GIB:.2f} "
              f"| {point(r['instance'], y)} |")
    if any(r['flagged'] for r in records):
        print('\n¹ the runner flagged the attempt.')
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
