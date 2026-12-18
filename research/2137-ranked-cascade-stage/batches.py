#!/usr/bin/env python3
"""Per-batch table of a stopped or finished 9x9 attempt, from the reply `m34_matrix` kept in a bench-job journal.

    batches.py JOB_DIR [JOB_DIR ...] [--json OUT]

Prints one markdown table per job: degree, matrix shape, nonzeros, the batch's elimination and bookkeeping
clocks, its wall, cumulative wall, and whether it completed. The last batch of a stopped attempt is the one
open at the stop. With --json, also writes the rows (one object per job) for the note's model.
"""
import argparse
import gzip
import json
import pathlib


def reply(job_dir):
    for line in (job_dir / 'journal' / 'journal.jsonl').read_text().splitlines():
        x = json.loads(line)
        if x.get('kind') == 'exit':
            text = gzip.open(job_dir / 'journal' / 'blobs' / f"{x['stdout']}.gz", 'rt').read()
            return json.loads(text), x['metadata']
    raise SystemExit(f'{job_dir}: no exit line')


def find_batches(obj):
    """The list of per-batch dicts, wherever the reply nests it."""
    if isinstance(obj, list) and obj and isinstance(obj[0], dict) and 'degree' in obj[0] and 'wall_ns' in obj[0]:
        return obj
    if isinstance(obj, dict):
        for v in obj.values():
            got = find_batches(v)
            if got:
                return got
    if isinstance(obj, list):
        for v in obj:
            got = find_batches(v)
            if got:
                return got
    return None


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job_dirs', nargs='+')
    p.add_argument('--json')
    a = p.parse_args()
    out = {}
    for job in map(pathlib.Path, a.job_dirs):
        r, meta = reply(job)
        rows = find_batches(r) or []
        hb = meta.get('heartbeat') or {}
        out[job.name] = dict(status=r.get('status'), peak_rss_bytes=r.get('peak_rss_bytes'),
                             cgroup_peak_bytes=(meta.get('cgroup') or {}).get('memory_peak_bytes'),
                             main_ns=r.get('main_ns'), heartbeat=hb.get('counts'),
                             batches=[{k: b.get(k) for k in ('degree', 'rows', 'columns', 'reducer_rows', 'selected',
                                                              'matrix_entries', 'elimination_ns', 'bookkeeping_ns',
                                                              'symbolic_ns', 'wall_ns', 'pending', 'completed')}
                                      for b in rows])
        print(f"## `{job.name}`: status {r.get('status')}, peak RSS {(r.get('peak_rss_bytes') or 0) / 2**30:.1f} GiB, "
              f"main {(r.get('main_ns') or 0) / 1e9:,.0f} s\n")
        print('| # | Degree | Rows | Columns | Entries (M) | Elimination (s) | Bookkeeping (s) | Wall (s) | Cumulative (s) | Done |')
        print('|--:|--:|--:|--:|--:|--:|--:|--:|--:|---|')
        cum = 0
        for i, b in enumerate(rows):
            cum += (b.get('wall_ns') or 0) / 1e9
            print(f"| {i} | {b['degree']} | {b.get('rows', 0):,} | {b.get('columns', 0):,} | "
                  f"{(b.get('matrix_entries') or 0) / 1e6:,.0f} | {(b.get('elimination_ns') or 0) / 1e9:,.0f} | "
                  f"{(b.get('bookkeeping_ns') or 0) / 1e9:,.0f} | {(b.get('wall_ns') or 0) / 1e9:,.0f} | {cum:,.0f} | "
                  f"{'yes' if b.get('completed') else '**open**'} |")
        print()
    if a.json:
        pathlib.Path(a.json).write_text(json.dumps(out, indent=1) + '\n')


if __name__ == '__main__':
    main()
