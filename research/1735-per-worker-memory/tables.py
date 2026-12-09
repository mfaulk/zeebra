#!/usr/bin/env python3
"""Tabulate package M's heap count (#1735) from `runs.jsonl` or `runs.jsonl.gz`.

    tables.py RUNS

One line per (row, worker count): the heap peak, the bytes other threads held at that peak, the
other threads' own peak, and the process peak RSS, with the other threads' share of each.
"""
import gzip
import json
import sys

GIB = 1 << 30


def load(path):
    opener = gzip.open if path.endswith('.gz') else open
    with opener(path, 'rt') as f:
        return [json.loads(line) for line in f if line.strip()]


def main():
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    runs = load(sys.argv[1])
    if not runs:
        return 1
    print('| Row | Workers | Status | Route | Call s | Heap peak GiB | Others at peak GiB '
          '| Others peak GiB | Peak RSS GiB | Others at peak ÷ heap | Others peak ÷ RSS |')
    print('|---|---:|---|---|---:|---:|---:|---:|---:|---:|---:|')
    for run in runs:
        r = run['reply']
        heap = r.get('heap_peak_bytes')
        if heap is None:
            print(f"| {run['row']} | {run['workers']} | {r.get('status')} | | | | | | | | |")
            continue
        at_peak = r['heap_other_threads_at_peak_bytes']
        others = r['heap_peak_other_threads_bytes']
        rss = r.get('call_peak_rss_bytes') or 0
        share = f'{100 * others / rss:.1f}%' if rss else ''
        print(f"| {run['row']} | {run['workers']} | {r.get('status')} | {r.get('route', 'sig')} "
              f"| {r.get('call_ns', 0) / 1e9:.1f} | {heap / GIB:.3f} | {at_peak / GIB:.3f} "
              f"| {others / GIB:.3f} | {rss / GIB:.3f} | {100 * at_peak / heap:.1f}% | {share} |")
    return 0


if __name__ == '__main__':
    sys.exit(main())
