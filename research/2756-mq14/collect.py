#!/usr/bin/env python3
"""Cut the #2756 records: grobx's round reports from M48 I's kept panel logs, and Zeebra's staged
replies from a bench-job journal. One JSON line per attempt."""

import argparse
import gzip
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = next(parent for parent in HERE.parents if (parent / "tools" / "research_records").is_dir())
sys.path.insert(0, str(ROOT / "tools"))
from research_records import sha256_file  # noqa: E402

# The driver's reply without its input echo; the report holds every round line.
GROBX_KEYS = ('version', 'revision', 'build', 'threads', 'solve_ns', 'parse_ns', 'stats', 'stopped',
              'flaw', 'exact_reduction', 'basis_reduced_v1', 'call_peak_rss_bytes', 'input_sha256', 'report')


def write(rows, out):
    with gzip.open(out, 'wt') as f:
        for row in rows:
            f.write(json.dumps(row, sort_keys=True) + '\n')


def grobx(args):
    rows = []
    for log in args.logs:
        lines = log.read_text().splitlines()
        reply = json.loads(lines[-1])
        row = {key: reply.get(key) for key in GROBX_KEYS}
        workers, rep = (int(x) for x in log.parent.name.rsplit('-', 2)[-2:])
        row.update(source=str(log), source_sha256=sha256_file(log), workers=workers, rep=rep)
        rows.append(row)
    write(rows, args.out)


def zeebra(args):
    rows = []
    for job in args.jobs:
        blobs = job / 'journal' / 'blobs'
        for line in (job / 'journal' / 'journal.jsonl').read_text().splitlines():
            entry = json.loads(line)
            if entry.get('kind') != 'exit':
                continue
            meta = entry['metadata']
            with gzip.open(blobs / f"{entry['stdout']}.gz", 'rt') as f:
                text = f.read()
            reply = json.loads(text) if text.strip() else None
            rows.append(dict(job=job.name, cell=entry['cell'], attempt=meta['attempt_id'],
                             exit=meta['exit'], wall_seconds=meta['wall_seconds'],
                             cpu_seconds=meta['cpu_seconds'], cpus=meta['cpus'], freq=meta['freq'],
                             binary_sha256=meta['binary_sha256'], argv=meta['argv'][1:],
                             solver_peak_rss_bytes=meta['solver_peak_rss_bytes'], reply=reply))
    write(rows, args.out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    g = sub.add_parser('grobx', help="kept comparand.log files, named <row>-<workers>-<rep>/")
    g.add_argument('logs', nargs='+', type=Path)
    g.add_argument('--out', type=Path, default=HERE / 'grobx.jsonl.gz')
    z = sub.add_parser('zeebra', help='bench-job directories')
    z.add_argument('jobs', nargs='+', type=Path)
    z.add_argument('--out', type=Path, default=HERE / 'zeebra.jsonl.gz')
    args = parser.parse_args()
    {'grobx': grobx, 'zeebra': zeebra}[args.command](args)


if __name__ == '__main__':
    main()
