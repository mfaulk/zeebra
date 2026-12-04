#!/usr/bin/env python3
"""#1593 item 4: every committed record of a `msolve -l 42` answer, and whether it is the answer
the other arms gave on the same row.

    exposure.py [RESEARCH_DIR]

Reads every `*.jsonl.gz` under `research/`, keeps the files that hold a `msolve-prob-42` record,
and prints one line per (file, field): the rows read, and on how many of them the `-l 42` answer
digest equals every other arm's. Exits 1 if any `-l 42` answer differs from another arm's.
"""
import collections
import gzip
import json
import sys
from pathlib import Path

ARM = 'msolve-prob-42'
DIGEST_KEYS = ('basis_sha256', 'digest')
ROW_KEYS = ('id', 'instance')


def first(record, keys):
    return next((record[k] for k in keys if record.get(k) is not None), None)


def field(row):
    """`eco-12@m31` and `m31/eco-12` both name the field m31."""
    return row.split('@')[1] if '@' in row else row.split('/')[0]


def main():
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]
    differ = 0
    print('| Records | Field | Rows with a `-l 42` answer | Same answer as every other arm | Differs |')
    print('|---|---|--:|--:|--:|')
    for path in sorted(root.rglob('*.jsonl.gz')):
        try:
            records = [json.loads(line) for line in gzip.open(path, 'rt')]
        except (OSError, ValueError):
            continue
        mine, others = collections.defaultdict(set), collections.defaultdict(set)
        for r in records:
            if not isinstance(r, dict):
                continue
            row, digest = first(r, ROW_KEYS), first(r, DIGEST_KEYS)
            if row is None or digest is None:
                continue
            (mine if r.get('arm') == ARM else others)[row].add(digest)
        by_field = collections.defaultdict(lambda: [0, 0, 0])
        for row, digests in mine.items():
            cell = by_field[field(row)]
            cell[0] += 1
            same = len(digests) == 1 and others[row] and others[row] == digests
            cell[1 if same else 2] += 1
        for name, (rows, same, bad) in sorted(by_field.items()):
            differ += bad
            print(f'| `{path.relative_to(root.parent)}` | {name} | {rows} | {same} | {bad} |')
    return 1 if differ else 0


if __name__ == '__main__':
    sys.exit(main())
