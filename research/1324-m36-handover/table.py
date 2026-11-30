#!/usr/bin/env python3
"""#1324: one line per row and arm from sweep.py's records.

    table.py sweep.jsonl

Columns: call seconds, the handover degree reached, the leg's seed size, prefix seconds, signature
and screening products (millions), and whether the digest equals the row's `sig` digest.
"""
import collections
import json
import sys

rows = collections.defaultdict(dict)
for line in open(sys.argv[1]):
    r = json.loads(line)
    rows[r['id']][r['arm']] = r
for row, arms in rows.items():
    want = arms.get('sig', {}).get('basis_sha256')
    print(f'\n{row}')
    for arm, r in arms.items():
        if r.get('status') != 'complete':
            print(f'  {arm:22} {r.get("status")} {str(r.get("error"))[:60]}')
            continue
        h = r.get('handover') or {}
        degree = h.get('degree')
        print(f'  {arm:22} {r["call_ns"] / 1e9:8.2f} s  deg={"-" if degree is None else degree:>2} '
              f'seed={h.get("seed", 0):5} prefix={h.get("prefix_ns", 0) / 1e9:7.2f} s '
              f'sigM={h.get("signature_products", 0) / 1e6:9.1f} '
              f'mcM={h.get("screening_products", 0) / 1e6:9.1f} '
              f'{"ok" if r.get("basis_sha256") == want else "DIGEST"}')
