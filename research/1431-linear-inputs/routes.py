#!/usr/bin/env python3
"""#1431: the route `adaptive` takes on each record, and each forced engine's product count.

    routes.py M34_MATRIX CATALOG > routes.jsonl

One worker, 60 s wall. Counts only: no clock is recorded. The product counts are those of
`research/1421-linear-generators/engines.py`.
"""
import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / '1421-linear-generators'))
import engines  # noqa: E402

binary, catalog = sys.argv[1:]
for record in json.load(open(catalog)):
    row = {'id': record['id']}
    for engine in ('adaptive', 'f4', 'sig'):
        argv = [binary, '--catalog', catalog, '--id', record['id'], '--engine', engine,
                '--workers', '1', '--stages', '--wall-s', '60']
        reply = json.loads(subprocess.check_output(argv, text=True))
        if engine == 'adaptive':
            row['route'] = reply.get('route')
        else:
            row[engine] = {'status': reply['status'], 'basis_sha256': reply.get('basis_sha256'),
                           'products': engines.counts(engine, reply)['products']}
    print(json.dumps(row, sort_keys=True), flush=True)
