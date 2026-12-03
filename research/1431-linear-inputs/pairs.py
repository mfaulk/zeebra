#!/usr/bin/env python3
"""#1431: each record that takes a substitute, solved as read and substituted, with a hard time limit.

    pairs.py M34_MATRIX AS_READ.json SUBSTITUTED.json > pairs.jsonl

The records are those of `research/1421-linear-generators/engines.py`, whose `table` reads them, plus
the route `adaptive` takes. `m34_matrix --wall-s` is not checked inside a batch, so a solve that is
still running at `KILL_S` is killed and recorded as `killed`, without counts. One worker, no clock.
"""
import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / '1421-linear-generators'))
import engines  # noqa: E402

WALL_S, KILL_S = 60, 90


def solve(binary, catalog, rid, engine):
    argv = [binary, '--catalog', catalog, '--id', rid, '--engine', engine,
            '--workers', '1', '--stages', '--wall-s', str(WALL_S)]
    try:
        done = subprocess.run(argv, text=True, capture_output=True, timeout=KILL_S)
    except subprocess.TimeoutExpired:
        return {'status': 'killed'}
    return json.loads(done.stdout) if done.returncode == 0 else {'status': f'exit {done.returncode}'}


def main():
    binary, as_read, substituted = sys.argv[1:]
    for rid in [r['id'] for r in json.load(open(substituted))]:
        for arm, catalog in (('as_read', as_read), ('substituted', substituted)):
            for engine in ('f4', 'sig', 'adaptive'):
                reply = solve(binary, catalog, rid, engine)
                row = {'id': rid, 'engine': engine, 'arm': arm, 'status': reply.get('status')}
                if engine == 'adaptive':
                    row['route'] = reply.get('route')
                else:
                    row.update(basis_sha256=reply.get('basis_sha256'), basis_elements=reply.get('basis_elements'),
                               **engines.counts(engine, reply))
                print(json.dumps(row, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
