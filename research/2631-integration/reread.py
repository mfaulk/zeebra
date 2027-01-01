#!/usr/bin/env python3
"""One more read of the guard cells a flagged attempt left short (#2631; M48 A's `reread.py`, #2624).

    reread.py screen --records prefreeze-records.jsonl.gz --agent ID --job NAME [--repetitions N] > jobs/X.json

`guard_protocol.py manifest` reads every guard row at every worker count. A re-read is only the
cells a flag left short: fewer than three clean pairs of Z0's and the final tree's default links.
This takes the stage's manifest at `--repetitions` (default one) and keeps, for each worker count,
only those rows, one arm group a worker count (`guard<W>-<tree>[.l<N>]`, which the protocol's arm
pattern reads as the same tree and link).
"""
import argparse
import collections
import gzip
import json
import math
import os
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import guard_protocol as gp  # noqa: E402

Z0 = ROOT / 'research/2590-guard-protocol/build-z0.json'
FINAL = pathlib.Path(__file__).resolve().parent / 'build-final.json'


def short_cells(stage, records):
    """workers -> rows whose cell lacks its stage's clean repetitions."""
    out = collections.defaultdict(set)
    for (row, workers), cell in gp.cells_of(records).items():
        pairs = set(cell.get(('z0', 0), {})) & set(cell.get(('final', 0), {}))
        if len(pairs) < gp.SCREEN_PAIRS:
            out[workers].add(row)
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('stage', choices=('screen',))
    p.add_argument('--records', required=True)
    p.add_argument('--agent', required=True)
    p.add_argument('--job', required=True)
    p.add_argument('--repetitions', type=int, default=1, help='more than one rotates which arm runs first')
    a = p.parse_args()
    short = short_cells(a.stage, [json.loads(line) for line in gzip.open(a.records, 'rt')])
    if not short:
        sys.exit(f'reread: every {a.stage} cell holds its repetitions')
    builds = {'z0': gp.read_build(Z0), 'final': gp.read_build(FINAL)}
    base = gp.manifest(a.stage, builds, agent=a.agent, issue=2631,
                       store=os.environ.get('ZEEBRA_PINNED_STORE') or gp.PINNED,
                       workers=sorted(short), repetitions=a.repetitions)
    walls, arms, estimate = gp.estimates(), [], 0.0
    for w, rows in sorted(short.items()):
        rows = [i['name'] for i in base['instances'] if i['name'] in rows]
        for arm in base['arms']:
            arms.append(dict(arm, name=arm['name'].replace('guard-', f'guard{w}-'), workers=[w], instances=rows))
            estimate += a.repetitions * sum(walls.get((r, w), gp.ATTEMPT_CAP) + gp.ATTEMPT_OVERHEAD for r in rows)
    used = {r for rows in short.values() for r in rows}
    base['instances'] = [i for i in base['instances'] if i['name'] in used]
    base['arms'] = arms
    base['run']['limits']['aggregate_wall_seconds'] = math.ceil(1.5 * estimate) + gp.ATTEMPT_CAP + 30
    base['context']['job'] = a.job
    print(json.dumps(base, indent=1))


if __name__ == '__main__':
    main()
