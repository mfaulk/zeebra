#!/usr/bin/env python3
"""One more repetition of the guard cells a flagged attempt left short (#2624).

    reread.py floor  --records floor-records.jsonl.gz --agent ID --job NAME [--repetitions N] > jobs/X.json
    reread.py screen --records guard-records.jsonl.gz --agent ID --job NAME > jobs/X.json

`guard_protocol.py manifest` reads every guard row at every worker count. A re-read is only the
cells a flag left short: for the floor, fewer than three repetitions holding all three of Z0's
links unflagged; for the screen, fewer than three clean pairs of `v0.11.0` and Z0's default links.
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
M46 = ROOT / 'research/2624-baseline/build-m46.json'


def short_cells(stage, records):
    """workers -> rows whose cell lacks its stage's clean repetitions."""
    out = collections.defaultdict(set)
    for (row, workers), cell in gp.cells_of(records).items():
        if stage == 'floor':
            reps, _ = gp._medians(cell, 'z0', gp.LAYOUTS)
            if len(reps) < gp.FLOOR_REPS:
                out[workers].add(row)
        else:
            pairs = set(cell.get(('z0', 0), {})) & set(cell.get(('m46', 0), {}))
            if len(pairs) < gp.SCREEN_PAIRS:
                out[workers].add(row)
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('stage', choices=('floor', 'screen'))
    p.add_argument('--records', required=True)
    p.add_argument('--agent', required=True)
    p.add_argument('--job', required=True)
    p.add_argument('--repetitions', type=int, default=1, help='more than one rotates which arm runs first')
    a = p.parse_args()
    short = short_cells(a.stage, [json.loads(line) for line in gzip.open(a.records, 'rt')])
    if not short:
        sys.exit(f'reread: every {a.stage} cell holds its repetitions')
    builds = {'z0': gp.read_build(Z0)} if a.stage == 'floor' else {'m46': gp.read_build(M46),
                                                                   'z0': gp.read_build(Z0)}
    base = gp.manifest(a.stage, builds, agent=a.agent, issue=2624,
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
