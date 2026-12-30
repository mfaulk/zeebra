#!/usr/bin/env python3
"""One more repetition of Z0's three links on the floor cells a flagged attempt left short (#2624).

    floor_reread.py --records floor-records.jsonl.gz --agent ID [--job NAME] [--repetitions N] > jobs/floor-reread.json

`guard_protocol.py manifest floor` reads every row at every worker count; a re-read is the cells
with fewer than three repetitions holding all three links unflagged, so this takes that manifest
at `--repetitions` (default one) and keeps, for each worker count, only those rows, one arm group a worker count (`guard<W>-z0.l<N>`, which the protocol's arm
pattern reads as `z0`'s layouts).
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

BUILD = ROOT / 'research/2590-guard-protocol/build-z0.json'


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('--records', required=True)
    p.add_argument('--agent', required=True)
    p.add_argument('--job', default='guard-floor-reread-z0')
    p.add_argument('--repetitions', type=int, default=1, help='more than one rotates which link runs first')
    a = p.parse_args()
    # A cell is short when fewer than FLOOR_REPS repetitions hold all three links unflagged.
    flagged = collections.defaultdict(set)
    cells = gp.cells_of([json.loads(line) for line in gzip.open(a.records, 'rt')])
    for (row, workers), cell in cells.items():
        reps, _ = gp._medians(cell, 'z0', gp.LAYOUTS)
        if len(reps) < gp.FLOOR_REPS:
            flagged[workers].add(row)
    if not flagged:
        sys.exit('floor_reread: every cell holds its repetitions')
    built = gp.read_build(BUILD)
    base = gp.manifest('floor', {'z0': built}, agent=a.agent, issue=2624,
                       store=os.environ.get('ZEEBRA_PINNED_STORE') or gp.PINNED,
                       workers=sorted(flagged), repetitions=a.repetitions)
    walls, arms, estimate = gp.estimates(), [], 0.0
    for w, rows in sorted(flagged.items()):
        rows = [i['name'] for i in base['instances'] if i['name'] in rows]
        for arm in base['arms']:
            arms.append(dict(arm, name=arm['name'].replace('guard-', f'guard{w}-'), workers=[w], instances=rows))
            estimate += a.repetitions * sum(walls.get((r, w), gp.ATTEMPT_CAP) + gp.ATTEMPT_OVERHEAD for r in rows)
    used = {r for rows in flagged.values() for r in rows}
    base['instances'] = [i for i in base['instances'] if i['name'] in used]
    base['arms'] = arms
    base['run']['limits']['aggregate_wall_seconds'] = math.ceil(1.5 * estimate) + gp.ATTEMPT_CAP + 30
    base['context']['job'] = a.job
    print(json.dumps(base, indent=1))


if __name__ == '__main__':
    main()
