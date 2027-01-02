#!/usr/bin/env python3
"""One more repetition of the guard screen cells a flagged attempt left short (#2755; #2754's reread.py with this study's paths).

    reread.py --records screen-records.jsonl.gz --agent ID --job NAME [--repetitions N] > jobs/X.json

M48 A's `research/2624-baseline/reread.py` with its floor stage removed: a screen cell is short
when it holds fewer than the protocol's clean pairs of `cand` and Z0's default links. This takes
the screen manifest at `--repetitions` (default one) and keeps, for each worker count, only those
rows, one arm group a worker count (`guard<W>-<tree>`, which the protocol's arm pattern reads as
the same tree and link).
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

BUILDS = {'z0': ROOT / 'research/2752-baseline/build-z0.json',
          'cand': ROOT / 'research/2755-dispatch/build-cand.json'}


def short_cells(records):
    """workers -> rows whose cell lacks the screen's clean pairs."""
    out = collections.defaultdict(set)
    for (row, workers), cell in gp.cells_of(records).items():
        pairs = set(cell.get(('z0', 0), {})) & set(cell.get(('cand', 0), {}))
        if len(pairs) < gp.SCREEN_PAIRS:
            out[workers].add(row)
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('--records', required=True)
    p.add_argument('--agent', required=True)
    p.add_argument('--job', required=True)
    p.add_argument('--repetitions', type=int, default=1, help='more than one rotates which arm runs first')
    a = p.parse_args()
    short = short_cells([json.loads(line) for line in gzip.open(a.records, 'rt')])
    if not short:
        sys.exit('reread: every screen cell holds its pairs')
    builds = {tree: gp.read_build(path) for tree, path in BUILDS.items()}
    base = gp.manifest('screen', builds, agent=a.agent, issue=2755,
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
