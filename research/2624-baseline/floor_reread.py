#!/usr/bin/env python3
"""One more repetition of Z0's three links on the floor cells that hold a flagged attempt (#2624).

    floor_reread.py --records floor-records.jsonl.gz --agent ID > jobs/floor-reread.json

`guard_protocol.py manifest floor` reads every row at every worker count; a re-read is the cells a
flag left short, so this takes that manifest at one repetition and keeps, for each worker count,
only those rows, one arm group a worker count (`guard<W>-z0.l<N>`, which the protocol's arm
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
    a = p.parse_args()
    flagged = collections.defaultdict(set)
    for line in gzip.open(a.records, 'rt'):
        r = json.loads(line)
        if r['flagged'] or not r['complete']:
            flagged[r['workers']].add(r['instance'])
    built = gp.read_build(BUILD)
    base = gp.manifest('floor', {'z0': built}, agent=a.agent, issue=2624,
                       store=os.environ.get('ZEEBRA_PINNED_STORE') or gp.PINNED,
                       workers=sorted(flagged), repetitions=1)
    walls, arms, estimate = gp.estimates(), [], 0.0
    for w, rows in sorted(flagged.items()):
        rows = [i['name'] for i in base['instances'] if i['name'] in rows]
        for arm in base['arms']:
            arms.append(dict(arm, name=arm['name'].replace('guard-', f'guard{w}-'), workers=[w], instances=rows))
            estimate += sum(walls.get((r, w), gp.ATTEMPT_CAP) + gp.ATTEMPT_OVERHEAD for r in rows)
    used = {r for rows in flagged.values() for r in rows}
    base['instances'] = [i for i in base['instances'] if i['name'] in used]
    base['arms'] = arms
    base['run']['limits']['aggregate_wall_seconds'] = math.ceil(1.5 * estimate) + gp.ATTEMPT_CAP + 30
    base['context']['job'] = 'guard-floor-reread-z0'
    print(json.dumps(base, indent=1))


if __name__ == '__main__':
    main()
