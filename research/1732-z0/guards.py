#!/usr/bin/env python3
"""Rewrite one of M40's integration manifests as the guard re-read at M41's Z0 (#1732).

    guards.py M40_MANIFEST.json --zeebra BIN --agent ID --label e31|e64 > manifest.json

The input is M40 package I's `confirm` (the 13 BabyBear rows of E31 and X31) or `guard` (the 11
rows at 2^64 - 59 of E64) manifest, as `../1657-m40-integration/manifest.py` wrote it. Rows,
request files, limits and the grobx driver are kept by hash. The Zeebra arm becomes M41's Z0
binary with the same command line, and only the arms the guards compare stay: Zeebra and grobx
`exact_reduction` at 1 and 8 workers.
"""
import argparse
import hashlib
import json
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import manifest as stage  # noqa: E402

WORKERS = [1, 8]
KEEP = {'zeebra-exact': WORKERS, 'grobx-exact': [1], 'grobx-exact-t1': [1], 'grobx-exact-t8': [8]}


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('m40')
    p.add_argument('--zeebra', required=True)
    p.add_argument('--agent', required=True)
    p.add_argument('--label', choices=('e31', 'e64'), required=True)
    a = p.parse_args()
    job = json.loads(pathlib.Path(a.m40).read_text())
    arms = []
    for arm in job['arms']:
        if arm['name'] not in KEEP:
            continue
        arm['workers'] = KEEP[arm['name']]
        if arm['name'] == 'zeebra-exact':
            arm.update(commit=stage.Z0, binary=a.zeebra,
                       sha256=hashlib.sha256(pathlib.Path(a.zeebra).read_bytes()).hexdigest())
            arm['build']['recipe'] = (f'git archive {stage.Z0} | tar -x; RUSTC_WRAPPER="" '
                                      'CARGO_INCREMENTAL=0 cargo build --release --locked '
                                      '--example m34_matrix')
        arms.append(arm)
    job.update(arms=arms, context=dict(issue=1732, agent=a.agent, job=f'z0-guard-{a.label}'))
    job['run'].update(workers=WORKERS, mode_wait_seconds=3600)
    print(json.dumps(job, indent=1))


if __name__ == '__main__':
    main()
