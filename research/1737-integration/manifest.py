#!/usr/bin/env python3
"""Rewrite one of package A's manifests as M41's integration read: the final tree beside Z0 (#1737).

    manifest.py A_JOB_DIR --z0 BIN --final BIN --final-commit C --agent ID --label NAME \
        --budget-s N [--workers 1,8] [--repetitions N] [--mode publication|dev] > manifest.json

The input is the `bench-job` directory of one of package A's jobs, written from
`../1732-z0/confirm.py` or `../1732-z0/guards.py`: its rows, the job's own copies of their
records, the limits, the session and the Zeebra arm's command line are kept. The comparand arms are
dropped and the Zeebra arm is read twice, from Z0's binary and from the final tree's, arm order
rotated each repetition. No package of M41 adopted an engine change, so the read asks one thing:
whether the tree the milestone ends on is the Z0 that package A scored.
"""
import argparse
import copy
import hashlib
import json
import pathlib
import sys

Z0 = '8acc419b'
ZEEBRA = ('zeebra-adaptive', 'zeebra-exact')


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('source')
    for flag in ('--z0', '--final', '--final-commit', '--agent', '--label'):
        p.add_argument(flag, required=True)
    p.add_argument('--budget-s', type=int, required=True)
    p.add_argument('--workers')
    p.add_argument('--repetitions', type=int)
    p.add_argument('--mode', choices=('publication', 'dev'))
    a = p.parse_args()
    source = pathlib.Path(a.source)
    job = json.loads((source / 'manifest.json').read_text())
    base = next((arm for arm in job['arms'] if arm['name'] in ZEEBRA), None)
    if base is None:
        print(f'{a.source}: no Zeebra arm', file=sys.stderr)
        return 2
    # The Zeebra arm reads only the record. Take the job's own verified copy of it: the path
    # the manifest names may since have been rewritten or swept.
    for instance in job['instances']:
        record = instance['inputs']['record']
        copy_dir = source / 'inputs' / instance['name'].replace('/', '__') / 'record'
        kept = copy_dir / pathlib.Path(record['path']).name
        if not kept.is_file() or sha(kept) != record['sha256']:
            print(f'{kept}: not the record of {instance["name"]}', file=sys.stderr)
            return 2
        instance['inputs'] = dict(record=dict(path=str(kept), sha256=record['sha256']))
    workers = [int(w) for w in a.workers.split(',')] if a.workers else base['workers']
    arms = []
    for name, commit, binary in (('zeebra-z0', Z0, a.z0), ('zeebra-final', a.final_commit, a.final)):
        arm = copy.deepcopy(base)
        arm.update(name=name, commit=commit, binary=binary, sha256=sha(binary), workers=workers)
        arm['build']['recipe'] = (f'git archive {commit} | tar -x; RUSTC_WRAPPER="" '
                                  'CARGO_INCREMENTAL=0 cargo build --release --locked '
                                  '--example m34_matrix')
        arms.append(arm)
    job.update(arms=arms, context=dict(issue=1737, agent=a.agent, job=f'm41-i-{a.label}'))
    if a.mode:
        job['mode'] = a.mode
    job['run']['workers'] = workers
    job['run']['limits']['aggregate_wall_seconds'] = a.budget_s
    if a.repetitions:
        job['run']['repetitions'] = a.repetitions
    print(json.dumps(job, indent=1))
    return 0


if __name__ == '__main__':
    sys.exit(main())
