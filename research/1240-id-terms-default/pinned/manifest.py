#!/usr/bin/env python3
"""Write the bench-job manifest for the id-terms default's pinned read (#1240, M37 package D).

    manifest.py --binary B --commit C --from Z0_MANIFEST --agent ID > manifest.json

One binary. `off` and `on` are the dispatcher with full terms and with id-backed terms, at 1 and 16
workers; `off-columns` and `on-columns` take the basis as a `ColumnBasis` (#1342), at 1 worker.
Rows are development rows; instances come from a Z0 manifest (`m37_scoreboard.py manifest`).
"""
import argparse
import hashlib
import json

ROWS = [f'{field}/{row}' for field in ('m31', 'w59')
        for row in ('eco-13', 'katsura-12', 'gen-chandrasekhar-h-13', 'mq-full-12-s0', 'noon-9')]
ARMS = {
    'off': (['--no-id-terms'], [1, 16]),
    'on': (['--id-terms'], [1, 16]),
    'off-columns': (['--no-id-terms', '--column-basis'], [1]),
    'on-columns': (['--id-terms', '--column-basis'], [1]),
}


def sha(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()


def main():
    p = argparse.ArgumentParser()
    for name in ('binary', 'commit', 'from', 'agent'):
        p.add_argument(f'--{name}', required=True)
    p.add_argument('--reps', type=int, default=5)
    a = p.parse_args()
    z0 = json.load(open(getattr(a, 'from')))
    recipe = f'git archive {a.commit} | tar -x; cargo build --release --example m34_matrix'
    base = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--wall-s', '300',
            '--engine', 'adaptive']
    arms = [dict(name=name, commit=a.commit, binary=a.binary, sha256=sha(a.binary),
                 build=dict(profile='release', flags='thin LTO, codegen-units 16', recipe=recipe),
                 argv=base + extra, workers=workers, library='zeebra') for name, (extra, workers) in ARMS.items()]
    instances = [i for i in z0['instances'] if i['name'] in ROWS]
    assert len(instances) == len(ROWS), [i['name'] for i in instances]
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode='publication',
        context=dict(issue=1240, agent=a.agent, job='id-terms-default-pinned'),
        arms=arms, instances=instances,
        run=dict(workers=[1, 16], cpus='8-23', repetitions=a.reps, interleave='rotate', seeds=[0], retries=0,
                 mode_wait_seconds=3600,
                 limits=dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=17179869184,
                             live_bytes=None, output_bytes=1073741824))), indent=1))


if __name__ == '__main__':
    main()
