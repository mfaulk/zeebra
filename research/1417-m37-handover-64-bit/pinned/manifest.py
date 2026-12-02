#!/usr/bin/env python3
"""Write the bench-job manifest for the handover's pinned read (#1417, M37 package E).

    manifest.py --binary B --commit C --grobx G --from Z0_MANIFEST --agent ID > manifest.json

One worker. Zeebra arms of one binary: `sig` (the exact signature engine), `mc` (Monte Carlo
conventional F4) and the handover continuing at degree 7 and at degree 8; grobx default beside.
Rows are development rows at 2^64 - 59 only: the note's 2^64 - 353 rows are untouched rows of the
M37 panel and stay unread until package I. Instances and the grobx arm's build are taken from a
Z0 manifest (`m37_scoreboard.py manifest`), so both sides are the Z0 binaries.
"""
import argparse
import hashlib
import json

ROWS = ('w59/mq-full-11-s0', 'w59/mq-full-12-s0', 'w59/eco-13')
SEED = ['--seed', '1']
ARMS = {
    'sig': ['--engine', 'sig'],
    'mc': ['--engine', 'mc', *SEED],
    'handover-7': ['--engine', 'handover', '--carry', 'continue@7', *SEED],
    'handover-8': ['--engine', 'handover', '--carry', 'continue@8', *SEED],
}


def sha(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()


def main():
    p = argparse.ArgumentParser()
    for name in ('binary', 'commit', 'grobx', 'from', 'agent'):
        p.add_argument(f'--{name}', required=True)
    p.add_argument('--reps', type=int, default=9)
    a = p.parse_args()
    z0 = json.load(open(getattr(a, 'from')))
    recipe = (f'git archive {a.commit} | tar -x; cargo build --release '
              '--features research-sigf4 --example m34_matrix')
    base = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--wall-s', '300']
    arms = [dict(name=name, commit=a.commit, binary=a.binary, sha256=sha(a.binary),
                 build=dict(profile='release', flags='--features research-sigf4; thin LTO, codegen-units 16',
                            recipe=recipe),
                 argv=base + extra, workers=[1], library='zeebra') for name, extra in ARMS.items()]
    grobx = dict(next(arm for arm in z0['arms'] if arm['name'] == 'grobx'), binary=a.grobx, sha256=sha(a.grobx))
    grobx.pop('instances', None)
    instances = [i for i in z0['instances'] if i['name'] in ROWS]
    assert len(instances) == len(ROWS), [i['name'] for i in instances]
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode='publication',
        context=dict(issue=1417, agent=a.agent, job='handover-pinned'),
        arms=arms + [grobx], instances=instances,
        run=dict(workers=[1], cpus='8-23', repetitions=a.reps, interleave='rotate', seeds=[0], retries=0,
                 mode_wait_seconds=3600,
                 limits=dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=17179869184,
                             live_bytes=None, output_bytes=34359738368))), indent=1))


if __name__ == '__main__':
    main()
