#!/usr/bin/env python3
"""Write the bench-job manifest for the interreduction lane's pinned read (#1571, M38 package N).

    manifest.py --binary B --commit C --from Z0_MANIFEST --agent ID [--reps 9] > manifest.json

One worker, one binary, two arms: `sig` (the signature engine at shipping options) and `sig-ir-lane`
(the same with `--interreduction-lane`). Instances are taken from a Z0 manifest
(`m37_scoreboard.py manifest`), so the records are Z0's. The 2^31 - 1 rows are the adoption rows;
KoalaBear is the Montgomery proxy, reported; the 2^64 - 59 rows are the 64-bit guard, where the
switch does nothing and the arms must read within 1.02.
"""
import argparse
import hashlib
import json

FAMILIES = ('mq-full-11-s0', 'mq-full-12-s0', 'eco-12', 'eco-13', 'katsura-12', 'gen-chandrasekhar-h-12')
ROWS = tuple(f'm31/{r}' for r in FAMILIES + ('noon-9',)) \
    + tuple(f'koalabear/{r}' for r in FAMILIES) \
    + tuple(f'w59/{r}' for r in FAMILIES)
ARMS = {
    'sig': ['--engine', 'sig'],
    'sig-ir-lane': ['--engine', 'sig', '--interreduction-lane'],
}


def sha(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()


def main():
    p = argparse.ArgumentParser()
    for name in ('binary', 'commit', 'from', 'agent'):
        p.add_argument(f'--{name}', required=True)
    p.add_argument('--reps', type=int, default=9)
    a = p.parse_args()
    z0 = json.load(open(getattr(a, 'from')))
    recipe = (f'git archive {a.commit} | tar -x; cargo build --release '
              '--features research-sigf4 --example m34_matrix')
    base = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--wall-s', '300']
    arms = [dict(name=name, commit=a.commit, binary=a.binary, sha256=sha(a.binary),
                 build=dict(profile='release', flags='--features research-sigf4', recipe=recipe),
                 argv=base + extra, workers=[1], library='zeebra') for name, extra in ARMS.items()]
    instances = [i for i in z0['instances'] if i['name'] in ROWS]
    assert len(instances) == len(ROWS), sorted(set(ROWS) - {i['name'] for i in instances})
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode='publication',
        context=dict(issue=1571, agent=a.agent, job='interreduction-lane-pinned'),
        arms=arms, instances=instances,
        run=dict(workers=[1], cpus='8-23', repetitions=a.reps, interleave='rotate', seeds=[0], retries=0,
                 mode_wait_seconds=3600,
                 limits=dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=17179869184,
                             live_bytes=None, output_bytes=34359738368))), indent=1))


if __name__ == '__main__':
    main()
