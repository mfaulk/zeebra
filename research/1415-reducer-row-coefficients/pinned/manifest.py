#!/usr/bin/env python3
"""Write the bench-job manifest for the shared-coefficients default's pinned read (#1415, M37 package D).

    manifest.py --binary B --commit C --control-binary B0 --control-commit C0 --from MANIFEST --agent ID

`off` and `on` are one binary of the PR head with reducer rows holding their own coefficients and
sharing the element's; `main` is the PR's base. Every arm takes the basis as a `ColumnBasis`, at 1
and 16 workers. Rows are development rows; instances come from an earlier manifest.
"""
import argparse
import hashlib
import json

ROWS = [f'{field}/{row}' for field in ('m31', 'w59')
        for row in ('eco-13', 'katsura-12', 'gen-chandrasekhar-h-13', 'mq-full-12-s0', 'noon-9')]


def sha(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()


def main():
    p = argparse.ArgumentParser()
    for name in ('binary', 'commit', 'control-binary', 'control-commit', 'from', 'agent'):
        p.add_argument(f'--{name}', required=True)
    p.add_argument('--reps', type=int, default=5)
    a = p.parse_args()
    src = json.load(open(getattr(a, 'from')))
    base = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--wall-s', '300',
            '--engine', 'adaptive', '--column-basis']

    def arm(name, commit, binary, extra):
        recipe = f'git archive {commit} | tar -x; cargo build --release --example m34_matrix'
        return dict(name=name, commit=commit, binary=binary, sha256=sha(binary),
                    build=dict(profile='release', flags='thin LTO, codegen-units 16', recipe=recipe),
                    argv=base + extra, workers=[1, 16], library='zeebra')

    arms = [arm('off', a.commit, a.binary, ['--no-shared-coefficients']),
            arm('on', a.commit, a.binary, ['--shared-coefficients']),
            arm('main', a.control_commit, a.control_binary, [])]
    instances = [i for i in src['instances'] if i['name'] in ROWS]
    assert len(instances) == len(ROWS), [i['name'] for i in instances]
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode='publication',
        context=dict(issue=1415, agent=a.agent, job='shared-coefficients-default-pinned'),
        arms=arms, instances=instances,
        run=dict(workers=[1, 16], cpus='8-23', repetitions=a.reps, interleave='rotate', seeds=[0], retries=0,
                 mode_wait_seconds=3600,
                 limits=dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=17179869184,
                             live_bytes=None, output_bytes=1073741824))), indent=1))


if __name__ == '__main__':
    main()
