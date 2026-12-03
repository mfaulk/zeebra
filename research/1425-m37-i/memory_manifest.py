#!/usr/bin/env python3
"""Write the bench-job manifest for package I's memory re-read (#1425) on package A's memory rows.

    memory_manifest.py --z0 BIN --zf BIN --from MANIFEST [--from MANIFEST ...] --agent ID > manifest.json

Three arms at one worker: `z0` and `zf` are the dispatcher at Z0 and ZF with default arguments, and
`zf-columns` takes the basis as a `ColumnBasis` (#1342). Instances come from Z0's manifests.
"""
import argparse
import hashlib
import json

Z0 = '3778ffd49baa99e48db26a4a986c83168c364393'
ZF = '66549b2662f194789f148926d778a4eb28c79549'
ROWS = [f'{f}/{r}' for f in ('m31', 'w59')
        for r in ('eco-13', 'gen-chandrasekhar-h-12', 'gen-chandrasekhar-h-13', 'katsura-12')]


def sha(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--z0', required=True)
    p.add_argument('--zf', required=True)
    p.add_argument('--from', dest='sources', action='append', required=True)
    p.add_argument('--agent', required=True)
    a = p.parse_args()
    inst = {i['name']: i for s in a.sources for i in json.load(open(s))['instances']}
    base = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--wall-s', '300',
            '--engine', 'adaptive']

    def arm(name, commit, binary, extra):
        recipe = f'git archive {commit} | tar -x; cargo build --release --example m34_matrix'
        return dict(name=name, commit=commit, binary=binary, sha256=sha(binary),
                    build=dict(profile='release', flags='thin LTO, codegen-units 16', recipe=recipe),
                    argv=base + extra, workers=[1], library='zeebra')

    arms = [arm('z0', Z0, a.z0, []), arm('zf', ZF, a.zf, []), arm('zf-columns', ZF, a.zf, ['--column-basis'])]
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode='publication',
        context=dict(issue=1425, agent=a.agent, job='memory-zf'),
        arms=arms, instances=[inst[r] for r in ROWS],
        run=dict(workers=[1], cpus='8-23', repetitions=5, interleave='rotate', seeds=[0], retries=0,
                 mode_wait_seconds=3600,
                 limits=dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=17179869184,
                             live_bytes=None, output_bytes=1073741824))), indent=1))


if __name__ == '__main__':
    main()
