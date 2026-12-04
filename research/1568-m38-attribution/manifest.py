#!/usr/bin/env python3
"""Write the inputs and the bench-job manifest for M38's Z0 read and stage attribution (#1568).

    manifest.py --from DIR --inputs DIR --plain BIN --sig BIN --census BIN --grobx BIN --agent ID \\
                [--repetitions N] [--job NAME] > manifest.json

`--from` holds #1549's saved requests (`<field>/<row>/record.json` and `grobx_exact.json`), which
are M37's with `exact_reduction` set. The three Zeebra binaries are `m34_matrix` built from one
`git archive` of the frozen commit with no feature, `research-sigf4` and `research-lane-census`.
"""
import argparse
import hashlib
import json
import pathlib
import shutil

ZEEBRA = 'a70aa22a48e11f6818e001ea76f6b583fe93ddb1'
GROBX = '0ac297af76c594162e0de80578be9a84e0d3d795'
ROWS = ('eco-12', 'eco-13', 'gen-chandrasekhar-h-11', 'gen-chandrasekhar-h-12',
        'gen-chandrasekhar-h-13', 'katsura-12', 'katsura-13', 'mq-full-11-s0', 'mq-full-12-s0',
        'noon-9', 'noon-10')
FIELDS = ('m31', 'w59')
FILES = dict(record='record.json', grobx_exact='grobx_exact.json')


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def instance(source, inputs, field, row):
    out = inputs / field / row
    out.mkdir(parents=True, exist_ok=True)
    for name in FILES.values():
        shutil.copyfile(source / field / row / name, out / name)
    return dict(name=f'{field}/{row}', params=dict(id=f'{row}@{field}'),
                inputs={k: dict(path=str(out / f), sha256=sha(out / f)) for k, f in FILES.items()})


def zeebra(name, binary, features, flags, instances=None):
    build = 'cargo build --release --locked --example m34_matrix' + (
        f' --features {features}' if features else '')
    arm = dict(name=name, commit=ZEEBRA, binary=binary, sha256=sha(binary),
               build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                          recipe=f'git archive {ZEEBRA} | tar -x; {build}'),
               argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                     '--wall-s', '300', *flags],
               workers=[1], library='zeebra')
    if instances is not None:
        arm['instances'] = instances
    return arm


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--from', dest='source', type=pathlib.Path, required=True)
    p.add_argument('--inputs', type=pathlib.Path, required=True)
    for name in ('plain', 'sig', 'census', 'grobx', 'agent'):
        p.add_argument(f'--{name}', required=True)
    p.add_argument('--repetitions', type=int, default=5)
    p.add_argument('--job', default='m38-z0-attribution')
    a = p.parse_args()

    m31 = [f'm31/{row}' for row in ROWS]
    recipe = 'grobx 0.202.1: tools/external/grobx-driver at c2f02439, cargo build --release --locked'
    arms = [
        zeebra('zeebra-exact', a.plain, None, ['--engine', 'adaptive']),
        dict(name='grobx-exact', commit=GROBX, binary=a.grobx, sha256=sha(a.grobx),
             build=dict(profile='release', flags='thin LTO, codegen-units 16, -C target-cpu=x86-64-v3',
                        recipe=recipe, comparand=recipe),
             argv=['{inputs[grobx_exact]}'], workers=[1], library='grobx-0202-exact'),
        zeebra('zeebra-sig', a.sig, 'research-sigf4', ['--engine', 'sig', '--stages']),
        zeebra('census-arms', a.census, 'research-lane-census',
               ['--engine', 'sig', '--stages', '--lane-census', 'arms'], m31),
        zeebra('census-batches', a.census, 'research-lane-census',
               ['--engine', 'sig', '--stages', '--lane-census', 'batches'], m31),
    ]
    instances = [instance(a.source, a.inputs, f, r) for f in FIELDS for r in ROWS]
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode='publication',
        context=dict(issue=1568, agent=a.agent, job=a.job),
        arms=arms, instances=instances,
        run=dict(workers=[1], cpus='8-23', repetitions=a.repetitions, interleave='rotate',
                 seeds=[0], retries=0, mode_wait_seconds=3600,
                 limits=dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=17179869184,
                             live_bytes=None, output_bytes=1073741824))), indent=1))


if __name__ == '__main__':
    main()
