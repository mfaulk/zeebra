#!/usr/bin/env python3
"""Write the inputs and the bench-job manifest for M39's worker-scaling attribution (#1609).

    manifest.py --from DIR --inputs DIR --commit SHA --sig BIN --plain BIN --z0 BIN --z0-commit SHA \\
                --grobx BIN --agent ID [--repetitions N] [--job NAME] > manifest.json

`--from` holds #1549's saved requests as M38's attribution copied them (`m31/<row>/record.json`
and `grobx_exact.json`). `--sig` and `--plain` are `m34_matrix` built from one `git archive` of
`--commit` with `research-sigf4` and with no feature; `--z0` is M39's frozen baseline build and
`--grobx` the grobx 0.202.1 driver built from the same tree (`/buildcache/cargo-target/zb-m39/z0`).
"""
import argparse
import hashlib
import json
import pathlib

GROBX = '0ac297af76c594162e0de80578be9a84e0d3d795'
ROWS = ('eco-12', 'eco-13', 'gen-chandrasekhar-h-11', 'gen-chandrasekhar-h-12',
        'gen-chandrasekhar-h-13', 'katsura-12', 'katsura-13', 'mq-full-11-s0', 'mq-full-12-s0',
        'noon-9')
FIELD = 'm31'
WORKERS = (1, 4, 8)
GROBX_THREADS = (1, 8)
# The corrective job: the off-arm pair alone, on the row whose interval the first job left above
# 1.00 and on the one row of the off-arm rule's six that the first job did not hold.
OFF_ARM_ROWS = ('katsura-13', 'noon-10')


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def instance(source, inputs, row):
    """One row's record and one grobx request per thread count: the saved request with `workers`
    set, and nothing else changed."""
    out = inputs / FIELD / row
    out.mkdir(parents=True, exist_ok=True)
    (out / 'record.json').write_bytes((source / FIELD / row / 'record.json').read_bytes())
    request = json.loads((source / FIELD / row / 'grobx_exact.json').read_text())
    assert request['workers'] == 1 and request['exact_reduction'] is True, row
    files = dict(record='record.json')
    for threads in GROBX_THREADS:
        name = f'grobx_exact_t{threads}.json'
        (out / name).write_text(json.dumps(dict(request, workers=threads)))
        files[f'grobx_exact_t{threads}'] = name
    return dict(name=f'{FIELD}/{row}', params=dict(id=f'{row}@{FIELD}'),
                inputs={k: dict(path=str(out / f), sha256=sha(out / f)) for k, f in files.items()})


def zeebra(name, commit, binary, features, flags, workers):
    build = 'cargo build --release --locked --example m34_matrix' + (
        f' --features {features}' if features else '')
    return dict(name=name, commit=commit, binary=binary, sha256=sha(binary),
                build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                           recipe=f'git archive {commit} | tar -x; {build}'),
                argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                      '--wall-s', '300', *flags],
                workers=list(workers), library='zeebra')


def grobx(binary, threads, driver_commit):
    recipe = (f'grobx 0.202.1: tools/external/grobx-driver at {driver_commit[:8]}, '
              'cargo build --release --locked')
    return dict(name=f'grobx-exact-t{threads}', commit=GROBX, binary=binary, sha256=sha(binary),
                build=dict(profile='release',
                           flags='thin LTO, codegen-units 16, -C target-cpu=x86-64-v3',
                           recipe=recipe, comparand=recipe),
                argv=[f'{{inputs[grobx_exact_t{threads}]}}'], workers=[threads],
                library='grobx-0202-exact')


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--from', dest='source', type=pathlib.Path, required=True)
    p.add_argument('--inputs', type=pathlib.Path, required=True)
    for name in ('commit', 'sig', 'plain', 'z0', 'z0-commit', 'grobx', 'agent'):
        p.add_argument(f'--{name}', required=True)
    p.add_argument('--repetitions', type=int, default=5)
    p.add_argument('--job', default='m39-t-scaling-attribution')
    p.add_argument('--off-arm', action='store_true',
                   help='the corrective job: zeebra-exact and z0-exact at one worker')
    a = p.parse_args()

    arms = [
        zeebra('zeebra-sig', a.commit, a.sig, 'research-sigf4', ['--engine', 'sig', '--stages'],
               WORKERS),
        zeebra('zeebra-exact', a.commit, a.plain, None, ['--engine', 'adaptive'], WORKERS),
        zeebra('z0-exact', a.z0_commit, a.z0, None, ['--engine', 'adaptive'], (1,)),
        *(grobx(a.grobx, t, a.z0_commit) for t in GROBX_THREADS),
    ]
    rows, workers = ROWS, WORKERS
    if a.off_arm:
        arms = [dict(arm, workers=[1]) for arm in arms if arm['name'] in ('zeebra-exact', 'z0-exact')]
        rows, workers = OFF_ARM_ROWS, (1,)
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode='publication',
        context=dict(issue=1609, agent=a.agent, job=a.job),
        arms=arms, instances=[instance(a.source, a.inputs, row) for row in rows],
        run=dict(workers=list(workers), cpus='8-23', repetitions=a.repetitions,
                 interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=3600,
                 limits=dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=17179869184,
                             live_bytes=None, output_bytes=1073741824))), indent=1))


if __name__ == '__main__':
    main()
