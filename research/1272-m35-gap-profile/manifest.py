#!/usr/bin/env python3
"""#1272: the two development-mode `bench-job` manifests behind the timed stage figures.

    manifest.py --job stages|n14 --bin SIG_F4_STUDY --commit SHA --grobx DRIVER --inputs DIR \
        --agent ID --out manifest.json

`stages`: Eco-12/13 and Chandrasekhar-H 11-13 at `wide64`, the signature engine and grobx's default
route, one worker, 5 repetitions. `n14`: Chandrasekhar-H 14 and Eco-14 at 2^64 - 59 with the batch
limits raised, one repetition: the default final interreduction, the raised one
(`--interreduction-live-gib`, Chandrasekhar-H 14 only) and grobx. `--inputs` is the directory
`research/1163-m35-confirmation/confirm.py inputs` wrote.
"""
import argparse
import hashlib
import json
from pathlib import Path

GROBX_COMMIT = '8005a2a1670a7264617a6f49eeb2618d7fa21701'
GROBX_RECIPE = 'grobx 0.155.1 (M33 pin): research/m33-baseline/grobx-pin.sh, pins.json'
RAISED = ['--live-gib', '48', '--matrix-side', '20000000']
JOBS = {
    'stages': dict(
        rows=[('wide64', 'eco-12'), ('wide64', 'eco-13'), ('wide64', 'gen-chandrasekhar-h-11'),
              ('wide64', 'gen-chandrasekhar-h-12'), ('wide64', 'gen-chandrasekhar-h-13')],
        arms=[('zeebra', [], '300', None)], repetitions=5, wall=330, rss=16 << 30),
    'n14': dict(
        rows=[('p64', 'gen-chandrasekhar-h-14'), ('w59', 'eco-14')],
        arms=[('zeebra-default-inter', RAISED, '300', None),
              ('zeebra-raised-inter', RAISED + ['--interreduction-live-gib', '48'], '900',
               ['p64/gen-chandrasekhar-h-14'])],
        repetitions=1, wall=960, rss=40 << 30),
}
# `sig_f4_study` names 2^64 - 59 `w59`; #1163's inputs file Chandrasekhar-H 14 under `p64`.
FIELD = {'wide64': 'wide64', 'w59': 'w59', 'p64': 'w59'}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def main():
    p = argparse.ArgumentParser()
    for name in ('job', 'bin', 'commit', 'grobx', 'inputs', 'agent', 'out'):
        p.add_argument('--' + name, required=True)
    a = p.parse_args()
    job = JOBS[a.job]
    instances = []
    for sub, row in job['rows']:
        d = Path(a.inputs, sub, row)
        instances.append(dict(
            name=f'{sub}/{row}', params=dict(id=f'{row}@{sub}', field=FIELD[sub]),
            inputs={k: dict(path=str(d / f), sha256=sha(d / f))
                    for k, f in (('record', 'record.json'), ('grobx', 'grobx.json'))}))
    build = dict(profile='release',
                 flags='--features research-sigf4; fat LTO, codegen-units 1 (Cargo.toml); '
                       '-C target-cpu=x86-64-v3 (.cargo/config.toml); RUSTC_WRAPPER="" CARGO_INCREMENTAL=0',
                 recipe=f'git archive {a.commit} | tar -x; '
                        'cargo build --release --features research-sigf4 --example sig_f4_study')
    arms = []
    for name, flags, wall, only in job['arms']:
        arm = dict(name=name, commit=a.commit, binary=a.bin, sha256=sha(a.bin), build=build, library='zeebra',
                   workers=[1],
                   argv=['--field', '{field}', '--catalog', '{inputs[record]}', '--name', '{id}', '--engine',
                         'sigf4', '--workers', '1', '--wall-s', wall, '--digest-only'] + flags)
        if only:
            arm['instances'] = only
        arms.append(arm)
    arms.append(dict(name='grobx', commit=GROBX_COMMIT, binary=a.grobx, sha256=sha(a.grobx), library='grobx',
                     workers=[1], argv=['{inputs[grobx]}'],
                     build=dict(profile='release', flags='as provisioned (pins.json)', recipe=GROBX_RECIPE,
                                comparand=GROBX_RECIPE)))
    manifest = dict(
        schema='bench-job-manifest-v1', mode='dev', context=dict(issue=1272, agent=a.agent, job=a.job),
        arms=arms, instances=instances,
        run=dict(workers=[1], cpus='8-23', repetitions=job['repetitions'], interleave='rotate', seeds=[0],
                 retries=0, limits=dict(wall_seconds=job['wall'], kill_after_seconds=30, rss_bytes=job['rss'],
                                        live_bytes=None, output_bytes=34359738368)))
    Path(a.out).write_text(json.dumps(manifest, indent=1, sort_keys=True) + '\n')


if __name__ == '__main__':
    main()
