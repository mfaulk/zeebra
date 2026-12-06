#!/usr/bin/env python3
"""Write the bench-job manifests for #1652 step 2's two reads.

    manifest.py off-arm --babybear DIR --z0 BIN --arm BIN --commit C --agent ID > off.json
    manifest.py pinned  --m31 DIR --koalabear DIR --z0 BIN --arm BIN --commit C --agent ID > pinned.json

`off-arm` is `../1602-main-vs-z0/chain.py`'s read: Z0 and the arm with the switch off, both
`m34_matrix --engine adaptive` at one worker, on its six BabyBear rows. `pinned` reads Z0, the arm
with the switch off and the arm with `--parallel-symbolic` at 1, 8 and 16 workers on the five
kernel rows at 2^31 - 1 and at KoalaBear. Each `DIR` holds `<row>/record.json`.
"""
import argparse
import hashlib
import json
import pathlib

Z0 = 'ddee84183bb01b738ca922fa1ab595e00b0eeece'
CHAIN_ROWS = ('noon-10', 'noon-9', 'gen-chandrasekhar-h-12', 'katsura-12', 'eco-12', 'mq-full-11-s0')
KERNEL = ('eco-13', 'katsura-13', 'gen-chandrasekhar-h-13', 'mq-full-12-s0', 'noon-9')
WORKERS = (1, 8, 16)


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def arm(name, commit, binary, workers, flags=()):
    return dict(name=name, commit=commit, binary=binary, sha256=sha(binary),
                build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                           recipe=f'git archive {commit} | tar -x; '
                                  'cargo build --release --locked --example m34_matrix'),
                argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                      '--wall-s', '300', '--engine', 'adaptive', *flags],
                workers=list(workers), library='zeebra')


def instance(field, directory, row):
    record = pathlib.Path(directory) / row / 'record.json'
    return dict(name=f'{field}/{row}', params=dict(id=f'{row}@{field}'),
                inputs=dict(record=dict(path=str(record), sha256=sha(record))))


def main():
    p = argparse.ArgumentParser()
    p.add_argument('read', choices=('off-arm', 'pinned'))
    for name in ('babybear', 'm31', 'koalabear'):
        p.add_argument(f'--{name}')
    for name in ('z0', 'arm', 'commit', 'agent'):
        p.add_argument(f'--{name}', required=True)
    p.add_argument('--repetitions', type=int)
    p.add_argument('--job')
    a = p.parse_args()
    if a.read == 'off-arm':
        workers = (1,)
        arms = [arm('z0', Z0, a.z0, workers), arm('s-off', a.commit, a.arm, workers)]
        instances = [instance('babybear', a.babybear, r) for r in CHAIN_ROWS]
        reps = a.repetitions or 11
    else:
        workers = WORKERS
        arms = [arm('z0', Z0, a.z0, workers), arm('s-off', a.commit, a.arm, workers),
                arm('s-on', a.commit, a.arm, workers, ('--parallel-symbolic',))]
        instances = [instance(f, d, r) for f, d in (('m31', a.m31), ('koalabear', a.koalabear))
                     for r in KERNEL]
        reps = a.repetitions or 5
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode='publication',
        context=dict(issue=1652, agent=a.agent, job=a.job or f'1652-{a.read}'),
        arms=arms, instances=instances,
        run=dict(workers=list(workers), cpus='8-23', repetitions=reps, interleave='rotate',
                 seeds=[0], retries=0, mode_wait_seconds=3600,
                 limits=dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=17179869184,
                             live_bytes=None, output_bytes=1073741824))), indent=1))


if __name__ == '__main__':
    main()
