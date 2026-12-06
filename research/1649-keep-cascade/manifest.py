#!/usr/bin/env python3
"""Write the bench-job manifest for E's adoption read (#1649, plan §6).

    manifest.py adoption --inputs DIR --z0 BIN --arm-commit SHA --arm BIN --agent ID

Rows: Eco-12 and the five kernel rows at 2^31 - 1, `inputs/m31/<row>/record.json`. Arms, all
`m34_matrix --engine adaptive` at 1 and 8 workers: Z0, then E's binary with the switch off, on,
and on with `--band-cascade`. Every ratio is an arm against Z0, paired by repetition.

The off-arm read is `../1602-main-vs-z0/chain.py manifest` with `--arm z0=… --arm e-off=…`.
"""
import argparse
import hashlib
import json
import pathlib

Z0 = 'ddee84183bb01b738ca922fa1ab595e00b0eeece'
FIELD = 'm31'
ROWS = ('eco-12', 'eco-13', 'katsura-13', 'gen-chandrasekhar-h-13', 'mq-full-12-s0', 'noon-9')
WORKERS = (1, 8)


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def arm(name, commit, binary, flags=()):
    return dict(name=name, commit=commit, binary=binary, sha256=sha(binary),
                build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                           recipe=f'git archive {commit} | tar -x; '
                                  'cargo build --release --locked --example m34_matrix'),
                argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                      '--wall-s', '300', '--engine', 'adaptive', *flags],
                workers=list(WORKERS), library='zeebra')


def main():
    p = argparse.ArgumentParser()
    p.add_argument('job', choices=('adoption',))
    p.add_argument('--inputs', type=pathlib.Path, required=True)
    p.add_argument('--z0', required=True)
    p.add_argument('--arm-commit', required=True)
    p.add_argument('--arm', required=True)
    p.add_argument('--agent', required=True)
    p.add_argument('--repetitions', type=int, default=5)
    p.add_argument('--label', default='m40-e-adoption')
    a = p.parse_args()
    instances = []
    for row in ROWS:
        record = a.inputs / FIELD / row / 'record.json'
        instances.append(dict(name=f'{FIELD}/{row}', params=dict(id=f'{row}@{FIELD}'),
                              inputs=dict(record=dict(path=str(record), sha256=sha(record)))))
    arms = [arm('z0', Z0, a.z0),
            arm('e-off', a.arm_commit, a.arm, ('--no-keep-cascade',)),
            arm('e-on', a.arm_commit, a.arm, ('--keep-cascade',)),
            arm('e-on-band', a.arm_commit, a.arm, ('--keep-cascade', '--band-cascade'))]
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode='publication',
        context=dict(issue=1649, agent=a.agent, job=a.label),
        arms=arms, instances=instances,
        run=dict(workers=list(WORKERS), cpus='8-23', repetitions=a.repetitions,
                 interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=3600,
                 limits=dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=17179869184,
                             live_bytes=None, output_bytes=1073741824))), indent=1))


if __name__ == '__main__':
    main()
