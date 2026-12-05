#!/usr/bin/env python3
"""Write the inputs and a bench-job manifest for M39's confirmation read (#1610).

    manifest.py confirm --babybear DIR --inputs DIR --zeebra BIN --z0 BIN --grobx BIN --agent ID
    manifest.py guard   --dev DIR      --inputs DIR --zeebra BIN --z0 BIN --agent ID

`--babybear` holds the saved requests of the 13 untouched BabyBear rows
(`babybear/<row>/record.json` and `grobx.json`), the files M37's and M38's package I read.
`--dev` holds #1549's requests for the development rows (`<field>/<row>/record.json`). Each row's
directory under `--inputs` gets a copy and, for `confirm`, the grobx requests derived from
`grobx.json`: `exact_reduction` at 1, 4 and 8 threads.

`confirm` is the scored read: E31, D31 and X31 in one job, with Z0 as a paired control. `guard`
is F against Z0 on the eleven rows at 2^64 - 59 and on dense MQ-11, dense MQ-12 and Noon-9 at
2^31 - 1, with F's own `--no-band` arm beside them: the one-binary read #1488 asks for before a
guard miss counts.
"""
import argparse
import hashlib
import json
import pathlib
import shutil

Z0 = '6cf14a21fa133651f8c22427ee98c29f25cac1fd'
GROBX = '0ac297af76c594162e0de80578be9a84e0d3d795'
BABYBEAR = ('eco-12', 'eco-13', 'eco-14', 'gen-chandrasekhar-h-11', 'gen-chandrasekhar-h-12',
            'gen-chandrasekhar-h-13', 'gen-chandrasekhar-h-14', 'katsura-12', 'katsura-13',
            'mq-full-11-s0', 'mq-full-12-s0', 'noon-9', 'noon-10')
# The Z0 control skips the two rows over 40 s a call, as M38's did.
Z0_SKIPS = ('eco-14', 'gen-chandrasekhar-h-14')
GUARD = ('eco-12', 'eco-13', 'gen-chandrasekhar-h-11', 'gen-chandrasekhar-h-12',
         'gen-chandrasekhar-h-13', 'katsura-12', 'katsura-13', 'mq-full-11-s0', 'mq-full-12-s0',
         'noon-9', 'noon-10')
OPEN_M31 = ('mq-full-11-s0', 'mq-full-12-s0', 'noon-9')
WORKERS = (1, 4, 8, 16)
THREADS = (4, 8)
DERIVED = {'grobx_exact': dict(exact_reduction=True)}
for _t in THREADS:
    DERIVED[f'grobx_exact_t{_t}'] = dict(workers=_t, exact_reduction=True)
GROBX_FLAGS = 'thin LTO, codegen-units 16, -C target-cpu=x86-64-v3'
GROBX_RECIPE = (f'grobx 0.202.1: git archive {Z0} tools/external/grobx-driver; '
                "RUSTFLAGS='-C target-cpu=x86-64-v3' cargo build --release --locked")
# `run.mode_wait_seconds` is spent by run time as well as by waiting (#1623), so it is set past
# the job's expected length: a load refusal after a 16-worker attempt then waits and does not
# stop the job.
MODE_WAIT = dict(confirm=14400, guard=7200)


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def instance(source, inputs, field, row, derive):
    out = inputs / field / row
    out.mkdir(parents=True, exist_ok=True)
    names = ('record.json', 'grobx.json') if derive else ('record.json',)
    for name in names:
        shutil.copyfile(source / field / row / name, out / name)
    files = dict(record='record.json')
    if derive:
        base = json.loads((out / 'grobx.json').read_text())
        if base.get('workers') != 1 or base.get('exact_reduction'):
            raise SystemExit(f'{field}/{row}: grobx.json is not the one-thread default request')
        for key, overrides in DERIVED.items():
            (out / f'{key}.json').write_text(json.dumps(dict(base, **overrides)))
        files.update(grobx='grobx.json', **{k: f'{k}.json' for k in DERIVED})
    return dict(name=f'{field}/{row}', params=dict(id=f'{row}@{field}'),
                inputs={k: dict(path=str(out / f), sha256=sha(out / f)) for k, f in files.items()})


def zeebra(name, commit, binary, workers, instances=None, extra=()):
    arm = dict(name=name, commit=commit, binary=binary, sha256=sha(binary),
               build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                          recipe=f'git archive {commit} | tar -x; CARGO_INCREMENTAL=0 '
                                 'cargo build --release --locked --example m34_matrix'),
               argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                     '--wall-s', '300', '--engine', 'adaptive', *extra],
               workers=list(workers), library='zeebra')
    if instances is not None:
        arm['instances'] = instances
    return arm


def grobx(name, binary, key, threads):
    return dict(name=name, commit=GROBX, binary=binary, sha256=sha(binary),
                build=dict(profile='release', flags=GROBX_FLAGS, recipe=GROBX_RECIPE,
                           comparand=GROBX_RECIPE),
                argv=['{inputs[' + key + ']}'], workers=[threads], library=name)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('job', choices=('confirm', 'guard'))
    p.add_argument('--babybear', type=pathlib.Path)
    p.add_argument('--dev', type=pathlib.Path)
    p.add_argument('--inputs', type=pathlib.Path, required=True)
    p.add_argument('--commit', required=True, help="F's full commit")
    p.add_argument('--zeebra', required=True)
    p.add_argument('--z0', required=True)
    p.add_argument('--grobx')
    p.add_argument('--agent', required=True)
    p.add_argument('--repetitions', type=int)
    a = p.parse_args()
    if a.job == 'confirm':
        if not (a.babybear and a.grobx):
            p.error('confirm needs --babybear and --grobx')
        instances = [instance(a.babybear, a.inputs, 'babybear', r, True) for r in BABYBEAR]
        control = [f'babybear/{r}' for r in BABYBEAR if r not in Z0_SKIPS]
        arms = [zeebra('zeebra-exact', a.commit, a.zeebra, WORKERS),
                zeebra('zeebra-z0', Z0, a.z0, [1], control),
                grobx('grobx-exact', a.grobx, 'grobx_exact', 1),
                grobx('grobx', a.grobx, 'grobx', 1)]
        arms += [grobx(f'grobx-exact-t{t}', a.grobx, f'grobx_exact_t{t}', t) for t in THREADS]
        workers = list(WORKERS)
    else:
        if not a.dev:
            p.error('guard needs --dev')
        instances = ([instance(a.dev, a.inputs, 'w59', r, False) for r in GUARD]
                     + [instance(a.dev, a.inputs, 'm31', r, False) for r in OPEN_M31])
        arms = [zeebra('zeebra-exact', a.commit, a.zeebra, [1]),
                zeebra('zeebra-z0', Z0, a.z0, [1]),
                zeebra('zeebra-noband', a.commit, a.zeebra, [1], extra=['--no-band'])]
        workers = [1]
    repetitions = a.repetitions or dict(confirm=5, guard=7)[a.job]
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode='publication',
        context=dict(issue=1610, agent=a.agent, job=f'm39-i-{a.job}'),
        arms=arms, instances=instances,
        run=dict(workers=workers, cpus='8-23', repetitions=repetitions, interleave='rotate',
                 seeds=[0], retries=0, mode_wait_seconds=MODE_WAIT[a.job],
                 limits=dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=17179869184,
                             live_bytes=None, output_bytes=1073741824))), indent=1))


if __name__ == '__main__':
    main()
