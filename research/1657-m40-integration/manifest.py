#!/usr/bin/env python3
"""Write the inputs and a bench-job manifest for M40's integration read (#1657).

    manifest.py confirm --babybear DIR --inputs DIR --commit SHA --zeebra BIN --z0 BIN --grobx BIN --agent ID
    manifest.py guard   --dev DIR      --inputs DIR --commit SHA --zeebra BIN --z0 BIN --grobx BIN --agent ID
    manifest.py stages  --dev DIR      --inputs DIR --commit SHA --zeebra BIN --sig BIN --grobx BIN --agent ID
    manifest.py msolve  --panel DIR    --commit SHA --cli BIN --msolve BIN --agent ID

`--babybear` holds the saved requests of the 13 untouched BabyBear rows M37's, M38's and M39's
package I read (`babybear/<row>/record.json` and `grobx.json`); `--dev` holds #1549's requests for
the development rows (`<field>/<row>/...`). Each row under `--inputs` gets a copy and the grobx
requests M39 package A derives (`../1605-m39-a/manifest.py`): `exact_reduction`, and both grobx
routes at 4 and 8 threads.

- `confirm` is the scored read: E31, D31 and X31 in one job, both grobx routes at 1, 4 and 8
  threads, with Z0 at every count beside F on every row but the two over 40 s.
- `guard` is the E64 guard and X64 on the eleven rows at 2^64 - 59: F at every count, Z0 at one
  worker, and `zeebra-off`, F's binary with M40's four switches off, the one-binary read #1488
  asks for before a guard miss counts.
- `stages` is M39 package T's stage table at F (`--engine sig --stages`, the `research-sigf4`
  build) on the five kernel rows at 2^31 - 1, at 1, 4 and 8 workers, with the arm names package A
  used so that its `tables.py stages` reads the job unchanged.
- `msolve` is T1 of #1351's panel at GF(65521), exact against exact: F's command line with
  `--engine adaptive` (the default since #1683) against `msolve -l 2`, both at 1, 4, 8 and 16.
  Inputs come from `../1351-small-prime-panel/panel.py inputs`.
"""
import argparse
import importlib.util
import json
import pathlib

HERE = pathlib.Path(__file__).resolve()


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


m39 = _load('m39_a_manifest', HERE.parents[1] / '1605-m39-a' / 'manifest.py')

Z0 = 'ddee84183bb01b738ca922fa1ab595e00b0eeece'
BABYBEAR = ('eco-12', 'eco-13', 'eco-14', 'gen-chandrasekhar-h-11', 'gen-chandrasekhar-h-12',
            'gen-chandrasekhar-h-13', 'gen-chandrasekhar-h-14', 'katsura-12', 'katsura-13',
            'mq-full-11-s0', 'mq-full-12-s0', 'noon-9', 'noon-10')
# The Z0 control skips the two rows over 40 s a call, as M38's and M39's did.
Z0_SKIPS = ('eco-14', 'gen-chandrasekhar-h-14')
KERNEL = ('eco-13', 'katsura-13', 'gen-chandrasekhar-h-13', 'mq-full-12-s0', 'noon-9')
WORKERS = (1, 4, 8, 16)
STAGE_WORKERS = (1, 4, 8)
THREADS = (1, 4, 8)
# M40's four switches, each on by default at F; Z0 has none of them.
OFF = ('--no-parallel-symbolic', '--no-band-cascade', '--no-keep-cascade',
       '--no-interreduction-team')
MSOLVE_FIELD = 'gf65521'
MSOLVE_ROWS = ('gen-chandrasekhar-h-11', 'gen-chandrasekhar-h-12', 'katsura-11', 'katsura-12',
               'eco-12', 'eco-13', 'cyclic-7', 'cyclic-8', 'mq-full-11-s0', 'mq-full-12-s0',
               'noon-8', 'noon-9')
GROBX_RECIPE = (f'grobx 0.202.1: git archive {Z0} tools/external/grobx-driver; '
                "RUSTFLAGS='-C target-cpu=x86-64-v3' cargo build --release --locked")
# `run.mode_wait_seconds` is spent by run time as well as by waiting (#1623), so it is set past
# each job's expected length.
MODE_WAIT = dict(confirm=14400, guard=7200, stages=3600, msolve=7200)
REPETITIONS = dict(confirm=3, guard=3, stages=3, msolve=3)


def zeebra(name, commit, binary, workers, features=None, flags=('--engine', 'adaptive'),
           instances=None):
    build = 'cargo build --release --locked --example m34_matrix' + (
        f' --features {features}' if features else '')
    arm = dict(name=name, commit=commit, binary=binary, sha256=m39.sha(binary),
               build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                          recipe=f'git archive {commit} | tar -x; CARGO_INCREMENTAL=0 {build}'),
               argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                     '--wall-s', '300', *flags],
               workers=list(workers), library='zeebra')
    if instances is not None:
        arm['instances'] = list(instances)
    return arm


def grobx(name, binary, key, threads, instances=None):
    arm = dict(name=name, commit=m39.GROBX, binary=binary, sha256=m39.sha(binary),
               build=dict(profile='release', flags=m39.GROBX_FLAGS, recipe=GROBX_RECIPE,
                          comparand=GROBX_RECIPE),
               argv=['{inputs[' + key + ']}'], workers=[threads], library=name)
    if instances is not None:
        arm['instances'] = list(instances)
    return arm


def grobx_arms(binary, exact_names, default_names):
    """Both grobx routes at each thread count, under the given arm names (t -> name)."""
    out = []
    for t in THREADS:
        suffix = '' if t == 1 else f'_t{t}'
        if t in exact_names:
            out.append(grobx(exact_names[t], binary, f'grobx_exact{suffix}', t))
        if t in default_names:
            out.append(grobx(default_names[t], binary, f'grobx{suffix}', t))
    return out


def bench_jobs(a):
    if a.job == 'confirm':
        instances = [m39.instance(a.babybear, a.inputs, 'babybear', r) for r in BABYBEAR]
        control = [f'babybear/{r}' for r in BABYBEAR if r not in Z0_SKIPS]
        arms = [zeebra('zeebra-exact', a.commit, a.zeebra, WORKERS),
                zeebra('zeebra-z0', Z0, a.z0, WORKERS, instances=control)]
        arms += grobx_arms(a.grobx, {1: 'grobx-exact', 4: 'grobx-exact-t4', 8: 'grobx-exact-t8'},
                           {1: 'grobx', 4: 'grobx-t4', 8: 'grobx-t8'})
        return instances, arms, list(WORKERS)
    if a.job == 'guard':
        instances = [m39.instance(a.dev, a.inputs, 'w59', r) for r in m39.ROWS]
        arms = [zeebra('zeebra-exact', a.commit, a.zeebra, WORKERS),
                zeebra('zeebra-z0', Z0, a.z0, [1]),
                zeebra('zeebra-off', a.commit, a.zeebra, [1], flags=('--engine', 'adaptive', *OFF))]
        arms += grobx_arms(a.grobx, {1: 'grobx-exact-t1', 4: 'grobx-exact-t4',
                                     8: 'grobx-exact-t8'}, {})
        return instances, arms, list(WORKERS)
    instances = [m39.instance(a.dev, a.inputs, 'm31', r) for r in KERNEL]
    arms = [zeebra('zeebra-sig', a.commit, a.sig, STAGE_WORKERS, features='research-sigf4',
                   flags=('--engine', 'sig', '--stages')),
            zeebra('zeebra-exact', a.commit, a.zeebra, STAGE_WORKERS)]
    arms += grobx_arms(a.grobx, {1: 'grobx-exact-t1', 8: 'grobx-exact-t8'}, {})
    return instances, arms, list(STAGE_WORKERS)


def msolve_job(a):
    panel = _load('small_prime_panel', HERE.parents[1] / '1351-small-prime-panel' / 'panel.py')
    instances = []
    for row in MSOLVE_ROWS:
        d = pathlib.Path(a.panel, MSOLVE_FIELD, row)
        files = dict(record='record.json', ms='in.ms')
        instances.append(dict(name=f'{MSOLVE_FIELD}/{row}', params=dict(id=f'{row}@{MSOLVE_FIELD}'),
                              inputs={k: dict(path=str(d / f), sha256=m39.sha(d / f))
                                      for k, f in files.items()}))
    spec = panel.ARMS['msolve-exact']
    cli = dict(name='zeebra-adaptive', commit=a.commit, binary=a.cli, sha256=m39.sha(a.cli),
               build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                          recipe=f'git archive {a.commit} | tar -x; CARGO_INCREMENTAL=0 cargo build '
                                 '--release --locked --features external-runners --bin zeebra'),
               argv=panel.arm_argv('zeebra-adaptive', 'T1'), workers=list(WORKERS),
               library='zeebra', guarantee='exact')
    ms = dict(name='msolve-exact', commit=spec['commit'], binary=a.msolve, sha256=m39.sha(a.msolve),
              build=dict(profile='release', flags='as provisioned', recipe=spec['provenance'],
                         comparand=spec['provenance']),
              argv=panel.arm_argv('msolve-exact', 'T1'), workers=list(WORKERS),
              library='msolve', guarantee='exact')
    return instances, [cli, ms], list(WORKERS), dict(
        wall_seconds=panel.CAP_S + 30, kill_after_seconds=30, rss_bytes=panel.RSS, live_bytes=None,
        output_bytes=panel.OUTPUT)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('job', choices=('confirm', 'guard', 'stages', 'msolve'))
    p.add_argument('--babybear', type=pathlib.Path)
    p.add_argument('--dev', type=pathlib.Path)
    p.add_argument('--panel', type=pathlib.Path)
    p.add_argument('--inputs', type=pathlib.Path)
    p.add_argument('--commit', required=True, help="F's full commit")
    p.add_argument('--zeebra')
    p.add_argument('--z0')
    p.add_argument('--sig')
    p.add_argument('--grobx')
    p.add_argument('--cli')
    p.add_argument('--msolve')
    p.add_argument('--agent', required=True)
    p.add_argument('--repetitions', type=int)
    a = p.parse_args()
    need = dict(confirm=('babybear', 'inputs', 'zeebra', 'z0', 'grobx'),
                guard=('dev', 'inputs', 'zeebra', 'z0', 'grobx'),
                stages=('dev', 'inputs', 'zeebra', 'sig', 'grobx'),
                msolve=('panel', 'cli', 'msolve'))[a.job]
    missing = [k for k in need if getattr(a, k) is None]
    if missing:
        p.error(f'{a.job} needs ' + ', '.join(f'--{k}' for k in missing))
    limits = dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=17179869184, live_bytes=None,
                  output_bytes=1073741824)
    if a.job == 'msolve':
        instances, arms, workers, limits = msolve_job(a)
        label = 'm40-i-msolve-t1'
    else:
        instances, arms, workers = bench_jobs(a)
        label = f'm40-i-{a.job}'
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode='publication',
        context=dict(issue=1657, agent=a.agent, job=label),
        arms=arms, instances=instances,
        run=dict(workers=workers, cpus='8-23', repetitions=a.repetitions or REPETITIONS[a.job],
                 interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=MODE_WAIT[a.job],
                 limits=limits)), indent=1))


if __name__ == '__main__':
    main()
