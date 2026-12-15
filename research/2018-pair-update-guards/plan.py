#!/usr/bin/env python3
"""The jobs of #2018's pinned guards for #1936, as declared before any attempt.

    plan.py JOB --agent ID --after M34_1936 --before M34_1935 --catalog DIR [--mode MODE] > job.json
    plan.py --list

Two arms of `m34_matrix`, #1936's commit (`after`) and its parent, #1935's build (`before`), with the
command line of #1935's and #1936's laptop reads. The named rows and the AIR chain are forced to
conventional F4 (`--engine f4`), the engine #1936 changed. M40's guard rows run at the default
(`--engine adaptive`), as M40 and M43 read them: forced conventional F4 does not finish
Chandrasekhar-H 14 or Eco-14 in 120 s at eight workers, where the default takes 19 and 9 s.
`--catalog DIR` holds the records `records.py` writes for the issue's named rows; every other row
reads the record an earlier job already pinned, by path and SHA-256.
"""
import argparse
import hashlib
import json
import pathlib

AFTER = '1844c5e96b209694a89edc63941b2727fd537d73'   # measured/1936-pair-update-lcms
BEFORE = '2e0c4a201a2e4b7ebcbf6a791355c0f05d3ee9b6'  # measured/1935-f4-remainder-clocks
JOBS_ROOT = pathlib.Path('/buildcache/bench-jobs')
# The SMT siblings of cores 8-39 (CCDs 1-4), as the M44 session's window assigns; the widest attempt
# is 8 workers, and a publication job holds the machine-wide lock, so the cores' other threads idle.
CPUS = '72-103'

# The issue's named guards, from records.py's catalog.
NAMED = [('m31/katsura-7', 'katsura-7@m31', None), ('m31/katsura-11', 'katsura-11@m31', None),
         ('m31/cyclic-5', 'cyclic-5@m31', None), ('m31/cyclic-7', 'cyclic-7@m31', None)]
# Planted MQ-20 at eight workers only: a development probe of forced conventional F4 on it took
# 456 s at eight workers and passed 600 s at one, on a loaded box.
MQ20 = [('m31/mq-dense-20-s20', 'mq-dense-20-s20@m31', 'b67448f651aa')]
# M40's guard rows, as M43 package I read them (jobs 0b3be4d89b90 and 883e0d8c37cb).
M40 = ([(f'w59/{r}', f'{r}@w59', '9a9191db763f') for r in (
    'eco-12', 'eco-13', 'gen-chandrasekhar-h-11', 'gen-chandrasekhar-h-12', 'gen-chandrasekhar-h-13',
    'katsura-12', 'katsura-13', 'mq-full-11-s0', 'mq-full-12-s0', 'noon-9', 'noon-10')]
    + [(f'babybear/{r}', f'{r}@babybear', '8a34bb917fcf') for r in (
        'eco-12', 'eco-13', 'eco-14', 'gen-chandrasekhar-h-11', 'gen-chandrasekhar-h-12',
        'gen-chandrasekhar-h-13', 'gen-chandrasekhar-h-14', 'katsura-12', 'katsura-13',
        'mq-full-11-s0', 'mq-full-12-s0', 'noon-9', 'noon-10')])
# The AIR chain at heights 1 and 2, package A's records (job b7110f065937).
AIR = [(f'babybear/poseidon2-air-chain-{h}', f'poseidon2-air-chain-{h}@babybear', 'b7110f065937')
       for h in (1, 2)]

# job: (rows, engine, workers, staged arms too, repetitions, solver wall s, attempt cap s, rss bytes, budget s)
JOBS = {
    'named': (NAMED, 'f4', [1, 8], False, 9, 300, 360, 16 << 30, 3600),
    'mq20': (MQ20, 'f4', [8], False, 9, 1080, 1200, 64 << 30, 9000),
    'm40': (M40, 'adaptive', [1, 8], False, 9, 300, 330, 16 << 30, 10800),
    'air': (AIR, 'f4', [1, 8], True, 9, 300, 360, 64 << 30, 7200),
}
COMMON = ['--task', 'gb', '--live-budget-mb', '68720', '--matrix-side', '100000000']


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def instance(name, row_id, job, catalog):
    if job:
        path = JOBS_ROOT / job / 'inputs' / name.replace('/', '__') / 'record' / 'record.json'
    else:
        path = catalog / f'{row_id}.json'
    return dict(name=name, params=dict(id=row_id), inputs=dict(record=dict(path=str(path), sha256=sha(path))))


def arm(name, binary, commit, engine, workers, wall, staged):
    argv = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--engine', engine, *COMMON,
            '--wall-s', str(wall)] + (['--stages'] if staged else [])
    return dict(name=name, commit=commit, binary=str(binary), sha256=sha(binary), library='zeebra',
                workers=workers,
                build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                           recipe=f'git archive {commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 '
                                  'cargo build --release --locked -j16 --example m34_matrix'),
                argv=argv)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=sorted(JOBS))
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--after', type=pathlib.Path)
    p.add_argument('--before', type=pathlib.Path)
    p.add_argument('--catalog', type=pathlib.Path)
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    a = p.parse_args()
    if a.list or not a.job:
        for name, (rows, engine, workers, staged, reps, wall, cap, rss, budget) in JOBS.items():
            print(f"{name}: {len(rows)} rows, --engine {engine}, workers {workers}, {reps} repetitions, solver wall {wall} s, "
                  f"budget {budget} s, arms after, before{', after-stages, before-stages' if staged else ''}")
        return
    rows, engine, workers, staged, reps, wall, cap, rss, budget = JOBS[a.job]
    arms = [arm('after', a.after, AFTER, engine, workers, wall, False), arm('before', a.before, BEFORE, engine, workers, wall, False)]
    if staged:
        arms += [arm('after-stages', a.after, AFTER, engine, workers, wall, True),
                 arm('before-stages', a.before, BEFORE, engine, workers, wall, True)]
    job = {
        'schema': 'bench-job-manifest-v1', 'mode': a.mode,
        'context': dict(issue=2018, agent=a.agent, job=f'm44-2018-{a.job}'),
        'arms': arms,
        'instances': [instance(n, i, j, a.catalog) for n, i, j in rows],
        'run': dict(workers=workers, cpus=CPUS, placement='whole-ccd', repetitions=reps,
                    interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=3600,
                    limits=dict(wall_seconds=cap, kill_after_seconds=60, rss_bytes=rss, live_bytes=None,
                                output_bytes=1 << 30, aggregate_wall_seconds=budget)),
    }
    print(json.dumps(job, indent=1))


if __name__ == '__main__':
    main()
