#!/usr/bin/env python3
"""The jobs of M43's integration read (#1911), as declared before any attempt.

    plan.py JOB --agent ID --final DIR --commit SHA [--mode publication|dev] [--budget-s N]
                [--repetitions N] [--heldout INSTANCES.json] > job.json
    plan.py --list

Every job is derived from package A's Z0 jobs under /buildcache/bench-jobs: A's rows, the records
those jobs kept (checked by hash), A's limits and A's command lines. A Zeebra arm is A's
`zeebra-gb` line run by one of two binaries: `zeebra-f`, the final tree's `m34_matrix` under
`--final`, and `zeebra-z0`, package A's frozen one. `-stages` adds `--stages --heartbeat`. The
comparand arms are A's `grobx-gb` and `msolve-gb` arms unchanged (Z0's `comparand_arm`, the pinned
driver), with their kept directory moved under `--final`. `--heldout` is the `instances` list of
`research/1908-z0/manifest.py probe --row mq-dense-20-s1020@gf31`, the one row no Z0 job holds.
"""
import argparse
import hashlib
import json
import pathlib
import sys

JOBS_ROOT = pathlib.Path('/buildcache/bench-jobs')
Z0_DIR = pathlib.Path('/buildcache/cargo-target/zeebra-1908')
Z0 = '9b61b17146f98443ad2b1c0fb4346b9183c4b0ba'
PLANTED, DENSE, STRUCTURED, W1 = 'b67448f651aa', '5e83b0095b61', '0edb1713f692', 'e1c8aa3a9789'
POSEIDON, POINT, GUARD31, GUARD64 = '1804c4a25f61', '5bc0aab1256c', '8a34bb917fcf', '9a9191db763f'
HELDOUT = 'heldout'

M31, GF31 = 'm31/mq-dense-20-s20', 'gf31/mq-dense-20-s20'
GF31_HELD = 'gf31/mq-dense-20-s1020'
MQ14, MQ13 = 'babybear/mq-full-14-s0', 'goldilocks/mq-full-13-s0'
MINRANK, BILINEAR = 'gamba/gamba-minrank_d_3_p_2_q_8_r_2-15', 'babybear/bilinear-4x12-s1'
P2, PT = 'goldilocks/poseidon2-rf2-rp3-s0', 'goldilocks/pt-poseidon2-rf2-rp3-s0'
MULTI = [8, 16, 32]
F, Z, FS, ZS, G, M = 'zeebra-f', 'zeebra-z0', 'zeebra-f-stages', 'zeebra-z0-stages', 'grobx-gb', 'msolve-gb'

# job: (bases, rows or None for all, repetitions, budget s, arms). The budget is the estimate and one
# attempt's cap, which the journal charges ahead (#1856); the limits are package A's, unchanged.
# arm: (name, workers, rows or None for the job's)
JOBS = {
    # (b) Level at 32: Zeebra against grobx at 32 workers on both planted MQ-20 rows, nine pairs.
    'level': ([PLANTED], [M31, GF31], 9, 3200, [(F, [32], None), (Z, [32], None), (G, [32], None)]),
    'level-heldout': ([HELDOUT], [GF31_HELD], 9, 2500, [(F, [32], None), (Z, [32], None), (G, [32], None)]),
    # (c) L's memory cell: planted MQ-20 at GF(31), 8 workers, nine pairs.
    'l-memory': ([PLANTED], [GF31], 9, 2800, [(F, [8], None), (Z, [8], None)]),
    # (d) The remainder at 32 workers.
    'stages': ([PLANTED], [M31, GF31], 3, 2200, [(FS, [32], None), (ZS, [32], None)]),
    # (a) The panel at 8, 16 and 32 with each comparand's own 8 and 32.
    'panel-mq': ([PLANTED, DENSE], [M31, GF31, MQ14, MQ13], 3, 6400,
                 [(F, MULTI, None), (Z, MULTI, None), (G, [8, 32], None), (M, [8, 32], [M31, GF31])]),
    'panel-structured': ([STRUCTURED], [MINRANK, BILINEAR], 3, 4000,
                         [(F, MULTI, None), (Z, MULTI, None), (G, [8, 32], [MINRANK]), (M, [8, 32], [BILINEAR])]),
    'long-comparands': ([STRUCTURED], [MINRANK, BILINEAR], 1, 3100,
                        [(G, [8, 32], [BILINEAR]), (M, [8, 32], [MINRANK])]),
    'poseidon': ([POSEIDON], [P2], 1, 4800, [(F, MULTI, None), (Z, MULTI, None), (G, [8, 32], None)]),
    'poseidon-more': ([POSEIDON], [P2], 2, 3600, [(F, MULTI, None)]),
    # One worker: the panel's six rows on the final tree, Z0 beside it where no flip is a lane.
    'w1': ([W1], [M31, GF31, MQ14, MQ13, MINRANK, BILINEAR], 1, 3900,
           [(F, [1], None), (Z, [1], [M31, MQ14, MQ13, BILINEAR])]),
    # (c) M40's 24 guard rows at 1 and 8 workers.
    'guard-e31': ([GUARD31], None, 3, 2500, [('zeebra-guard-f', [1, 8], None), ('zeebra-guard-z0', [1, 8], None)]),
    'guard-e64': ([GUARD64], None, 3, 1800, [('zeebra-guard-f', [1, 8], None), ('zeebra-guard-z0', [1, 8], None)]),
    # Read only if hours remain: conversion at D = 16,807.
    'conversion': ([POINT], [PT], 1, 2900, [('zeebra-point-f', [16, 32], None)]),
    # Amendment A1: grobx alone at 32 workers, run with `--mode dev`, to say whether the mode moves its cell.
    'grobx-mode': ([PLANTED], [M31, GF31], 3, 2100, [(G, [32], None)]),
}


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def instances_of(source, rows, heldout):
    if source == HELDOUT:
        items = json.loads(pathlib.Path(heldout).read_text())
        for item in items:
            record = item['inputs']['record']
            if sha(record['path']) != record['sha256']:
                raise SystemExit(f"{record['path']}: not the record of {item['name']}")
        return items
    base = JOBS_ROOT / source
    out = []
    for item in json.loads((base / 'manifest.json').read_text())['instances']:
        if rows is not None and item['name'] not in rows:
            continue
        record = item['inputs']['record']
        kept = base / 'inputs' / item['name'].replace('/', '__') / 'record' / pathlib.Path(record['path']).name
        if not kept.is_file() or sha(kept) != record['sha256']:
            raise SystemExit(f'{kept}: not the record of {item["name"]}')
        out.append(dict(item, inputs=dict(record=dict(path=str(kept), sha256=record['sha256']))))
    return out


def base_arm(job, name):
    for arm in json.loads((JOBS_ROOT / job / 'manifest.json').read_text())['arms']:
        if arm['name'] == name:
            return arm
    raise SystemExit(f'{job} has no arm {name}')


def arm_of(name, workers, rows, a, label):
    if name in (G, M):
        arm = dict(base_arm(PLANTED, name))
        argv = list(arm['argv'])
        kind = name.split('-')[0]
        argv[argv.index('--work-dir') + 1] = f'{a.final}/work/comparand/{label}/{kind}/{{instance}}-{{workers}}-{{rep}}'
        if sha(arm['binary']) != arm['sha256']:
            raise SystemExit(f"{arm['binary']}: not package A's comparand_arm")
        arm.update(argv=argv)
    else:
        source = dict(guard=(GUARD31, 'zeebra-guard'), point=(POINT, 'zeebra-point')).get(
            name.split('-')[1], (PLANTED, 'zeebra-gb'))
        arm = dict(base_arm(*source))
        final = not name.replace('-stages', '').endswith('-z0')
        binary = str((pathlib.Path(a.final) if final else Z0_DIR) / 'target/release/examples/m34_matrix')
        commit = a.commit if final else Z0
        argv = list(arm['argv'])
        if name.endswith('-stages'):
            argv += ['--stages', '--heartbeat', '{heartbeat}']
        arm.update(name=name, commit=commit, binary=binary, sha256=sha(binary), argv=argv, library='zeebra',
                   build=dict(arm['build'], recipe=f'git archive {commit} | tar -x; RUSTC_WRAPPER="" '
                              'CARGO_INCREMENTAL=0 cargo build --release --locked -j24 --example m34_matrix'))
    arm['workers'] = workers
    arm.pop('instances', None)
    if rows:
        arm['instances'] = rows
    return arm


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=sorted(JOBS))
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--final', help="the final tree's build directory")
    p.add_argument('--commit', help="the final tree's commit")
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    p.add_argument('--heldout')
    p.add_argument('--repetitions', type=int, help='in place of the declared count')
    p.add_argument('--budget-s', type=int, help='in place of the declared budget')
    a = p.parse_args()
    if a.list or not a.job:
        for name, (_, rows, repetitions, budget, arms) in JOBS.items():
            print(f"{name}: {repetitions} repetitions, budget {budget} s; "
                  f"arms {', '.join(f'{n} at {w}' for n, w, _ in arms)}; rows {', '.join(rows) if rows else 'all'}")
        return
    bases, rows, repetitions, budget, arms = JOBS[a.job]
    instances = [item for source in bases for item in instances_of(source, rows, a.heldout)]
    missing = set(rows or ()) - {item['name'] for item in instances}
    if missing or not instances:
        raise SystemExit(f'rows not in the base jobs: {sorted(missing)}')
    first = PLANTED if bases[0] == HELDOUT else bases[0]
    run = json.loads((JOBS_ROOT / first / 'manifest.json').read_text())['run']
    limits = dict(run['limits'], aggregate_wall_seconds=a.budget_s or budget)
    built = [arm_of(name, workers, only, a, a.job) for name, workers, only in arms]
    run = dict(run, workers=sorted({w for _, workers, _ in arms for w in workers}), cpus='8-39',
               placement='whole-ccd', repetitions=a.repetitions or repetitions, interleave='rotate',
               seeds=[0], retries=0, mode_wait_seconds=600, limits=limits)
    print(json.dumps(dict(schema='bench-job-manifest-v1', mode=a.mode,
                          context=dict(issue=1911, agent=a.agent, job=f'm43-i-{a.job}'),
                          arms=built, instances=instances, run=run), indent=1))


if __name__ == '__main__':
    main()
