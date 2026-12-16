#!/usr/bin/env python3
"""The jobs of #1953's pinned read, as declared before any attempt.

    plan.py JOB --agent ID --idle BIN --plain BIN > job.json
    plan.py --list

`share`: the counters on in M42's configuration (`--no-pairs-team --no-lane16`) on M42's six rows at
8, 16 and 32 workers, for the 2-point share check against `research/1806-team-idle/records.jsonl`.
`cost`: three arms on two short rows at 8 and 32 workers: `on` and `off` are one
`research-team-idle` binary with and without `--team-idle`, `plain` is the default-feature build, so
the 0.5% limit covers probes compiled in but off as well as switched on.
"""
import argparse
import hashlib
import json
import pathlib

COMMIT = 'e053ca4a521c39c6f5ebdb3be4478614fc521251'  # measured/1953-stage-accounting
INPUTS = pathlib.Path('/buildcache/bench-jobs/19d1c3b42b95/inputs')  # M42's pinned records
# CCDs 1-4; an attempt takes the first w cores, SMT siblings (64-127) idle.
CPUS = '8-39'
ROWS = [('babybear/bilinear-4x12-s1', 'bilinear-4x12-s1@babybear'),
        ('babybear/mq-full-14-s0', 'mq-full-14-s0@babybear'),
        ('m31/mq-dense-20-s20', 'mq-dense-20-s20@m31'),
        ('goldilocks/mq-full-13-s0', 'mq-full-13-s0@goldilocks'),
        ('gf31/mq-dense-20-s20', 'mq-dense-20-s20@gf31'),
        ('gamba/gamba-minrank_d_3_p_2_q_8_r_2-15', 'gamba-minrank_d_3_p_2_q_8_r_2-15')]
# #2174's paired cost rows: 13 and 30 s at 8 workers in the development read.
COST_ROWS = [r for r in ROWS if r[1] in ('mq-dense-20-s20@gf31', 'mq-full-13-s0@goldilocks')]
# M42's discovery-tier flags (research/1806-team-idle/jobs/).
COMMON = ['--task', 'gb', '--engine', 'sig', '--wall-s', '1740', '--live-budget-mb', '68720',
          '--matrix-side', '100000000', '--conversion-mb', '68720', '--conversion-dimension', '40000',
          '--memory-ceiling', '{rss_bytes}']
RECIPE = (f'git archive {COMMIT} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 '
          'cargo build --release --locked -j16 --example m34_matrix')

# job: (rows, workers, repetitions, aggregate budget s, expected wall s)
# Expected wall: the minimum per cell of #2174's development reads, which ran under load.
JOBS = {
    'share': (ROWS, [8, 16, 32], 2, 4500, 2230),
    'cost': (COST_ROWS, [8, 32], 10, 4500, 2020),
}


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def instance(name, row_id):
    path = INPUTS / name.replace('/', '__') / 'record' / 'record.json'
    return dict(name=name, params=dict(id=row_id), inputs=dict(record=dict(path=str(path), sha256=sha(path))))


def arm(name, binary, workers, extra, features):
    return dict(name=name, commit=COMMIT, binary=str(binary), sha256=sha(binary), library='zeebra',
                workers=workers,
                build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                           recipe=RECIPE + (f' --features {features}' if features else '')),
                argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                      *COMMON, *extra])


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=sorted(JOBS))
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--idle', type=pathlib.Path, help='m34_matrix built --features research-team-idle')
    p.add_argument('--plain', type=pathlib.Path, help='m34_matrix built with default features')
    a = p.parse_args()
    if a.list or not a.job:
        for name, (rows, workers, reps, budget, wall) in JOBS.items():
            print(f'{name}: {len(rows)} rows, workers {workers}, {reps} repetitions, '
                  f'expected wall {wall} s, budget {budget} s')
        return
    rows, workers, reps, budget, _ = JOBS[a.job]
    idle = 'research-team-idle'
    if a.job == 'share':
        arms = [arm('on-m42cfg', a.idle, workers, ['--no-pairs-team', '--no-lane16', '--team-idle'], idle)]
    else:
        arms = [arm('off', a.idle, workers, [], idle), arm('on', a.idle, workers, ['--team-idle'], idle),
                arm('plain', a.plain, workers, [], None)]
    job = {
        'schema': 'bench-job-manifest-v1', 'mode': 'publication',
        'context': dict(issue=1953, agent=a.agent, job=f'm44-1953-{a.job}'),
        'arms': arms,
        'instances': [instance(n, i) for n, i in rows],
        'run': dict(workers=workers, cpus=CPUS, placement='whole-ccd', repetitions=reps,
                    interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=3600,
                    limits=dict(wall_seconds=1800, kill_after_seconds=60, rss_bytes=64 << 30,
                                memory_max_bytes=73014444032, live_bytes=None, output_bytes=1 << 30,
                                aggregate_wall_seconds=budget)),
    }
    print(json.dumps(job, indent=1))


if __name__ == '__main__':
    main()
