#!/usr/bin/env python3
"""Write the inputs and a bench-job manifest for one job of M43's Z0 read (#1908).

    manifest.py JOB --commit C --zeebra BIN --runner BIN --grobx BIN --msolve BIN --bin DIR \
        --kept DIR --work DIR --agent ID --budget-s N [--mode dev|publication] \
        [--guard-job DIR] [--row ID --workers 16,32 --arms zeebra,grobx --tier T --repetitions N]

`--zeebra` is Z0's `m34_matrix` and `--runner` its `comparand_arm`; `--bin` holds the commit's
generator examples; `--kept` holds `<row id>.json`, the catalog record of a row whose generator
needs a fixture (the MinRank rows), checked against the manifest's frozen identity like any
other. `--budget-s` is the journal's budget of child wall, charged ahead by one attempt's cap.
Every read states its tier's explicit limits on CPUs 8-39, whole CCDs, an attempt on the first
w of them.

Arms: `zeebra` is the default route's timing record; `stages` the same with `--stages` and the
heartbeat (the remainder's split, not a timing record); `grobx` and `msolve` run through
`comparand_arm`, which keeps each attempt's directory under `--work` so that `tables.py extract`
can read the comparand's own clock from its log; `point` is `--task point --stages` (the conversion row). `guards` reads M40's
guard rows from one of M42 package A's guard jobs. `probe` reads named rows (`--row`).
"""
import argparse
import hashlib
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_manifest as campaign  # noqa: E402
import campaign_record  # noqa: E402

CPUS = '8-39'
MULTI = [8, 16, 32]
GROBX = '0ac297af76c594162e0de80578be9a84e0d3d795'
PINS = dict(
    grobx="grobx 0.202.1 (0ac297af): git archive ddee8418 tools/external/grobx-driver; "
          "RUSTFLAGS='-C target-cpu=x86-64-v3' cargo build --release --locked (M40 package A)",
    msolve='msolve 0.11.0 as tools/external/provision.sh installs it')

PLANTED = ('mq-dense-20-s20@m31', 'mq-dense-20-s20@gf31')
DENSE = ('mq-full-14-s0@babybear', 'mq-full-13-s0@goldilocks')
MINRANK = 'gamba-minrank_d_3_p_2_q_8_r_2-15'
BILINEAR = 'bilinear-4x12-s1@babybear'
POSEIDON = 'poseidon2-rf2-rp3-s0@goldilocks'
POINT = 'pt-poseidon2-rf2-rp3-s0@goldilocks'
SIX = PLANTED + DENSE + (MINRANK, BILINEAR)
# job: (repetitions, ((arm, workers, row ids), ...))
JOBS = {
    'planted': (3, (('zeebra', MULTI, PLANTED), ('stages', [8, 32], PLANTED),
                    ('grobx', MULTI, PLANTED), ('msolve', MULTI, PLANTED))),
    'dense': (3, (('zeebra', MULTI, DENSE), ('stages', [8, 32], DENSE), ('grobx', MULTI, DENSE),
                  ('msolve', MULTI, DENSE[1:]))),
    'structured': (3, (('zeebra', MULTI, (MINRANK, BILINEAR)), ('stages', [8, 32], (MINRANK, BILINEAR)),
                       ('grobx', MULTI, (MINRANK,)), ('msolve', MULTI, (BILINEAR,)))),
    'long-comparands': (1, (('grobx', MULTI, (BILINEAR,)), ('msolve', MULTI, (MINRANK,)))),
    'w1': (1, (('zeebra', [1], SIX), ('stages', [1], PLANTED))),
    'w1-comparands': (1, (('grobx', [1], SIX), ('msolve', [1], PLANTED + (MINRANK, BILINEAR)))),
    'poseidon': (1, (('zeebra', MULTI, (POSEIDON,)), ('stages', [8, 32], (POSEIDON,)),
                     ('grobx', MULTI, (POSEIDON,)), ('msolve', [8], (POSEIDON,)))),
    'conversion': (1, (('point', [16, 32], (POINT,)),)),
}


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def record_of(row, a):
    kept = pathlib.Path(a.kept) / f"{row['id']}.json" if a.kept else None
    if kept is not None and kept.is_file():
        record = dict(json.loads(kept.read_text())[0], id=row['id'], task=row['task'])
    else:
        record = campaign.build(row, a.bin)
        if record is None:
            raise SystemExit(f"{row['id']}: its generator needs --bin, or its record --kept")
    campaign.check_identity(row, record)
    return record


def recipe(a, example):
    return (f'git archive {a.commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release '
            f'--locked -j24 --example {example}')


def arm_of(kind, workers, names, a, tier):
    build = dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)')
    base = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}']
    if kind in ('grobx', 'msolve'):
        binary = str(pathlib.Path(getattr(a, kind)).resolve())
        return dict(name=f'{kind}-gb', commit=a.commit, binary=a.runner, sha256=sha(a.runner),
                    contract='T-GB', instances=names, workers=workers, library=kind, configuration=tier,
                    build=dict(build, recipe=recipe(a, 'comparand_arm'),
                               comparand=f'{PINS[kind]}; {binary}, sha256 {sha(binary)}'),
                    argv=base + campaign.comparand_flags(a.m, tier, kind) + [
                        '--binary', binary, '--work-dir',
                        f'{a.work}/comparand/{a.label or a.job}/{kind}/{{instance}}-{{workers}}-{{rep}}'])
    task = 'point' if kind == 'point' else 'gb'
    argv = base + ['--task', task] + campaign.flags(a.m, tier, 'adaptive')
    if kind == 'zeebra':
        argv += ['--memory-ceiling', '{rss_bytes}']
    elif kind == 'stages':
        argv += ['--memory-ceiling', '{rss_bytes}', '--stages', '--heartbeat', '{heartbeat}']
    else:  # as M42 read the point task: the reply then carries `point_stages` and the FGLM stages
        argv += ['--stages']
    name = dict(zeebra='zeebra-gb', stages='zeebra-gb-stages', point='zeebra-point')[kind]
    return dict(name=name, commit=a.commit, binary=a.zeebra, sha256=sha(a.zeebra),
                contract='T-PT1' if kind == 'point' else 'T-GB', instances=names, workers=workers,
                library='zeebra', configuration='dispatcher',
                build=dict(build, recipe=recipe(a, 'm34_matrix')), argv=argv)


def guards(a, limits):
    """M40's guard rows as one of M42 package A's guard jobs holds them, Zeebra at this commit."""
    source = pathlib.Path(a.guard_job)
    job = json.loads((source / 'manifest.json').read_text())
    base = job['arms'][0]
    for item in job['instances']:
        record = item['inputs']['record']
        kept = source / 'inputs' / item['name'].replace('/', '__') / 'record' / pathlib.Path(record['path']).name
        if not kept.is_file() or sha(kept) != record['sha256']:
            raise SystemExit(f'{kept}: not the record of {item["name"]}')
        item['inputs'] = dict(record=dict(path=str(kept), sha256=record['sha256']))
    counts = [int(w) for w in a.workers.split(',')] if a.workers else [1, 8]
    arm = dict(base, name='zeebra-guard', commit=a.commit, binary=a.zeebra, sha256=sha(a.zeebra),
               workers=counts, build=dict(base['build'], recipe=recipe(a, 'm34_matrix')))
    run = dict(job['run'], workers=counts, cpus=CPUS, placement='whole-ccd', repetitions=a.repetitions or 1,
               mode_wait_seconds=600)
    run['limits'] = dict(job['run']['limits'], aggregate_wall_seconds=limits['aggregate_wall_seconds'])
    return [arm], job['instances'], run


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', choices=sorted(JOBS) + ['guards', 'probe'])
    for flag in ('--commit', '--zeebra', '--runner', '--grobx', '--msolve', '--agent'):
        p.add_argument(flag, required=True)
    p.add_argument('--work', type=pathlib.Path, required=True)
    p.add_argument('--budget-s', type=int, required=True)
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    p.add_argument('--bin')
    p.add_argument('--kept')
    p.add_argument('--guard-job')
    p.add_argument('--row', action='append', default=[])
    p.add_argument('--workers', help='probe and guards: the counts')
    p.add_argument('--arms', default='zeebra', help='probe: the arms')
    p.add_argument('--tier', default='discovery')
    p.add_argument('--label', default='')
    p.add_argument('--repetitions', type=int)
    a = p.parse_args()
    campaign_record.head = lambda: a.commit  # the generators are the commit's, not this checkout's
    a.m = json.loads(campaign.MANIFEST.read_text())
    rows = {r['id']: r for r in a.m['rows']}
    limits = dict(campaign.job_limits(a.m, a.tier), kill_after_seconds=60, live_bytes=None,
                  aggregate_wall_seconds=a.budget_s, output_bytes=1 << 30)
    if a.job == 'guards':
        arms, instances, run = guards(a, limits)
    else:
        if a.job == 'probe':
            counts = [int(w) for w in a.workers.split(',')]
            repetitions = a.repetitions or 1
            groups = tuple((arm, counts, tuple(a.row)) for arm in a.arms.split(','))
        else:
            repetitions, groups = JOBS[a.job]
        ids = list(dict.fromkeys(rid for _, _, rids in groups for rid in rids))
        instances = [campaign.instance(rows[rid], record_of(rows[rid], a), a.work / 'inputs') for rid in ids]
        arms = [arm_of(kind, workers, [campaign.name(rows[rid]) for rid in rids], a, a.tier)
                for kind, workers, rids in groups]
        run = dict(workers=sorted({w for _, workers, _ in groups for w in workers}), cpus=CPUS,
                   placement='whole-ccd', repetitions=repetitions, interleave='rotate', seeds=[0],
                   retries=0, mode_wait_seconds=600, limits=limits)
    print(json.dumps(dict(schema='bench-job-manifest-v1', mode=a.mode,
                          context=dict(issue=1908, agent=a.agent, job=f'm43-a-{a.label or a.job}'),
                          arms=arms, instances=instances, run=run), indent=1))


if __name__ == '__main__':
    main()
