#!/usr/bin/env python3
"""Write a bench-job manifest for one job of M42's integration read (#1807).

    manifest.py pair A_JOB_DIR --label NAME [--workers 8,16,32] [--repetitions N] COMMON
    manifest.py point JOB --src DIR --bin DIR --work DIR [--row ID ...] [--repetitions N] COMMON

    COMMON: --z0 BIN --final BIN --final-commit C --agent ID --budget-s N [--mode publication|dev]

`pair` rewrites one of package A's `T-GB` or `T-GB-conv` jobs (`../1804-z0/manifest.py`): its rows,
the job's own copies of their records, the limits and the Zeebra arm's command line are kept, the
comparand arms are dropped, and the Zeebra arm is read twice, from Z0's binary and from the final
tree's, arm order rotated each repetition.

`point` writes a `T-PT1` job through the point driver of Z0's archive (`--src`; the driver is
unchanged at the final tree): the final tree's default route (`zeebra-point`), Z0's (`z0-point`)
and the frozen grobx pipeline at 8 workers (`grobx-point`), one clock for all three.
`--budget-s` is the journal's budget of child wall, the wall the job may spend plus one cap.
"""
import argparse
import copy
import importlib.util
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('z0_manifest', HERE.parent / '1804-z0' / 'manifest.py')
z0m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(z0m)

Z0 = '610eb940653049ab18733665eb39364f039de07e'
GOLD_DEV = ('pt-poseidon2-rf2-rp2-s0@goldilocks', 'pt-poseidon2-rf2-rp2-s2@goldilocks')
KOALA_DEV = ('pt-poseidon2-rf2-rp3-s0@koalabear', 'pt-poseidon2-rf2-rp3-s2@koalabear')
MQ_DEV = ('mq-dense-18-s18@m31', 'mq-dense-18-s18@w59', 'mq-dense-18-s18@gf31')
GOLD_CONF, KOALA_CONF = ('pt-poseidon2-rf2-rp2-s1@goldilocks',), ('pt-poseidon2-rf2-rp3-s3@koalabear',)
MQ_CONF = ('mq-dense-16-s16@babybear', 'mq-dense-18-s18@goldilocks', 'mq-dense-20-s1020@gf31')
# job: (repetitions, ((arm, workers, row ids), ...)). The Zeebra arms are read at 8, 16 and 32, and
# at one worker where Z0's one-worker read was within 1.2x of its fastest (KoalaBear).
POINT = {
    'confirm': (9, (('zeebra', [8, 16, 32], GOLD_CONF + KOALA_CONF + MQ_CONF),
                    ('zeebra', [1], KOALA_CONF),
                    ('z0', [32], GOLD_CONF + KOALA_CONF + MQ_CONF),
                    ('grobx', [8], GOLD_CONF + KOALA_CONF + MQ_CONF))),
    'develop': (3, (('zeebra', [8, 16, 32], GOLD_DEV + KOALA_DEV + MQ_DEV),
                    ('zeebra', [1], KOALA_DEV),
                    ('z0', [8, 16, 32], GOLD_DEV + KOALA_DEV + MQ_DEV),
                    ('grobx', [8], GOLD_DEV + KOALA_DEV + MQ_DEV))),
    # D = 16,807: no comparand returns a point in the tier (m42-a-z0.md §3.2), so Zeebra alone.
    'long': (1, (('zeebra', [16, 32], ()),)),
}


def recipe(commit):
    return (f'git archive {commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 '
            'cargo build --release --locked --example m34_matrix')


def pair(a):
    source = pathlib.Path(a.job)
    job = json.loads((source / 'manifest.json').read_text())
    base = next((arm for arm in job['arms'] if arm.get('library') == 'zeebra'), None)
    if base is None:
        raise SystemExit(f'{a.job}: no Zeebra arm')
    keep = set(base.get('instances') or [i['name'] for i in job['instances']])
    job['instances'] = [i for i in job['instances'] if i['name'] in keep]
    # Take the job's own verified copy of each record: the path the manifest names is swept.
    for instance in job['instances']:
        record = instance['inputs']['record']
        kept = (source / 'inputs' / instance['name'].replace('/', '__') / 'record'
                / pathlib.Path(record['path']).name)
        if not kept.is_file() or z0m.sha(kept) != record['sha256']:
            raise SystemExit(f'{kept}: not the record of {instance["name"]}')
        instance['inputs'] = dict(record=dict(path=str(kept), sha256=record['sha256']))
    workers = [int(w) for w in a.workers.split(',')] if a.workers else base['workers']
    arms = []
    for name, commit, binary in (('zeebra-z0', Z0, a.z0), ('zeebra-final', a.final_commit, a.final)):
        arm = copy.deepcopy(base)
        arm.update(name=name, commit=commit, binary=binary, sha256=z0m.sha(binary), workers=workers)
        arm['build'] = dict(arm['build'], recipe=recipe(commit))
        arms.append(arm)
    job.update(arms=arms)
    job['run'].update(workers=workers, interleave='rotate')
    job['run']['limits']['aggregate_wall_seconds'] = a.budget_s
    if a.repetitions:
        job['run']['repetitions'] = a.repetitions
    return job


def point(a):
    a.m = json.loads(z0m.campaign.MANIFEST.read_text())
    a.tiers = a.m['tiers']
    a.commit, a.gamba, a.air, a.grobx, a.msolve, a.roots = Z0, None, None, a.grobx_bin, a.msolve_bin, a.roots_bin
    rows = {r['id']: r for r in a.m['rows']}
    repetitions, groups = POINT[a.job]
    if a.row:
        groups = tuple((arm, workers, tuple(a.row)) for arm, workers, _ in groups)
    limits = dict(z0m.campaign.job_limits(a.m, 'discovery'), kill_after_seconds=60, live_bytes=None,
                  aggregate_wall_seconds=a.budget_s, output_bytes=1073741824)
    (a.work / 'tmp').mkdir(parents=True, exist_ok=True)
    ids = list(dict.fromkeys(rid for _, _, rids in groups for rid in rids))
    instances = [z0m.instance(rid, z0m.record_of(rid, rows, a), a) for rid in ids]
    wrapper = z0m.point_wrapper(a)
    binaries = dict(zeebra=(a.final_commit, a.final), z0=(Z0, a.z0))
    arms = []
    for arm, workers, rids in groups:
        names = [z0m.name(rid) for rid in rids]
        if arm == 'grobx':
            arms.append(z0m.point_arm('grobx', workers, names, a, 'discovery', wrapper))
            continue
        a.commit, a.zeebra = binaries[arm]
        entry = z0m.point_arm('zeebra', workers, names, a, 'discovery', wrapper)
        entry['name'] = f'{arm}-point' + ('-w1' if workers == [1] else '')
        entry['build']['recipe'] = (f'{recipe(a.commit)}; git archive {Z0} | tar -x; '
                                    'tools/external/point_pipeline.py run --arm zeebra')
        arms.append(entry)
        a.commit = Z0
    run = dict(workers=sorted({w for _, workers, _ in groups for w in workers}), cpus=z0m.CPUS,
               placement='whole-ccd', repetitions=a.repetitions or repetitions, interleave='rotate',
               seeds=[0], retries=0, mode_wait_seconds=600, limits=limits)
    return dict(schema='bench-job-manifest-v1', arms=arms, instances=instances, run=run)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('kind', choices=('pair', 'point'))
    p.add_argument('job', help="pair: package A's job directory; point: " + ', '.join(POINT))
    for flag in ('--z0', '--final', '--final-commit', '--agent'):
        p.add_argument(flag, required=True)
    p.add_argument('--budget-s', type=int, required=True)
    p.add_argument('--mode', choices=('publication', 'dev'), default='publication')
    p.add_argument('--label')
    p.add_argument('--workers')
    p.add_argument('--repetitions', type=int)
    p.add_argument('--src')
    p.add_argument('--bin')
    p.add_argument('--work', type=pathlib.Path)
    p.add_argument('--row', action='append', default=[])
    for name in ('grobx', 'msolve', 'roots'):
        p.add_argument(f'--{name}', dest=f'{name}_bin')
    a = p.parse_args()
    job = pair(a) if a.kind == 'pair' else point(a)
    label = a.label or a.job
    job.update(mode=a.mode, context=dict(issue=1807, agent=a.agent, job=f'm42-i-{label}'))
    print(json.dumps(job, indent=1))


if __name__ == '__main__':
    sys.exit(main())
