#!/usr/bin/env python3
"""M44's two integration jobs (#2161): Z0 beside the frozen final tree, declared before any attempt.

    plan.py guards  --agent ID [--mode publication|dev] > guards.json
    plan.py heldout --agent ID --bin DIR --work DIR [--mode ...] > heldout.json
    plan.py --list

`guards`, three repetitions: guard-z0 / guard-final on M40's 24 guard rows (M43 A jobs
`8a34bb917fcf`, `9a9191db763f`) at 1 and 8 workers, and wide-z0 / wide-final on planted MQ-20
(`b67448f651aa`) and Poseidon2 R_P = 3 s0 at Goldilocks (`1804c4a25f61`) at 8 workers, with those
jobs' command lines. The plan's guard rule reads final / z0 per row.

`heldout`, nine repetitions, the rows no package read (docs/research/m44-z0.md 1.4):
bilinear 4x12 s8014 at BabyBear at 8 and 32 workers (z0, final, and final with the opt-in
`--ranked-cascade`, #2242/#2254), Poseidon2 R_P = 3 s8014 basis and its point task at 32 workers,
and M43's held-out `mq-dense-20-s1020@gf31` at 32 workers. The s8014 records are generated here
from the campaign manifest (`--bin` holds `sig_f4_study` for the bilinear row) and identity-checked
against the frozen digests; the MQ record is M43 I's (`6d77c1630052`), hash-checked.
"""
import argparse
import hashlib
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_manifest as campaign  # noqa: E402
import campaign_record  # noqa: E402

JOBS_ROOT = pathlib.Path('/buildcache/bench-jobs')
HERE = pathlib.Path(__file__).resolve().parent
Z0 = '9b61b17146f98443ad2b1c0fb4346b9183c4b0ba'
Z0_BIN = (pathlib.Path('/buildcache/cargo-target/zeebra-1908/target/release/examples/m34_matrix'),
          '61f7bcd6325621e30eeca157622b8a718949c6ef24d688bff03cd03929e4da36')
GUARD_JOBS = ('8a34bb917fcf', '9a9191db763f')
MQ20_JOB, POSEIDON_JOB = 'b67448f651aa', '1804c4a25f61'
BILINEAR_JOB, POINT_JOB, MQ_HELDOUT_JOB = '0edb1713f692', '5bc0aab1256c', '6d77c1630052'
HELDOUT_ROWS = ('bilinear-4x12-s8014@babybear', 'poseidon2-rf2-rp3-s8014@goldilocks',
                'pt-poseidon2-rf2-rp3-s8014@goldilocks')
CAP = 1800
# Z0's walls: guards ~443 s an arm a repetition, MQ-20 82 s, Poseidon2 321 s (#2242's job); the
# held-out cells ~600 s a repetition (4x12 20-45 s a call, R_P = 3 ~112 s at 32, MQ 19 s).
JOBS = {
    'guards': dict(reps=3, estimate=6000, workers=[1, 8]),
    'heldout': dict(reps=9, estimate=6600, workers=[8, 32]),
    # `heldout` stopped at its aggregate cap after 75 of 108 attempts (six or seven pairs a cell):
    # the point task runs ~325 s a call, not the ~120 s estimated, so a repetition is ~1,075 s. The
    # three missing repetitions run as their own job on the same arms, inputs and binaries; pairs
    # stay within a repetition, so the ratios pool across the two jobs.
    'heldout-rest': dict(reps=3, estimate=3600, workers=[8, 32]),
}


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def manifest(job):
    return json.loads((JOBS_ROOT / job / 'manifest.json').read_text())


def arm_template(job, name):
    return next(x for x in manifest(job)['arms'] if x['name'] == name)


def binaries():
    if sha(Z0_BIN[0]) != Z0_BIN[1]:
        raise SystemExit(f'{Z0_BIN[0]}: SHA-256 is not the frozen Z0 binary')
    b = json.loads((HERE / 'build-final.json').read_text())
    if sha(b['binary']) != b['sha256']:
        raise SystemExit(f"{b['binary']}: SHA-256 is not the recorded final build")
    recipe = (f"git archive {b['commit']} | tar -x; RUSTC_WRAPPER=\"\" CARGO_INCREMENTAL=0 "
              "cargo build --release --locked -j24 --example m34_matrix (build.sh)")
    return {'z0': dict(binary=str(Z0_BIN[0]), sha256=Z0_BIN[1], commit=Z0),
            'final': dict(binary=b['binary'], sha256=b['sha256'], commit=b['commit'], recipe=recipe)}


def arm(template, name, which, bins, instances, workers, extra=()):
    a = {k: v for k, v in template.items() if k != 'instances'}
    b = bins[which]
    a.update(name=name, workers=workers, argv=list(template['argv']) + list(extra),
             instances=instances, configuration='dispatcher', binary=b['binary'], sha256=b['sha256'],
             commit=b['commit'])
    if 'recipe' in b:
        a['build'] = dict(template['build'], recipe=b['recipe'])
    return a


def checked(instances, job):
    """`instances` pointed at the job's own input copies, each SHA-checked against the job's record.
    The original paths went with the 2026-12-21/22 buildcache wipe; the copies are what the job ran."""
    out = []
    for inst in instances:
        rec = dict(inst['inputs']['record'])
        rec['path'] = str(JOBS_ROOT / job / 'inputs' / inst['name'].replace('/', '__') / 'record' / 'record.json')
        inst = dict(inst, inputs=dict(inst['inputs'], record=rec))
        out.append(inst)
        if sha(rec['path']) != rec['sha256']:
            raise SystemExit(f"{rec['path']}: SHA-256 is not the one its job recorded")
    return out


def guards(bins):
    guard_i = [i for j in GUARD_JOBS for i in checked(manifest(j)['instances'], j)]
    wide_i = checked(manifest(MQ20_JOB)['instances'], MQ20_JOB) + checked(manifest(POSEIDON_JOB)['instances'], POSEIDON_JOB)
    gt = manifest(GUARD_JOBS[0])['arms'][0]
    wt = arm_template(MQ20_JOB, 'zeebra-gb')
    if arm_template(POSEIDON_JOB, 'zeebra-gb')['argv'] != wt['argv']:
        raise SystemExit('the MQ-20 and Poseidon2 jobs ran different command lines')
    g, w = [i['name'] for i in guard_i], [i['name'] for i in wide_i]
    arms = [arm(gt, 'guard-z0', 'z0', bins, g, [1, 8]), arm(gt, 'guard-final', 'final', bins, g, [1, 8]),
            arm(wt, 'wide-z0', 'z0', bins, w, [8]), arm(wt, 'wide-final', 'final', bins, w, [8])]
    return arms, guard_i + wide_i, manifest(MQ20_JOB)['run']


def heldout(bins, bin_dir, work, job='heldout'):
    m = json.loads(campaign.MANIFEST.read_text())
    by_id = {r['id']: r for r in m['rows']}
    campaign_record.head = lambda: bins['final']['commit']
    made = {}
    for rid in HELDOUT_ROWS:
        row = by_id[rid]
        record = campaign.build(row, bin_dir)
        if record is None:
            raise SystemExit(f'{rid}: its generator is not under --bin')
        campaign.check_identity(row, record)
        made[rid] = campaign.instance(row, record, work / 'inputs' / job)
    mq = checked(manifest(MQ_HELDOUT_JOB)['instances'], MQ_HELDOUT_JOB)
    gb = arm_template(BILINEAR_JOB, 'zeebra-gb')
    if arm_template(POSEIDON_JOB, 'zeebra-gb')['argv'] != gb['argv']:
        raise SystemExit('the bilinear and Poseidon2 jobs ran different command lines')
    pt = arm_template(POINT_JOB, 'zeebra-point')
    mq_t = arm_template(MQ_HELDOUT_JOB, 'zeebra-z0')
    bl = [made[HELDOUT_ROWS[0]]['name']]
    basis = [made[HELDOUT_ROWS[1]]['name']]
    point = [made[HELDOUT_ROWS[2]]['name']]
    mqn = [i['name'] for i in mq]
    arms = [arm(gb, 'bl-z0', 'z0', bins, bl, [8, 32]),
            arm(gb, 'bl-final', 'final', bins, bl, [8, 32]),
            arm(gb, 'bl-final-ranked', 'final', bins, bl, [8, 32], ['--ranked-cascade']),
            arm(gb, 'basis-z0', 'z0', bins, basis, [32]),
            arm(gb, 'basis-final', 'final', bins, basis, [32]),
            arm(pt, 'point-z0', 'z0', bins, point, [32]),
            arm(pt, 'point-final', 'final', bins, point, [32]),
            arm(mq_t, 'mq-z0', 'z0', bins, mqn, [32]),
            arm(mq_t, 'mq-final', 'final', bins, mqn, [32])]
    return arms, [made[r] for r in HELDOUT_ROWS] + mq, manifest(BILINEAR_JOB)['run']


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=sorted(JOBS))
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--bin', type=pathlib.Path)
    p.add_argument('--work', type=pathlib.Path)
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    a = p.parse_args()
    if a.list or not a.job:
        for name, j in JOBS.items():
            print(f"{name}: {j['reps']} repetitions, estimate {j['estimate'] / 3600:.1f} h")
        return
    bins = binaries()
    if a.job == 'guards':
        arms, instances, base_run = guards(bins)
    else:
        if not (a.bin and a.work):
            p.error('heldout needs --bin and --work')
        arms, instances, base_run = heldout(bins, a.bin, a.work, a.job)
    j = JOBS[a.job]
    limits = dict(base_run['limits'], wall_seconds=CAP, aggregate_wall_seconds=j['estimate'] + CAP)
    run = dict(base_run, workers=j['workers'], cpus='8-39', placement='whole-ccd', repetitions=j['reps'],
               interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=600, limits=limits)
    print(json.dumps(dict(schema='bench-job-manifest-v1', mode=a.mode,
                          context=dict(issue=2161, agent=a.agent, job=f'm44-integration-{a.job}'),
                          arms=arms, instances=instances, run=run), indent=1))


if __name__ == '__main__':
    main()
