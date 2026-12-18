#!/usr/bin/env python3
"""The one publication job that gates #2242 (ranked cascade) and #2244 (package D's F4 options), declared before any attempt.

    plan.py --agent ID [--mode publication|dev] > job.json
    plan.py --list

Arms, interleaved per repetition by `bench-job`'s rotation:
  guard-z0          the pinned Z0 `m34_matrix` (`9b61b171`, hash checked, never rebuilt)
  guard-off         `main-off`: main before the flips, every switch at its old default (off)
  guard-on          `flipped`: the branch, every switch at its new default (on)
  guard-on-noranked `flipped --no-ranked-cascade`: package D's options on, the ranked cascade off
on M40's 24 guard rows (M43 A jobs `8a34bb917fcf`, `9a9191db763f`) at 1 and 8 workers, with those
jobs' command line; and wide-off / wide-on / wide-on-noranked on planted MQ-20 (`b67448f651aa`,
signature route) and wide-off / wide-on on Poseidon2 R_P = 3 at Goldilocks (`1804c4a25f61`,
`Shipping(SparseHighDegree)`, which the ranked cascade does not reach), at 8 workers, with those
jobs' command line. #2242 reads guard-on / guard-z0 and guard-on / guard-on-noranked; #2244 reads
guard-on-noranked / guard-off, wide-on-noranked / wide-off (MQ-20) and wide-on / wide-off
(Poseidon2). `main-off` and `flipped` differ only in defaults and `m34_matrix`'s `--no-` flags.
"""
import argparse
import hashlib
import json
import pathlib

JOBS_ROOT = pathlib.Path('/buildcache/bench-jobs')
HERE = pathlib.Path(__file__).resolve().parent
Z0 = '9b61b17146f98443ad2b1c0fb4346b9183c4b0ba'
Z0_BIN = (pathlib.Path('/buildcache/cargo-target/zeebra-1908/target/release/examples/m34_matrix'),
          '61f7bcd6325621e30eeca157622b8a718949c6ef24d688bff03cd03929e4da36')
GUARD_JOBS = ('8a34bb917fcf', '9a9191db763f')
MQ20_JOB, POSEIDON_JOB = 'b67448f651aa', '1804c4a25f61'
REPS = 3
# Z0's own walls over these cells sum to ~2,600 s a repetition (guards 443 s an arm, MQ-20 82 s,
# Poseidon2 321 s); three repetitions plus process overhead.
ESTIMATE = 9000
CAP = 1800  # the wide jobs' per-attempt cap; the guards keep their own --wall-s 300

# arm: (build or 'z0', extra argv, instance group, workers)
ARMS = {
    'guard-z0': ('z0', [], 'guard', [1, 8]),
    'guard-off': ('main-off', [], 'guard', [1, 8]),
    'guard-on': ('flipped', [], 'guard', [1, 8]),
    'guard-on-noranked': ('flipped', ['--no-ranked-cascade'], 'guard', [1, 8]),
    'wide-off': ('main-off', [], 'wide', [8]),
    'wide-on': ('flipped', [], 'wide', [8]),
    'wide-on-noranked': ('flipped', ['--no-ranked-cascade'], 'mq20', [8]),
}


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def manifest(job):
    return json.loads((JOBS_ROOT / job / 'manifest.json').read_text())


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    a = p.parse_args()
    if a.list:
        for name, (build, extra, group, workers) in ARMS.items():
            print(f"{name}: {build} {' '.join(extra)} on {group} at {workers}")
        print(f'{REPS} repetitions, estimate {ESTIMATE / 3600:.1f} h, aggregate {ESTIMATE + CAP} s')
        return
    if sha(Z0_BIN[0]) != Z0_BIN[1]:
        raise SystemExit(f'{Z0_BIN[0]}: SHA-256 is not the frozen Z0 binary')
    builds = {}
    for name in ('main-off', 'flipped'):
        b = json.loads((HERE / f'build-{name}.json').read_text())
        if sha(b['binary']) != b['sha256']:
            raise SystemExit(f"{b['binary']}: SHA-256 is not the recorded {name} build")
        builds[name] = b
    guard_m = [manifest(j) for j in GUARD_JOBS]
    mq_m, pos_m = manifest(MQ20_JOB), manifest(POSEIDON_JOB)
    groups = {
        'guard': [i for m in guard_m for i in m['instances']],
        'mq20': list(mq_m['instances']),
        'wide': list(mq_m['instances']) + list(pos_m['instances']),
    }
    instances = groups['guard'] + groups['wide']
    for inst in instances:
        rec = inst['inputs']['record']
        if sha(rec['path']) != rec['sha256']:
            raise SystemExit(f"{rec['path']}: SHA-256 is not the one its job recorded")
    templates = {'guard': guard_m[0]['arms'][0],
                 'wide': next(x for x in mq_m['arms'] if x['name'] == 'zeebra-gb')}
    pos_template = next(x for x in pos_m['arms'] if x['name'] == 'zeebra-gb')
    if pos_template['argv'] != templates['wide']['argv']:
        raise SystemExit('the MQ-20 and Poseidon2 jobs ran different command lines')
    arms = []
    for name, (build, extra, group, workers) in ARMS.items():
        template = templates['guard' if group == 'guard' else 'wide']
        arm = {k: v for k, v in template.items() if k != 'instances'}
        arm.update(name=name, workers=workers, argv=list(template['argv']) + extra,
                   instances=[i['name'] for i in groups[group]], configuration='dispatcher')
        if build == 'z0':
            arm.update(binary=str(Z0_BIN[0]), sha256=Z0_BIN[1], commit=Z0)
        else:
            b = builds[build]
            recipe = (f"git archive {b['commit']} | tar -x; RUSTC_WRAPPER=\"\" CARGO_INCREMENTAL=0 "
                      "cargo build --release --locked -j24 --example m34_matrix (build.sh)")
            arm.update(binary=b['binary'], sha256=b['sha256'], commit=b['commit'],
                       build=dict(template['build'], recipe=recipe))
        arms.append(arm)
    limits = dict(mq_m['run']['limits'], wall_seconds=CAP, aggregate_wall_seconds=ESTIMATE + CAP)
    run = dict(mq_m['run'], workers=[1, 8], cpus='8-39', placement='whole-ccd', repetitions=REPS,
               interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=600, limits=limits)
    print(json.dumps(dict(schema='bench-job-manifest-v1', mode=a.mode,
                          context=dict(issue=2244, agent=a.agent, job='m44-default-flips-guards'),
                          arms=arms, instances=instances, run=run), indent=1))


if __name__ == '__main__':
    main()
