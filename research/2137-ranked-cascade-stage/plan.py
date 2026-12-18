#!/usr/bin/env python3
"""The P620 jobs that validate the ranked cascade (#2156) against Z0 for #2137, as declared before any attempt.

    plan.py JOB --agent ID [--mode publication|dev] > job.json
    plan.py --list

Three arms from two builds, interleaved by `bench-job`'s rotation: `z0` is M44 package A's frozen
binary (`9b61b171`, `/buildcache/cargo-target/zeebra-1908`, hashes checked here, never rebuilt);
`zeebra-off` and `zeebra-on` are ONE `m34_matrix` built from `main` (`BUILD`, below) and differ only in
`--no-ranked-cascade` / `--ranked-cascade`. Rows are the four bilinear records `inputs.py` writes
(equal to M43's where M43 kept one). Limits and the runner's command line are the M43 jobs' own
(`765c3832c06e` for 4x12, `1a2e8a2d75b0` for 8x8), changed only in the wall caps and the aggregate.
"""
import argparse
import hashlib
import json
import pathlib

JOBS_ROOT = pathlib.Path('/buildcache/bench-jobs')
HERE = pathlib.Path(__file__).resolve().parent
WORK = pathlib.Path('/buildcache/cargo-target/zeebra-2137')
Z0 = '9b61b17146f98443ad2b1c0fb4346b9183c4b0ba'
Z0_BIN = (pathlib.Path('/buildcache/cargo-target/zeebra-1908/target/release/examples/m34_matrix'),
          '61f7bcd6325621e30eeca157622b8a718949c6ef24d688bff03cd03929e4da36')
BUILD = HERE / 'build.json'  # written by build.sh: commit and SHA-256 of the main binary
INPUTS = HERE / 'inputs.json'  # written by inputs.py
M43_4X12, M43_8X8 = '765c3832c06e', '1a2e8a2d75b0'

# job: (instance names, repetitions, estimate s, per-attempt wall cap s, workers, stages[, arms])
# The aggregate is the estimate plus one attempt's cap, which the journal charges ahead (#2145's rule).
JOBS = {
    # T32/T8 on 4x12 at both fields (plan §3 C): the required read.
    '4x12': (['babybear/bilinear-4x12-s1', 'goldilocks/bilinear-4x12-s1'], 5, 5400, 900, [8, 32], False),
    # Wall at 32 workers on 8x8 (plan §3 C, at least 25% less on Goldilocks): one pair is all 10 hours allow.
    '8x8': (['babybear/bilinear-8x8-s1', 'goldilocks/bilinear-8x8-s1'], 1, 22200, 10800, [32], True),
    # The re-attempt of 9x9 under the selected tier (#2137 work item 4), the switch on only: Z0's shape of
    # tree stopped at the 4-hour wall in M43 F (job e6af6e268f73), so a Z0 arm would spend 4 h to repeat that.
    '9x9': (['babybear/bilinear-9x9-s1'], 1, 14400, 14400, [32], True, ('zeebra-on',)),
}
ARMS = ('zeebra-z0', 'zeebra-off', 'zeebra-on')


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def base_arm(job, name):
    for arm in json.loads((JOBS_ROOT / job / 'manifest.json').read_text())['arms']:
        if arm['name'] == name:
            return dict(arm)
    raise SystemExit(f'{job} has no arm {name}')


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=sorted(JOBS))
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    a = p.parse_args()
    if a.list or not a.job:
        for name, (rows, reps, est, cap, workers, stages, *rest) in JOBS.items():
            print(f"{name}: {reps} repetitions, estimate {est / 3600:.1f} h, cap {cap} s, aggregate "
                  f"{est + cap} s; arms {', '.join(rest[0] if rest else ARMS)} at {workers}; rows {', '.join(rows)}")
        return
    rows, reps, estimate, cap, workers, stages, *rest = JOBS[a.job]
    job_arms = rest[0] if rest else ARMS
    if sha(Z0_BIN[0]) != Z0_BIN[1]:
        raise SystemExit(f'{Z0_BIN[0]}: SHA-256 is not the frozen Z0 binary')
    build = json.loads(BUILD.read_text())
    if sha(build['binary']) != build['sha256']:
        raise SystemExit(f"{build['binary']}: SHA-256 is not the recorded main build")
    inputs = json.loads(INPUTS.read_text())
    template_job = M43_8X8 if stages else M43_4X12
    template = base_arm(template_job, 'zeebra-gb-selected' if stages else 'zeebra-z0')
    manifest = json.loads((JOBS_ROOT / template_job / 'manifest.json').read_text())
    wall = cap - 60
    argv = list(template['argv'])
    argv[argv.index('--wall-s') + 1] = str(wall)
    if stages and '--stages' not in argv:
        argv += ['--stages', '--heartbeat', '{heartbeat}']
    instances = []
    for name in rows:
        rec = inputs[name]
        if sha(rec['path']) != rec['sha256']:
            raise SystemExit(f'{rec["path"]}: SHA-256 is not the one inputs.py recorded')
        instances.append(dict(name=name, params=dict(id=rec['id']),
                              inputs=dict(record=dict(path=rec['path'], sha256=rec['sha256']))))
    recipe_main = (f"git archive {build['commit']} | tar -x; RUSTC_WRAPPER=\"\" CARGO_INCREMENTAL=0 "
                   "cargo build --release --locked -j24 --example m34_matrix (build.sh)")
    recipe_z0 = (f'git archive {Z0} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 '
                 'cargo build --release --locked -j24 --example m34_matrix')
    arms = []
    for name in job_arms:
        arm = dict(template, name=name, workers=workers, argv=list(argv))
        arm.pop('instances', None)
        if name == 'zeebra-z0':
            arm.update(binary=str(Z0_BIN[0]), sha256=Z0_BIN[1], commit=Z0,
                       build=dict(template['build'], recipe=recipe_z0))
        else:
            arm.update(binary=build['binary'], sha256=build['sha256'], commit=build['commit'],
                       build=dict(template['build'], recipe=recipe_main))
            arm['argv'] += ['--ranked-cascade' if name == 'zeebra-on' else '--no-ranked-cascade']
        arm['configuration'] = 'dispatcher'
        arms.append(arm)
    limits = dict(manifest['run']['limits'], wall_seconds=cap, aggregate_wall_seconds=estimate + cap)
    run = dict(manifest['run'], workers=sorted(workers), cpus='8-39', placement='whole-ccd', repetitions=reps,
               interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=600, limits=limits)
    print(json.dumps(dict(schema='bench-job-manifest-v1', mode=a.mode,
                          context=dict(issue=2137, agent=a.agent, job=f'm44-c-ranked-{a.job}'),
                          arms=arms, instances=instances, run=run), indent=1))


if __name__ == '__main__':
    main()
