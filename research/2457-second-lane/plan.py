#!/usr/bin/env python3
"""#2457's development A/B: `main` against the second lane, as bench-job manifests.

    plan.py JOB --agent ID > jobs/JOB.json      JOB is ab or guards
    plan.py --list

`ab`: bilinear 4x12 at BabyBear (the held-out seed) at 8 and 32 workers, five pairs, and bilinear
8x8 at BabyBear at 32 workers, one pair. `guards`: M40's 24 guard rows at 8 workers, one attempt
an arm, for the basis digests. Rows, catalogs and the command line are #2443's
(`research/2443-census/plan.py`) and M45's (`research/2277-combined/plan.py`).
"""
import argparse
import importlib.util
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def load(issue_dir):
    path = ROOT / 'research' / issue_dir / 'plan.py'
    spec = importlib.util.spec_from_file_location('plan_' + issue_dir[:4], path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


C, M45 = load('2443-census'), load('2277-combined')
ARMS = ['base', 'lane']
# name: (repetitions, estimate of child wall, groups of (prefix, workers, engine wall, rows))
JOBS = {
    'ab': (1, 2100, [('bb', [8, 32], 240, 5, [C.BB]), ('b8', [32], 3600, 1, [C.B8])]),
    'guards': (1, 900, [('guard', [8], 300, 1, None)]),
}


def binary(arm):
    path = HERE / f'build-{arm}.json'
    if not path.exists():
        raise SystemExit(f'plan.py: {path.name} is missing; run build.sh <commit> {arm} first')
    built = json.loads(path.read_text())
    return built['commit'], built['sha256']


def manifests(name, agent):
    """One manifest a group, since a job has one repetition count."""
    _, estimate, groups = JOBS[name]
    out = []
    for prefix, workers, wall, reps, rows in groups:
        if rows is None:
            table = M45.rows() if hasattr(M45, 'rows') else None
            names = M45.guard_rows()
            instances = [dict(name=n, params=table[n]['params'], inputs=table[n]['inputs']) for n in names]
            argv = list(M45.GUARD)
        else:
            names = rows
            instances = [dict(name=n, params=dict(id=C.ROWS[n][0]),
                              inputs=dict(record=dict(path=C.store_path(C.ROWS[n][1]), sha256=C.ROWS[n][1])))
                         for n in names]
            argv = [str(wall) if w == '{wall}' else w for w in C.WIDE]
        arms = []
        for arm in ARMS:
            commit, digest = binary(arm)
            recipe = (f'git archive {commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release '
                      '--locked -j24 --example m34_matrix (research/2457-second-lane/build.sh)')
            arms.append(dict(name=f'{prefix}-{arm}', library='zeebra', contract='T-GB', configuration='dispatcher',
                             commit=commit, binary=C.store_path(digest), sha256=digest,
                             build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                                        recipe=recipe),
                             workers=workers, instances=names, argv=argv))
        cap = wall + 30
        limits = dict(wall_seconds=cap, kill_after_seconds=30, rss_bytes=68719476736, memory_max_bytes=73014444032,
                      live_bytes=None, output_bytes=1073741824, aggregate_wall_seconds=estimate + cap + 30)
        run = dict(workers=sorted(workers), cpus='8-39', placement='whole-ccd', repetitions=reps,
                   interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=1800, limits=limits)
        out.append((prefix, dict(schema='bench-job-manifest-v1', mode='dev',
                                 context=dict(issue=2457, agent=agent, job=f'm46-c-second-lane-{name}-{prefix}'),
                                 arms=arms, instances=instances, run=run)))
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=sorted(JOBS))
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--out', type=pathlib.Path, default=HERE / 'jobs')
    a = p.parse_args()
    if a.list or not a.job:
        for name, (_, estimate, groups) in JOBS.items():
            print(f'{name}: estimate {estimate} s; ' + '; '.join(
                f"{g[0]}: {g[3]} repetitions at {g[1]}" for g in groups))
        return
    for prefix, manifest in manifests(a.job, a.agent):
        path = a.out / f'{a.job}-{prefix}.json'
        path.write_text(json.dumps(manifest, indent=1) + '\n')
        print(path)


if __name__ == '__main__':
    main()
