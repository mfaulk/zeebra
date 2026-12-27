#!/usr/bin/env python3
"""M46 package R, the combined read of the shape rules (#2459): every job, declared before any attempt.

    plan.py JOB --agent ID [--mode publication|dev] [--only ARM,...] [--repetitions N] > jobs/JOB.json
    plan.py --list

One binary, the rule tree's `m34_matrix` (`build.json`, written by `build.sh`), from the pinned
store. `off` is that binary with no flag: today's defaults. `rules` is it under `--m46-rules`,
which is `F4Options::with_pending_defaults()`: the four shape rules, `uncounted_forward` and the
two forward lanes. A per-rule arm passes one rule's flag, and is declared where the census
(`routes.tsv`, `interreduction-fill.tsv`) says the rule fires on a guard or two rules fire on one
row. Rows, command lines and limits are M45's, imported from `research/2277-combined/plan.py`
and `research/2279-panel/inputs.json`: nothing is generated here.

An arm's name is `<group>-<name>`. Estimates are child wall: the committed records' solver
clocks for the `off` arm, taken for every arm, times 1.3.
"""
import argparse
import importlib.util
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUDGET = 32400  # 9.0 h of child wall, rereads included


def load(issue_dir):
    path = ROOT / 'research' / issue_dir / 'plan.py'
    spec = importlib.util.spec_from_file_location('plan_' + issue_dir[:4], path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


M45 = load('2277-combined')
SIG, F4, POINT = M45.SIG, M45.F4, M45.POINT
RECIPE = ('git archive {} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24 '
          '--example m34_matrix (research/2459-rules/build.sh, the recipe of research/2161-integration/build.sh)')

RULES = ['--m46-rules']
COPRIME = ['--coprime-stop-on-overdetermined']
LANE = ['--interreduction-lane-by-occupancy']
BILINEAR = ['--sparse-bilinear-parallel']
PROMOTE = ['--promote-first-on-quadratic']
FORWARD = ['--uncounted-forward', '--lane31', '--f4-lane64']
# #2374's size rule for the dependence team (#2471). The flag exists from `014f6211` on, so the
# `dep` job needs a binary built at or after it: `build.json`'s is older, and `main` refuses it.
DEPENDENCE_RULE = ['--sized-dependence-team']
DEPENDENCE_SINCE = '014f6211'

OFF = ('off', [])
BOTH = [OFF, ('rules', RULES)]
PANEL = json.loads((ROOT / 'research/2279-panel/inputs.json').read_text())
MQ20 = ['gf31/mq-dense-20-s1020', 'gf31/mq-dense-20-s20', 'm31/mq-dense-20-s20']
MINRANK = ['gamba/gamba-minrank_d_3_p_2_q_7_r_2-15', 'gamba/gamba-minrank_d_3_p_2_q_8_r_2-15']
DENSE_GUARDS = ['babybear/mq-full-11-s0', 'babybear/mq-full-12-s0']
MQ_RANDOM = ['m31/mq-random-10-s1', 'm31/mq-random-10-s3']


def rows():
    """name -> instance: M45's rows, the F4 read's serial rows and the panel's."""
    out = dict(M45.rows())
    for name, digest in F4.SERIAL.items():
        out.setdefault(name, M45.inst(name, F4.row_id(name), digest))
    for name, v in PANEL.items():
        out.setdefault(name, M45.inst(name, v['id'], v['sha256']))
    return out


def binary():
    built = json.loads((HERE / 'build.json').read_text())
    return built['commit'], built['sha256']


def planted():
    return [n for n in rows() if '/planted-' in n]


def kipnis_shamir():
    return [n for n, v in rows().items() if v.get('set', '').startswith('ks-')]


GUARD, WIDE, RULE = M45.GUARD, M45.WIDE, M45.RULE
FORCED = M45.walled(F4.F4_ARGV, 300)
POINT_ARGV = M45.point_argv('point', None, False)
# job: repetitions, estimate s, attempt cap s, groups. group: (prefix, argv, workers, arms, rows);
# arm: (name, extra argv).
JOBS = {
    # M40's 24 guard rows. No dispatch rule fires on one (`routes.tsv`); the lane rule takes the
    # sweep's lane on the two dense MQ guards at BabyBear, 59% and 60% full, so it is read alone
    # there (`interreduction-fill.tsv`).
    'guards': (3, 3900, 330, [
        ('guard', GUARD, [1, 8, 32], BOTH, M45.guard_rows),
        ('gmq', GUARD, [1, 8, 32], [OFF, ('lane', LANE)], lambda: DENSE_GUARDS)]),
    # Nine pairs where a rule claims speed. `over`: planted MQ and MinRank, overdetermined on the
    # signature route, where the coprime stop fires and, on MinRank, the lane too. `mq20`: the
    # panel's three dense MQ-20 rows, which no development run of this package touched: the
    # coprime rule's held-out rows. `ks`: the Kipnis-Shamir rows, quadratic and shipped
    # conventional, where the promotion rule fires. `mqr`: the two `mq-random-10` rows the worker
    # crossover ships. `named`: #2018's conventional guards under the forced engine. `ctl`:
    # #2276's six point controls.
    'claims9': (9, 4800, 1800, [
        ('over', RULE, [8, 32], BOTH + [('coprime', COPRIME), ('lane', LANE)], lambda: planted() + MINRANK),
        ('mq20', WIDE, [8, 32], BOTH + [('coprime', COPRIME)], lambda: MQ20),
        ('ks', RULE, [8, 32], BOTH, kipnis_shamir),
        ('mqr', RULE, [8, 32], BOTH + [('promote', PROMOTE)], lambda: MQ_RANDOM),
        ('named', FORCED, [1, 8], BOTH, lambda: list(F4.NAMED)),
        ('ctl', POINT_ARGV, [8, 32], BOTH, lambda: M45.CONTROLS)]),
    # #1858's seeded sparse bilinear rows, where the bilinear rule ships conventional F4 from 8
    # workers. `bilinear` is that rule alone: under `rules` the shipped route also promotes first.
    # `coprime` keeps the signature route with the stop, which in development took 0.27 and 0.03 of
    # the call on two of these rows at 1 and 4 workers: the arm that says which rule should hold them.
    'sparse': (3, 2500, 270, [
        ('sp', RULE, [8, 32], BOTH + [('bilinear', BILINEAR), ('coprime', COPRIME)], lambda: M45.SPARSE),
        ('sp8', RULE, [8], BOTH + [('bilinear', BILINEAR), ('coprime', COPRIME)], lambda: M45.SPARSE_8)]),
    # Rows conventional F4 ships or is forced on, where `uncounted_forward` and the forward lanes
    # act and the promotion rule must not: Poseidon2 R_P = 3 at 8 workers (#2325's row), the AIR
    # chain, and the F4 read's serial rows at one worker, the cells #2326's excursions were seen
    # in. `forward` is F4 and F5 without the promotion rule. `rp3-promote` is the unconditioned
    # `promote_first` on #2325's row, which the rule keeps off it: the arm that settles #2325.
    'conventional': (3, 4400, 1800, [
        ('rp3', M45.walled(F4.WIDE_ARGV, 1740), [8], BOTH + [('promote', ['--promote-first'])],
         lambda: list(F4.POSEIDON)),
        ('air', M45.walled(F4.WIDE_ARGV, 600), [8, 32], BOTH, lambda: list(F4.AIR)),
        ('serial', FORCED, [1], BOTH + [('forward', FORWARD)], lambda: list(F4.SERIAL))]),
    # M45's held-out bilinear 4x12 row, on which no rule fires: the read's control at the widest team.
    'h412': (3, 400, 270, [('wide', WIDE, [8, 32], BOTH, lambda: [M45.BB])]),
}
if DEPENDENCE_RULE:
    JOBS['dep'] = (9, 600, 1800, [
        ('ctl', POINT_ARGV, [8, 32], [OFF, ('team', DEPENDENCE_RULE)], lambda: M45.CONTROLS),
        ('d2401', M45.point_argv('point', None, True), [16, 32], [OFF, ('team', DEPENDENCE_RULE)],
         lambda: [M45.point_name(POINT.D2401)]),
        ('k13', M45.point_argv('lex', None, True), [16, 32], [OFF, ('team', DEPENDENCE_RULE)],
         lambda: [M45.point_name(POINT.K13)])])
ORDER = [n for n in ('guards', 'claims9', 'sparse', 'conventional', 'h412', 'dep') if n in JOBS]
POINT_GROUPS = ('ctl', 'd2401', 'k13')


def manifest(name, agent, mode, only=None, reps=None):
    declared, estimate, cap, groups = JOBS[name]
    commit, digest = binary()
    table, arms, used, workers = rows(), [], [], []
    for prefix, argv, group_workers, group_arms, group_rows in groups:
        names = group_rows()
        for arm, extra in group_arms:
            full = f'{prefix}-{arm}'
            if only and full not in only:
                continue
            used += [n for n in names if n not in used]
            workers += [w for w in group_workers if w not in workers]
            arms.append(dict(name=full, library='zeebra', contract='T-GB', configuration='dispatcher',
                             commit=commit, binary=SIG.store_path(digest), sha256=digest,
                             build=dict(SIG.BUILD, recipe=RECIPE.format(commit)), workers=group_workers,
                             instances=names, argv=argv + extra))
    instances = []
    for n in used:
        row = table[n]
        point = any(a['name'].split('-')[0] in POINT_GROUPS and n in a['instances'] for a in arms)
        instances.append(dict(name=n, params=dict(id=row['point_id'] if point else row['params']['id']),
                              inputs=row['inputs']))
    limits = dict(wall_seconds=cap, kill_after_seconds=30, rss_bytes=68719476736, memory_max_bytes=73014444032,
                  live_bytes=None, output_bytes=1073741824, aggregate_wall_seconds=estimate + cap + 30)
    run = dict(workers=sorted(workers), cpus='8-39', placement='whole-ccd', repetitions=reps or declared,
               interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=1800, limits=limits)
    return dict(schema='bench-job-manifest-v1', mode=mode,
                context=dict(issue=2459, agent=agent, job=f'm46-r-rules-{name}'),
                arms=arms, instances=instances, run=run)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=ORDER)
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    p.add_argument('--only', help='comma-separated full arm names: a cut, recorded in the ledger')
    p.add_argument('--repetitions', type=int, help='in place of the declared count: a cut, recorded in the ledger')
    a = p.parse_args()
    if a.list or not a.job:
        for name in ORDER:
            reps, estimate, cap, groups = JOBS[name]
            print(f'{name}: {reps} repetitions, estimate {estimate} s ({estimate / 3600:.2f} h), attempt cap {cap} s; '
                  + '; '.join(f"{g[0]}: {', '.join(x[0] for x in g[3])} on {len(g[4]())} rows at {g[2]}"
                              for g in groups))
        total = sum(JOBS[n][1] for n in ORDER)
        print(f"the read ({', '.join(ORDER)}): {total} s ({total / 3600:.2f} h) of {BUDGET} s")
        return
    if a.job == 'dep':
        import subprocess
        commit = binary()[0]
        if subprocess.run(['git', '-C', str(ROOT), 'merge-base', '--is-ancestor', DEPENDENCE_SINCE, commit]).returncode:
            sys.exit(f'plan.py: dep needs a binary at or after {DEPENDENCE_SINCE}; build.json has {commit[:12]}')
    print(json.dumps(manifest(a.job, a.agent, a.mode, a.only.split(',') if a.only else None, a.repetitions),
                     indent=1))


if __name__ == '__main__':
    main()
