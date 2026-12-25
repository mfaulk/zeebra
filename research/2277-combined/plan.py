#!/usr/bin/env python3
"""M45 S, the combined read (#2277): every job, declared before any attempt.

    plan.py JOB --agent ID [--mode publication|dev] [--only ARM,...] [--repetitions N] > jobs/JOB.json
    plan.py --list

Binaries, all from the pinned store: `z0` is Z0's `m34_matrix` (`7c194615`); `cand` is the
candidate tree's (`build-candidate.json`) with no flag; `ranked` is the candidate's under
`--ranked-on-bilinear` (#2254); `final` is the final tree's (`build-final.json`), which is the
candidate's unless the ranked rule is adopted. Rows, command lines and limits are the four S
reads' own, imported from their `plan.py` and `inputs.json`: nothing is generated here.

One job cannot give one arm name two command lines, so an arm is `<group>-<name>`; `tables.py`
splits the two. Estimates are child wall from the S reads' committed records.
"""
import argparse
import functools
import importlib.util
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUDGET = 21600  # 6.0 h of child wall, retries, bisection and the confirmation included


def load(issue_dir):
    path = ROOT / 'research' / issue_dir / 'plan.py'
    spec = importlib.util.spec_from_file_location('plan_' + issue_dir[:4], path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


SIG, F4, DISPATCH, POINT = (load(d) for d in ('2273-signature-switches', '2274-f4-switches',
                                              '2275-dispatch-rules', '2276-point-switches'))
Z0 = SIG.BINARIES['z0']
RANKED = ['--ranked-on-bilinear']
COMPLETE = ['--point-route', 'complete']
WALK = POINT.WALK
RECIPE = ('git archive {} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24 '
          '--example m34_matrix (research/2277-combined/build.sh, the recipe of research/2161-integration/build.sh)')
# The nine Kipnis-Shamir rows whose signature route (Z0's route for them) finishes inside 20 s.
KS_SLOW = set(DISPATCH.KS_SLOW)
# Ten of #1858's 23 seeded sparse rows, spread over shape, generator count and density, on which the
# signature route finished at 1 and 8 workers in #2275's read (`off`, 0.4 to 31 s; the last at 58 s
# at 8 workers and 106 s at one, so it is read at 8 only).
SPARSE = ['babybear/bilinear-6x8-s6-m17-d150', 'babybear/bilinear-6x8-s6-m21-d150',
          'babybear/bilinear-7x7-s3-m17-d50', 'babybear/bilinear-7x7-s3-m17-d150',
          'babybear/bilinear-7x7-s3-m28-d150', 'babybear/bilinear-7x7-s4-m17-d100',
          'babybear/bilinear-7x7-s4-m21-d100', 'babybear/bilinear-7x7-s6-m18-d150',
          'babybear/bilinear-7x7-s6-m20-d150']
SPARSE_8 = ['babybear/bilinear-8x8-s6-m23-d150']


def binary(which):
    if which == 'z0':
        return Z0
    built = json.loads((HERE / ('build-final.json' if which == 'final' else 'build-candidate.json')).read_text())
    return built['commit'], built['sha256']


def inst(name, row_id, digest):
    return dict(name=name, params=dict(id=row_id),
                inputs=dict(record=dict(path=SIG.store_path(digest), sha256=digest)))


@functools.lru_cache(maxsize=None)
def rows():
    """name -> instance, for every row any job names."""
    out = {}
    for name, v in json.loads((ROOT / 'research/2273-signature-switches/inputs.json').read_text()).items():
        out[name] = dict(inst(name, v['id'], v['sha256']), role=v['role'])
    for name, digest in dict(F4.NAMED, **F4.AIR, **F4.POSEIDON).items():
        out[name] = inst(name, F4.row_id(name), digest)
    for r in json.loads((ROOT / 'research/2275-dispatch-rules/inputs.json').read_text()):
        out[r['name']] = dict(inst(r['name'], r['id'], r['sha256']), set=r['set'])
    for rid, v in json.loads((ROOT / 'research/2276-point-switches/inputs.json').read_text()).items():
        out.setdefault(v['name'], inst(v['name'], rid, v['sha256']))
        out[v['name']]['point_id'] = rid
    return out


def point_name(rid):
    return json.loads((ROOT / 'research/2276-point-switches/inputs.json').read_text())[rid]['name']


def point_argv(task, wall, stages):
    """#2276's command line for a point or lex row (`plan.py`, `zeebra_arm`)."""
    m = json.loads(POINT.campaign.MANIFEST.read_text())
    flags = POINT.campaign.flags(m, POINT.TIER, 'adaptive')
    flags[flags.index('--wall-s') + 1] = str(wall or m['tiers'][POINT.TIER]['solver_wall_seconds'])
    return (['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--task', task]
            + flags + (['--stages'] if stages else []))


def walled(argv, wall):
    return [str(wall) if w == '{wall}' else w for w in argv]


GUARD = walled(SIG.GUARD_ARGV, 300)
WIDE = walled(SIG.WIDE_ARGV, 240)
RULE = DISPATCH.RULE_ARGV + ['--engine', 'adaptive']
CONTROLS = [point_name(r) for r in POINT.CONTROLS]
AIR_POINT = [point_name(POINT.AIR1), point_name(POINT.AIR2)]
BB, GL, B8 = SIG.BB, SIG.GL, SIG.B8
PHOS = 'p31/gen-phosphorylation-7'
Z0_CAND = [('z0', 'z0', []), ('cand', 'cand', [])]
Z0_FINAL = [('z0', 'z0', []), ('final', 'final', [])]
THREE = Z0_CAND + [('ranked', 'cand', RANKED)]


def guard_rows():
    return [n for n, v in rows().items() if v.get('role') == 'guard']


def ks(slow):
    return [n for n, v in rows().items() if v.get('set', '').startswith('ks-') and (n in KS_SLOW) == slow]


# job: repetitions, estimate s, attempt cap s, groups. group: (prefix, argv, workers, arms, rows);
# arm: (name, binary, extra argv).
JOBS = {
    # The 24 guard rows at 1, 8 and 32 workers. The census says the ranked rule fires on none.
    'guards': (3, 3200, 330, [('guard', GUARD, [1, 8, 32], Z0_CAND, guard_rows)]),
    # Nine pairs where a cell is short or was near the gate: #2276's six point controls (the S tree
    # read 1.019-1.024 on the KoalaBear rows at 32 workers), #2018's four conventional guards, the
    # D = 2,401 point, and `gen-phosphorylation-7`, on which the ranked rule fires.
    'small9': (9, 800, 1800, [
        ('ctl', point_argv('point', None, False), [8, 32], Z0_CAND, lambda: CONTROLS),
        ('named', walled(F4.F4_ARGV, 300), [1, 8], Z0_CAND, lambda: list(F4.NAMED)),
        ('d2401', point_argv('point', None, True), [16, 32], Z0_CAND, lambda: [point_name(POINT.D2401)]),
        ('phos', RULE, [1, 8, 32], THREE, lambda: [PHOS])]),
    # The held-out bilinear row, nine pairs: the ranked rule's speed claim and the tier clause.
    'h412': (9, 1400, 270, [('wide', WIDE, [8, 32], THREE, lambda: [BB])]),
    # Three pairs on the rows each newly default switch claimed, and 4x12 at Goldilocks.
    'claims': (3, 2400, 630, [
        ('air', walled(F4.WIDE_ARGV, 600), [8, 32], Z0_CAND, lambda: list(F4.AIR)),
        ('airpt', point_argv('point', 120, False), [8, 32], Z0_CAND, lambda: AIR_POINT),
        ('ks', RULE, [1, 8, 32], Z0_CAND, lambda: ks(False)),
        ('ksslow', RULE, [1, 8, 32], [('cand', 'cand', [])], lambda: ks(True)),
        ('wide', WIDE, [8, 32], [('cand', 'cand', []), ('ranked', 'cand', RANKED)], lambda: [GL])]),
    # The long rows, on the final tree since `bisect-kb` sent P5 back to opt-in: the D = 16,807
    # point at 32 workers, Katsura-13's lex task on its default route, and Poseidon2 R_P = 3's
    # basis at 8 workers, the row conventional F4 ships on. As first staged this job read the
    # candidate and had Katsura-13's forced walk, which reads the default that was reverted.
    'long': (3, 3900, 1800, [
        ('d16807', point_argv('point', None, True), [32], Z0_FINAL, lambda: [point_name(POINT.D16807)]),
        ('k13', point_argv('lex', None, True), [16, 32], Z0_FINAL, lambda: [point_name(POINT.K13)]),
        ('rp3', walled(F4.WIDE_ARGV, 1740), [8], Z0_FINAL, lambda: list(F4.POSEIDON))]),
    'guards-reread': (1, 450, 330, [('guard', GUARD, [1, 8, 32], Z0_CAND, lambda: guard_rows()[:7])]),
    # Added after `guards` was scored: the one cell over 1.02, on two pairs (0.977 and 1.106), to nine.
    'guards-near': (7, 60, 330, [('guard', GUARD, [1], Z0_CAND, lambda: ['babybear/gen-chandrasekhar-h-12'])]),
    # Added after `small9` was scored: the two KoalaBear point controls fail at 8 and 32 workers
    # (1.067-1.092, nine pairs). One escape flag an arm, on the complete route so the harness's
    # stage clocks are in the reply; `alloff` passes every escape.
    'bisect-kb': (9, 250, 1800, [('kb', point_argv('point', None, False), [8, 32], Z0_CAND + [
        ('complete', 'cand', COMPLETE),
        ('nosort', 'cand', COMPLETE + ['--no-support-term-sort']),
        ('nomoment', 'cand', COMPLETE + ['--no-moment-certificate']),
        ('noparked', 'cand', COMPLETE + ['--no-parked-products']),
        ('dw1', 'cand', COMPLETE + ['--dependence-workers', '1']),
        ('alloff', 'cand', COMPLETE + ['--no-support-term-sort', '--no-moment-certificate', '--no-parked-products',
                                       '--dependence-workers', '1', '--no-bilinear-conventional'])],
                                  lambda: [point_name(POINT.KB_POINT), point_name(POINT.KB_NONE)])]),
    # The final tree with no flag against Z0: the guards at 8 workers, three pairs; the six point
    # controls and the D = 2,401 point, nine pairs, since the final tree differs from the
    # candidate by P5 and the candidate failed on two of those controls; the held-out 4x12 row at
    # 8 and 32 workers, nine pairs, which is also the Successful tier's T32 / T8.
    'confirm': (3, 700, 330, [('guard', GUARD, [8], Z0_FINAL, guard_rows)]),
    # Added when the final tree was frozen: `main` had taken fourteen other merges since the
    # candidate, ten of them adding modules under `src/`, so the guards are read on the final binary at the
    # other two counts as well. Last in the order, and the first job to go if the budget is short.
    'confirm-wide': (3, 2170, 330, [('guard', GUARD, [1, 32], Z0_FINAL, guard_rows)]),
    # Added after `confirm` was scored: `eco-14@babybear` at 8 workers read 1.026 [1.015, 1.026] of
    # Z0 on three pairs, over 1.02 with an interval that reaches it, so it is re-read to nine with
    # the two next cells (`eco-12` 1.015, `katsura-12` 1.013). The candidate runs as a third arm, to
    # say whether the final tree differs from it.
    'confirm-near': (6, 600, 330, [('guard', GUARD, [8], Z0_FINAL + [('cand', 'cand', [])],
                                    lambda: ['babybear/eco-14', 'babybear/eco-12', 'babybear/katsura-12'])]),
    # Added after `confirm-wide` was scored: bench-clock flags left five of its cells at 32 workers
    # with one or two pairs. Three more repetitions of those cells.
    'confirm-short': (3, 30, 330, [('guard', GUARD, [32], Z0_FINAL, lambda: [
        'babybear/katsura-12', 'w59/katsura-12', 'babybear/gen-chandrasekhar-h-11', 'w59/gen-chandrasekhar-h-11',
        'babybear/eco-12'])]),
    'confirm-point': (9, 500, 1800, [
        ('ctl', point_argv('point', None, False), [8, 32], Z0_FINAL, lambda: CONTROLS),
        ('d2401', point_argv('point', None, True), [16, 32], Z0_FINAL, lambda: [point_name(POINT.D2401)])]),
    'confirm-4x12': (9, 900, 270, [('wide', WIDE, [8, 32], Z0_FINAL, lambda: [BB])]),
}
ORDER = ['guards', 'guards-reread', 'guards-near', 'small9', 'bisect-kb', 'h412', 'claims', 'long', 'sparse', 'b8x8', 'confirm', 'confirm-point', 'confirm-4x12', 'confirm-near', 'confirm-wide', 'confirm-short']


def manifest(name, agent, mode, only=None, reps=None):
    declared, estimate, cap, groups = JOBS[name]
    table, arms, used, workers = rows(), [], [], []
    for prefix, argv, group_workers, group_arms, group_rows in groups:
        names = group_rows()
        for arm, which, extra in group_arms:
            full = f'{prefix}-{arm}'
            if only and full not in only:
                continue
            commit, digest = binary(which)
            used += [n for n in names if n not in used]
            workers += [w for w in group_workers if w not in workers]
            arms.append(dict(name=full, library='zeebra', contract='T-GB', configuration='dispatcher',
                             commit=commit, binary=SIG.store_path(digest), sha256=digest,
                             build=dict(SIG.BUILD, recipe=RECIPE.format(commit)), workers=group_workers,
                             instances=names, argv=argv + extra))
    instances = []
    for n in used:
        row = table[n]
        # A point row is called by its campaign id; the same file serves a basis row of that name.
        point = any(a['name'].split('-')[0] in ('ctl', 'kb', 'd2401', 'airpt', 'd16807', 'k13', 'k13walk')
                    and n in a['instances'] for a in arms)
        instances.append(dict(name=n, params=dict(id=row['point_id'] if point else row['params']['id']),
                              inputs=row['inputs']))
    limits = dict(wall_seconds=cap, kill_after_seconds=30, rss_bytes=68719476736, memory_max_bytes=73014444032,
                  live_bytes=None, output_bytes=1073741824, aggregate_wall_seconds=estimate + cap + 30)
    run = dict(workers=sorted(workers), cpus='8-39', placement='whole-ccd', repetitions=reps or declared,
               interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=1800, limits=limits)
    return dict(schema='bench-job-manifest-v1', mode=mode,
                context=dict(issue=2277, agent=agent, job=f'm45-s-combined-{name}'),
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
        first = ORDER[:10]
        print(f"the read ({', '.join(first)}): {sum(JOBS[n][1] for n in first)} s of {BUDGET} s")
        return
    print(json.dumps(manifest(a.job, a.agent, a.mode, a.only.split(',') if a.only else None, a.repetitions),
                     indent=1))


if __name__ == '__main__':
    main()
