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
BUDGET = 25200  # 7.0 h of child wall, rereads included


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
# #2374's size rule for the dependence team (#2471).
DEPENDENCE_RULE = ['--sized-dependence-team']

# Z0 is v0.11.0 (`4d6333ae`), M46's frozen baseline, pinned by #2456.
Z0_COMMIT = '4d6333ae1c5d'
Z0_SHA = '13aef68bbaa3bf997c985d1891aa9bd98f4e4e011f7ea18ae872030d4c0c441b'
# Other trees from the pinned store, to say which change a guard's ratio to Z0 comes from: `pre`
# is this read's first binary (`main` after #2476), `wbase` and `clane` are #2457's two arms,
# `main` before and after the ranked pivot lane, both before #2475 and #2513 to #2515.
PINNED = {
    'z0': (Z0_COMMIT, Z0_SHA),
    'pre': ('228a1463a001', 'bf25c4a62b432d2bb226eb1b015a19730f599e9eb83df5a802e1a9ec92d9a6d6'),
    'wbase': ('0c7f205a158c', 'fe472a7f0691b20303d70521b606ddf850c23824318db2c65c406a9a917ac6dc'),
    'clane': ('17ea5556d969', '4f813a5badeaea670a2f0caa65b214ca4dbd0a0bf1af0fe29c4f78e0f26b56e3'),
}
OFF = ('off', [])
Z0 = ('z0', [], 'z0')
TREES = [Z0, ('pre', [], 'pre'), ('wbase', [], 'wbase'), ('clane', [], 'clane')] + [OFF, ('rules', ['--m46-rules'])]
BOTH = [OFF, ('rules', RULES)]
PANEL = json.loads((ROOT / 'research/2279-panel/inputs.json').read_text())
MQ20 = ['gf31/mq-dense-20-s1020', 'gf31/mq-dense-20-s20', 'm31/mq-dense-20-s20']
MINRANK = ['gamba/gamba-minrank_d_3_p_2_q_7_r_2-15', 'gamba/gamba-minrank_d_3_p_2_q_8_r_2-15']
PLANTED = ['gf32003/planted-15x30-s1', 'gf31/planted-16x29-s1']
DENSE_GUARDS = ['babybear/mq-full-11-s0', 'babybear/mq-full-12-s0']
MQ_RANDOM = ['m31/mq-random-10-s1', 'm31/mq-random-10-s3']
# Six of M45's ten sparse rows: four the bilinear shape admits and two it does not.
SPARSE6 = ['babybear/bilinear-6x8-s6-m21-d150', 'babybear/bilinear-7x7-s3-m17-d50',
           'babybear/bilinear-7x7-s3-m28-d150', 'babybear/bilinear-7x7-s4-m21-d100',
           'babybear/bilinear-6x8-s6-m17-d150', 'babybear/bilinear-7x7-s6-m18-d150']
# #2374's rows, by `m34_matrix` id, from its `read.py`.
DEP_LIMITS = ['--engine', 'adaptive', '--live-budget-mb', '68720', '--matrix-side', '100000000',
              '--conversion-mb', '68720', '--conversion-dimension', '40000']
DEP_WALK = ['--conversion', 'classical', '--border-ceiling', '64G']
TEAM16 = ['--dependence-workers', '16']
DEP_KB = ['pt-poseidon2-rf2-rp2-s0@koalabear', 'pt-poseidon2-rf2-rp2-s1@koalabear']
DEP_WIDE = ['eco-12@w59', 'katsura-12@w59']
DEP_NARROW = ['eco-12@babybear', 'katsura-12@babybear', 'katsura-13@babybear']
DEP_K13 = ['conv-katsura-13@wide64']


def dep_argv(task, extra):
    return (['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--task', task,
             '--wall-s', '1740', '--stages'] + DEP_LIMITS + extra)


def dep_rows():
    """`dep/<id>` -> instance, for the rows #2374's read names (its `read.py`, `rows`)."""
    spec = importlib.util.spec_from_file_location('read_2374', ROOT / 'research/2374-dependence-team-rule/read.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    out = {}
    for rid, (_, path) in module.rows().items():
        digest = pathlib.Path(path).parent.name
        out[dep_name(rid)] = M45.inst(dep_name(rid), rid, digest)
    return out


def dep_name(rid):
    return 'dep/' + rid.replace('@', '.')


def dep(ids):
    return lambda: [dep_name(i) for i in ids]


def rows():
    """name -> instance: M45's rows, the F4 read's serial rows and the panel's."""
    out = dict(M45.rows())
    for name, digest in F4.SERIAL.items():
        out.setdefault(name, M45.inst(name, F4.row_id(name), digest))
    for name, v in PANEL.items():
        out.setdefault(name, M45.inst(name, v['id'], v['sha256']))
    out.update(dep_rows())
    return out


def binary(which='cand'):
    if which in PINNED:
        return PINNED[which]
    built = json.loads((HERE / 'build.json').read_text())
    return built['commit'], built['sha256']


def kipnis_shamir(which):
    return lambda: [n for n, v in rows().items() if v.get('set') == which]


GUARD, WIDE, RULE = M45.GUARD, M45.WIDE, M45.RULE
FORCED = M45.walled(F4.F4_ARGV, 300)
POINT_ARGV = M45.point_argv('point', None, False)
DEP_ARMS = [OFF, ('rule', DEPENDENCE_RULE), ('team16', TEAM16)]
# job: repetitions, estimate s, attempt cap s, groups. group: (prefix, argv, workers, arms, rows);
# arm: (name, extra argv) on the read's binary, or (name, extra argv, 'z0').
JOBS = {
    # M40's 24 guard rows against Z0: the adoption rule is no guard slower than 1.02x Z0 for `off`
    # (the tree as it is, with package C's lane and #1916's changes) and for `rules`. No dispatch
    # rule fires on a guard (`routes.tsv`); the lane rule takes the sweep's lane on the two dense
    # MQ guards at BabyBear, so it is read alone there.
    'guards': (3, 5800, 330, [
        ('guard', GUARD, [1, 8, 32], [Z0] + BOTH, M45.guard_rows),
        ('gmq', GUARD, [1, 8, 32], [OFF, ('lane', LANE)], lambda: DENSE_GUARDS)]),
    # Nine pairs where a rule claims speed. `pl`: the two largest planted rows, coprime alone and
    # in `rules`. `mr`: MinRank, where the coprime stop and the lane both fire, each alone as well.
    # `mq20`: the panel's three dense MQ-20 rows, the coprime rule's held-out rows; the row at
    # 2^31 - 1 at 8 workers is package F's go-rule row. `ks`: the seven held-out Kipnis-Shamir
    # rows, quadratic and shipped conventional, where the promotion rule fires. `mqr`: the two
    # `mq-random-10` rows the worker crossover ships.
    'claims9': (9, 3500, 1800, [
        ('pl', RULE, [8, 32], BOTH + [('coprime', COPRIME)], lambda: PLANTED),
        ('mr', RULE, [8, 32], BOTH + [('coprime', COPRIME), ('lane', LANE)], lambda: MINRANK),
        ('mq20', WIDE, [8, 32], BOTH + [('coprime', COPRIME)], lambda: MQ20),
        ('ks', RULE, [8], BOTH, kipnis_shamir('ks-held-out')),
        ('mqr', RULE, [8, 32], BOTH, lambda: MQ_RANDOM)]),
    # #1858's seeded sparse bilinear rows. `bilinear` ships conventional F4 from 8 workers on the
    # rows the shape admits; `coprime` keeps the signature route with the stop; `rules` is both
    # (and the promotion on the shipped route): the arms that say which rule should hold them.
    'sparse': (3, 2000, 270, [
        ('sp', RULE, [8, 32], BOTH + [('bilinear', BILINEAR), ('coprime', COPRIME)], lambda: SPARSE6)]),
    # Rows conventional F4 ships or is forced on, where `uncounted_forward` and the forward lanes
    # act and the promotion rule must not. `rp3-promote` is the unconditioned `promote_first` on
    # #2325's row. `forward` is F4 and F5 without the promotion rule. `named` and `ctl` are #2018's
    # conventional guards under the forced engine and #2276's six point controls.
    'conventional': (3, 5200, 1800, [
        ('rp3', M45.walled(F4.WIDE_ARGV, 1740), [8], BOTH + [('promote', ['--promote-first'])],
         lambda: list(F4.POSEIDON)),
        ('air', M45.walled(F4.WIDE_ARGV, 600), [8, 32], BOTH, lambda: list(F4.AIR)),
        ('serial', FORCED, [1], BOTH + [('forward', FORWARD)], lambda: list(F4.SERIAL)),
        ('named', FORCED, [1, 8], BOTH, lambda: list(F4.NAMED)),
        ('ctl', POINT_ARGV, [8, 32], BOTH, lambda: M45.CONTROLS)]),
    # M45's held-out bilinear 4x12 row, on which no rule fires: a control at the widest team.
    'h412': (3, 400, 270, [('wide', WIDE, [8, 32], BOTH, lambda: [M45.BB])]),
    # #2374's size rule for the dependence team. `depkb`: the two rows that blocked P5, nine
    # pairs. `dep`: forced classical walks either side of the rule's two dimensions at 16 workers
    # (D = 1,024 to 4,096), Katsura-13's forced walk at 16 and 32 and its default route at 16.
    'depkb': (9, 300, 1800, [('kb', dep_argv('point', []), [8, 32], DEP_ARMS, dep(DEP_KB))]),
    'dep': (3, 2600, 1800, [
        ('wide', dep_argv('lex', DEP_WALK), [16], DEP_ARMS, dep(DEP_WIDE)),
        ('narrow', dep_argv('lex', DEP_WALK), [16], DEP_ARMS, dep(DEP_NARROW)),
        ('k13walk', dep_argv('lex', DEP_WALK), [16, 32], DEP_ARMS[:2], dep(DEP_K13)),
        ('k13', dep_argv('lex', []), [16], DEP_ARMS[:2], dep(DEP_K13))]),
    # Declared after `guards` was read (README, *Changed after staging*). `over`: the three
    # guard cells whose `off` or `rules` median was above 1.02 x Z0 on three pairs, at nine fresh
    # pairs, with the three older trees beside them. `again`: the cells of the nine attempts the
    # harness flagged and of the one attempt with #2326's executable-mapping peak, once more.
    'reread': (9, 700, 330, [
        ('guard', GUARD, [8, 32], TREES, lambda: ['babybear/eco-13', 'babybear/katsura-13', 'w59/eco-13'])]),
    'again': (3, 400, 330, [
        ('guard', GUARD, [1, 32], [Z0] + BOTH, lambda: [
            'w59/eco-12', 'w59/gen-chandrasekhar-h-11', 'w59/gen-chandrasekhar-h-12', 'w59/katsura-12',
            'babybear/eco-12', 'babybear/katsura-12', 'w59/mq-full-11-s0'])]),
    # #2374's held row, left out of `dep` when it was staged: the one completed census row besides
    # the blocking two whose default route is the walk (D = 1,820, under the narrow dimension).
    'dephold': (3, 400, 1800, [('held', dep_argv('lex', []), [8], DEP_ARMS, dep(['bilinear-4x12-s1@babybear']))]),
    # The cells of `claims9` that a flagged attempt left short of nine clean pairs, four more
    # pairs each, declared after `claims9` was read.
    'claimsagain': (4, 500, 1800, [
        ('pl', RULE, [32], BOTH + [('coprime', COPRIME)], lambda: PLANTED),
        ('mr', RULE, [32], BOTH + [('coprime', COPRIME), ('lane', LANE)], lambda: MINRANK[1:]),
        ('mq20', WIDE, [32], BOTH + [('coprime', COPRIME)], lambda: MQ20),
        ('ks', RULE, [8], BOTH, lambda: ['gf31/minrank-ks-m8-n8-k4-r4-s1', 'gf31/minrank-ks-m9-n9-k4-r5-s1'])]),
    # Six more pairs of the dependence rule's claimed cell, Katsura-13's forced walk at 16 workers
    # (the row is not one the rule's two dimensions were set on), for nine with `dep`'s three.
    'depclaim': (6, 1400, 1800, [('k13walk', dep_argv('lex', DEP_WALK), [16], DEP_ARMS[:2], dep(DEP_K13))]),
    # `sparse` once more at six pairs, for nine on every cell: the bilinear rule's claim, and the
    # seven attempts of `sparse` the harness flagged. Declared after `sparse` was read.
    'sparseagain': (6, 600, 270, [
        ('sp', RULE, [8, 32], BOTH + [('bilinear', BILINEAR), ('coprime', COPRIME)], lambda: SPARSE6)]),
    # Declared after `conventional` was read: the two cells over 1.02 on three pairs (AIR chain
    # height 1 and the Goldilocks point control, both at 32 workers) and Noon-9's forced serial
    # cell, at 1.019, six more pairs each; and the cells of two attempts with #2326's peak.
    'convagain': (6, 500, 1800, [
        ('air', M45.walled(F4.WIDE_ARGV, 600), [32], BOTH, lambda: ['babybear/poseidon2-air-chain-1']),
        ('serial', FORCED, [1], BOTH + [('forward', FORWARD)], lambda: ['goldilocks/noon-9']),
        ('named', FORCED, [1], BOTH, lambda: ['m31/cyclic-5']),
        ('ctl', POINT_ARGV, [32], BOTH, lambda: ['goldilocks/pt-poseidon2-rf2-rp2-s0', 'babybear/mq-full-11-s0'])]),
}
ORDER = ['guards', 'claims9', 'sparse', 'conventional', 'h412', 'depkb', 'dep', 'reread', 'again', 'dephold', 'claimsagain', 'depclaim', 'sparseagain', 'convagain']
POINT_GROUPS = ('ctl',)


def manifest(name, agent, mode, only=None, reps=None):
    declared, estimate, cap, groups = JOBS[name]
    table, arms, used, workers = rows(), [], [], []
    for prefix, argv, group_workers, group_arms, group_rows in groups:
        names = group_rows()
        for arm, extra, *which in group_arms:
            full = f'{prefix}-{arm}'
            if only and full not in only:
                continue
            commit, digest = binary(*which)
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
    print(json.dumps(manifest(a.job, a.agent, a.mode, a.only.split(',') if a.only else None, a.repetitions),
                     indent=1))


if __name__ == '__main__':
    main()
