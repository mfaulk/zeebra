#!/usr/bin/env python3
"""The jobs of M43 R's bench-host regret read (#1878, #1895, #1850), as declared before any read.

    plan.py JOB --agent ID --rows BASE.json [--mode publication|dev] [--build DIR] > job.json
    plan.py --list

Each job is `research/1805-r-adoption/adoption_manifest.py` over package A's Z0 jobs or over
`rows.py`'s base manifest (`--rows`): the rows, records, limits and command line of the base,
with arms that are the candidate's binary under other flags. `--build` is the candidate's build
directory: `target-sigf4` (built with `research-sigf4`, which the forced signature arm needs)
holds every regret arm, and `target` (no feature, as Z0 was built) the guard arms.
"""
import argparse
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST = HERE.parent / '1805-r-adoption' / 'adoption_manifest.py'
JOBS_ROOT = pathlib.Path('/buildcache/bench-jobs')
CANDIDATE = '0fa5007cf85be97679816fabd4faf625e539c6b6'
PLANTED, DENSE, STRUCTURED, W1 = 'b67448f651aa', '5e83b0095b61', '0edb1713f692', 'e1c8aa3a9789'
POSEIDON, AIR = '1804c4a25f61', 'b7110f065937'
GUARD31, GUARD64 = '8a34bb917fcf', '9a9191db763f'
ROWS = 'rows'

# The eight distinct systems among the 11 Poseidon2 rows at KoalaBear that `sparse_cubic` takes:
# `pt-…-rp2-s0`, `pt-…-rp2-s1` and `pt-…-rp3-s0` are the equations of the `T-GB` rows of the same
# name (one `normalized_input_digest` each) and are not timed twice.
SHORT = ['koalabear/poseidon2-rf2-rp0-s0', 'koalabear/pt-poseidon2-rf2-rp0-s3',
         'koalabear/poseidon2-rf2-rp2-s0', 'koalabear/poseidon2-rf2-rp2-s1']
RP3 = ['koalabear/poseidon2-rf2-rp3-s0', 'koalabear/poseidon2-rf2-rp3-s1',
       'koalabear/pt-poseidon2-rf2-rp3-s2', 'koalabear/pt-poseidon2-rf2-rp3-s3']
CHAIN1, CHAIN2 = 'babybear/poseidon2-air-chain-1', 'babybear/poseidon2-air-chain-2'
KS = [f'gf31/minrank-ks-{p}' for p in (
    'm6-n6-k4-r3-s1', 'm6-n6-k5-r3-s1', 'm6-n6-k5-r3-s2', 'm6-n6-k6-r3-s1', 'm7-n7-k4-r4-s1')] + [
    'm31/minrank-ks-m8-n8-k5-r4-s1']
KS_HELD_OUT = ['gf32003/minrank-ks-m7-n7-k4-r4-s2', 'gf31/minrank-ks-m7-n7-k6-r4-s1',
               'gf31/minrank-ks-m8-n8-k4-r4-s1', 'gf31/minrank-ks-m8-n8-k6-r4-s1',
               'gf31/minrank-ks-m9-n9-k4-r5-s1', 'm31/minrank-ks-m9-n9-k5-r5-s1',
               'gf31/minrank-ks-m9-n9-k6-r5-s1']
SMALL = ['p31/gen-phosphorylation-7', 'gf31/minrank-ks-m5-n5-k4-r3-s1']
PANEL = ['m31/mq-dense-20-s20', 'gf31/mq-dense-20-s20', 'babybear/mq-full-14-s0',
         'goldilocks/mq-full-13-s0', 'gamba/gamba-minrank_d_3_p_2_q_8_r_2-15', 'babybear/bilinear-4x12-s1']
GUARD_SAMPLE = ['babybear/eco-14', 'w59/katsura-13', 'w59/noon-10']

LINEAR, BILINEAR = '--sparse-cubic-linear', '--bilinear-conventional'
RULES = f'{LINEAR} {BILINEAR}'
SIG, F4 = '--engine sig', '--engine f4'

# job: (bases, rows or None for all, workers, repetitions, budget seconds, wall, arms)
# wall: seconds for every row, a dict of row -> seconds, or None for the base's
# arm: (name, extra argv, rows or None, workers or None, binary: 'sigf4' or 'plain')
JOBS = {
    # `sparse_cubic` and its linear clause on the Poseidon2 rows at KoalaBear.
    'r-cubic-w1': ([ROWS], SHORT + RP3, '1', 3, 2400, None,
                   [('default', '', None, None, 'sigf4'), ('linear', LINEAR, None, None, 'sigf4'),
                    ('sig', SIG, None, None, 'sigf4'), ('f4', F4, None, None, 'sigf4')]),
    'r-cubic-mw': ([ROWS], SHORT + RP3, '8,16,32', 3, 1800, None,
                   [('default', '', None, None, 'sigf4'), ('linear', LINEAR, None, None, 'sigf4'),
                    ('f4', F4, None, None, 'sigf4'), ('sig', SIG, SHORT, None, 'sigf4')]),
    # The forced signature route on the four R_P = 3 systems, once a cell beside forced F4.
    'r-cubic-sig-mw': ([ROWS], RP3, '8,16,32', 1, 1200, None,
                       [('sig', SIG, None, None, 'sigf4'), ('f4', F4, None, None, 'sigf4')]),
    # The AIR chain: the dispatcher, the clause and forced F4; then the forced signature route,
    # asked only whether it finishes inside a bound several times forced F4's call.
    'r-air': ([AIR], None, '1,8,16,32', 3, 1500, 300,
              [('default', '', None, None, 'sigf4'), ('linear', LINEAR, None, None, 'sigf4'),
               ('f4', F4, None, None, 'sigf4')]),
    'r-air-sig': ([AIR], None, '1,32', 1, 600, {CHAIN1: 20, CHAIN2: 60},
                  [('sig', SIG, None, None, 'sigf4')]),
    # `bilinear_conventional` on Kipnis-Shamir: the rule beside forced F4, three pairs.
    'r-ks': ([ROWS], KS + KS_HELD_OUT, '1,8,16,32', 3, 1500, 120,
             [('bilinear', BILINEAR, None, None, 'sigf4'), ('f4', F4, None, None, 'sigf4')]),
    # The shipped dispatcher and the forced signature route there, once a cell and bounded: all
    # four counts on the six fitted shapes (wall 60 s), 1 and 32 workers under a 20 s wall on the held-out.
    'r-ks-slow': ([ROWS], KS + KS_HELD_OUT, '1,8,16,32', 1, 1800,
                  dict({row: 60 for row in KS}, **{row: 20 for row in KS_HELD_OUT}),
                  [('bilinear', BILINEAR, None, None, 'sigf4'), ('f4', F4, None, None, 'sigf4'),
                   ('default', '', KS, None, 'sigf4'), ('sig', SIG, KS, None, 'sigf4'),
                   ('sig-bound', SIG, KS_HELD_OUT, [1, 32], 'sigf4')]),
    # The one cached row outside its family that the rule moves, and a square pencil it leaves.
    'r-small': ([ROWS], SMALL, '1,8,16,32', 15, 600, None,
                [('default', '', None, None, 'sigf4'), ('bilinear', BILINEAR, None, None, 'sigf4'),
                 ('sig', SIG, None, None, 'sigf4'), ('f4', F4, None, None, 'sigf4')]),
    # The panel: the dispatcher with both candidate rules beside the forced signature route.
    'r-panel-mw': ([PLANTED, DENSE, STRUCTURED], PANEL, '8,16,32', 3, 3000, 600,
                   [('rules', RULES, None, None, 'sigf4'), ('sig', SIG, None, None, 'sigf4')]),
    'r-poseidon-w32': ([POSEIDON], None, '32', 1, 1200, 600,
                       [('rules', RULES, None, None, 'sigf4'), ('f4', F4, None, None, 'sigf4')]),
    'r-panel-w1': ([W1], PANEL, '1', 1, 2700, 900,
                   [('rules', RULES, None, None, 'sigf4'), ('sig', SIG, None, None, 'sigf4')]),
    # M40's 24 guard rows at one worker, the candidate built as Z0 was: default beside both rules.
    'r-guards-w1': ([GUARD31, GUARD64], None, '1', 3, 2400, None,
                    [('default', '', None, None, 'plain'), ('rules', RULES, None, None, 'plain')]),
    # Added after `r-guards-w1`: its one cell over 1.02 on three pairs, read again with twelve, as
    # M42's guard read did (`m42-r-adoption.md` §3).
    'r-guard-reread': ([GUARD31], ['babybear/gen-chandrasekhar-h-13'], '1', 12, 900, None,
                       [('default', '', None, None, 'plain'), ('rules', RULES, None, None, 'plain')]),
    'r-guards-sample': ([GUARD31, GUARD64], GUARD_SAMPLE, '1', 5, 900, None,
                        [('default', '', None, None, 'plain'), ('rules', RULES, None, None, 'plain')]),
}


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=sorted(JOBS))
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--mode', choices=('dev', 'publication'), default='dev')
    p.add_argument('--build', type=pathlib.Path, default=pathlib.Path('/buildcache/cargo-target/zeebra-1878-r'))
    p.add_argument('--rows', help="rows.py's base manifest")
    p.add_argument('--repetitions', type=int, help='in place of the declared count')
    p.add_argument('--budget-s', type=int, help='in place of the declared budget')
    p.add_argument('--wall-s', type=int, help='in place of the declared wall, where that is one number')
    a = p.parse_args()
    if a.list or not a.job:
        for name, (_, rows, workers, repetitions, budget, wall, arms) in JOBS.items():
            print(f"{name}: workers {workers}, {repetitions} repetitions, budget {budget} s, wall {wall}, "
                  f"arms {', '.join(arm[0] for arm in arms)}; rows {', '.join(rows) if rows else 'all'}")
        return
    bases, rows, workers, repetitions, budget, wall, arms = JOBS[a.job]
    binaries = dict(sigf4=(a.build / 'target-sigf4/release/examples/m34_matrix', 'research-sigf4'),
                    plain=(a.build / 'target/release/examples/m34_matrix', ''))
    argv = [sys.executable, str(MANIFEST), '--issue', '1878', '--label', a.job, '--agent', a.agent,
            '--job-prefix', 'm43-adoption', '--budget-s', str(a.budget_s or budget),
            '--repetitions', str(a.repetitions or repetitions), '--workers', workers, '--mode', a.mode,
            '--cpus', '8-39']
    for base in bases:
        argv += ['--base', a.rows if base == ROWS else str(JOBS_ROOT / base)]
    for row in rows or ():
        argv += ['--row', row]
    if isinstance(wall, dict):
        for row, seconds in wall.items():
            argv += ['--wall', f'{row}={seconds}']
    elif wall:
        argv += ['--wall-s', str(a.wall_s or wall)]
    for name, extra, only, counts, binary in arms:
        path, features = binaries[binary]
        argv += ['--arm', '|'.join([name, str(path), CANDIDATE, features, extra, ','.join(only or ()),
                                    ','.join(str(w) for w in counts or ())])]
    sys.exit(subprocess.run(argv).returncode)


if __name__ == '__main__':
    main()
