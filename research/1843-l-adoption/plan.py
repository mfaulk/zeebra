#!/usr/bin/env python3
"""The jobs of M43's adoption reads of L (#1843, #1840) and K (#1874), as declared before any read.

    plan.py JOB --agent ID [--mode publication|dev] [--z0 DIR] [--noon BASE.json] > job.json
    plan.py --list

Each job is `research/1805-r-adoption/adoption_manifest.py` over package A's Z0 jobs (or, for the
Noon rows, over `noon_base.py`'s base manifest): A's rows, records, limits and command line, with
arms that are all Z0's own binary under other flags. `--z0` is package A's build directory.
"""
import argparse
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST = HERE.parent / '1805-r-adoption' / 'adoption_manifest.py'
JOBS_ROOT = pathlib.Path('/buildcache/bench-jobs')
Z0 = '9b61b17146f98443ad2b1c0fb4346b9183c4b0ba'
PLANTED, DENSE, STRUCTURED, W1 = 'b67448f651aa', '5e83b0095b61', '0edb1713f692', 'e1c8aa3a9789'
GUARD31, GUARD64 = '8a34bb917fcf', '9a9191db763f'
NOON = 'noon'

M31, GF31 = 'm31/mq-dense-20-s20', 'gf31/mq-dense-20-s20'
MINRANK, BILINEAR = 'gamba/gamba-minrank_d_3_p_2_q_8_r_2-15', 'babybear/bilinear-4x12-s1'
MQ14, MQ13 = 'babybear/mq-full-14-s0', 'goldilocks/mq-full-13-s0'
GUARD_SAMPLE = ['babybear/eco-14', 'w59/katsura-13', 'w59/noon-10']
COUNT_ROWS = ['babybear/eco-13', 'w59/katsura-12', 'w59/noon-9']

RULE = '--lane16 --lane16-min-reuse 4'
NEVER = '--lane16 --lane16-min-reuse 4000000'
IR = '--interreduction-lane'
TEAM = '--pairs-team'
STAGES = '--stages'

# job: (issue, bases, rows or None for all, workers, repetitions, budget seconds, arms)
# arm: (name, extra argv, rows or None, binary: 'z0' or 'sigf4')
JOBS = {
    # L. One worker on the gate's two rows, the rule and the rule with #1840's lane.
    'l-gf31-w1': (1843, [W1], [GF31], '1', 3, 3900,
                  [('z0', '', None, 'z0'), ('rule', RULE, None, 'z0'), ('rule-ir', f'{RULE} {IR}', None, 'z0')]),
    'l-minrank-w1': (1843, [W1], [MINRANK], '1', 3, 4100,
                     [('z0', '', None, 'z0'), ('rule', RULE, None, 'z0'), ('rule-ir', f'{RULE} {IR}', None, 'z0')]),
    'l-targets-mw': (1843, [PLANTED, STRUCTURED], [GF31, MINRANK], '8,32', 3, 3000,
                     [('z0', '', None, 'z0'), ('rule', RULE, None, 'z0'), ('rule-ir', f'{RULE} {IR}', None, 'z0')]),
    # Noon-6 to -9 at GF(32003), Noon-7 and -8 at GF(7681): the rule, the lane on and never
    # admitted, #1840's lane alone and both.
    'l-noon-w1': (1843, [NOON], None, '1', 15, 2400,
                  [('z0', '', None, 'z0'), ('rule', RULE, None, 'z0'), ('never', NEVER, None, 'z0'),
                   ('ir', IR, None, 'z0'), ('rule-ir', f'{RULE} {IR}', None, 'z0')]),
    'l-noon-mw': (1843, [NOON], None, '8,32', 5, 1500,
                  [('z0', '', None, 'z0'), ('rule', RULE, None, 'z0'), ('ir', IR, None, 'z0')]),
    # M40's 24 guard rows at one worker; the forced signature route's `lane_batches` on three.
    'l-guards-w1': (1843, [GUARD31, GUARD64], None, '1', 3, 2100,
                    [('z0', '', None, 'z0'), ('rule', RULE, None, 'z0'),
                     ('count-z0', f'--engine sig {STAGES}', COUNT_ROWS, 'sigf4'),
                     ('count-rule', f'--engine sig {STAGES} {RULE}', COUNT_ROWS, 'sigf4')]),
    'l-guards-sample': (1843, [GUARD31, GUARD64], GUARD_SAMPLE, '1', 5, 900,
                        [('z0', '', None, 'z0'), ('rule', RULE, None, 'z0')]),
    # K. The gate's three rows at 32 workers; GF(31) with the lane off and on.
    'k-w32': (1874, [PLANTED, STRUCTURED], [M31, GF31, BILINEAR], '32', 9, 3600,
              [('z0', '', None, 'z0'), ('team', TEAM, None, 'z0'),
               ('lane', RULE, [GF31], 'z0'), ('lane-team', f'{RULE} {TEAM}', [GF31], 'z0')]),
    'k-stages-w32': (1874, [PLANTED], [M31, GF31], '32', 3, 2400,
                     [('z0-stages', STAGES, None, 'z0'), ('team-stages', f'{TEAM} {STAGES}', None, 'z0'),
                      ('lane-stages', f'{RULE} {STAGES}', [GF31], 'z0'),
                      ('lane-team-stages', f'{RULE} {TEAM} {STAGES}', [GF31], 'z0')]),
    'k-w8': (1874, [PLANTED, DENSE, STRUCTURED], [M31, GF31, MQ14, MQ13, MINRANK, BILINEAR], '8', 3, 3900,
             [('z0', '', None, 'z0'), ('team', TEAM, None, 'z0'),
              ('lane', RULE, [GF31], 'z0'), ('lane-team', f'{RULE} {TEAM}', [GF31], 'z0')]),
    'k-w16': (1874, [PLANTED, DENSE, STRUCTURED], [M31, GF31, MQ14, MQ13, MINRANK, BILINEAR], '16', 3, 3300,
              [('z0', '', None, 'z0'), ('team', TEAM, None, 'z0'),
               ('lane', RULE, [GF31], 'z0'), ('lane-team', f'{RULE} {TEAM}', [GF31], 'z0')]),
    # One worker, where the switch is not read: three guard rows, and the team's clock on one.
    'k-guards-w1': (1874, [GUARD31, GUARD64], GUARD_SAMPLE + ['babybear/eco-13'], '1', 3, 900,
                    [('z0', '', GUARD_SAMPLE, 'z0'), ('team', TEAM, GUARD_SAMPLE, 'z0'),
                     ('z0-stages', STAGES, ['babybear/eco-13'], 'z0'),
                     ('team-stages', f'{TEAM} {STAGES}', ['babybear/eco-13'], 'z0')]),
}


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=sorted(JOBS))
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    p.add_argument('--z0', type=pathlib.Path, default=pathlib.Path('/buildcache/cargo-target/zeebra-1908'))
    p.add_argument('--noon', help="noon_base.py's base manifest")
    p.add_argument('--repetitions', type=int, help='in place of the declared count')
    p.add_argument('--budget-s', type=int, help='in place of the declared budget')
    a = p.parse_args()
    if a.list or not a.job:
        for name, (issue, _, rows, workers, repetitions, budget, arms) in JOBS.items():
            print(f"{name}: #{issue}, workers {workers}, {repetitions} repetitions, budget {budget} s, "
                  f"arms {', '.join(arm[0] for arm in arms)}; rows {', '.join(rows) if rows else 'all'}")
        return
    issue, bases, rows, workers, repetitions, budget, arms = JOBS[a.job]
    binaries = dict(z0=(a.z0 / 'target/release/examples/m34_matrix', ''),
                    sigf4=(a.z0 / 'target-sigf4/release/examples/m34_matrix', 'research-sigf4'))
    argv = [sys.executable, str(MANIFEST), '--issue', str(issue), '--label', a.job, '--agent', a.agent,
            '--job-prefix', 'm43-adoption', '--budget-s', str(a.budget_s or budget),
            '--repetitions', str(a.repetitions or repetitions), '--workers', workers, '--mode', a.mode,
            '--cpus', '8-39']
    for base in bases:
        argv += ['--base', a.noon if base == NOON else str(JOBS_ROOT / base)]
    for row in rows or ():
        argv += ['--row', row]
    for name, extra, only, binary in arms:
        path, features = binaries[binary]
        argv += ['--arm', '|'.join([name, str(path), Z0, features, extra, ','.join(only or ())])]
    sys.exit(subprocess.run(argv).returncode)


if __name__ == '__main__':
    main()
