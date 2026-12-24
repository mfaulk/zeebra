#!/usr/bin/env python3
"""M45 S, signature F4 (#2273): the five publication jobs that read S1-S6, declared before any attempt.

    plan.py JOB --agent ID [--mode publication|dev] [--repetitions N] > jobs/JOB.json
    plan.py --list

Two binaries from the pinned store, never rebuilt: `z0` is Z0's `m34_matrix` (`7c194615`), every
other arm is the S tree's (`dc6cdf88`) under other flags. `off` passes no flag. The on arms:

    ranked         --ranked-cascade                                         S1
    ranked-band8   --ranked-cascade --band-width 8                          S4, on top of S1
    ir0            --interreduction-lane --interreduction-min-column-entries 0     S2, ungated
    ir512          --interreduction-lane --interreduction-min-column-entries 512   S2, gated
    coprime        --coprime-stop                                           S3
    shared-narrow  --shared-lane-reducers --narrow-columns                  S5 with S6
    shared, narrow each of the two alone, on the Eco-13 rows only

Jobs, in read order (the plan's rule: on / off on one binary and on / Z0; guards at 1 and 8
workers, claimed rows at 8 and 32, three paired repetitions, arms rotated):

    guards   M40's 24 guard rows at 1 and 8 workers, z0, off and the six on arms
    s1-4x12  bilinear 4x12: s8014 at BabyBear (z0, off, ranked, ranked-band8), s1 at Goldilocks
             (z0, off, ranked), at 8 and 32
    s4-8x8   bilinear 8x8 s1 at BabyBear at 32: one pair, ranked against ranked-band8 (the accepted
             reduction of m45-a-baseline.md section 5)
    s2       MinRank d=3 q=7 and q=8 at GF(32003), Noon-6..9 at GF(32003), Noon-7, -8 at GF(7681),
             dense MQ-11 and -12 at 2^31 - 1: z0, off, ir0, ir512, at 1, 8 and 32 (the claims and
             the Noon losses were read at one worker)
    s3-s5    #1538's eight planted rows: z0, off, coprime. Eco-13 at 2^31 - 1 and 2^64 - 59: z0, off,
             shared-narrow, shared, narrow. At 1, 8 and 32

The budget is 18,000 s (5.0 h) of child wall over all five, retries included. `run.sh` checks the
ledger before each job and starts none whose estimate would pass it.
"""
import argparse
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STORE = ROOT / 'tools' / 'pinned_store.py'
BUDGET = 18000
BINARIES = {
    'z0': ('7c194615dbc4f5d875fb2a78a1a71ddc3fdb3922',
           '15273c653ba9271fd4b7ece9b631dfbfdee45973d9f70e471308a4885489aa5a'),
    's': ('dc6cdf8892a8ada8ceb8f403dddd7a98cdca1bd0',
          'e252f5efbadf732d6206c0e29b7c3227f347fec58f2b16eadb46883db9fe2b2c'),
}
BUILD = dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)')
FLAGS = {
    'z0': [], 'off': [],
    'ranked': ['--ranked-cascade'],
    'ranked-band8': ['--ranked-cascade', '--band-width', '8'],
    'ir0': ['--interreduction-lane', '--interreduction-min-column-entries', '0'],
    'ir512': ['--interreduction-lane', '--interreduction-min-column-entries', '512'],
    'coprime': ['--coprime-stop'],
    'shared-narrow': ['--shared-lane-reducers', '--narrow-columns'],
    'shared': ['--shared-lane-reducers'],
    'narrow': ['--narrow-columns'],
}
GUARD_ARGV = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--wall-s', '{wall}',
              '--engine', 'adaptive']
# M44's wide command line (jobs fcdf5c2e0b8d, 0484d60c164e): the bilinear rows' own.
WIDE_ARGV = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--task', 'gb',
             '--engine', 'adaptive', '--wall-s', '{wall}', '--live-budget-mb', '68720', '--matrix-side', '100000000',
             '--conversion-mb', '68720', '--conversion-dimension', '40000', '--memory-ceiling', '{rss_bytes}']
WIDE = dict(argv=WIDE_ARGV, wall=240, workers=[8, 32], prefix='wide-')
MINRANK = 'gamba/gamba-minrank_d_3_p_2_q_{}_r_2-15'
S2_ROWS = [MINRANK.format(8), MINRANK.format(7)] + [f'gf32003/noon-{n}' for n in (6, 7, 8, 9)] \
    + ['gf7681/noon-7', 'gf7681/noon-8', 'm31/mq-full-11-s0', 'm31/mq-full-12-s0']
ECO = ['m31/eco-13', 'w59/eco-13']
BB, GL, B8 = 'babybear/bilinear-4x12-s8014', 'goldilocks/bilinear-4x12-s1', 'babybear/bilinear-8x8-s1'

# job: argv, engine wall s, workers, repetitions, estimate s, [(arms, rows or a role)].
# The attempt cap is the engine wall + 30 s (the harness stops itself 10 s past the wall) + 30 s to
# kill; the aggregate is the estimate plus one cap, which the journal charges ahead (#1856).
# Estimates are sums of process wall from committed records: guards 392 s an arm a repetition
# (M44 I, final tree); 4x12 M44 I and #2137; 8x8 #2137's on arm, 822 s; MinRank q=8 M43 L's `rule`
# arm (112, 39 and 30 s at 1, 8 and 32); the rest are guessed from laptop figures.
JOBS = {
    'guards': (GUARD_ARGV, 300, [1, 8], 3, 9900,
               [(['z0', 'off', 'ranked', 'ranked-band8', 'ir0', 'ir512', 'coprime', 'shared-narrow'], 'guard')]),
    's1-4x12': (WIDE_ARGV, 240, [8, 32], 3, 1900,
                [(['z0', 'off', 'ranked'], [BB, GL]), (['ranked-band8'], [BB])]),
    's4-8x8': (WIDE_ARGV, 1140, [32], 1, 1800, [(['ranked', 'ranked-band8'], [B8])]),
    's2': (GUARD_ARGV, 300, [1, 8, 32], 3, 3100, [(['z0', 'off', 'ir0', 'ir512'], S2_ROWS)]),
    's3-s5': (GUARD_ARGV, 300, [1, 8, 32], 3, 1000,
              [(['z0', 'off'], 'planted+eco'), (['coprime'], 'planted'),
               (['shared-narrow', 'shared', 'narrow'], ECO)]),
    # `s1-4x12`, `s2` and `s3-s5` as one job, staged after `guards` had run and before any of the
    # three had an attempt: the other three S reads queue on the same exclusive lock, and each job
    # boundary hands it to one of them. Same rows, arms, command lines, workers and repetitions; the
    # bilinear arms carry a `wide-` prefix because one job cannot give one arm name two command lines.
    'claims': (GUARD_ARGV, 300, [1, 8, 32], 3, 6000,
               [(['z0', 'off', 'ranked'], [BB, GL], WIDE), (['ranked-band8'], [BB], WIDE),
                (['z0', 'off', 'ir0', 'ir512'], S2_ROWS),
                (['z0', 'off'], 'planted+eco'), (['coprime'], 'planted'),
                (['shared-narrow', 'shared', 'narrow'], ECO)]),
}
ORDER = ['guards', 's1-4x12', 's4-8x8', 's2', 's3-s5', 'claims']


def store_path(digest):
    done = subprocess.run([sys.executable, str(STORE), 'get', digest], capture_output=True, text=True)
    if done.returncode:
        raise SystemExit(f'pinned store: {digest[:12]} rc {done.returncode}: {done.stderr.strip()}')
    return done.stdout.strip()


def rows_of(spec, inputs):
    if isinstance(spec, list):
        return spec
    planted = [n for n in inputs if '/planted-' in n]
    return {'guard': [n for n, v in inputs.items() if v['role'] == 'guard'], 'planted': planted,
            'planted+eco': planted + ECO}[spec]


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=ORDER)
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    p.add_argument('--repetitions', type=int, help='in place of the declared count (a cut, recorded in the ledger)')
    p.add_argument('--estimate', type=int, help='in place of the declared estimate, with --repetitions')
    a = p.parse_args()
    if a.list or not a.job:
        for name in ORDER:
            _, wall, workers, reps, est, groups = JOBS[name]
            print(f"{name}: {reps} repetitions at {workers}, engine wall {wall} s, estimate {est} s ({est / 3600:.2f} h); "
                  + '; '.join(f"{', '.join(g[0])} on {g[1] if isinstance(g[1], str) else len(g[1])} rows" for g in groups))
        print(f"as run (guards, claims, s4-8x8): {sum(JOBS[n][4] for n in ('guards', 'claims', 's4-8x8'))} s of {BUDGET} s")
        return
    argv, wall, workers, reps, estimate, groups = JOBS[a.job]
    reps, estimate = a.repetitions or reps, a.estimate or estimate
    inputs = json.loads((HERE / 'inputs.json').read_text())
    paths = {which: store_path(digest) for which, (_, digest) in BINARIES.items()}
    by_arm, used, how = {}, [], {}
    for names, spec, *over in groups:
        over = over[0] if over else {}
        rows = rows_of(spec, inputs)
        used += [r for r in rows if r not in used]
        for name in names:
            full = over.get('prefix', '') + name
            by_arm.setdefault(full, []).extend(rows)
            how[full] = (name, over.get('argv', argv), over.get('wall', wall), over.get('workers', workers))
    arms = []
    for full, rows in by_arm.items():
        name, arm_argv, arm_wall, arm_workers = how[full]
        which = 'z0' if name == 'z0' else 's'
        commit, digest = BINARIES[which]
        recipe = (f'git archive {commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 '
                  'cargo build --release --locked -j24 --example m34_matrix (research/2161-integration/build.sh)')
        arms.append(dict(name=full, library='zeebra', contract='T-GB', configuration='dispatcher', commit=commit,
                         binary=paths[which], sha256=digest, build=dict(BUILD, recipe=recipe), workers=arm_workers,
                         instances=rows, argv=[str(arm_wall) if w == '{wall}' else w for w in arm_argv] + FLAGS[name]))
    instances = [dict(name=n, params=dict(id=inputs[n]['id']),
                      inputs=dict(record=dict(path=inputs[n]['path'], sha256=inputs[n]['sha256']))) for n in used]
    cap = wall + 30
    limits = dict(wall_seconds=cap, kill_after_seconds=30, rss_bytes=68719476736, memory_max_bytes=73014444032,
                  live_bytes=None, output_bytes=1073741824, aggregate_wall_seconds=estimate + cap + 30)
    run = dict(workers=workers, cpus='8-39', placement='whole-ccd', repetitions=reps, interleave='rotate',
               seeds=[0], retries=0, mode_wait_seconds=1800, limits=limits)
    print(json.dumps(dict(schema='bench-job-manifest-v1', mode=a.mode,
                          context=dict(issue=2273, agent=a.agent, job=f'm45-s-signature-{a.job}'),
                          arms=arms, instances=instances, run=run), indent=1))


if __name__ == '__main__':
    main()
