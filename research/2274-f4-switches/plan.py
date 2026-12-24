#!/usr/bin/env python3
"""M45 S, conventional F4 (#2274): the publication jobs that read F1-F5, each declared before its first attempt.

    plan.py JOB --agent ID [--mode publication|dev] [--repetitions N] > jobs/JOB.json
    plan.py --list

Two binaries from the pinned store, never rebuilt: `z0` is Z0's `m34_matrix` (`7c194615`), every
other arm is the S tree's (`dc6cdf88`) under other flags. `off` passes no flag. The on arms:

    f1   --support-term-sort              F1  F4Reduction::support_term_sort (#2262)
    f2   --dense-quadratic-fewest-fl      F2  F4Reduction::dense_quadratic_fewest_fl (#997)
    f3   --promote-first                  F3  F4Reduction::promote_first (#1423)
    f4   --uncounted-forward              F4  F4Reduction::uncounted_forward (#1818)
    f5   --lane31 --f4-lane64             F5  F4Lanes::prime31_lane and prime64_lane (#1308, #1409)
    all  the six flags together           the shared all-on arm

`--lane31` also names the signature engine's 31-bit lane, which is already on by default, so on
that engine `f5` and `all` change nothing.

Jobs, in read order (the plan's rule: on / off on one binary and on / Z0, arms rotated):

    named     #2018's four conventional guards at 2^31 - 1 (Katsura-7, Katsura-11, Cyclic-5,
              Cyclic-7), forced to conventional F4, at 1 and 8 workers: z0, off, f1-f5
    m40       M40's 24 guard rows at the default route, at 1 and 8 workers: z0, off, all
    poseidon  Poseidon2 R_P = 3 s0 at Goldilocks at the default route, at 8 workers: z0, off, all
    wide      F1 on the AIR chain at heights 1-4 (default route) and F2 on MQ10 and
              mq-random-10-s3 at 2^31 - 1 (forced conventional F4), at 8 and 32 workers
    serial    F3-F5's one-worker rows, forced to conventional F4: Katsura-12, Eco-11, Eco-12,
              Noon-7, MQ10 and mq-random-10-s3 at 2^31 - 1, Katsura-11, Noon-9 and MQ-10 seed 0
              at Goldilocks: z0, off, f3, f4, f5, and f2 on the three MQ rows

    bisect    declared after `poseidon` read (job 44efe129a2be): its `all` arm failed the guard at
              1.022 on / off and 1.033 on / Z0, so the same row and worker count with one arm a
              switch: z0, off, f1, f3, f4, f5, two repetitions. F2 has no arm: its rule admits
              only input whose generators all have degree two (`admits_dense_quadratic`)

The budget is 14,400 s (4.0 h) of child wall over all six, retries included. `serial` was declared
at four repetitions and 2,400 s; it was cut to three and 1,800 s, before it started, to pay for
`bisect` (claimed rows before guards).
"""
import argparse
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STORE = ROOT / 'tools' / 'pinned_store.py'
BUDGET = 14400
BINARIES = {
    'z0': ('7c194615dbc4f5d875fb2a78a1a71ddc3fdb3922',
           '15273c653ba9271fd4b7ece9b631dfbfdee45973d9f70e471308a4885489aa5a'),
    's': ('dc6cdf8892a8ada8ceb8f403dddd7a98cdca1bd0',
          'e252f5efbadf732d6206c0e29b7c3227f347fec58f2b16eadb46883db9fe2b2c'),
}
BUILD = dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)')
SWITCH = {
    'f1': ['--support-term-sort'],
    'f2': ['--dense-quadratic-fewest-fl'],
    'f3': ['--promote-first'],
    'f4': ['--uncounted-forward'],
    'f5': ['--lane31', '--f4-lane64'],
}
FLAGS = dict(SWITCH, z0=[], off=[], all=[flag for flags in SWITCH.values() for flag in flags])

HEAD = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}']
# #2018's command line for the conventional engine (job 59f4a9dd4a55).
F4_ARGV = HEAD + ['--engine', 'f4', '--task', 'gb', '--live-budget-mb', '68720', '--matrix-side', '100000000',
                  '--wall-s', '{wall}']
# M40's guard command line, as M44 I ran it (job 95a5a066c982, `guard-*`).
GUARD_ARGV = HEAD + ['--wall-s', '{wall}', '--engine', 'adaptive']
# M44's wide command line (job 95a5a066c982, `wide-*`; #2145's AIR job).
WIDE_ARGV = HEAD + ['--task', 'gb', '--engine', 'adaptive', '--wall-s', '{wall}', '--live-budget-mb', '68720',
                    '--matrix-side', '100000000', '--conversion-mb', '68720', '--conversion-dimension', '40000',
                    '--memory-ceiling', '{rss_bytes}']

# Input records in the pinned store, by SHA-256. `records.py` generated the rows marked (g) and
# checked each against the earlier frozen record of the same row; the others are earlier jobs'
# copies under the hash those jobs recorded.
NAMED = {  # #2018, job 59f4a9dd4a55
    'm31/katsura-7': '725b0c191c4e8ffacd1ae2045130dcb38c3256c2acb5af80d05ec77f6859c752',
    'm31/katsura-11': 'dd4ec3a342e62edd0993cfa8fc2f1b05f186f8d07eedb1e35d8fe7ff42f7f3e7',
    'm31/cyclic-5': '44ba08f0839fe666927fba77018fc4c1ae20dab8a9bdf3a1b3d9415eba2d891b',
    'm31/cyclic-7': '946d395b920e111b6b84fd3ff4ccac0ce3a6734887b8ca31b1d0e74079d4e910',
}
AIR = {  # M44 package A's records (heights 1-3) and M44 F's (height 4)
    'babybear/poseidon2-air-chain-1': 'eb421da82beeb02b4dad399b06780084c0331201345abb2c8c3bfdbbca48426c',
    'babybear/poseidon2-air-chain-2': '33fcca7ff98087a8a369819591fc8ff3ba0c900242d1b5299cae6448e461972b',
    'babybear/poseidon2-air-chain-3': 'a3a9e55538464dcd2464278b4d0d37d9b33a3e1b42adc095d48b9c9a593f62a4',
    'babybear/poseidon2-air-chain-4': 'ff281b7a3bb714459ae3f04062df6462d8a26b6de00ef750bed889bc8f721011',
}
POSEIDON = {  # M43 A's record, as M44 I read it
    'goldilocks/poseidon2-rf2-rp3-s0': '210b6098c572a437e7887a64a43a1d14bc30edd35e79cc8fa59b10500eff6ea7',
}
MQ = {  # (g)
    'm31/mq-random-10-s1': 'b230d7ef6cac15de42a9b48ccf2cc8db6271f185be93ffd7b226e201f06d3d1b',
    'm31/mq-random-10-s3': 'b8cc4dce1a2a8d9395f2561fd68f156ca3deb5b9e11759932c7788450dfde534',
}
SERIAL = dict(MQ, **{  # (g)
    'm31/katsura-12': '9c9e454cf12fcb03556c3154d010453f25646132a0d937636fa6f5b5c09de40b',
    'm31/eco-11': '05bf7d963cc65f8f2e3cfdf3fe020cfd65b4ab2d4a99a18099c671e4579da145',
    'm31/eco-12': '20ff63c41c1723c00e1dd15122536b71674d6ee160e94326fa880e52cf170a4a',
    'm31/noon-7': '49d707f2e197c5f9e594994a4b2b442db59880875ebd167c04f6a5e0232589b2',
    'goldilocks/katsura-11': '94036a9c81cdf046ff38455a239538861000fc7744c006e411e02187e93510ad',
    'goldilocks/noon-9': '55b5c895ee8c038da844f8168b32cf1b8791886fa22c3e407be7ed24494476f6',
    'goldilocks/mq-random-10-s0': 'd9a32060f34032018042df09210fc9e3e8a693106b78802b8c2e85f5e73d0669',
})
MQ_SERIAL = list(MQ) + ['goldilocks/mq-random-10-s0']
M40_JOB = ROOT / 'research' / '2161-integration' / 'job-95a5a066c982.json'

# job: engine wall s, rss bytes, workers, repetitions, allowance s, [(argv, arms, rows)].
# The attempt cap is the engine wall + 30 s (the harness stops itself 10 s past the wall), with
# 30 s to kill; the aggregate is the allowance plus one cap, which the journal charges ahead
# (#1856). Allowances are 1.15 times the expected process wall, which is: named, #2018's 0.04 h
# for 144 attempts scaled to 504; m40, 392 s an arm a repetition (M44 I, final tree); poseidon,
# 306 s an attempt (M44 I, `wide-final`); wide and serial, development probes of the S binary on
# unreserved CPUs on 2026-12-23 (AIR 3.3, 12, 24 and about 50 s of process wall at heights 1-4,
# most of it reading the record; the serial rows 110 s an arm, 70 s of it Katsura-12).
JOBS = {
    'named': (300, 16 << 30, [1, 8], 9, 800,
              [(F4_ARGV, ['z0', 'off', 'f1', 'f2', 'f3', 'f4', 'f5'], list(NAMED))]),
    'm40': (300, 16 << 30, [1, 8], 3, 4060, [(GUARD_ARGV, ['z0', 'off', 'all'], 'm40')]),
    'poseidon': (1740, 64 << 30, [8], 3, 3170, [(WIDE_ARGV, ['z0', 'off', 'all'], list(POSEIDON))]),
    'wide': (600, 64 << 30, [8, 32], 3, 2100,
             [(WIDE_ARGV, ['air-z0', 'air-off', 'air-f1'], list(AIR)),
              (F4_ARGV, ['mq-z0', 'mq-off', 'mq-f2'], list(MQ))]),
    'bisect': (1740, 64 << 30, [8], 2, 3800,
               [(WIDE_ARGV, ['z0', 'off', 'f1', 'f3', 'f4', 'f5'], list(POSEIDON))]),
    'serial': (300, 16 << 30, [1], 3, 1800,
               [(F4_ARGV, ['z0', 'off', 'f3', 'f4', 'f5'], list(SERIAL)), (F4_ARGV, ['f2'], MQ_SERIAL)]),
}
ORDER = ['named', 'm40', 'poseidon', 'wide', 'bisect', 'serial']


def store_path(digest):
    done = subprocess.run([sys.executable, str(STORE), 'get', digest], capture_output=True, text=True)
    if done.returncode:
        raise SystemExit(f'pinned store: {digest[:12]} rc {done.returncode}: {done.stderr.strip()}')
    return done.stdout.strip()


def row_id(name):
    field, row = name.split('/')
    return f'{row}@{field}'


def m40_rows():
    """M40's 24 guard rows with the hashes M44 I's guard job recorded."""
    manifest = json.loads(M40_JOB.read_text())
    rows = next(a for a in manifest['arms'] if a['name'] == 'guard-final')['instances']
    by_name = {i['name']: i for i in manifest['instances']}
    return {n: by_name[n]['inputs']['record']['sha256'] for n in rows}


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=ORDER)
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    p.add_argument('--repetitions', type=int, help='in place of the declared count (a cut, recorded in the ledger)')
    p.add_argument('--allowance', type=int, help='in place of the declared allowance, with --repetitions')
    a = p.parse_args()
    if a.list or not a.job:
        for name in ORDER:
            wall, _, workers, reps, allowance, groups = JOBS[name]
            print(f'{name}: {reps} repetitions at {workers}, engine wall {wall} s, allowance {allowance} s '
                  f'({allowance / 3600:.2f} h); '
                  + '; '.join(f"{', '.join(arms)} on {rows if isinstance(rows, str) else len(rows)} rows"
                              for _, arms, rows in groups))
        print(f'total allowance {sum(j[4] for j in JOBS.values())} s of {BUDGET} s')
        return
    wall, rss, workers, reps, allowance, groups = JOBS[a.job]
    reps, allowance = a.repetitions or reps, a.allowance or allowance
    digests = dict(NAMED, **AIR, **POSEIDON, **SERIAL)
    if a.job == 'm40':
        digests = m40_rows()
    paths = {which: store_path(digest) for which, (_, digest) in BINARIES.items()}
    arms, used = [], []
    for argv, names, rows in groups:
        rows = list(digests) if rows == 'm40' else rows
        used += [r for r in rows if r not in used]
        for name in names:
            which = 'z0' if name.endswith('z0') else 's'
            commit, digest = BINARIES[which]
            recipe = (f'git archive {commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 '
                      'cargo build --release --locked -j24 --example m34_matrix (research/2161-integration/build.sh)')
            arms.append(dict(name=name, library='zeebra', contract='T-GB', configuration='dispatcher',
                             commit=commit, binary=paths[which], sha256=digest, build=dict(BUILD, recipe=recipe),
                             workers=workers, instances=rows,
                             argv=[str(wall) if w == '{wall}' else w for w in argv] + FLAGS[name.split('-')[-1]]))
    instances = [dict(name=n, params=dict(id=row_id(n)),
                      inputs=dict(record=dict(path=store_path(digests[n]), sha256=digests[n]))) for n in used]
    cap = wall + 30
    limits = dict(wall_seconds=cap, kill_after_seconds=30, rss_bytes=rss, live_bytes=None,
                  output_bytes=1073741824, aggregate_wall_seconds=allowance + cap + 30)
    if rss > 16 << 30:
        limits['memory_max_bytes'] = 73014444032
    run = dict(workers=workers, cpus='8-39', placement='whole-ccd', repetitions=reps, interleave='rotate',
               seeds=[0], retries=0, mode_wait_seconds=1800, limits=limits)
    print(json.dumps(dict(schema='bench-job-manifest-v1', mode=a.mode,
                          context=dict(issue=2274, agent=a.agent, job=f'm45-s-conventional-{a.job}'),
                          arms=arms, instances=instances, run=run), indent=1))


if __name__ == '__main__':
    main()
