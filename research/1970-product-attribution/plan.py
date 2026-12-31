#!/usr/bin/env python3
"""M48 P, the attribution (#1970): both jobs, declared before any attempt.

    plan.py JOB --agent ID [--mode publication|dev] [--repetitions N] > jobs/JOB.json
    plan.py inputs           # after `clock`: pin msolve's input files from its kept work dirs
    plan.py --list

Zeebra is Z0, the `m34_matrix` of tag `v0.12.0` (`8c8b6836`) from the pinned store, under the
panel's command line (`research/2279-panel/plan.py`, `discovery` tier) with no flag: the route
that ships. msolve 0.12.0 is the provisioned binary through the panel's `comparand_arm` with
`--signature-f4 0`. The rows are the panel's bytes (`research/2279-panel/inputs.json`).

`clock` reads each row at 1, 8 and 32 workers, three pairs: Z0 plain (the call), Z0 `--stages`
(the split), msolve's F4 (its own TIMINGS block), and at 8 workers the forced signature engine
with `--coprime-stop` (planted rows) or without (bilinear) for its product counters.
`profile` is one `perf record -e cycles:u` a cell for Z0 plain and for msolve's F4 on the input
file `clock`'s msolve arm wrote: flat samples, no stacks (`perf_event_paranoid` 2), one profile at
a time because the job runs its attempts in turn.
"""
import argparse
import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_manifest as campaign  # noqa: E402
import pinned_store  # noqa: E402

WORK = pathlib.Path('/buildcache/bench-jobs/work-1970')
TIER = 'discovery'
GRACE = 300
BUDGET = 14400  # 4.0 P620 child-wall hours, #1970's share of P's 12

Z0 = ('8c8b6836a0e582c626f75b365193806cadbd0fe6',
      'a4b53f905b4ed8bc9d53fcca1ea6c62343de1758d41ba101945d6bb67dcae387')
Z0_RECIPE = ('git archive 8c8b6836a0e582c626f75b365193806cadbd0fe6 | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 '
             'cargo build --release --locked -j24 --example m34_matrix (Z0 of M48, #2624; '
             'research/2456-baseline/build.sh\'s recipe)')
RUNNER = ('559a2b7f', '7256d4c4906055824364d4cd5987488433485637f9b890172226d88706cc548e')
MSOLVE = str(pathlib.Path.home() / '.local/opt/zeebra-ext/msolve-0.12.0/bin/msolve')
MSOLVE_SHA = 'dd49faeb99588d4b03dfc0a8225560da10780a746e4f8eb275ce9bce1e33242f'
MSOLVE_PIN = 'msolve 0.12.0 (ee8e27aa), provisioned (#2256)'
PERF = '/usr/bin/perf'

M31, GF31, BB = 'm31/mq-dense-20-s20', 'gf31/mq-dense-20-s20', 'babybear/bilinear-4x12-s1'
ROWS = [M31, GF31, BB]
PLANTED = [M31, GF31]
PANEL = json.loads((ROOT / 'research/2279-panel/inputs.json').read_text())
INPUTS = HERE / 'inputs.json'  # msolve's input files, written by `plan.py inputs`
BUILD = dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)')

# job: repetitions, workers, estimate (child wall s), arms. Estimates: M46 F's cells
# (m46-f-msolve-f4-products.md §3, §4), the stop's 2.92x on the planted rows.
JOBS = {
    'clock': (3, [1, 8, 32], 2400, ['z0', 'z0-stages', 'msolve-f4', 'count-stop', 'count-sig']),
    'profile': (1, [1, 8, 32], 900, ['prof-z0', 'prof-msolve-f4']),
}


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def stored(digest, what):
    path = pinned_store.lookup(digest)
    if path is None:
        raise SystemExit(f'{what}: the pinned store does not hold {digest}')
    return str(path)


def zeebra_argv(engine='adaptive'):
    m = json.loads(campaign.MANIFEST.read_text())
    flags = campaign.flags(m, TIER, 'adaptive')
    flags[flags.index('--engine') + 1] = engine
    return (['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--task', 'gb'] + flags
            + ['--memory-ceiling', '{rss_bytes}'])


def z0_arm(name, extra, rows, workers, engine='adaptive'):
    commit, digest = Z0
    return dict(name=name, commit=commit, binary=stored(digest, 'Z0'), sha256=digest, library='zeebra',
                configuration='dispatcher' if engine == 'adaptive' else 'forced-signature',
                contract='T-GB', build=dict(BUILD, recipe=Z0_RECIPE), instances=rows, workers=workers,
                argv=zeebra_argv(engine) + extra)


def msolve_arm():
    m = json.loads(campaign.MANIFEST.read_text())
    if sha(MSOLVE) != MSOLVE_SHA:
        raise SystemExit(f'{MSOLVE} is not the pinned msolve 0.12.0')
    grace, _ = campaign.comparand_grace(m, TIER, GRACE)
    return dict(
        name='msolve-f4', commit=RUNNER[0], binary=stored(RUNNER[1], 'comparand_arm'), sha256=RUNNER[1],
        contract='T-GB', library='msolve', library_version='0.12.0', configuration='no-signature-f4',
        build=dict(BUILD, recipe=f'git archive {RUNNER[0]} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build '
                                 '--release --locked --example comparand_arm',
                   comparand=f'{MSOLVE_PIN} at {MSOLVE}, sha256 {MSOLVE_SHA}'),
        pinned={'msolve-f4': dict(path=MSOLVE, sha256=MSOLVE_SHA)}, instances=ROWS,
        argv=(['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}']
              + campaign.comparand_flags(m, TIER, 'msolve-f4', grace)
              + ['--binary', '{pinned[msolve-f4]}', '--work-dir', f'{WORK}/kept/clock/msolve-f4/{{slug}}-{{workers}}-{{rep}}']))


def perf_arm(name, solver, rows):
    """`perf record` around one solver: flat user-mode cycle samples, no stacks."""
    perf_sha = sha(PERF)
    version = subprocess.run([PERF, '--version'], capture_output=True, text=True).stdout.strip()
    record = ['record', '-q', '-e', 'cycles:u', '-F', '1999', '-o',
              f'{WORK}/profile/{name}/{{slug}}-{{workers}}.perf.data', '--']
    if solver == 'z0':
        commit, digest = Z0
        pinned = {'z0': dict(path=stored(digest, 'Z0'), sha256=digest)}
        argv = record + ['{pinned[z0]}'] + zeebra_argv()
    else:
        commit = RUNNER[0]
        pinned = {'msolve': dict(path=MSOLVE, sha256=MSOLVE_SHA)}
        argv = record + ['{pinned[msolve]}', '-f', '{inputs[ms]}', '-o',
                         f'{WORK}/profile/{name}/{{slug}}-{{workers}}.out.ms', '-v', '1', '-t', '{workers}',
                         '-g', '2', '--signature-f4', '0']
    return dict(name=name, commit=commit, binary=PERF, sha256=perf_sha, configuration='perf-record',
                build=dict(BUILD, recipe=f'the host perf ({version}); the solver is pinned: '
                                         + (Z0_RECIPE if solver == 'z0' else MSOLVE_PIN),
                           comparand=f'{version} at {PERF}, sha256 {perf_sha}, around '
                                     + ('Z0 m34_matrix' if solver == 'z0' else MSOLVE_PIN)),
                pinned=pinned, instances=rows, argv=argv)


def instance(row, with_ms):
    p = PANEL[row]
    files = dict(record=dict(path=p['path'], sha256=p['sha256']))
    if with_ms:
        ms = json.loads(INPUTS.read_text())[row]
        files['ms'] = dict(path=ms['path'], sha256=ms['sha256'])
    return dict(name=row, params=dict(id=p['id'], slug=row.replace('/', '__')), inputs=files)


def manifest(name, agent, mode, reps=None):
    declared, workers, estimate, arm_names = JOBS[name]
    builders = {
        'z0': lambda: z0_arm('z0', [], ROWS, workers),
        'z0-stages': lambda: z0_arm('z0-stages', ['--stages'], ROWS, workers),
        'msolve-f4': msolve_arm,
        'count-stop': lambda: z0_arm('count-stop', ['--coprime-stop', '--stages'], PLANTED, [8], 'sig'),
        'count-sig': lambda: z0_arm('count-sig', ['--stages'], [BB], [8], 'sig'),
        'prof-z0': lambda: perf_arm('prof-z0', 'z0', ROWS),
        'prof-msolve-f4': lambda: perf_arm('prof-msolve-f4', 'msolve', ROWS),
    }
    arms = [builders[a]() for a in arm_names]
    m = json.loads(campaign.MANIFEST.read_text())
    cap = campaign.comparand_grace(m, TIER, GRACE)[1]
    limits = dict(campaign.job_limits(m, TIER), wall_seconds=cap, kill_after_seconds=60, live_bytes=None,
                  output_bytes=1 << 30, aggregate_wall_seconds=estimate + cap + 60)
    run = dict(workers=workers, cpus='8-39', placement='whole-ccd', repetitions=reps or declared,
               interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=3600, limits=limits)
    return dict(schema='bench-job-manifest-v1', mode=mode,
                context=dict(issue=1970, agent=agent, job=f'm48-p-attribution-{name}'),
                arms=arms, instances=[instance(r, name == 'profile') for r in ROWS], run=run)


def make_inputs():
    """Pin the `in.ms` each row's msolve arm wrote at 1 worker, repetition 0, in `clock`."""
    out = {}
    for row in ROWS:
        src = WORK / 'kept/clock/msolve-f4' / f"{row.replace('/', '__')}-1-0" / 'in.ms'
        digest = sha(src)
        pinned_store.main(['put', str(src), '--sha256', digest,
                           '--note', f'M48 P #1970 msolve input for {row}, written by comparand_arm in job clock'])
        out[row] = dict(path=stored(digest, row), sha256=digest)
    INPUTS.write_text(json.dumps(out, indent=1, sort_keys=True) + '\n')


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=sorted(JOBS) + ['inputs'])
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    p.add_argument('--repetitions', type=int)
    a = p.parse_args()
    if a.list or not a.job:
        for n, (reps, workers, est, arms) in JOBS.items():
            print(f'{n}: {reps} repetitions at {workers}, estimate {est} s; arms {", ".join(arms)}')
        print(f'declared: {sum(j[2] for j in JOBS.values())} s of {BUDGET} s')
        return
    if a.job == 'inputs':
        make_inputs()
        return
    for d in ('prof-z0', 'prof-msolve-f4'):
        (WORK / 'profile' / d).mkdir(parents=True, exist_ok=True)
    print(json.dumps(manifest(a.job, a.agent, a.mode, a.repetitions), indent=1))


if __name__ == '__main__':
    main()
