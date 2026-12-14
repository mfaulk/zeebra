#!/usr/bin/env python3
"""The job of M43 package C's bench-host read (#1909), as declared before any attempt.

    plan.py JOB --agent ID --zeebra M34_MATRIX --runner COMPARAND_ARM --grobx GROBX_DRIVER \
        --commit SHA --work DIR [--mode publication|dev] > job.json
    plan.py --list

The Zeebra arms are `research/1805-r-adoption/adoption_manifest.py` over package A's AIR chain
job: its two rows, records, limits and command line, with two arms of one binary at its defaults
(`stages` adds `--stages`; `wall` is the unstaged call). The `grobx` arm is `comparand_arm` under
the same tier, keeping each attempt's directory so that the engine's own clock can be read.
"""
import argparse
import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_manifest as campaign  # noqa: E402

MANIFEST = HERE.parent / '1805-r-adoption' / 'adoption_manifest.py'
AIR = pathlib.Path('/buildcache/bench-jobs/b7110f065937')
ROWS = ['babybear/poseidon2-air-chain-1', 'babybear/poseidon2-air-chain-2']
TIER = 'discovery'
GROBX_PIN = ('grobx 0.202.1 (0ac297af): tools/external/grobx-driver at 28f72318 (the adapter of #1855, '
             'unchanged on main since), cargo build --release --locked')

# job: (workers, repetitions, budget seconds, solver wall seconds)
JOBS = {
    'c-air': ('1,8,32', 3, 2400, 300),
    # Entered only if `c-air` is cut by its cap: the two counts the task names, nothing else.
    'c-air-w1-w32': ('1,32', 3, 1800, 300),
}
EXTRA = dict(stages='--stages', wall='')


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job', nargs='?', choices=sorted(JOBS))
    p.add_argument('--list', action='store_true')
    p.add_argument('--agent')
    p.add_argument('--zeebra', type=pathlib.Path)
    p.add_argument('--runner', type=pathlib.Path)
    p.add_argument('--grobx', type=pathlib.Path)
    p.add_argument('--commit')
    p.add_argument('--work', type=pathlib.Path)
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    a = p.parse_args()
    if a.list or not a.job:
        for name, (workers, repetitions, budget, wall) in JOBS.items():
            print(f"{name}: workers {workers}, {repetitions} repetitions, budget {budget} s, wall {wall} s, "
                  f"arms stages, wall, grobx; rows {', '.join(ROWS)}")
        return
    workers, repetitions, budget, wall = JOBS[a.job]
    argv = [sys.executable, str(MANIFEST), '--issue', '1909', '--label', a.job, '--agent', a.agent,
            '--job-prefix', 'm43-c', '--budget-s', str(budget), '--repetitions', str(repetitions),
            '--workers', workers, '--mode', a.mode, '--cpus', '8-39', '--base', str(AIR),
            '--wall-s', str(wall)]
    for row in ROWS:
        argv += ['--row', row]
    for name in ('stages', 'wall'):
        argv += ['--arm', '|'.join([name, str(a.zeebra), a.commit, '', EXTRA[name]])]
    job = json.loads(subprocess.run(argv, check=True, capture_output=True, text=True).stdout)
    flags = campaign.comparand_flags(json.loads(campaign.MANIFEST.read_text()), TIER, 'grobx')
    flags[flags.index('--wall-s') + 1] = str(wall)
    driver = str(a.grobx.resolve())
    job['arms'].append(dict(
        name='grobx', commit=a.commit, binary=str(a.runner), sha256=sha(a.runner), library='grobx',
        contract='T-GB', configuration=TIER,
        build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                   recipe=f'git archive {a.commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 '
                          'cargo build --release --locked --example comparand_arm',
                   comparand=f'{GROBX_PIN}; {driver}, sha256 {sha(driver)}'),
        argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}'] + flags + [
            '--binary', driver, '--work-dir', f'{a.work}/comparand/{a.job}/{{instance}}-{{workers}}-{{rep}}']))
    print(json.dumps(job, indent=1))


if __name__ == '__main__':
    main()
