#!/usr/bin/env python3
"""The P620 job that reads eight-row band claims against four (#2250), as declared before any attempt.

    plan.py --agent ID [--mode publication|dev] > job.json

Two arms from one build, interleaved by `bench-job`'s rotation: `zeebra-w4` and `zeebra-w8` are ONE
`m34_matrix` built by `build.sh` and differ only in `--band-width 4` / `--band-width 8`. Both run
`--ranked-cascade`. The rows are #2137's bilinear 8x8 records at BabyBear and Goldilocks, copied
with their hashes; the runner's command line is #2137's 8x8 `zeebra-on` arm (job `0484d60c164e`),
changed only in the binary, the wall cap and the band width. Goldilocks has no 31-bit lane, so it
never bands: its pair is a null control and should read 1.00.
"""
import argparse
import hashlib
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
BUILD = HERE / 'build.json'  # written by build.sh
TEMPLATE = HERE.parent / '2137-ranked-cascade-stage' / 'jobs' / '8x8-0484d60c164e.json'
INPUTS = pathlib.Path('/buildcache/cargo-target/zeebra-2250/inputs')
ROWS = {
    'babybear/bilinear-8x8-s1': ('bilinear-8x8-s1@babybear',
                                 'ee00d7f2cfbffbf70d7007301ba088dc48902c341a748db96f9ab5761412bc91'),
    'goldilocks/bilinear-8x8-s1': ('bilinear-8x8-s1@goldilocks',
                                   'b678a9c61b929bd42e70833d9b52f24ae790cd4e0491d07a8f75df224114aff6'),
}
# #2137's 8x8 on arm: 822 s at BabyBear and 2,677 s at Goldilocks, one attempt each. Two arms, one
# repetition: 2 x (822 + 2,677) = 6,998 s, plus mode waits and start-up, about 7,600 s.
ESTIMATE, CAP = 7600, 5400
WIDTHS = {'zeebra-w4': '4', 'zeebra-w8': '8'}


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('--agent', required=True)
    p.add_argument('--mode', choices=('dev', 'publication'), default='publication')
    a = p.parse_args()
    build = json.loads(BUILD.read_text())
    if sha(build['binary']) != build['sha256']:
        raise SystemExit(f"{build['binary']}: SHA-256 is not the recorded build")
    template = json.loads(TEMPLATE.read_text())
    on = next(arm for arm in template['arms'] if arm['name'] == 'zeebra-on')
    argv = list(on['argv'])
    argv[argv.index('--wall-s') + 1] = str(CAP - 60)
    assert argv[-1] == '--ranked-cascade' and '--stages' in argv, argv
    instances = []
    for name, (ident, digest) in ROWS.items():
        path = INPUTS / name.replace('/', '__') / 'record.json'
        if sha(path) != digest:
            raise SystemExit(f'{path}: SHA-256 is not #2137\'s record')
        instances.append(dict(name=name, params=dict(id=ident),
                              inputs=dict(record=dict(path=str(path), sha256=digest))))
    recipe = (f"git archive {build['commit']} | tar -x; RUSTC_WRAPPER=\"\" CARGO_INCREMENTAL=0 "
              "cargo build --release --locked -j24 --example m34_matrix (build.sh)")
    arms = []
    for name, width in WIDTHS.items():
        arm = dict(on, name=name, workers=[32], argv=argv + ['--band-width', width],
                   binary=build['binary'], sha256=build['sha256'], commit=build['commit'],
                   build=dict(on['build'], recipe=recipe))
        arm.pop('instances', None)
        arms.append(arm)
    limits = dict(template['run']['limits'], wall_seconds=CAP, aggregate_wall_seconds=ESTIMATE + CAP)
    run = dict(template['run'], workers=[32], cpus='8-39', placement='whole-ccd', repetitions=1,
               interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=600, limits=limits)
    print(json.dumps(dict(schema='bench-job-manifest-v1', mode=a.mode,
                          context=dict(issue=2250, agent=a.agent, job='m44-band-width-8x8'),
                          arms=arms, instances=instances, run=run), indent=1))


if __name__ == '__main__':
    main()
