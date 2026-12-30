#!/usr/bin/env python3
"""#2522's A/B: AIR chain heights 1-4 and the narrow guards at 8 workers, main against the candidate, Z0 on the chain."""
import argparse
import json

STORE = '/buildcache/bench-jobs/pinned/sha256/'
RECORDS = {
    'babybear/poseidon2-air-chain-1': ('poseidon2-air-chain-1@babybear',
        'eb421da82beeb02b4dad399b06780084c0331201345abb2c8c3bfdbbca48426c/babybear__poseidon2-air-chain-1.record.json'),
    'babybear/poseidon2-air-chain-2': ('poseidon2-air-chain-2@babybear',
        '33fcca7ff98087a8a369819591fc8ff3ba0c900242d1b5299cae6448e461972b/babybear__poseidon2-air-chain-2.record.json'),
    'babybear/poseidon2-air-chain-3': ('poseidon2-air-chain-3@babybear',
        'a3a9e55538464dcd2464278b4d0d37d9b33a3e1b42adc095d48b9c9a593f62a4/babybear__poseidon2-air-chain-3.record.record.json'),
    'babybear/poseidon2-air-chain-4': ('poseidon2-air-chain-4@babybear',
        'ff281b7a3bb714459ae3f04062df6462d8a26b6de00ef750bed889bc8f721011/babybear__poseidon2-air-chain-4.record.record.json'),
    'm31/katsura-7': ('katsura-7@m31',
        '725b0c191c4e8ffacd1ae2045130dcb38c3256c2acb5af80d05ec77f6859c752/m31__katsura-7.record.json'),
    'm31/cyclic-5': ('cyclic-5@m31',
        '44ba08f0839fe666927fba77018fc4c1ae20dab8a9bdf3a1b3d9415eba2d891b/m31__cyclic-5.record.json'),
    'm31/cyclic-7': ('cyclic-7@m31',
        '946d395b920e111b6b84fd3ff4ccac0ce3a6734887b8ca31b1d0e74079d4e910/m31__cyclic-7.record.json'),
    'babybear/katsura-12': ('katsura-12@babybear',
        '570c82259c45783e81f8f6166bbaf49f3ca95be9b8dca0b294416eb8c3f9bed3/babybear__katsura-12.record.record.json'),
    'm31/mq-dense-20-s20': ('mq-dense-20-s20@m31',
        '058e144f15d17dec133718a11c51888c6cea7faa088371bc4e3be530425a04fb/m31__mq-dense-20-s20.record.json'),
}
CHAIN = [name for name in RECORDS if 'air-chain' in name]
ARGV = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--task', 'gb',
        '--engine', 'adaptive', '--wall-s', '300', '--memory-ceiling', '{rss_bytes}']
RECIPE = 'git archive {0} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked --example m34_matrix'
Z0 = ('8c8b6836', 'a4b53f905b4ed8bc9d53fcca1ea6c62343de1758d41ba101945d6bb67dcae387')


def arm(name, commit, sha, instances):
    return dict(name=name, commit=commit, binary=f'{STORE}{sha}/m34_matrix', sha256=sha, library='zeebra',
                contract='T-GB', configuration='dispatcher', argv=ARGV, instances=instances,
                build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)', recipe=RECIPE.format(commit)))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--main', nargs=2, metavar=('COMMIT', 'SHA'), required=True)
    p.add_argument('--candidate', nargs=2, metavar=('COMMIT', 'SHA'), required=True)
    p.add_argument('--agent', required=True)
    p.add_argument('--name', default='sparse-terms', help="the candidate arm's name")
    p.add_argument('--no-z0', action='store_true', help='leave out the Z0 arm')
    p.add_argument('--repetitions', type=int, default=9)
    a = p.parse_args()
    arms = [arm('main', *a.main, list(RECORDS)), arm(a.name, *a.candidate, list(RECORDS))]
    if not a.no_z0:
        arms.append(arm('z0', *Z0, CHAIN))
    instances = [dict(name=n, params=dict(id=i), inputs=dict(record=dict(path=STORE + path, sha256=path.split('/')[0])))
                 for n, (i, path) in RECORDS.items()]
    limits = dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=68719476736, live_bytes=None,
                  output_bytes=1073741824, aggregate_wall_seconds=7200)
    print(json.dumps(dict(schema='bench-job-manifest-v1', mode='dev',
                          context=dict(issue=2522, agent=a.agent, job='m48-w-sparse-basis-terms-ab'),
                          arms=arms, instances=instances,
                          run=dict(workers=[8], cpus='8-23', interleave='rotate', repetitions=a.repetitions,
                                   seeds=[0], retries=0, mode_wait_seconds=3600, limits=limits)), indent=1))


if __name__ == '__main__':
    main()
