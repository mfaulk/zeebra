#!/usr/bin/env python3
"""#2629's split job: heights 1 and 2 at 1 and 8 workers, Zeebra plain and staged beside msolve as it ships."""
import argparse
import json

STORE = '/buildcache/bench-jobs/pinned/sha256/'
RECORDS = {
    'babybear/poseidon2-air-chain-1': ('poseidon2-air-chain-1@babybear',
        'eb421da82beeb02b4dad399b06780084c0331201345abb2c8c3bfdbbca48426c/babybear__poseidon2-air-chain-1.record.json'),
    'babybear/poseidon2-air-chain-2': ('poseidon2-air-chain-2@babybear',
        '33fcca7ff98087a8a369819591fc8ff3ba0c900242d1b5299cae6448e461972b/babybear__poseidon2-air-chain-2.record.json'),
}
ZEEBRA_ARGV = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--task', 'gb',
               '--engine', 'adaptive', '--wall-s', '300', '--memory-ceiling', '{rss_bytes}']
COMPARAND = '7256d4c4906055824364d4cd5987488433485637f9b890172226d88706cc548e'
MSOLVE = ('/home/mfaulk/.local/opt/zeebra-ext/msolve-0.12.0/bin/msolve',
          'dd49faeb99588d4b03dfc0a8225560da10780a746e4f8eb275ce9bce1e33242f')
RECIPE = 'git archive {0} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked --example m34_matrix'


def zeebra(name, commit, sha, extra=()):
    return dict(name=name, commit=commit, binary=f'{STORE}{sha}/m34_matrix', sha256=sha, library='zeebra',
                contract='T-GB', configuration='dispatcher', argv=ZEEBRA_ARGV + list(extra),
                build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)', recipe=RECIPE.format(commit)))


def msolve(work):
    return dict(name='msolve', commit='559a2b7f', binary=f'{STORE}{COMPARAND}/comparand_arm', sha256=COMPARAND,
                contract='T-GB', library='msolve', library_version='0.12.0', configuration='default',
                build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                           recipe='git archive 559a2b7f | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked --example comparand_arm',
                           comparand=f'msolve 0.12.0 (ee8e27aa) at {MSOLVE[0]}, sha256 {MSOLVE[1]}'),
                pinned=dict(msolve=dict(path=MSOLVE[0], sha256=MSOLVE[1])),
                argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--arm', 'msolve',
                      '--tier', 'discovery', '--wall-s', '300', '--output-grace-s', '60', '--rss-bytes', '68719476736',
                      '--binary', '{pinned[msolve]}', '--work-dir', work + '/{instance}-{workers}-{rep}'])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--commit', required=True)
    p.add_argument('--sha', required=True, help="m34_matrix's SHA-256, in the pinned store")
    p.add_argument('--agent', required=True)
    p.add_argument('--repetitions', type=int, default=9)
    p.add_argument('--work', default='/buildcache/bench-jobs/work-2629/kept/msolve')
    a = p.parse_args()
    arms = [zeebra('plain', a.commit, a.sha), zeebra('staged', a.commit, a.sha, ['--stages']), msolve(a.work)]
    instances = [dict(name=n, params=dict(id=i), inputs=dict(record=dict(path=STORE + path, sha256=path.split('/')[0])))
                 for n, (i, path) in RECORDS.items()]
    limits = dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=68719476736, live_bytes=None,
                  output_bytes=1073741824, aggregate_wall_seconds=3600)
    print(json.dumps(dict(schema='bench-job-manifest-v1', mode='dev',
                          context=dict(issue=2629, agent=a.agent, job='m48-w-air-small-split'),
                          arms=arms, instances=instances,
                          run=dict(workers=[1, 8], cpus='8-23', interleave='rotate', repetitions=a.repetitions,
                                   seeds=[0], retries=0, mode_wait_seconds=3600, limits=limits)), indent=1))


if __name__ == '__main__':
    main()
