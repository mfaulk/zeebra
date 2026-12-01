#!/usr/bin/env python3
"""Build M36's `grobx-gated` driver (#1332): grobx 0.155.1 with its random tests closed.

    provision.py --source TREE --target DIR [--test]

TREE is a clean grobx tree at the M33 pin: cargo's own checkout of it, or `git archive` of the
pin extracted. It is checked against the pinned tree digest and copied; it is never edited.
DIR must be new and must not be under $HOME or this repository (CLAUDE.md, the btrfs rule).
Prints the binary's path and the identity whose `digest` is the arm's patch digest.
"""
import argparse
import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
DRIVER = HERE.parents[1]
REPO = HERE.parents[4]
sys.path.insert(0, str(HERE))
import overlay  # noqa: E402

RECIPES = ['overlay.py', 'gates.rs', 'driver-tests.rs', 'provision.py']


def retarget(driver):
    """Point the driver copy's two grobx git dependencies at the private source."""
    dependency = '{ git = "https://github.com/code1-de/grobx", rev = "' + overlay.PIN + '" }'
    cargo = driver / 'Cargo.toml'
    text = cargo.read_text()
    if text.count(dependency) != 2:
        raise ValueError(f'driver grobx dependencies are not both at {overlay.PIN[:8]}')
    cargo.write_text(text.replace(dependency, '{ path = "../source" }', 1)
                     .replace(dependency, '{ path = "../source/checker" }', 1))
    build = driver / 'build.rs'
    text = overlay.replace(build.read_text(), '        "build.rs",\n',
                           '        "build.rs",\n        "research-identity.json",\n')
    build.write_text(text)


def identity(changed, tree):
    out = {'upstream_revision': overlay.PIN, 'upstream_tree_sha256': tree, 'configuration': 'modified',
           'issue': 1332, 'modified_upstream_files': changed,
           'recipe': {name: hashlib.sha256((HERE / name).read_bytes()).hexdigest() for name in RECIPES}}
    out['digest'] = hashlib.sha256(json.dumps(out, sort_keys=True).encode()).hexdigest()
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--source', type=Path, required=True)
    p.add_argument('--target', type=Path, required=True)
    p.add_argument('--test', action='store_true', help="run the gate's and the driver's tests")
    p.add_argument('--jobs', type=int, default=8)
    p.add_argument('--profile', choices=('release', 'release-fat'), default='release',
                   help="the driver's own `release` (thin LTO, 16 units; #1459), or fat LTO at one "
                        'unit as M36 was built. Build it as the Zeebra arm beside it is built')
    a = p.parse_args()
    target = a.target.resolve()
    for forbidden in (Path.home().resolve(), REPO.resolve()):
        if target == forbidden or forbidden in target.parents:
            p.error(f'--target must not be under {forbidden}')
    if target.exists() and any(target.iterdir()):
        p.error('--target must be new or empty')
    tree = overlay.tree_digest(a.source)
    if tree != overlay.TREE:
        p.error(f'{a.source} is not the clean grobx {overlay.PIN[:8]} tree ({tree})')
    source, driver = target / 'source', target / 'driver'
    shutil.copytree(a.source, source, ignore=shutil.ignore_patterns('.git', '.cargo-ok'))
    shutil.copytree(DRIVER, driver, ignore=shutil.ignore_patterns('research', 'target'))
    retarget(driver)
    changed = overlay.apply(source, driver)
    ident = identity(changed, tree)
    (driver / 'research-identity.json').write_text(json.dumps(ident, sort_keys=True, indent=2) + '\n')
    (target / 'tmp').mkdir()
    env = dict(os.environ, CARGO_TARGET_DIR=str(target / 'build'), TMPDIR=str(target / 'tmp'), RUSTC_WRAPPER='')
    if a.profile == 'release-fat':
        env.update(CARGO_PROFILE_RELEASE_LTO='fat', CARGO_PROFILE_RELEASE_CODEGEN_UNITS='1')
    if platform.machine() in ('x86_64', 'AMD64'):
        env['RUSTFLAGS'] = '-C target-cpu=x86-64-v3'  # as the normal driver (grobx-pin.sh)
    run = lambda *argv, cwd=driver: subprocess.run(argv, cwd=cwd, env=env, check=True)  # noqa: E731
    run('cargo', 'build', '--release', '--offline', f'-j{a.jobs}')
    if a.test:
        run('cargo', 'test', '--release', '--offline', f'-j{a.jobs}')
        # Upstream's workspace has members (the Python binding) the driver never resolves, so this
        # step may fetch their registry metadata, locked, as #713's provisioner does.
        run('cargo', 'test', '--release', '--locked', '--manifest-path', str(source / 'Cargo.toml'),
            '-p', 'grobx', '--lib', 'research_gates::tests')
    binary = target / 'build/release/grobx-driver'
    print(json.dumps({'binary': str(binary), 'sha256': hashlib.sha256(binary.read_bytes()).hexdigest(),
                      'profile': a.profile, 'identity': ident}, indent=2))


if __name__ == '__main__':
    main()
