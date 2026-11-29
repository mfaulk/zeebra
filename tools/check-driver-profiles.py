#!/usr/bin/env python3
"""Fail when a comparand driver's build profile has drifted from the root crate's (#1173).

    tools/check-driver-profiles.py [--root DIR]

The drivers under tools/external/*/Cargo.toml are built outside Zeebra's workspace, so each restates
`[profile.release]` and `[profile.release-fat]`; a head-to-head is only a comparison of algorithms
while both sides are built alike (#385, #352). Profiles are compared as cargo resolves them —
built-in release defaults, then `inherits`, then the table — so a restated default is not drift.

Exit 0: every driver matches. 1: drift, one line per differing setting on stderr. 2: the check
could not run (no manifest, no driver, or the root lacks a profile), which is not a pass.
"""
import argparse
import sys
import tomllib
from pathlib import Path

PROFILES = ('release', 'release-fat')
# Cargo's built-in `release`, for the settings that change generated code.
RELEASE_DEFAULTS = {'opt-level': 3, 'lto': False, 'codegen-units': 16, 'panic': 'unwind',
                    'debug-assertions': False, 'overflow-checks': False}


def resolve(profiles, name):
    """The settings of `name` as cargo resolves them, or None when the manifest has no such table."""
    if name not in profiles:
        return None
    chain = [name]
    while chain[-1] != 'release':
        parent = profiles.get(chain[-1], {}).get('inherits')
        if parent is None or parent in chain:
            raise ValueError(f'[profile.{chain[-1]}] does not inherit from release')
        chain.append(parent)
    settings = dict(RELEASE_DEFAULTS)
    for table in reversed(chain):
        settings.update({k: v for k, v in profiles.get(table, {}).items() if k in RELEASE_DEFAULTS})
    if settings['lto'] is True:
        settings['lto'] = 'fat'
    return settings


def load(manifest):
    with open(manifest, 'rb') as f:
        return tomllib.load(f).get('profile', {})


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parent.parent)
    root = parser.parse_args().root
    try:
        wanted = {name: resolve(load(root / 'Cargo.toml'), name) for name in PROFILES}
        missing = [name for name, settings in wanted.items() if settings is None]
        if missing:
            raise ValueError(f'{root / "Cargo.toml"} has no [profile.{missing[0]}]')
        drivers = sorted((root / 'tools' / 'external').glob('*/Cargo.toml'))
        if not drivers:
            raise ValueError(f'no driver manifest under {root / "tools" / "external"}')
        found = {manifest: load(manifest) for manifest in drivers}
    except (OSError, ValueError) as error:
        print(f'check-driver-profiles: cannot check: {error}', file=sys.stderr)
        return 2

    drift = []
    for manifest, profiles in found.items():
        label = manifest.relative_to(root)
        for name in PROFILES:
            try:
                got = resolve(profiles, name)
            except ValueError as error:
                drift.append(f'{label}: {error}')
                continue
            if got is None:
                drift.append(f'{label}: no [profile.{name}]')
                continue
            drift += [f'{label}: [profile.{name}] {key} is {got[key]!r}, the root crate has {want!r}'
                      for key, want in wanted[name].items() if got[key] != want]
    if drift:
        print('\n'.join(drift), file=sys.stderr)
        print('check-driver-profiles: restate the root Cargo.toml profiles in each driver; a comparand '
              'built under another profile is not a matched build (#385)', file=sys.stderr)
        return 1
    for manifest in found:
        print(f'ok: {manifest.relative_to(root)} matches [profile.release] and [profile.release-fat]')
    return 0


if __name__ == '__main__':
    sys.exit(main())
