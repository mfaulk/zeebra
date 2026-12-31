#!/usr/bin/env python3
"""Prints the cargo flags for every target `cargo test --tests` builds except the library.

Cargo cannot leave the library out of `--tests`, and its test harness is the nightly's largest
compile, in a job of its own (#2386). Exits 2 when the manifest cannot be read or names no target.
"""
import json
import subprocess
import sys

FLAGS = {'bin': '--bin', 'example': '--example', 'test': '--test', 'bench': '--bench'}


def default_features(features):
    """The features `default` turns on, itself included."""
    on, todo = set(), ['default']
    while todo:
        feature = todo.pop()
        if feature in features and feature not in on:
            on.add(feature)
            todo += features[feature]
    return on


def flags(package):
    on = default_features(package['features'])
    out = []
    for target in package['targets']:
        flag = FLAGS.get(target['kind'][0])
        if flag and target['test'] and set(target.get('required-features', [])) <= on:
            out += [flag, target['name']]
    return out


def main():
    try:
        metadata = json.loads(subprocess.check_output(
            ['cargo', 'metadata', '--no-deps', '--format-version=1']))
        out = flags(next(p for p in metadata['packages'] if p['name'] == 'zeebra'))
    except (OSError, subprocess.CalledProcessError, ValueError, KeyError, StopIteration) as error:
        print(f'ci-other-targets: cannot read the manifest: {error!r}', file=sys.stderr)
        return 2
    if not out:
        print('ci-other-targets: no test target besides the library', file=sys.stderr)
        return 2
    print(' '.join(out))
    return 0


if __name__ == '__main__':
    sys.exit(main())
