"""Verify local ZBSIG001 matrices and replay both kernel settings."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import tempfile


def fingerprint(path):
    # The only variable field is the final Duration (bincode u64 seconds + u32 nanos).
    remaining = path.stat().st_size - 12
    h = hashlib.sha256()
    with path.open('rb') as f:
        if f.read(8) != b'ZBSIG001' or remaining < 8:
            raise ValueError('not a version 1 signature capture')
        f.seek(0)
        while remaining:
            buf = f.read(min(remaining, 1024 * 1024))
            if not buf:
                raise ValueError('truncated matrix')
            h.update(buf)
            remaining -= len(buf)
    return h.hexdigest()


def run(command):
    out = subprocess.run(command, check=True, capture_output=True, text=True).stdout
    print(out, end='', flush=True)
    return out.splitlines()


def outcome(lines, label):
    # The driver prints `<label> rows=.. pivots=.. pivot_sha256=.. output_sha256=..`.
    found = [line.split(' ', 1)[1] for line in lines if line.startswith(label + ' ')]
    if len(found) != 1:
        raise ValueError(f'expected one {label} line')
    return found[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('driver', type=Path)
    parser.add_argument('--case', action='append', help='restrict to a case from pins.txt')
    args = parser.parse_args()
    pins = [line.split() for line in Path(__file__).with_name('pins.txt').read_text().splitlines()]
    if set(args.case or []) - {name for name, _, _ in pins}:
        parser.error('unknown case')
    for name, batch, expected in pins:
        if args.case and name not in args.case:
            continue
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'matrix.zbsig'
            driver = args.driver.resolve()
            print(name, batch, flush=True)
            captured = outcome(run([driver, 'dump', name, path, batch]), 'captured')
            actual = fingerprint(path)
            if actual != expected:
                raise ValueError(f'{name} batch {batch}: SHA-256 {actual}, expected {expected}')
            for mode in ('replay', 'single'):
                lines = run([driver, mode, name, path, '3'])
                if outcome(lines, 'captured') != captured or outcome(lines, 'replayed') != captured:
                    raise ValueError(f'{name} batch {batch}: {mode} pivots or output differ')
            print(f'match {name} batch={batch} file_sha256={actual} {captured}', flush=True)


if __name__ == '__main__':
    main()
