"""Paired, one-worker signature replays on the pinned 31-bit inputs (#1972)."""
import json
from pathlib import Path
import runpy
import statistics
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
CAPTURES = ROOT.parent / '1952-signature-matrix'
CHECK = runpy.run_path(str(CAPTURES / 'check.py'))
PINS = {(case, batch): digest for case, batch, digest in
        (line.split() for line in (CAPTURES / 'pins.txt').read_text().splitlines())
        if case in ('mq12', 'mq14', 'mq20-m31', 'katsura12', 'eco13')}
PINS.update({
    ('mq12', '4'): '8aa3f8e11303bd282d0496b9c4d2934d40c85fe20fda76e771d2e0b7e3fc910b',
    ('mq14', '4'): '564c1bd4cc28647413b5e8d2ca1d2413635926dde53748148824385779a267bf',
})
PAIRS = 10


def reducer_mix(path):
    """Read only the pinned ZBSIG001 prefix. Mirror LaneKernel::pivot at 23c83ace."""
    with path.open('rb') as f:
        def integer(width=8):
            return int.from_bytes(f.read(width), 'little')

        f.seek(8)
        f.seek(integer(), 1)  # case
        _, workers, band, _, cell_bytes = struct.unpack('<QQ?QQ', f.read(33))
        if workers != 1 or cell_bytes != 8:
            raise ValueError('expected a single 31-bit lane worker')
        for _ in range(integer()):  # column monomials
            f.seek(4 * integer(), 1)
        dense = total = 0
        for _ in range(integer()):
            f.seek(4 * integer() + 4, 1)  # signature monomial and index
            tail = integer() - 1
            lead = integer(4)
            f.seek(4, 1)
            if tail:
                f.seek(8 * (tail - 1), 1)
                span = integer(4) - lead
                f.seek(4, 1)
                total += tail
                if tail * 100 >= span * 25:
                    dense += tail
        return dict(recorded_band=band, dense=dense, total=total)


def measure(driver, case, batch, path):
    def run(mode, count):
        return subprocess.check_output([driver, mode, case, path, str(count)], text=True).splitlines()

    digest = PINS[case, batch]
    lines = run('dump', batch)
    if CHECK['fingerprint'](path) != digest:
        raise ValueError(f'{case}: changed capture')
    expected = CHECK['outcome'](lines, 'captured')
    mix = reducer_mix(path)
    pairs = []
    for i in range(PAIRS):
        pair = {}
        for mode in (('single', 'band') if i % 2 == 0 else ('band', 'single')):
            replay = run(mode, 5)
            if (replay[0] != lines[0] or CHECK['outcome'](replay, 'replayed') != expected
                    or f'replay_band={str(mode == "band").lower()}' not in replay):
                raise ValueError(f'{case}: inconsistent {mode} replay')
            sample, = [line for line in replay if line.startswith('verified=5 median_ns=')]
            pair[mode] = int(sample.split('=')[-1])
        pairs.append(pair)
    return dict(case=case, batch=batch, fingerprint=digest, capture=lines[0], outcome=expected,
                pairs_ns=pairs, **mix)


def summarize(path):
    records = [json.loads(line) for line in path.read_text().splitlines()]
    if [(r['case'], r['batch']) for r in records] != list(PINS):
        raise ValueError('missing or unexpected cases')
    for r in records:
        pairs = r['pairs_ns']
        if len(pairs) != PAIRS or r['fingerprint'] != PINS[r['case'], r['batch']]:
            raise ValueError('incomplete pairs or changed input')
        ratios = [p['single'] / p['band'] for p in pairs]
        times = [statistics.median(p[m] for p in pairs) / 1e6 for m in ('single', 'band')]
        print(f"{r['case']} | {r['batch']} | {r['dense'] / r['total']:.2%} | {r['recorded_band']} | "
              f"{times[0]:.3f} | {times[1]:.3f} | {statistics.median(ratios):.3f} | "
              f"{min(ratios):.3f}–{max(ratios):.3f}")


if __name__ == '__main__':
    if len(sys.argv) == 1:
        summarize(ROOT / 'laptop.jsonl')
    else:
        with tempfile.TemporaryDirectory() as tmp:
            for name, batch in PINS:
                print(json.dumps(measure(sys.argv[1], name, batch, Path(tmp) / (name + batch))), flush=True)
