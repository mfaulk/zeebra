#!/usr/bin/env python3
"""#1593: what `msolve -g 2 -l 42` returns at 2^31 - 1, row by row.

    study.py rows   --msolve BIN --singular BIN [--preload LIB] FILE.ms ...
    study.py primes --msolve BIN FILE.ms PRIME ...

`rows` reads each input (msolve's format) and prints one table line: whether `-l 42` and `-l 44`
print `-l 2`'s basis at 1 and 16 threads, whether `-l 42` does once `rand()` is replaced
(`--preload`, the library built from `goodrand.c`), the most new elements a round keeps under each
method against the block count, and Singular's reading of `-l 42`'s output H against the input
ideal I. `primes` rewrites the input's characteristic and repeats the `-l 42` comparison.

No time is kept. The note is `docs/research/msolve-l42-mersenne31.md`.
"""
import argparse
import math
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROUND = re.compile(r'^\s*\d+\s+\d+\s+\d+\s+\d+ x \d+\s+[\d.]+%\s+(\d+) new\s+(\d+) zero', re.M)


def body(text):
    return ''.join(line for line in text.splitlines() if not line.startswith('#'))


def msolve(binary, path, la, threads=1, preload=None):
    """(basis text, [(new, zero) per round]) of one `-g 2` run."""
    env = dict(os.environ)
    if preload:
        env['DYLD_INSERT_LIBRARIES' if sys.platform == 'darwin' else 'LD_PRELOAD'] = str(Path(preload).resolve())
    run = subprocess.run([binary, '-f', str(path), '-t', str(threads), '-g', '2', '-l', str(la), '-v', '2'],
                         capture_output=True, text=True, timeout=600, env=env)
    rounds = [(int(n), int(z)) for n, z in ROUND.findall(run.stdout + '\n' + run.stderr)]
    return body(run.stdout), rounds


def blocks(rows):
    """The block count of msolve's probabilistic pass over `rows` rows to reduce (`nb`)."""
    return math.floor(math.sqrt(rows // 3)) + 1


def singular(binary, path, basis):
    """Singular's reading of H = `basis` against the input ideal I: H in I, I in <H>, whether H
    is a Groebner basis of <H>, and the dimension and degree of each."""
    variables, p, *equations = Path(path).read_text().strip().split('\n')
    h = basis.strip().rstrip(':').strip('[]')
    script = f'''ring r = {p},({variables}),dp; short = 0;
ideal i = {''.join(equations)};
ideal h = {h};
ideal g = std(i); ideal s = std(h);
print("ZB " + string(size(reduce(h, g)) == 0) + " " + string(size(reduce(i, s)) == 0) + " "
  + string(size(reduce(lead(s), std(lead(h)))) == 0) + " "
  + string(dim(g)) + " " + string(vdim(g)) + " " + string(dim(s)) + " " + string(vdim(s)));
quit;
'''
    with tempfile.NamedTemporaryFile('w', suffix='.sing', delete=False) as f:
        f.write(script)
    out = subprocess.run([binary, '-q', '--no-rc', '--no-warn', f.name], capture_output=True, text=True, timeout=600)
    os.unlink(f.name)
    line = next((x for x in out.stdout.splitlines() if x.startswith('ZB ')), None)
    if line is None:
        return None
    inside, generates, is_basis, dg, vg, ds, vs = line.split()[1:]
    return dict(inside=inside == '1', generates=generates == '1', is_basis=is_basis == '1',
                ideal=(int(dg), int(vg)), output=(int(ds), int(vs)))


def yes(flag):
    return 'yes' if flag else '**no**'


def shape(dim_degree):
    dim, degree = dim_degree
    return f'{degree} points' if dim == 0 else f'dimension {dim}'


def run_rows(a):
    print('| Input | `-l 42` = `-l 2` (1, 16 threads) | `-l 44` = `-l 2` (1, 16) | `-l 42`, `rand()` replaced | '
          'Rounds, `-l 2` / `-l 42` | Most new in a round, `-l 2` / `-l 42` | `-l 42` rounds over the block count | '
          'H ⊆ I | I ⊆ ⟨H⟩ | H a basis of ⟨H⟩ | V(I) | V(H) |')
    print('|---|---|---|---|--:|--:|--:|---|---|---|---|---|')
    failures = 0
    for path in a.inputs:
        exact, exact_rounds = msolve(a.msolve, path, 2)
        same = {}
        for la in (42, 44):
            same[la] = [all(msolve(a.msolve, path, la, t)[0] == exact for _ in range(3)) for t in (1, 16)]
        wrong, wrong_rounds = msolve(a.msolve, path, 42)
        fixed = msolve(a.msolve, path, 42, preload=a.preload)[0] == exact if a.preload else None
        over = sum(new > blocks(new + zero) for new, zero in wrong_rounds)
        s = singular(a.singular, path, wrong)
        if s is None:
            sys.exit(f'{path}: Singular gave no reading')
        failures += not all(same[42])
        name = Path(path).parent.name if Path(path).name == 'in.ms' else Path(path).name
        print(f'| `{name}` | {yes(same[42][0])}, {yes(same[42][1])} | {yes(same[44][0])}, {yes(same[44][1])} | '
              f'{"not run" if fixed is None else yes(fixed)} | {len(exact_rounds)} / {len(wrong_rounds)} | '
              f'{max((n for n, _ in exact_rounds), default="–")} / '
              f'{max((n for n, _ in wrong_rounds), default="–")} | {over} | '
              f'{yes(s["inside"])} | {yes(s["generates"])} | {yes(s["is_basis"])} | {shape(s["ideal"])} | '
              f'{shape(s["output"])} |', flush=True)
    return 1 if failures else 0


def run_primes(a):
    lines = Path(a.input).read_text().split('\n')
    print('| Characteristic | Bits | `-l 42` = `-l 2` (1, 16 threads) | `-l 44` = `-l 2` |')
    print('|--:|--:|---|---|')
    with tempfile.TemporaryDirectory() as d:
        for p in a.primes:
            lines[1] = p
            path = Path(d, 'in.ms')
            path.write_text('\n'.join(lines))
            exact = msolve(a.msolve, path, 2)[0]
            same = [all(msolve(a.msolve, path, 42, t)[0] == exact for _ in range(3)) for t in (1, 16)]
            print(f'| {p} | {int(p).bit_length()} | {yes(same[0])}, {yes(same[1])} | '
                  f'{yes(msolve(a.msolve, path, 44)[0] == exact)} |', flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest='command', required=True)
    r = sub.add_parser('rows')
    r.add_argument('--msolve', required=True)
    r.add_argument('--singular', required=True)
    r.add_argument('--preload')
    r.add_argument('inputs', nargs='+')
    q = sub.add_parser('primes')
    q.add_argument('--msolve', required=True)
    q.add_argument('input')
    q.add_argument('primes', nargs='+')
    a = p.parse_args()
    return run_rows(a) if a.command == 'rows' else run_primes(a)


if __name__ == '__main__':
    sys.exit(main() or 0)
