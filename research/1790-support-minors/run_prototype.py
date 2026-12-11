#!/usr/bin/env python3
"""#1790 item 2: the Wiedemann prototype on rows, checked against the pencil.

    python3 research/1790-support-minors/run_prototype.py BIN WORKDIR --commit SHA ROW... > prototype.jsonl

BIN is the built `support_minors_wiedemann` example (wiedemann.rs copied into examples/). For each
`sm` row: export the linearised system at the smallest b <= 2 that linearises (counts.py), solve it,
and check the returned x1..xK twice: by tools/minrank_pencil.py's rank test on M(x), which shares
nothing with the equations but the matrices, and against the planted x*. The export is not timed;
peak RSS is read from `/usr/bin/time -l`.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / 'tools'))
import counts  # noqa: E402
import minrank_corpus  # noqa: E402
import minrank_pencil  # noqa: E402


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('binary')
    parser.add_argument('workdir', type=Path)
    parser.add_argument('--commit', required=True)
    parser.add_argument('rows', nargs='+')
    args = parser.parse_args()
    args.workdir.mkdir(parents=True, exist_ok=True)
    for row in args.rows:
        _, pencil_name = minrank_corpus.parse(row)
        shape = minrank_pencil.parse(pencil_name)
        n, m, r, k = shape['n'], shape['m'], shape['r'], shape['k']
        b = 1 if counts.linearises(n, r, m, k, 1) else 2
        assert counts.linearises(n, r, m, k, b), row
        path = args.workdir / f'{row}.b{b}.txt'
        counts.export(row, b, path)
        done = subprocess.run(['/usr/bin/time', '-l', args.binary, '--system', str(path)],
                              capture_output=True, text=True)
        rss = re.search(r'(\d+)\s+maximum resident set size', done.stderr)
        instance = minrank_pencil.pencil(pencil_name)
        for line in done.stdout.splitlines():
            record = json.loads(line)
            if record['kind'] == 'solve':
                x = record['x']
                record['verifier_accepts'] = bool(minrank_pencil.accepts(instance, x))
                record['planted'] = x == list(instance['x'])
            print(json.dumps(dict(row=row, b=b, commit=args.commit, exit=done.returncode,
                                  peak_rss_bytes=int(rss.group(1)) if rss else None, **record)),
                  flush=True)
        path.unlink()
    return 0


if __name__ == '__main__':
    sys.exit(main())
