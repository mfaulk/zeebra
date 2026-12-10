#!/usr/bin/env python3
"""#1790: run the screen's measured half, one process per row, and write JSONL to stdout.

    python3 research/1790-support-minors/run.py BIN WORKDIR [--max-n N] > measured.jsonl

BIN is the built `support_minors_screen` example (screen.rs copied into examples/). WORKDIR gets
the msolve inputs, which are generated, not committed. The rows are counts.py's ladder; each of
the four ladders (r, b) runs in increasing n and stops at the first rung neither arm completes.
Calibrations at every ladder row's mean row weight run before and after the rows.

Per the rule (docs/research/1790-support-minors-screen.md §1): one repetition first; if both
arms finish within 30 s, three more interleaved repetitions, whose median is the figure; a 600 s
wall per attempt. Peak RSS of each process is read from `/usr/bin/time -l` (macOS).
"""
import argparse
import json
from math import comb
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

WALL_S = 600
QUICK_S = 30
SIDE = 4096
TARGET_OPERATIONS = 2e9


def weight(row):
    """Mean row weight of the b = 1 system, (K + 1)(r + 1), to the nearest integer."""
    return (row['k'] + 1) * (row['r'] + 1)


def calibrate(binary, weights, when):
    for w in sorted(weights):
        products = max(10, int(TARGET_OPERATIONS / (SIDE * w)))
        out = subprocess.run([binary, 'calibrate', '--side', str(SIDE), '--weight', str(w),
                              '--products', str(products)], capture_output=True, text=True,
                             check=True).stdout
        record = json.loads(out)
        record['when'] = when
        print(json.dumps(record), flush=True)


def attempts(binary, ms, planted, reps):
    command = ['/usr/bin/time', '-l', binary, 'basis', '--file', str(ms), '--planted', planted,
               '--arms', 'adaptive,f4', '--reps', str(reps), '--wall-s', str(WALL_S)]
    done = subprocess.run(command, capture_output=True, text=True)
    lines = [json.loads(line) for line in done.stdout.splitlines() if line.startswith('{')]
    rss = re.search(r'(\d+)\s+maximum resident set size', done.stderr)
    return lines, done.returncode, int(rss.group(1)) if rss else None


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('binary')
    parser.add_argument('workdir', type=Path)
    parser.add_argument('--max-n', type=int, default=14)
    parser.add_argument('--commit', required=True)
    args = parser.parse_args()
    args.workdir.mkdir(parents=True, exist_ok=True)
    rows = [row for row in counts.ladder() if row['n'] <= args.max_n]
    calibrate(args.binary, {weight(row) for row in rows}, 'before')
    stopped = set()
    for row in sorted(rows, key=lambda r: (r['n'], r['r'], r['b'])):
        ladder = (row['r'], row['b'])
        if ladder in stopped:
            continue
        name = counts.name(row)
        ms = args.workdir / f'{name}.ms'
        ms.write_text(minrank_corpus.ms_text(minrank_corpus.record(name, '0' * 40)))
        planted = ','.join(str(v) for v in minrank_corpus.planted(name))
        head = dict(row=name, n=row['n'], r=row['r'], k=row['k'], ladder_b=row['b'],
                    variables=row['k'] + comb(row['n'], row['r']) - 1, commit=args.commit)
        first, code, rss = attempts(args.binary, ms, planted, 1)
        for line in first:
            print(json.dumps(dict(head, **line, phase='probe', exit=code, peak_rss_bytes=rss)),
                  flush=True)
        complete = [line for line in first if line['status'] == 'complete']
        if not complete:
            print(json.dumps(dict(head, kind='ladder-stop', exit=code)), flush=True)
            stopped.add(ladder)
            continue
        if all(line['status'] == 'complete' and line['wall_s'] <= QUICK_S for line in first):
            more, code, rss = attempts(args.binary, ms, planted, 3)
            for line in more:
                print(json.dumps(dict(head, **line, phase='timed', exit=code, peak_rss_bytes=rss)),
                      flush=True)
    calibrate(args.binary, {weight(row) for row in rows}, 'after')
    return 0


if __name__ == '__main__':
    sys.exit(main())
