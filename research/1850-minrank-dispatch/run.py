#!/usr/bin/env python3
"""Collect #1850's records: each row's dispatch features, then conventional F4, the dispatcher
and the forced signature engine, interleaved, at 1 and 8 workers.

    run.py BINARY WORK --gamba DIR [--set fit|heldout|control ...] [--row NAME ...] > runs.jsonl

BINARY is `rows.rs` built as an example (README). WORK receives the msolve inputs that
`tools/minrank_corpus.py ms` writes. The gamba fixtures are GPL-3.0, read from `--gamba` and
checked against their SHA-256; nothing of them is written to the records but their name.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
GAMBA_SHA256 = {
    'minrank_d_3_p_2_q_6_r_2-15.txt':
        '4d72b7c23f9959937b3cf3d09dd9b025d477ecf2bd47a6d70b9683384d5b1d0e',
    'minrank_d_3_p_2_q_7_r_2-15.txt':
        '1e55fd15f4828367ec0a3006958f01c369a27326a1ed481b14549e957dc40d2e',
}

# (set, field, row, source, reps[, workers]). Source: None generates in the binary, 'corpus' is
# `tools/minrank_corpus.py`'s msolve input for the row, 'gamba' a fixture file.
ROWS = [
    # The issue's rows (#1791's generator): what the rule is fitted to.
    ('fit', 'gf31', 'ks-m6-n6-k5-r3-s1', None, 5),
    ('fit', 'gf31', 'ks-m6-n6-k5-r3-s2', None, 5),
    ('fit', 'gf31', 'ks-m6-n6-k5-r3-s3', None, 5),
    ('fit', 'gf31', 'ks-m7-n7-k4-r4-s1', None, 5),
    ('fit', 'gf16', 'ks-m6-n6-k5-r3-s1', None, 3),
    ('fit', 'gf256', 'ks-m6-n6-k5-r3-s1', None, 3),
    # Held out: #1789's pencils and modellings, a larger #1791 rung, the seeded bilinear family.
    ('heldout', 'gf31', 'ks-m8-n8-k5-r4-s1', None, 3),
    ('heldout', 'gf31', 'minrank-ks-m6-n6-k4-r3-s1@gf31', 'corpus', 5),
    ('heldout', 'gf31', 'minrank-ks-m6-n6-k6-r3-s1@gf31', 'corpus', 5),
    ('heldout', 'gf31', 'minrank-ks-m7-n7-k5-r4-s1@gf31', 'corpus', 3),
    ('heldout', 'gf31', 'minrank-ks-m8-n8-k4-r5-s1@gf31', 'corpus', 3),
    ('heldout', 'gf32003', 'minrank-ks-m6-n6-k5-r3-s1@gf32003', 'corpus', 5),
    ('heldout', 'gf32003', 'minrank-ks-m7-n7-k4-r4-s1@gf32003', 'corpus', 3),
    ('heldout', 'gf31', 'minrank-sm-m5-n5-k4-r2-s1@gf31', 'corpus', 5),
    ('heldout', 'gf32003', 'minrank-sm-m5-n5-k4-r2-s1@gf32003', 'corpus', 5),
    ('heldout', 'gf32003', 'minrank-sm-m6-n6-k4-r3-s1@gf32003', 'corpus', 3),
    ('heldout', 'babybear', 'bilinear-3x3-s1', None, 5),
    ('heldout', 'babybear', 'bilinear-4x4-s1', None, 5),
    ('heldout', 'babybear', 'bilinear-5x5-s1', None, 5),
    ('heldout', 'babybear', 'bilinear-6x6-s1', None, 3),
    ('heldout', 'babybear', 'bilinear-4x12-s1', None, 1, '8'),
    # Probes, added after the held-out read (the seeded family went the other way): square
    # Kipnis-Shamir (K at the codimension), and the seeded family overdetermined (-m) or
    # sparse (-d, support per mille).
    ('probe', 'gf31', 'ks-m4-n4-k4-r2-s1', None, 5),
    ('probe', 'gf31', 'ks-m5-n5-k4-r3-s1', None, 5),
    ('probe', 'babybear', 'bilinear-5x5-s1-m15', None, 5),
    ('probe', 'babybear', 'bilinear-6x6-s1-m14', None, 3),
    ('probe', 'babybear', 'bilinear-6x6-s1-m18', None, 3),
    ('probe', 'babybear', 'bilinear-7x7-s1-m21', None, 3),
    ('probe', 'babybear', 'bilinear-6x6-s1-d300', None, 3),
    ('probe', 'babybear', 'bilinear-6x6-s1-m18-d300', None, 3),
    # Controls the feature must leave alone: perturbed bilinear (one same-block product per
    # generator), dense MQ, Katsura, Eco, a minors modelling and gamba's MinRank sextics.
    ('control', 'babybear', 'bilinear-5x5-s1-p1', None, 5),
    ('control', 'babybear', 'bilinear-6x6-s1-p1', None, 3),
    ('control', 'gf31', 'mq-n10-m20-s1', None, 5),
    ('control', 'gf31', 'mq-n12-m24-s1', None, 3),
    ('control', 'gf31', 'katsura-10', None, 5),
    ('control', 'gf31', 'eco-11', None, 5),
    ('control', 'gf31', 'minrank-minors-m6-n6-k6-r3-s1@gf31', 'corpus', 3),
    ('control', 'gf32003', 'gamba-minrank_d_3_p_2_q_7_r_2-15', 'gamba', 3),
    # Held out from the partial-bilinear rule, chosen before it was read: square Kipnis-Shamir
    # with a share under 2/3, rectangular pencils, support minors of another pencil, and the
    # seeded family sparse enough to fall under the share, square and overdetermined.
    ('heldout2', 'gf31', 'ks-m7-n7-k4-r5-s1', None, 5),
    ('heldout2', 'gf31', 'ks-m8-n8-k4-r6-s1', None, 3),
    ('heldout2', 'gf31', 'ks-m8-n6-k5-r3-s1', None, 5),
    ('heldout2', 'gf31', 'ks-m6-n8-k5-r3-s2', None, 3),
    ('heldout2', 'gf32003', 'minrank-sm-m5-n5-k3-r2-s2@gf32003', 'corpus', 5),
    ('heldout2', 'gf32003', 'minrank-ks-m7-n7-k3-r4-s2@gf32003', 'corpus', 5),
    ('heldout2', 'babybear', 'bilinear-6x6-s2-d100', None, 3),
    ('heldout2', 'babybear', 'bilinear-6x6-s2-m18-d100', None, 3),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('binary', type=Path)
    parser.add_argument('work', type=Path)
    parser.add_argument('--gamba', type=Path)
    parser.add_argument('--set', action='append', choices=('fit', 'heldout', 'probe', 'control', 'heldout2'))
    parser.add_argument('--row', action='append')
    parser.add_argument('--workers', default='1,8')
    parser.add_argument('--wall-s', default='300')
    parser.add_argument('--features-only', action='store_true',
                        help='the decisions alone, at 1 and 8 workers, for every selected row')
    args = parser.parse_args()
    args.work.mkdir(parents=True, exist_ok=True)
    for kind, field, row, source, reps, *workers in ROWS:
        if args.set and kind not in args.set or args.row and row not in args.row:
            continue
        argv = [args.binary, '--field', field, '--row', row, '--workers',
                workers[0] if workers and not args.features_only else args.workers,
                '--reps', str(reps), '--wall-s', args.wall_s]
        if args.features_only:
            argv.append('--features-only')
        if source == 'corpus':
            path = args.work / f'{row}.ms'
            text = subprocess.run([sys.executable, ROOT / 'tools/minrank_corpus.py', 'ms', row],
                                  check=True, capture_output=True, text=True).stdout
            path.write_text(text)
            argv += ['--file', path]
        elif source == 'gamba':
            name = row.removeprefix('gamba-') + '.txt'
            path = args.gamba / name
            if hashlib.sha256(path.read_bytes()).hexdigest() != GAMBA_SHA256[name]:
                raise SystemExit(f'{path}: not the admitted fixture')
            argv += ['--file', path]
        out = subprocess.run([str(a) for a in argv], check=True, capture_output=True,
                             text=True).stdout
        for line in out.splitlines():
            record = json.loads(line)
            record['set'] = kind
            print(json.dumps(record), flush=True)


if __name__ == '__main__':
    main()
