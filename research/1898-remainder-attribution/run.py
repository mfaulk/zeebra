#!/usr/bin/env python3
"""#1898's attribution: the signature call's remainder on planted MQ, by stage.

    run.py MATRIX STUDY WORK OUTPUT --row ID ... --workers N --cpus LIST
        [--repetitions 3] [--arm NAME ...] [--engine adaptive|sig]

MATRIX is `m34_matrix` built without research features, STUDY `sig_f4_study` (the planted-MQ
generator, `research-sigf4`), WORK a scratch directory for the generated inputs. A row is
`mq-dense-N-sN@gf31` or `@m31`. Every attempt is `--engine adaptive`, pinned with `taskset -c
LIST`; a GF(31) row adds `--lane16 --lane16-min-reuse 4`, the lane under #1843's rule. Arms,
rotated by repetition:

    staged        --stages                 the remainder's split (#1907); not a timing
    staged-team   --stages --pairs-team    the same with the pair loop's team (above one worker)
    wall          neither                  the unstaged call
    wall-team     --pairs-team             the unstaged call with the team

`--engine sig` forces the signature route, which `m34_matrix` refuses unless it was built with
`research-sigf4`; no committed record uses it. Every attempt of a row must return one basis
digest. One line an attempt is appended to OUTPUT, without the input's text.
"""
import argparse
import json
import os
from pathlib import Path
import platform
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_record  # noqa: E402
from research_records import sha256_file  # noqa: E402

ARMS = {
    'staged': ['--stages'],
    'staged-team': ['--stages', '--pairs-team'],
    'wall': [],
    'wall-team': ['--pairs-team'],
}
LANE = ['--lane16', '--lane16-min-reuse', '4']


def catalog(row_id, study, work, revision):
    name, field = row_id.split('@')
    row_dir = work / row_id.replace('@', '_at_')
    path = row_dir / 'catalog.json'
    if not path.exists():
        row_dir.mkdir(parents=True, exist_ok=True)
        argv = [str(study), '--generate', '--engine', 'f4', '--field', field, '--name', name,
                '--input-only']
        lines = subprocess.run(argv, cwd=ROOT, check=True, capture_output=True, text=True,
                               timeout=600).stdout.splitlines()
        record = campaign_record.record(json.loads(lines[-1]), 'sig_f4_study', revision)
        path.write_text(json.dumps([record]) + '\n')
    return path, json.loads(path.read_text())[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ('matrix', 'study', 'work', 'output'):
        parser.add_argument(name, type=Path)
    parser.add_argument('--row', action='append', required=True)
    parser.add_argument('--workers', type=int, required=True)
    parser.add_argument('--cpus', required=True, help='taskset cpu list, one core a worker')
    parser.add_argument('--repetitions', type=int, default=3)
    parser.add_argument('--arm', action='append', choices=sorted(ARMS))
    parser.add_argument('--engine', choices=('adaptive', 'sig'), default='adaptive')
    parser.add_argument('--revision')
    parser.add_argument('--wall-s', type=int, default=1200)
    parser.add_argument('--rss-gib', type=int, default=24)
    args = parser.parse_args()
    revision = args.revision or subprocess.check_output(
        ['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    matrix, study = args.matrix.resolve(), args.study.resolve()
    arms = args.arm or [a for a in ARMS if args.workers > 1 or not a.endswith('team')]
    args.output.parent.mkdir(parents=True, exist_ok=True)
    out = args.output.open('a')
    out.write(json.dumps(dict(header=True, zeebra_revision=revision, platform=platform.platform(),
                              workers=args.workers, cpus=args.cpus, engine=args.engine,
                              binary_sha256=dict(matrix=sha256_file(matrix)))) + '\n')
    digests = {}
    for row_id in args.row:
        path, record = catalog(row_id, study, args.work.resolve(), revision)
        for rep in range(args.repetitions):
            for arm in arms[rep % len(arms):] + arms[:rep % len(arms)]:
                argv = ['taskset', '-c', args.cpus, str(matrix), '--catalog', str(path),
                        '--id', record['id'], '--engine', args.engine,
                        '--workers', str(args.workers), '--wall-s', str(args.wall_s),
                        '--memory-ceiling', f'{args.rss_gib}G', *ARMS[arm]]
                if row_id.endswith('@gf31'):
                    argv += LANE
                load = os.getloadavg()[0]
                done = subprocess.run(argv, cwd=ROOT, check=True, capture_output=True, text=True,
                                      timeout=args.wall_s + 120)
                reply = json.loads(done.stdout)
                if reply['status'] != 'complete':
                    raise ValueError(f'{row_id} {arm}: {reply["status"]}')
                if digests.setdefault(row_id, reply['basis_sha256']) != reply['basis_sha256']:
                    raise ValueError(f'{row_id} {arm}: digest {reply["basis_sha256"]}')
                out.write(json.dumps(dict(row=row_id, arm=arm, workers=args.workers,
                                          engine=args.engine, repetition=rep, cpus=args.cpus, load_before=load,
                                          call_ns=reply['call_ns'], reply=reply),
                                     sort_keys=True) + '\n')
                out.flush()
                print(row_id, arm, args.workers, rep, f'{reply["call_ns"] / 1e9:.2f}', flush=True)


if __name__ == '__main__':
    main()
