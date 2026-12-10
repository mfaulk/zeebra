#!/usr/bin/env python3
"""#1840's reads: the final interreduction in the small lane, on and off, against #1787's inputs.

    run.py MATRIX CENSUS_DIR OUTPUT [--engine adaptive|sig] [--workers 1,8] [--repetitions 3]
        [--row ID ...] [--arm NAME ...] [--stages]

CENSUS_DIR is a #1787 `run.py` output directory (`research/1787-small-field-gap/README.md`): each
row's `catalog.json`, and `census.json` for the row's reduced-basis digest. Every attempt must
return that digest. The gamba inputs are GPL-3.0 and stay in that directory; nothing here copies
an equation.

Arms, rotated by repetition so neither always runs first:

- `lane16`: `--lane16`, the batches in the small lane and the interreduction in the field;
- `lane16-ilane`: the same with `--interreduction-lane`;
- `default`, `default-ilane`: without `--lane16` (only when named with `--arm`).

`--engine adaptive` is #1787's scored command line (`--memory-ceiling 24G`, MATRIX built without
research features): the timing. `--engine sig` is the forced signature route, which reports the
interreduction's own counters (MATRIX built with `research-sigf4`): the work check. `--stages` adds
the stage clocks. Peak RSS is `/usr/bin/time -l`'s. Laptop figures are development figures.
"""
import argparse
import json
from pathlib import Path
import platform
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
from research_records import sha256_file  # noqa: E402

RSS = re.compile(r'^\s*(\d+)\s+maximum resident set size', re.M)
ARMS = {
    'lane16': ['--lane16'],
    'lane16-ilane': ['--lane16', '--interreduction-lane'],
    'default': [],
    'default-ilane': ['--interreduction-lane'],
}


def attempt(argv, timeout):
    done = subprocess.run(['/usr/bin/time', '-l', *map(str, argv)], cwd=ROOT, capture_output=True,
                          text=True, timeout=timeout, check=True)
    reply = json.loads(done.stdout)
    rss = RSS.search(done.stderr)
    return reply, int(rss.group(1)) if rss else None


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ('matrix', 'census', 'output'):
        parser.add_argument(name, type=Path)
    parser.add_argument('--engine', choices=('adaptive', 'sig'), default='adaptive')
    parser.add_argument('--workers', default='1,8')
    parser.add_argument('--repetitions', type=int, default=3)
    parser.add_argument('--row', action='append')
    parser.add_argument('--arm', action='append', choices=sorted(ARMS))
    parser.add_argument('--stages', action='store_true')
    parser.add_argument('--revision')
    parser.add_argument('--wall-s', type=int, default=1200)
    parser.add_argument('--rss-gib', type=int, default=24)
    args = parser.parse_args()
    census = json.loads((args.census / 'census.json').read_text())
    digests = {row['id']: row['zeebra']['basis_sha256'] for row in census['rows']}
    revision = args.revision or subprocess.check_output(
        ['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    out = args.output.open('a')
    out.write(json.dumps(dict(header=True, zeebra_revision=revision, platform=platform.platform(),
                              engine=args.engine, stages=args.stages,
                              binary_sha256=sha256_file(args.matrix))) + '\n')
    arms = args.arm or ['lane16', 'lane16-ilane']
    rows = args.row or [row['id'] for row in census['rows']]
    for workers in [int(w) for w in args.workers.split(',')]:
        for rep in range(args.repetitions):
            order = arms[rep % len(arms):] + arms[:rep % len(arms)]
            for row_id in rows:
                row_dir = args.census / row_id.replace('@', '_at_')
                record = json.loads((row_dir / 'catalog.json').read_text())[0]
                for arm in order:
                    argv = [args.matrix.resolve(), '--catalog', row_dir / 'catalog.json',
                            '--id', record['id'], '--engine', args.engine,
                            '--workers', str(workers), '--wall-s', str(args.wall_s),
                            '--memory-ceiling', f'{args.rss_gib}G', *ARMS[arm]]
                    if args.stages:
                        argv.append('--stages')
                    reply, rss = attempt(argv, args.wall_s + 120)
                    digest = reply.get('basis_sha256')
                    if digest != digests[row_id]:
                        raise ValueError(f'{row_id} {arm} t{workers}: digest {digest}')
                    line = dict(row=row_id, arm=arm, workers=workers, repetition=rep,
                                engine=args.engine, call_ns=reply.get('call_ns'),
                                peak_rss_bytes=rss, reply=reply)
                    out.write(json.dumps(line) + '\n')
                    out.flush()
                    print(row_id, arm, workers, rep, f"{reply.get('call_ns', 0) / 1e9:.2f}",
                          flush=True)


if __name__ == '__main__':
    main()
