#!/usr/bin/env python3
"""#1787's development timings: Zeebra's dispatcher with and without the small lane, and grobx.

    timing.py MATRIX GROBX CENSUS_DIR OUTPUT --workers 1,8 [--repetitions 2] [--row ID ...]
        [--stages]

Reads each row's `catalog.json` and `request.json` from a `run.py` output directory, so every
arm takes the inputs the census checked. MATRIX is `m34_matrix` built without research features.
Arms, rotated by repetition: `zeebra` (`--engine adaptive`, the scored command line: the memory
ceiling and no other flag), `zeebra-lane16` (the same with `--lane16`), and `grobx`
(`exact_reduction`). Each attempt must return the census's basis digest. `--stages` adds the
stage clocks to the Zeebra arms (4-12% of the call) and keeps grobx's report, so such a file
attributes time and is not a timing record. Peak RSS is `/usr/bin/time`'s (`-l` on macOS, `-v` on Linux). Laptop figures are development figures.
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

# BSD `time -l` reports bytes; GNU `time -v` reports kilobytes.
if platform.system() == 'Darwin':
    TIME_FLAG, RSS_UNIT = '-l', 1
    RSS = re.compile(r'^\s*(\d+)\s+maximum resident set size', re.M)
else:
    TIME_FLAG, RSS_UNIT = '-v', 1024
    RSS = re.compile(r'Maximum resident set size \(kbytes\): (\d+)')


def attempt(argv, timeout):
    done = subprocess.run(['/usr/bin/time', TIME_FLAG, *map(str, argv)], cwd=ROOT, capture_output=True,
                          text=True, timeout=timeout, check=True)
    reply = json.loads(done.stdout)
    rss = RSS.search(done.stderr)
    return reply, int(rss.group(1)) * RSS_UNIT if rss else None


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ('matrix', 'grobx', 'census', 'output'):
        parser.add_argument(name, type=Path)
    parser.add_argument('--workers', default='1,8')
    parser.add_argument('--repetitions', type=int, default=2)
    parser.add_argument('--row', action='append')
    parser.add_argument('--arm', action='append', choices=('zeebra', 'zeebra-lane16', 'grobx'))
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
                              stages=args.stages,
                              binary_sha256={k: sha256_file(getattr(args, k))
                                             for k in ('matrix', 'grobx')})) + '\n')
    arms = args.arm or ['zeebra', 'zeebra-lane16', 'grobx']
    rows = args.row or [row['id'] for row in census['rows']]
    for workers in [int(w) for w in args.workers.split(',')]:
        for rep in range(args.repetitions):
            order = arms[rep % len(arms):] + arms[:rep % len(arms)]
            for row_id in rows:
                row_dir = args.census / row_id.replace('@', '_at_')
                record = json.loads((row_dir / 'catalog.json').read_text())[0]
                for arm in order:
                    if arm == 'grobx':
                        request = json.loads((row_dir / 'request.json').read_text())
                        request['workers'] = workers
                        path = args.output.parent / f'request-{row_id}-t{workers}.json'
                        path.write_text(json.dumps(request) + '\n')
                        reply, rss = attempt([args.grobx.resolve(), path], args.wall_s + 120)
                        digest, call_ns = reply.get('basis_reduced_v1'), reply.get('solve_ns')
                        # The report (stage clocks, counts) only with --stages: it is large.
                        drop = ('input',) if args.stages else ('report', 'input')
                        keep = {k: v for k, v in reply.items() if k not in drop}
                    else:
                        argv = [args.matrix.resolve(), '--catalog', row_dir / 'catalog.json',
                                '--id', record['id'], '--engine', 'adaptive',
                                '--workers', str(workers), '--wall-s', str(args.wall_s),
                                '--memory-ceiling', f'{args.rss_gib}G']
                        if arm == 'zeebra-lane16':
                            argv.append('--lane16')
                        if args.stages:
                            argv.append('--stages')
                        reply, rss = attempt(argv, args.wall_s + 120)
                        digest, call_ns = reply.get('basis_sha256'), reply.get('call_ns')
                        keep = reply
                    if digest != digests[row_id]:
                        raise ValueError(f'{row_id} {arm} t{workers}: digest {digest}')
                    line = dict(row=row_id, arm=arm, workers=workers, repetition=rep,
                                call_ns=call_ns, peak_rss_bytes=rss, reply=keep)
                    out.write(json.dumps(line) + '\n')
                    out.flush()
                    print(row_id, arm, workers, rep, f'{call_ns / 1e9:.2f}', flush=True)


if __name__ == '__main__':
    main()
