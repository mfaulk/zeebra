#!/usr/bin/env python3
"""The Wiedemann certificate on the sequence's team, as unpinned development reads (#1828).

    run.py --matrix NAME=BIN [--matrix NAME=BIN ...] --inputs DIR --out FILE.jsonl CELL...

A CELL is `BUILD:ROW:WORKERS`, run one at a time in the order given. BUILD names one of the
`--matrix` binaries (`before` is the parent commit, `after` this change). ROW is a campaign row
id; its record is `DIR/<row with @ replaced by _>.json` (`campaign_manifest.build`). WORKERS goes
to `--workers` and `--wiedemann-workers`. Every cell runs
`m34_matrix --task lex --stages --conversion wiedemann` under the discovery tier's flags, under
`/usr/bin/time -l` for the peak resident set (macOS), and appends one line to FILE: the cell, the
exit status, the wall, the load average before it, the peak RSS and the reply. No `taskset` and
no reservation: these are laptop development figures.
"""
import argparse
import json
import os
import pathlib
import re
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_manifest as campaign  # noqa: E402

TIER = 'discovery'


def run(cell, a, m, binaries):
    build, rid, workers = cell.rsplit(':', 2)
    record = a.inputs / (rid.replace('@', '_') + '.json')
    argv = ['/usr/bin/time', '-l', binaries[build], '--catalog', str(record), '--id', rid,
            '--workers', workers, '--wiedemann-workers', workers, '--task', 'lex', '--stages']
    argv += campaign.flags(m, TIER, 'adaptive') + ['--conversion', 'wiedemann']
    load = os.getloadavg()[0]
    started = time.monotonic()
    out = subprocess.run(argv, capture_output=True, text=True)
    wall = time.monotonic() - started
    rss = re.search(r'(\d+)\s+maximum resident set size', out.stderr)
    try:
        reply = json.loads(out.stdout)
    except ValueError:
        reply = None
    line = dict(build=build, row=rid, workers=int(workers), argv=argv[3:], status=out.returncode,
                wall_s=round(wall, 3), load_before=load,
                peak_rss_bytes=int(rss.group(1)) if rss else None, reply=reply)
    with open(a.out, 'a') as f:
        f.write(json.dumps(line) + '\n')
    fglm = (reply or {}).get('fglm') or {}
    print(cell, out.returncode, f'{wall:.1f}s', (reply or {}).get('status'), fglm.get('route'),
          flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('--matrix', action='append', required=True)
    p.add_argument('--inputs', type=pathlib.Path, required=True)
    p.add_argument('--out', required=True)
    p.add_argument('cells', nargs='+')
    a = p.parse_args()
    binaries = dict(spec.split('=', 1) for spec in a.matrix)
    m = json.loads(campaign.MANIFEST.read_text())
    for cell in a.cells:
        run(cell, a, m, binaries)


if __name__ == '__main__':
    main()
