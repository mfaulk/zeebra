#!/usr/bin/env python3
"""Forced conversion routes on the conversion rows, as unpinned development reads (#1233).

    run.py --bin DIR --matrix BIN --inputs DIR --out FILE.jsonl CELL...

A CELL is `ROW:ARM:WORKERS`, run one at a time in the order given. ROW is a campaign row id
(`conv-katsura-13@wide64`). ARM is `default` (the library's rule), `classical`, `wiedemann`
(each forced with `--conversion`) or `operations` (`adaptive` under
`--dense-operator-rule operations`). WORKERS goes to `--workers` and `--wiedemann-workers`, and
the process is confined with `taskset` to that many cores from CPU 8, so the border batch's team
is that size too. `default` and an ARM ending in `-serial` leave `--wiedemann-workers` at 1,
the shipped default; `default+team` is `default` with the team. No CCD is reserved: these are
development figures.

Every cell runs `m34_matrix --stages` on the row's task (`lex`, or `point` for a `T-PT1` row) under the discovery tier's flags, is killed by
`tools/rss-guard.sh` at the tier's resident ceiling and by a timeout at its wall, and appends one
line to FILE: the cell, the exit status, the guard's status, the wall, the load average before
it, and the reply.
"""
import argparse
import json
import os
import pathlib
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_manifest as campaign  # noqa: E402

TIER = 'discovery'
TASKS = {'T-GB-conv': 'lex', 'T-PT1': 'point'}
ARMS = {
    'default': [],
    'classical': ['--conversion', 'classical'],
    'wiedemann': ['--conversion', 'wiedemann'],
    'operations': ['--conversion', 'adaptive', '--dense-operator-rule', 'operations'],
}


def record_path(row, a):
    out = a.inputs / row['id'].replace('@', '_')
    path = out / 'record.json'
    if not path.exists():
        record = campaign.build(row, a.bin, None, None)
        campaign.check_identity(row, record)
        out.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps([record]))
    return path


def run(cell, a, m, rows):
    rid, arm, workers = cell.rsplit(':', 2)
    workers = int(workers)
    base = arm.removesuffix('-serial').removesuffix('+team')
    team = 1 if arm == 'default' or arm.endswith('-serial') else workers
    limits = campaign.job_limits(m, TIER)
    argv = ['taskset', '-c', f'8-{7 + workers}', str(a.matrix), '--catalog',
            str(record_path(rows[rid], a)), '--id', rid, '--workers', str(workers),
            '--wiedemann-workers', str(team), '--task', TASKS[rows[rid]['task']], '--stages']
    argv += campaign.flags(m, TIER, 'adaptive') + ARMS[base]
    load = os.getloadavg()[0]
    started = time.monotonic()
    child = subprocess.Popen(argv, stdout=subprocess.PIPE, text=True)
    guard = subprocess.Popen(
        [str(ROOT / 'tools' / 'rss-guard.sh'), 'm34_matrix', rid, str(limits['rss_bytes'] // 1024),
         '--poll', '1', '--kill-pid', str(child.pid)],
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    try:
        out, _ = child.communicate(timeout=limits['wall_seconds'])
        status = child.returncode
    except subprocess.TimeoutExpired:
        child.kill()
        out, _ = child.communicate()
        status = 'wall'
    wall = time.monotonic() - started
    try:
        guarded = guard.wait(timeout=10)
    except subprocess.TimeoutExpired:
        guard.kill()
        guarded = None
    try:
        reply = json.loads(out)
    except ValueError:
        reply = None
    line = dict(row=rid, arm=arm, workers=workers, argv=argv[3:], status=status, guard=guarded,
                wall_s=round(wall, 3), load_before=load, reply=reply)
    with open(a.out, 'a') as f:
        f.write(json.dumps(line) + '\n')
    fglm = (reply or {}).get('fglm') or {}
    print(cell, status, guarded, f'{wall:.1f}s', (reply or {}).get('status'), fglm.get('route'),
          fglm.get('wiedemann_fallback'), flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('--bin', required=True)
    p.add_argument('--matrix', type=pathlib.Path, required=True)
    p.add_argument('--inputs', type=pathlib.Path, required=True)
    p.add_argument('--out', required=True)
    p.add_argument('cells', nargs='+')
    a = p.parse_args()
    m = json.loads(campaign.MANIFEST.read_text())
    rows = {r['id']: r for r in m['rows']}
    for cell in a.cells:
        run(cell, a, m, rows)


if __name__ == '__main__':
    main()
