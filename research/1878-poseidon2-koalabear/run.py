#!/usr/bin/env python3
"""#1878's count: m34_matrix --stages on each row (the point or gb task), each forced graded route beside
the dispatcher, interleaved (repetition i rotates the arm order by i). One JSON line per attempt.

    run.py BINARY CATALOG --rows A,B [--task point|gb] [--workers 1,8] [--arms adaptive,sig,f4]
        [--arm-flags NAME=ENGINE:FLAGS] [--reps 3] [--rep-start 0] [--label L]
"""
import argparse
import json
import os
import subprocess
import sys
import time

CAP_S = 600

p = argparse.ArgumentParser()
p.add_argument('binary')
p.add_argument('catalog')
p.add_argument('--rows', required=True)
p.add_argument('--workers', default='1,8')
p.add_argument('--arms', default='adaptive,sig,f4')
p.add_argument('--reps', type=int, default=3)
p.add_argument('--label', default='count')
p.add_argument('--task', default='point')
p.add_argument('--rep-start', type=int, default=0)
p.add_argument('--flags', default='', help='extra m34_matrix flags, space separated, for every arm')
p.add_argument('--arm-flags', action='append', default=[],
               help='NAME=ENGINE:FLAGS, an arm with its own engine and flags (e.g. rule=adaptive:--x)')
a = p.parse_args()

named = {}
for spec in a.arm_flags:
    name, _, rest = spec.partition('=')
    engine, _, flags = rest.partition(':')
    named[name] = (engine, flags.split())
arms = a.arms.split(',')
# The discovery tier's flags (tools/campaign_manifest.py flags --tier discovery).
tier = ['--wall-s', '1740', '--live-budget-mb', '68720', '--matrix-side', '100000000',
        '--conversion-mb', '68720', '--conversion-dimension', '40000']
for rep in range(a.rep_start, a.reps):
    for row in a.rows.split(','):
        for w in [int(x) for x in a.workers.split(',')]:
            order = arms[rep % len(arms):] + arms[:rep % len(arms)]
            for arm in order:
                engine, flags = named.get(arm, (arm, []))
                argv = [a.binary, '--catalog', a.catalog, '--id', row, '--workers', str(w),
                        '--task', a.task, '--stages', '--engine', engine] + tier + flags + a.flags.split()
                started = time.monotonic()
                proc = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                killed = False
                try:
                    out, err = proc.communicate(timeout=CAP_S)
                except subprocess.TimeoutExpired:
                    os.kill(proc.pid, 9)
                    out, err = proc.communicate()
                    killed = True
                wall = time.monotonic() - started
                rec = dict(label=a.label, rep=rep, row=row, workers=w, arm=arm, engine=engine,
                           flags=flags + a.flags.split(), wall_s=round(wall, 3), rc=proc.returncode,
                           killed=killed)
                try:
                    rec['reply'] = json.loads(out.decode().strip().splitlines()[-1])
                except (ValueError, IndexError):
                    rec['stdout'] = out.decode()[-2000:]
                    rec['stderr'] = err.decode()[-2000:]
                print(json.dumps(rec), flush=True)
                r = rec.get('reply', {})
                print(f'{row} w{w} {arm}: wall {wall:.2f}s grevlex {r.get("grevlex_ns", 0) / 1e9:.2f}s '
                      f'route {r.get("graded_route", r.get("route"))} rc {proc.returncode} killed {killed}',
                      file=sys.stderr, flush=True)
