#!/usr/bin/env python3
"""#2767 interleaved A/B stage clocks: main vs four-lane, conventional F4, --stages.

    ab-2767.py CATALOG OUT.jsonl REPS ROW[,ROW...] [WORKERS...]
"""
import json
import os
import time
import subprocess
import sys

BIN = {
    'main': '/private/tmp/claude-501/s/819039256700/scratchpad/target-2767-base/release/examples/m34_matrix',
    'lane4': '/private/tmp/claude-501/s/819039256700/scratchpad/target-2767/release/examples/m34_matrix',
}
catalog, out, reps, rows = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4].split(',')
workers = [int(w) for w in sys.argv[5:]] or [1, 8]
with open(out, 'a') as f:
    for rep in range(reps):
        for row in rows:
            for w in workers:
                arms = ['main', 'lane4'] if (rep + w) % 2 == 0 else ['lane4', 'main']
                # Start a pair only while no rustc runs on the machine (another agent's build).
                while subprocess.run(['pgrep', '-x', 'rustc'], capture_output=True).returncode == 0:
                    time.sleep(30)
                for arm in arms:
                    argv = [BIN[arm], '--catalog', catalog, '--id', row, '--workers', str(w),
                            '--engine', 'f4', '--task', 'gb', '--matrix-side', '100000000',
                            '--live-budget-mb', '16000', '--wall-s', '600', '--stages']
                    p = subprocess.run(argv, capture_output=True, text=True)
                    line = p.stdout.strip().splitlines()[-1] if p.stdout.strip() else '{}'
                    try:
                        r = json.loads(line)
                    except json.JSONDecodeError:
                        r = {}
                    rs = r.get('remainder_stages') or {}
                    c = r.get('counters') or {}
                    rec = dict(utc=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()), load1=os.getloadavg()[0],
                               rustc=subprocess.run(['pgrep', '-x', 'rustc'], capture_output=True).returncode == 0,
                               rep=rep, row=row, workers=w, arm=arm, rc=p.returncode,
                               status=r.get('status'), call_ns=r.get('call_ns'),
                               pairs_ns=rs.get('pairs_ns'), basis=r.get('basis_sha256'),
                               counters=c)
                    if p.returncode != 0 or rec['call_ns'] is None:
                        rec['stderr'] = p.stderr[-500:]
                        rec['stdout'] = p.stdout[-500:]
                    f.write(json.dumps(rec) + '\n')
                    f.flush()
                    print(rep, row, w, arm, rec['call_ns'], rec['pairs_ns'], flush=True)
