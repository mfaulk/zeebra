#!/usr/bin/env python3
"""#2326: loop one row under the three arms, recording the call's peak RSS. usage: loop.py CPU N OUT ROWKEY"""
import json, subprocess, sys, os
cpu, n, out, row = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]
BIN = sys.argv[5] if len(sys.argv) > 5 else '/buildcache/bench-jobs/pinned/sha256/3ae82ea448738f915695e319daed966a384858237e6b829058d36d68e6452101/m34_matrix'
ROWS = {
 'k11': ('/buildcache/bench-jobs/pinned/sha256/dd4ec3a342e62edd0993cfa8fc2f1b05f186f8d07eedb1e35d8fe7ff42f7f3e7/m31__katsura-11.record.json', 'katsura-11@m31'),
}
if row not in ROWS:
    path, rid = row.split(',')
    ROWS[row] = (path, rid)
cat, rid = ROWS[row]
ARMS = {'off': [], 'f4': ['--uncounted-forward'], 'f5': ['--lane31', '--f4-lane64']}
names = list(ARMS)
with open(out, 'a') as f:
    for i in range(n):
        for k in range(3):
            arm = names[(i + k) % 3]
            argv = ['taskset', '-c', cpu, BIN,
                    '--catalog', cat, '--id', rid, '--workers', '1', '--engine', 'f4', '--task', 'gb',
                    '--live-budget-mb', '68720', '--matrix-side', '100000000', '--wall-s', '300'] + ARMS[arm]
            r = json.loads(subprocess.run(argv, capture_output=True, text=True, check=True).stdout)
            rec = dict(arm=arm, i=i, cpu=cpu, peak=r['call_peak_rss_bytes'], live=r['peak_live_entries'],
                       rows=r['max_matrix_rows'], cols=r['max_matrix_columns'], call_ns=r['call_ns'], basis=r['basis_sha256'][:12])
            f.write(json.dumps(rec) + '\n'); f.flush()
