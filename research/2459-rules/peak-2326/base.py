#!/usr/bin/env python3
"""#2326: load base against peak RSS. usage: base.py CPU N OUT [setarch]. Katsura-7 at 2^31-1, forced f4, one worker, arms rotated."""
import json, subprocess, sys, os
cpu, n, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
pre = ['setarch', '-R'] if len(sys.argv) > 4 else []
BIN = '/buildcache/bench-jobs/pinned/sha256/3ae82ea448738f915695e319daed966a384858237e6b829058d36d68e6452101/m34_matrix'
K = '/buildcache/bench-jobs/pinned/sha256/725b0c191c4e8ffacd1ae2045130dcb38c3256c2acb5af80d05ec77f6859c752'
cat = os.path.join(K, os.listdir(K)[0])
ARMS = {'off': [], 'f4': ['--uncounted-forward'], 'f5': ['--lane31', '--f4-lane64']}
names = list(ARMS)
env = dict(os.environ, LD_SHOW_AUXV='1')
with open(out, 'a') as f:
    for i in range(n):
        for k in range(3):
            arm = names[(i + k) % 3]
            argv = pre + ['taskset', '-c', cpu, BIN, '--catalog', cat, '--id', 'katsura-7@m31', '--workers', '1', '--engine', 'f4',
                    '--task', 'gb', '--live-budget-mb', '68720', '--matrix-side', '100000000', '--wall-s', '300'] + ARMS[arm]
            o = subprocess.run(argv, capture_output=True, text=True, env=env).stdout
            # setarch and taskset print their own vectors first; the solver's is the last.
            phdr = [l for l in o.splitlines() if l.startswith('AT_PHDR')][-1]
            base = int(phdr.split()[-1], 16) - 0x40
            r = json.loads(o[o.index('{  "id"'):])
            f.write(json.dumps(dict(arm=arm, base=hex(base), base_mod_2mib=hex(base % (2 << 20)), call_peak=r['call_peak_rss_bytes'], peak=r['peak_rss_bytes'], basis=r['basis_sha256'][:12])) + '\n')
