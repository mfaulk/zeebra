#!/usr/bin/env python3
"""One development A/B on one row: interleaved pairs of two flag sets on one binary.

    ab.py BINARY ROW WORKERS PAIRS CPUS [base flags] -- [A flags] -- [B flags]

ROW is a name of `research/2277-combined/plan.py`'s rows, of the F4 read's serial rows or of the
panel's. The base flags default to the adaptive engine's basis task. One line out: both medians,
the paired B / A ratio with its range, the paired peak ratio. A pair whose two digests differ, or
that does not complete, is an assertion failure. A development figure, not a publication read.
"""
import json
import pathlib
import statistics
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'research/2277-combined'))
import plan  # noqa: E402

args = sys.argv[1:]
i = args.index('--')
head, rest = args[:i], args[i + 1:]
j = rest.index('--')
A, B = rest[:j], rest[j + 1:]
binary, row, workers, pairs, cpus = head[:5]
base = head[5:] or ['--task', 'gb', '--engine', 'adaptive', '--wall-s', '600']
table = plan.rows()
if row in table:
    path, rid = table[row]['inputs']['record']['path'], table[row]['params']['id']
elif row in plan.F4.SERIAL:
    path, rid = plan.SIG.store_path(plan.F4.SERIAL[row]), plan.F4.row_id(row)
else:
    v = json.loads((ROOT / 'research/2279-panel/inputs.json').read_text())[row]
    path, rid = v['path'], v['id']


def run(flags):
    out = subprocess.run(['taskset', '-c', cpus, binary, '--catalog', path, '--id', rid, '--workers', workers]
                         + base + flags, capture_output=True, text=True).stdout
    return json.loads(out)


a_s, b_s, ratio, peak = [], [], [], []
for k in range(int(pairs)):
    order = [('A', A), ('B', B)] if k % 2 == 0 else [('B', B), ('A', A)]
    res = {name: run(flags) for name, flags in order}
    x, y = res['A'], res['B']
    assert x['status'] == y['status'] == 'complete', (x['status'], y['status'], x.get('error'), y.get('error'))
    assert x['basis_sha256'] == y['basis_sha256'], 'digests differ'
    a_s.append(x['call_ns'] / 1e9)
    b_s.append(y['call_ns'] / 1e9)
    ratio.append(y['call_ns'] / x['call_ns'])
    peak.append(y['call_peak_rss_bytes'] / x['call_peak_rss_bytes'])
print(f"{row} w={workers} [{' '.join(B) or 'no flag'}] A={statistics.median(a_s):.3f}s B={statistics.median(b_s):.3f}s "
      f"B/A median {statistics.median(ratio):.3f} [{min(ratio):.3f}, {max(ratio):.3f}] n={len(ratio)} "
      f"peak B/A {statistics.median(peak):.3f} max {max(peak):.3f} routes {x.get('route')}|{y.get('route')}", flush=True)
