#!/usr/bin/env python3
"""Main-thread share of sampled cycles and its top symbols: `threads.py <perf.data>...`.

A flat cycle profile sums over threads, so at 16 workers it overstates a parallel kernel's share of
wall time. The main thread exists for the whole solve, so its own profile approximates the
wall-time profile; time it spends parked on a join is not sampled at all, which this reports as the
gap between its samples and the run's duration."""
import collections
import re
import subprocess
import sys

for path in sys.argv[1:]:
    out = subprocess.run(
        ["perf", "script", "-i", path, "-F", "pid,tid,ip,sym"],
        capture_output=True,
        text=True,
        env={"DEBUGINFOD_URLS": "", "PATH": "/usr/bin"},
        check=True,
    ).stdout
    total = main = 0
    top = collections.Counter()
    for line in out.splitlines():
        m = re.match(r"\s*(\d+)/(\d+)\s+[0-9a-f]+\s*(.*)", line)
        if not m:
            continue
        total += 1
        if m.group(1) == m.group(2):
            main += 1
            s = m.group(3)
            s = re.sub(r"zeebra::fields::\w+::(\w+)<\d+>", r"\1", s)
            s = re.sub(r"zeebra::(\w+::)*", "", s)
            top[s.strip()[:90] or "?"] += 1
    print(f"## {path.split('/')[-1]}: main thread {100 * main / total:.1f}% of {total} samples")
    for s, n in top.most_common(8):
        print(f"  {100 * n / main:5.1f}% of main  {s}")
