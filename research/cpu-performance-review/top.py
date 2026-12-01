#!/usr/bin/env python3
"""Print each profiled record's route, wall and RSS, then its top self-cycle symbols."""
import json, re, sys
n = int(sys.argv[1])
for path in sys.argv[2:]:
    d = json.load(open(path))
    print(f"## {d['id']} w{d['workers']} {d['status']} route={d['route']} call={d['call_ns']/1e9:.2f}s rss={d['peak_rss_bytes']>>20}MiB")
    for line in open(path[:-5] + ".top.txt").read().splitlines()[:n]:
        m = re.match(r"\s*([\d.]+%)\s+\[.\]\s+(.*)", line)
        if m:
            s = re.sub(r"<[^<>]*>", "<>", m.group(2)); s = re.sub(r"<[^<>]*>", "<>", s)
            print(f"  {m.group(1):>7} {s[:110]}")
