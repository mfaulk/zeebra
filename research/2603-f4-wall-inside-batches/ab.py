#!/usr/bin/env python3
"""ab.py REPS THREADS ENGINE FILE...: interleaved A/B wall of $ZEEBRA_BASE and $ZEEBRA_NEW (the zeebra CLI), medians,
and whether the two printed bases are byte-identical. $ZEEBRA_EXTRA adds CLI arguments to both
arms (#2600, #2603: `--time-limit 1000`). From research/2511-equal-lcm-partner/ab.py."""
import hashlib, statistics, subprocess, sys, time, os
here = os.path.dirname(os.path.abspath(__file__))
reps, threads, engine, files = int(sys.argv[1]), sys.argv[2], sys.argv[3], sys.argv[4:]
bins = {"base": os.environ["ZEEBRA_BASE"], "new": os.environ["ZEEBRA_NEW"]}
print(f"threads={threads} engine={engine} reps={reps}")
print(f"{'instance':16} {'base s':>9} {'new s':>9} {'new/base':>9}  same-basis  spread(base,new)")
for f in files:
    t = {"base": [], "new": []}; out = {}
    for r in range(reps):
        for k in (["base", "new"] if r % 2 == 0 else ["new", "base"]):
            s = time.perf_counter()
            p = subprocess.run([bins[k], "-f", f, "--engine", engine, "-t", threads] + os.environ.get("ZEEBRA_EXTRA", "").split(), capture_output=True, check=True)
            t[k].append(time.perf_counter() - s)
            out[k] = hashlib.sha256(p.stdout).hexdigest()
    mb, mn = statistics.median(t["base"]), statistics.median(t["new"])
    sp = lambda xs: (max(xs) - min(xs)) / statistics.median(xs)
    print(f"{os.path.basename(f)[:-3]:16} {mb:9.3f} {mn:9.3f} {mn/mb:9.3f}  {out['base']==out['new']!s:10}  {sp(t['base']):.2f},{sp(t['new']):.2f}", flush=True)
