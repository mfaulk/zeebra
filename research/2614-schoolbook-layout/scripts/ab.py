import subprocess, sys, statistics, re, os
# usage: ab.py kind(loop|school) rounds outdir armA:path armB:path ...
kind, rounds, outdir = sys.argv[1], int(sys.argv[2]), sys.argv[3]
arms = [a.split(':',1) for a in sys.argv[4:]]
os.makedirs(outdir, exist_ok=True)
data = {name: {} for name,_ in arms}
for r in range(rounds):
    order = arms if r % 2 == 0 else arms[::-1]
    for name, path in order:
        out = subprocess.run([path], capture_output=True, text=True).stdout
        open(f"{outdir}/{kind}_{name}_r{r+1}.txt","w").write(out)
        for line in out.splitlines():
            head, rest = line.split(':',1)
            for tok in rest.split():
                k, v = tok.rsplit(':',1)
                data[name].setdefault((head.strip(), k), []).append(float(v))
med = {n: {k: statistics.median(v) for k,v in d.items()} for n,d in data.items()}
base = arms[0][0]
keys = list(med[base].keys())
print("key", *[n for n,_ in arms], *[f"{n}/{base}" for n,_ in arms[1:]])
for k in keys:
    vals = [med[n][k] for n,_ in arms]
    print(f"{k[0]:>14} {k[1]:>8}", *[f"{v:9.1f}" for v in vals], *[f"{v/vals[0]:6.3f}" for v in vals[1:]])
if kind == 'loop':
    print("\n43/42 and 47/45 per arm (median across rounds), and worst over pads")
    for n,_ in arms:
        for fld in ('kb','m31'):
            pads = sorted({k[0] for k in keys if k[0].startswith(fld+' ')})
            r43 = [med[n][(p,'43')]/med[n][(p,'42')] for p in pads]
            r47 = [med[n][(p,'47')]/med[n][(p,'45')] for p in pads]
            print(f"{n:>6} {fld:>4} 43/42 max {max(r43):.3f} min {min(r43):.3f} | 47/45 max {max(r47):.3f} min {min(r47):.3f}")
