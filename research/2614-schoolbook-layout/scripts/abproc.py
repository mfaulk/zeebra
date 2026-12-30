import subprocess, sys, statistics, itertools, json
# usage: abproc.py rounds seconds outjson fields ns pads arm:path ...
rounds, secs, outjson = int(sys.argv[1]), sys.argv[2], sys.argv[3]
fields = sys.argv[4].split(','); ns = [int(x) for x in sys.argv[5].split(',')]; pads = [int(x) for x in sys.argv[6].split(',')]
arms = [a.split(':', 1) for a in sys.argv[7:]]
data = {}
for r in range(rounds):
    for f, n, p in itertools.product(fields, ns, pads):
        order = arms[r % len(arms):] + arms[:r % len(arms)]
        for name, path in order:
            out = subprocess.run([path], env={"ONE": f"{f},{n},{p},{secs}"}, capture_output=True, text=True).stdout
            data.setdefault(f"{name}|{f}|{n}|{p}", []).append(float(out.split()[0]))
json.dump(data, open(outjson, "w"))
med = {k: statistics.median(v) for k, v in data.items()}
for f in fields:
    print(f"== {f}: median ns over {rounds} processes, pads {pads}")
    print("n    " + "  ".join(f"{name:>22}" for name, _ in arms))
    for n in ns:
        cells = []
        for name, _ in arms:
            vals = [med[f"{name}|{f}|{n}|{p}"] for p in pads]
            cells.append(f"{min(vals):6.0f}-{max(vals):6.0f}")
        print(f"{n:<4} " + "  ".join(f"{c:>22}" for c in cells))
    for name, _ in arms:
        for a, b in [(43, 42), (47, 45)]:
            if a in ns and b in ns:
                rs = [med[f"{name}|{f}|{a}|{p}"] / med[f"{name}|{f}|{b}|{p}"] for p in pads]
                allr = [x / y for x, y in zip(data[f"{name}|{f}|{a}|{pads[0]}"], data[f"{name}|{f}|{b}|{pads[0]}"])]
                print(f"  {name:>6} {a}/{b}: per-pad medians {min(rs):.3f}-{max(rs):.3f}; per-process at pad {pads[0]} {min(allr):.3f}-{max(allr):.3f}")
    for name, _ in arms[1:]:
        rs = [med[f"{name}|{f}|{n}|{p}"] / med[f"{arms[0][0]}|{f}|{n}|{p}"] for n in ns for p in pads]
        print(f"  {name}/{arms[0][0]}: geomean {statistics.geometric_mean(rs):.3f}, min {min(rs):.3f}, max {max(rs):.3f}")
