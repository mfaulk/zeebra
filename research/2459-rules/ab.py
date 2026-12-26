import json, sys, statistics as st
rows = [json.loads(l) for l in open(sys.argv[1])]
arms = sys.argv[2].split()
cases = sorted({r["height"] for r in rows}, key=str)
key = "point" if "point" in rows[0] else "fingerprint"
for c in cases:
    prints = {r[key] for r in rows if r["height"] == c}
    med = {a: st.median(r["call_ms"] for r in rows if r["height"] == c and r["arm"] == a) for a in arms}
    n = sum(1 for r in rows if r["height"] == c and r["arm"] == arms[0])
    base = med[arms[0]]
    print(c, "n=%d" % n, "prints=%d" % len(prints), " ".join(f"{a}={med[a]:.2f}ms({base/med[a]:.2f}x)" for a in arms))
