import json, sys, statistics as st
from collections import defaultdict
rows = defaultdict(lambda: defaultdict(list)); sha = defaultdict(set); bad = []
for f in sys.argv[1:]:
    for l in open(f):
        r = json.loads(l)
        k = (r["id"], r["workers"])
        if r["rc"] != 0 or r["call_ns"] is None: bad.append(r); continue
        rows[k][r["arm"]].append(r["call_ns"] / 1e9); sha[k].add(r["basis_sha256"])
print("| row | workers | pairs | main median s | branch median s | branch/main | per-pair ratio range | digests |")
print("|---|--:|--:|--:|--:|--:|--:|---|")
for k in rows:
    m, b = rows[k]["main"], rows[k]["branch"]
    n = min(len(m), len(b)); ratios = sorted(b[i] / m[i] for i in range(n))
    print(f"| {k[0]} | {k[1]} | {n} | {st.median(m):.4f} | {st.median(b):.4f} | {st.median(b)/st.median(m):.3f} | {ratios[0]:.3f}–{ratios[-1]:.3f} | {'equal' if len(sha[k])==1 else 'DIFFER'} |")
print("failures:", len(bad))
