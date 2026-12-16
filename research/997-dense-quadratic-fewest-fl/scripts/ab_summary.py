import json, statistics, sys

cells = {}
for line in open(sys.argv[1]):
    r = json.loads(line)
    key = (r["field"], r["name"], r["order"], r["workers"])
    cells.setdefault(key, {}).setdefault(r["pair"], {})[r["engine"]] = r

print("| row | field | order | w | pairs | median ratio | min | max | f4 median s | digests equal |")
for (field, name, order, w), pairs in cells.items():
    ratios, base, same = [], [], True
    for p in pairs.values():
        if "f4" not in p or "mq-fewest-fl" not in p:
            continue
        a, b = p["f4"], p["mq-fewest-fl"]
        same &= a["status"] == b["status"] == "complete" and a["basis_m33"] == b["basis_m33"]
        ratios.append(b["call_ns"] / a["call_ns"])
        base.append(a["call_ns"] / 1e9)
    print(f"| {name} | {field} | {order} | {w} | {len(ratios)} | {statistics.median(ratios):.3f} | "
          f"{min(ratios):.3f} | {max(ratios):.3f} | {statistics.median(base):.2f} | {same} |")
