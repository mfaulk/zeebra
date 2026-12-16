import json, sys

rows = {}
for path in sys.argv[1:]:
    for line in open(path):
        r = json.loads(line)
        if "failed" in r or "stopped" in r:
            print("STOP/FAIL", r)
            continue
        key = (r["row"], r["characteristic"])
        mats = r["batches"] + [r["outside_batch"]]
        products = sum(m["forward"]["products"] + m["backward"]["products"] for m in mats)
        matrix_rows = sum(m["rows"] for m in mats)
        arm = "on" if r["dense_quadratic_fewest_fl"] else "off"
        rows.setdefault(key, {})[arm] = dict(
            admits=r["dense_quadratic_admits"], products=products, rows=matrix_rows,
            basis=r["basis"],
        )


def ratio(a, b):
    return f"{a / b:.3f}" if b else "-"


print("| row | p | admits | products off | products on | ratio | rows off | rows on | ratio | basis |")
for (row, p), a in rows.items():
    if "off" not in a or "on" not in a:
        print("INCOMPLETE", row, p)
        continue
    off, on = a["off"], a["on"]
    print(f"| {row} | {p} | {on['admits']} | {off['products']:,} | {on['products']:,} | "
          f"{ratio(on['products'], off['products'])} | {off['rows']:,} | {on['rows']:,} | "
          f"{ratio(on['rows'], off['rows'])} | {off['basis']}/{on['basis']} |")
