#!/usr/bin/env python3
"""#2458: coefficient products by round of Zeebra's shipped route and of msolve 0.12.0's
conventional F4 (`--signature-f4 0`), on two rows of M45's panel.

    counts.py run --harness M34_MATRIX --runner COMPARAND_ARM --msolve PINNED_MSOLVE \\
        --msolve-count COUNTING_COPY/.libs/msolve --row ID [--scratch DIR]
    counts.py timing --harness M34_MATRIX --msolve PINNED_MSOLVE --scratch DIR [--pairs 5]
    counts.py table

`run` takes the row's record from the bytes M45's panel read (`research/2279-panel/inputs.json`),
has the panel's `msolve-f4` arm write msolve's input for it, and writes `records/<id>.json`:
Zeebra's rounds at one worker under the panel's flags (`m34_matrix --engine adaptive --stages`,
built with `research-round-products`), the same with `--coprime-stop` on a planted row, and
msolve's rounds from the counting copy (`tools/external/msolve-count.py`, then `shape_patch.py`),
`-t 1 -g 2 -l 2 --signature-f4 0`. Every figure kept is a count; clocks are dropped.

`timing` appends development clocks to `dev-timings.jsonl`: interleaved attempts of planted MQ-20
at 8 workers on CPUs 8-15 with the stop off, with it on, and msolve's conventional F4.

`table` prints `tables.md` from the records and the timings.
"""
import argparse
import collections
import gzip
import hashlib
import importlib.util
import json
import pathlib
import re
import statistics
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RECORDS = HERE / "records"
TIMINGS = HERE / "dev-timings.jsonl"
PANEL = ROOT / "research/2279-panel/inputs.json"

# id -> (the panel's row key, whether the coprime stop is read on it)
ROWS = {
    "mq-dense-20-s20@m31": ("m31/mq-dense-20-s20", True),
    "bilinear-4x12-s1@babybear": ("babybear/bilinear-4x12-s1", False),
    "mq-dense-20-s20@gf31": ("gf31/mq-dense-20-s20", True),
    "mq-dense-20-s1020@gf31": ("gf31/mq-dense-20-s1020", True),
}
# The panel's `zeebra` line (`research/2279-panel/jobs/w8-57821da26fc0.json`), less the wall's ceiling.
PANEL_FLAGS = ["--task", "gb", "--engine", "adaptive", "--wall-s", "1740", "--live-budget-mb", "68720",
               "--matrix-side", "100000000", "--conversion-mb", "68720", "--conversion-dimension", "40000"]
BATCH_KEYS = ("degree", "entries", "selected", "rows", "columns", "reducer_rows", "matrix_entries",
              "rejected_product", "rejected_koszul", "rejected_zero_row", "rejected_rewrite",
              "rejected_duplicate", "zero_rows", "coefficient_products", "products_on_zero_rows",
              "pending", "completed")
SHAPE = re.compile(r"ZB_SHAPE nru (\d+) nrl (\d+) ncl (\d+) ncr (\d+) nnz_upper (\d+) nnz_lower (\d+)")


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


counts_2257 = load("counts_2257", ROOT / "research/2257-msolve-012-work/counts.py")


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def panel_record(row):
    entry = json.loads(PANEL.read_text())[ROWS[row][0]]
    if sha(entry["path"]) != entry["sha256"]:
        raise SystemExit(f"{entry['path']} is not the record the panel read")
    return entry


def zeebra(harness, record, row, workers, extra=(), prefix=()):
    out = subprocess.run([*prefix, harness, "--catalog", record, "--id", row, "--workers", str(workers),
                          *PANEL_FLAGS, "--stages", *extra], check=True, capture_output=True, text=True)
    return json.loads(out.stdout)


def zeebra_counts(reply):
    """The counts of one `m34_matrix --stages` reply on the signature route."""
    if reply["status"] != "complete" or reply["route"] != "Signature":
        raise SystemExit(f"{reply['id']}: {reply['status']} on route {reply['route']}")
    batches = [{k: b[k] for k in BATCH_KEYS} for b in reply["signature_attempt"]["batches"]]
    return dict(route=reply["route"], workers=reply["workers"], coprime_stop=reply["coprime_stop"],
                basis_elements=reply["basis_elements"], basis_sha256=reply["basis_sha256"],
                batches=batches)


def msolve_counts(log):
    """2257's parse of a counting log, with each call's split from its `ZB_SHAPE` line."""
    arm = counts_2257.parse(log)
    calls = ([arm["input_echelon"]] if arm["input_echelon"] else []) + arm["rounds"] + [arm["final"]]
    shapes = SHAPE.findall(log)
    if len(shapes) != len(calls):
        raise SystemExit(f"{len(shapes)} ZB_SHAPE lines for {len(calls)} counted calls")
    for call, shape in zip(calls, shapes):
        nru, nrl, ncl, ncr, upper, lower = map(int, shape)
        if nru + nrl != call["rows"] or ncl + ncr != call["columns"]:
            raise SystemExit(f"a split {shape} beside a {call['rows']} x {call['columns']} matrix")
        call.update(reducer_rows=nru, lower_rows=nrl, pivot_columns=ncl, other_columns=ncr,
                    reducer_nonzeros=upper, lower_nonzeros=lower)
    return arm


def run(args):
    row = args.row
    entry = panel_record(row)
    scratch = pathlib.Path(args.scratch) / row
    scratch.mkdir(parents=True, exist_ok=True)
    arm = subprocess.run([args.runner, "--catalog", entry["path"], "--id", row, "--workers", "8",
                          "--arm", "msolve-f4", "--tier", "discovery", "--wall-s", "1740",
                          "--output-grace-s", "300", "--binary", args.msolve, "--work-dir", str(scratch)],
                         check=True, capture_output=True, text=True)
    arm = json.loads(arm.stdout)
    if arm["outcome"] != "completed":
        raise SystemExit(f"{row}: the panel's msolve-f4 arm ended {arm['outcome']}")
    record = dict(row=row, record_sha256=entry["sha256"], characteristic=arm["characteristic"],
                  msolve_input_sha256=sha(scratch / "in.ms"), msolve_sha256=sha(args.msolve))
    shipped = zeebra(args.harness, entry["path"], row, 1)
    record["zeebra"] = zeebra_counts(shipped)
    if ROWS[row][1]:
        record["zeebra_coprime_stop"] = zeebra_counts(zeebra(args.harness, entry["path"], row, 1,
                                                             ["--coprime-stop"]))
        if record["zeebra_coprime_stop"]["basis_sha256"] != record["zeebra"]["basis_sha256"]:
            raise SystemExit(f"{row}: the stop changed the basis")
    if args.msolve_count:
        binary = pathlib.Path(args.msolve_count)
        env = dict(LD_LIBRARY_PATH=str(binary.parents[1] / "src/neogb/.libs"), PATH="/usr/bin:/bin")
        log = subprocess.run([str(binary), "-f", str(scratch / "in.ms"), "-o", "/dev/null", "-t", "1",
                              "-g", "2", "-l", "2", "-v", "2", "--signature-f4", "0"], check=True,
                             capture_output=True, text=True, env=env)
        record["msolve_f4"] = msolve_counts(log.stdout + log.stderr)
        if record["msolve_f4"]["final"]["new"] != record["zeebra"]["basis_elements"]:
            raise SystemExit(f"{row}: msolve's basis has {record['msolve_f4']['final']['new']} elements")
    RECORDS.mkdir(exist_ok=True)
    (RECORDS / f"{row}.json").write_text(json.dumps(record, indent=1, sort_keys=True) + "\n")


def timing(args):
    row = args.row
    entry = panel_record(row)
    pin = ["taskset", "-c", "8-15"]
    msolve_input = pathlib.Path(args.scratch) / row / "in.ms"
    with TIMINGS.open("a") as out:
        for pair in range(args.pairs):
            for arm in ("off", "on", "msolve-f4"):
                if arm == "msolve-f4":
                    log = subprocess.run([*pin, args.msolve, "-f", str(msolve_input), "-o", "/dev/null", "-t", "8",
                                          "-g", "2", "-l", "2", "-v", "2", "--signature-f4", "0"], check=True,
                                         capture_output=True, text=True)
                    text = log.stdout + log.stderr
                    line = dict(clock_s=float(re.search(r"overall\(elapsed\)\s+([\d.]+) sec", text)[1]),
                                stages={k.strip(): float(v) for k, v in re.findall(
                                    r"^(select|symbolic prep\.|update|convert|linear algebra|reduce gb)"
                                    r"\s+([\d.]+) sec", text, re.M)})
                else:
                    reply = zeebra(args.harness, entry["path"], row, 8, ["--coprime-stop"] * (arm == "on"), pin)
                    named = dict(reply["stages"], **reply["remainder_stages"])
                    line = dict(clock_s=reply["call_ns"] / 1e9,
                                stages={k[:-3]: v / 1e9 for k, v in named.items() if v},
                                batches=[[b["degree"], b["wall_ns"] / 1e9, b["elimination_ns"] / 1e9]
                                         for b in reply["signature_attempt"]["batches"]])
                load = float(pathlib.Path("/proc/loadavg").read_text().split()[0])
                out.write(json.dumps(dict(row=row, arm=arm, workers=8, cpus="8-15", pair=pair, load1=load,
                                          **line), sort_keys=True) + "\n")
                out.flush()


def fmt(n):
    return f"{n:,}"


def ratio(a, b):
    return f"{a / b:.2f}×" if b else "—"


def by_degree(rounds, keys):
    """Sum `keys` over the rounds of each degree, in order of first appearance."""
    out = {}
    for r in rounds:
        slot = out.setdefault(r["degree"], dict(rounds=0, **{k: 0 for k in keys}))
        slot["rounds"] += 1
        for k in keys:
            slot[k] += r[k]
    return out


def msolve_products(call):
    return call["forward_products"] + call["newpiv_products"]


def zeebra_total(arm):
    return sum(b["coefficient_products"] for b in arm["batches"])


def rates(records):
    """The panel's clocks over the counts: products a second, each engine by its own clock."""
    cells = collections.defaultdict(list)
    with gzip.open(ROOT / "research/2279-panel/records.jsonl.gz", "rt") as lines:
        for line in lines:
            a = json.loads(line)
            if a["arm"] in ("zeebra", "msolve-f4") and a["outcome"] == "completed":
                cells[a["instance"], a["workers"], a["arm"]].append(a["clock_ns"] / 1e9)
    print("""
## 2. Products a second on M45's panel

The counts above over the panel's median clocks (`research/2279-panel/records.jsonl.gz`,
publication mode, Zeebra `1d0cf1e0`). The counts are one worker's and do not change with the
team: Zeebra's 8-worker replies carry the same products.

| row | workers | Zeebra (s) | msolve F4 (s) | time, Zeebra ÷ msolve | products, Zeebra ÷ msolve | Zeebra, 10⁹ products/s | msolve, 10⁹ products/s | msolve ÷ Zeebra |
|---|---:|---:|---:|---:|---:|---:|---:|---:|""")
    for r in records:
        if "msolve_f4" not in r:
            continue
        m = r["msolve_f4"]
        calls = m["rounds"] + ([m["input_echelon"]] if m["input_echelon"] else [])
        zt, mt = zeebra_total(r["zeebra"]), sum(msolve_products(c) for c in calls)
        for workers in (1, 8, 32):
            z = statistics.median(cells[ROWS[r["row"]][0], workers, "zeebra"])
            ms = statistics.median(cells[ROWS[r["row"]][0], workers, "msolve-f4"])
            print(f"| {r['row']} | {workers} | {z:.2f} | {ms:.2f} | {z / ms:.2f} | {zt / mt:.2f} | "
                  f"{zt / z / 1e9:.1f} | {mt / ms / 1e9:.1f} | {(mt / ms) / (zt / z):.2f}× |")


def table(_args):
    records = [json.loads((RECORDS / f"{row}.json").read_text()) for row in ROWS
               if (RECORDS / f"{row}.json").exists()]
    print("""# Products by round: Zeebra's shipped route and msolve 0.12.0's conventional F4 (#2458)

Generated by `counts.py table` from `records/` and `dev-timings.jsonl`. Counts are deterministic
and taken at one worker. Zeebra is `m34_matrix --engine adaptive` under the panel's flags; both
rows take the signature route. msolve is 0.12.0 `--signature-f4 0 -g 2 -l 2 -t 1` through the
counting copy. A product is one entry of a pivot row applied to a row. msolve's totals leave out
its final reduction and include its echelon form of the input; Zeebra's leave out the final
interreduction. Zeebra's degree is a signature degree and msolve's a pair degree, so rounds of
one number are not the same work.

## 1. Totals

| row | Zeebra products | on rows that end zero | msolve F4 products | of them dense pivots | Zeebra ÷ msolve | Zeebra, stop on | stop on ÷ msolve |
|---|---:|---:|---:|---:|---:|---:|---:|""")
    for r in records:
        z = r["zeebra"]
        zt = zeebra_total(z)
        zz = sum(b["products_on_zero_rows"] for b in z["batches"])
        line = f"| {r['row']} | {fmt(zt)} | {fmt(zz)} ({100 * zz / zt:.0f}%) | "
        if "msolve_f4" in r:
            m = r["msolve_f4"]
            calls = m["rounds"] + ([m["input_echelon"]] if m["input_echelon"] else [])
            mt = sum(msolve_products(c) for c in calls)
            dense = sum(c["dense_products"] for c in calls)
            line += f"{fmt(mt)} | {fmt(dense)} ({100 * dense / mt:.0f}%) | {ratio(zt, mt)} | "
        else:
            mt = None
            line += "— | — | — | "
        if "zeebra_coprime_stop" in r:
            st = zeebra_total(r["zeebra_coprime_stop"])
            line += f"{fmt(st)} | {ratio(st, mt) if mt else '—'} |"
        else:
            line += "— | — |"
        print(line)
    rates(records)
    for r in records:
        print(f"\n## {r['row']}\n")
        print("### Zeebra, by signature degree\n")
        print("| degree | rounds | queue entries | selected | rows | columns | reducer rows | nonzeros | "
              "zero rows | products | on zero rows | share of run |")
        print("|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
        z = r["zeebra"]
        zt = zeebra_total(z)
        keys = ("entries", "selected", "reducer_rows", "matrix_entries", "zero_rows", "coefficient_products",
                "products_on_zero_rows")
        shapes = {}
        for b in z["batches"]:
            rows, cols = shapes.get(b["degree"], (0, 0))
            shapes[b["degree"]] = (max(rows, b["rows"]), max(cols, b["columns"]))
        for degree, s in by_degree(z["batches"], keys).items():
            rows, cols = shapes[degree]
            print(f"| {degree} | {s['rounds']} | {fmt(s['entries'])} | {fmt(s['selected'])} | {fmt(rows)} | "
                  f"{fmt(cols)} | {fmt(s['reducer_rows'])} | {fmt(s['matrix_entries'])} | {fmt(s['zero_rows'])} | "
                  f"{fmt(s['coefficient_products'])} | {fmt(s['products_on_zero_rows'])} | "
                  f"{100 * s['coefficient_products'] / zt:.1f}% |")
        if "zeebra_coprime_stop" in r:
            stop = r["zeebra_coprime_stop"]
            last = max(b["degree"] for b in stop["batches"])
            print(f"\nWith `--coprime-stop` the run ends after signature degree {last}: "
                  f"{fmt(zeebra_total(stop))} products, {zeebra_total(stop) / zt:.3f} of the shipped run's, "
                  f"and the same basis digest. Its rounds through degree {last} are the shipped run's.")
        if "msolve_f4" not in r:
            continue
        m = r["msolve_f4"]
        print("\n### msolve 0.12.0 F4, round by round\n")
        print("| round | pair degree | pairs selected | rows | columns | reducer rows | rows to reduce | "
              "columns right of the pivots | reducer nonzeros | lower nonzeros | new | zero | forward products | "
              "new-pivot products | of both, dense | share of run |")
        print("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
        calls = ([m["input_echelon"]] if m["input_echelon"] else []) + m["rounds"]
        mt = sum(msolve_products(c) for c in calls)
        for i, c in enumerate(m["rounds"], 1):
            print(f"| {i} | {c['degree']} | {fmt(c['selected'])} | {fmt(c['rows'])} | {fmt(c['columns'])} | "
                  f"{fmt(c['reducer_rows'])} | {fmt(c['lower_rows'])} | {fmt(c['other_columns'])} | "
                  f"{fmt(c['reducer_nonzeros'])} | {fmt(c['lower_nonzeros'])} | {fmt(c['new'])} | "
                  f"{fmt(c['zero'])} | {fmt(c['forward_products'])} | {fmt(c['newpiv_products'])} | "
                  f"{fmt(c['dense_products'])} | {100 * msolve_products(c) / mt:.1f}% |")
        f = m["final"]
        print(f"\nFinal reduction, outside the totals: {fmt(f['rows'])} x {fmt(f['columns'])}, "
              f"{fmt(f['final_products'])} products.")
    if TIMINGS.exists():
        every = [json.loads(line) for line in TIMINGS.read_text().splitlines()]
        print("""
## 3. Development clocks at 8 workers

Not a publication read: unreserved CPUs 8-15 beside other sessions' builds, attempts interleaved
off, on, msolve. A ratio pairs the two attempts of one repetition.""")
        for row in dict.fromkeys(line["row"] for line in every):
            clocks([line for line in every if line["row"] == row], row)


def clocks(lines, row):
    print(f"""
### {row}

| arm | attempts | median (s) | min–max (s) | 1-minute load, min–max |
|---|---:|---:|---|---|""")
    arms = {}
    for line in lines:
        arms.setdefault(line["arm"], {})[line["pair"]] = line
    names = {"off": "Zeebra, shipped", "on": "Zeebra, `--coprime-stop`", "msolve-f4": "msolve 0.12.0 F4"}
    for arm, runs in arms.items():
        seconds = [x["clock_s"] for x in runs.values()]
        loads = [x["load1"] for x in runs.values()]
        print(f"| {names[arm]} | {len(seconds)} | {statistics.median(seconds):.2f} | "
              f"{min(seconds):.2f}–{max(seconds):.2f} | {min(loads):.0f}–{max(loads):.0f} |")
    print()
    print("| ratio | pairs | median | min–max |")
    print("|---|---:|---:|---|")
    for a, b in (("off", "on"), ("off", "msolve-f4"), ("on", "msolve-f4")):
        pairs = [arms[a][p]["clock_s"] / arms[b][p]["clock_s"] for p in arms[a] if p in arms.get(b, {})]
        print(f"| {names[a]} ÷ {names[b]} | {len(pairs)} | {statistics.median(pairs):.2f} | "
              f"{min(pairs):.2f}–{max(pairs):.2f} |")
    print("""
By stage, the median of each arm's own clocks in seconds. Zeebra's `rest` is the call less
elimination and symbolic preprocessing: selection, the criteria, the pair team and extraction.

| arm | linear algebra | symbolic | rest | of the linear algebra, signature degree 5 | degree 6 |
|---|---:|---:|---:|---:|---:|""")
    for arm, runs in arms.items():
        runs = list(runs.values())

        def mid(f):
            return statistics.median(f(x) for x in runs)
        if arm == "msolve-f4":
            la, symbolic = mid(lambda x: x["stages"]["linear algebra"]), mid(lambda x: x["stages"]["symbolic prep."])
            print(f"| {names[arm]} | {la:.2f} | {symbolic:.2f} | "
                  f"{mid(lambda x: x['clock_s'] - x['stages']['linear algebra'] - x['stages']['symbolic prep.']):.2f}"
                  " | — | — |")
        else:
            def at(degree):
                return mid(lambda x: sum(e for d, _, e in x["batches"] if d == degree))
            print(f"| {names[arm]} | {mid(lambda x: x['stages']['elimination']):.2f} | "
                  f"{mid(lambda x: x['stages']['symbolic']):.2f} | "
                  f"{mid(lambda x: x['clock_s'] - x['stages']['elimination'] - x['stages']['symbolic']):.2f} | "
                  f"{at(5):.2f} | {at(6):.2f} |")
    off = list(arms["off"].values())
    shares = [sum(w for d, w, _ in x["batches"] if d >= 6) / x["clock_s"] for x in off]
    print(f"\nIn the shipped arm the rounds of signature degree 6 and above take a median "
          f"{100 * statistics.median(shares):.0f}% of the call ({100 * min(shares):.0f}–"
          f"{100 * max(shares):.0f}%), which projects the stop at "
          f"{1 / (1 - statistics.median(shares)):.2f}× before the cost of its check.")


def main():
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="command", required=True)
    r = sub.add_parser("run")
    r.add_argument("--harness", required=True)
    r.add_argument("--runner", required=True)
    r.add_argument("--msolve", required=True)
    r.add_argument("--msolve-count")
    r.add_argument("--row", required=True, choices=list(ROWS))
    r.add_argument("--scratch", default="/tmp")
    r.set_defaults(call=run)
    t = sub.add_parser("timing")
    t.add_argument("--harness", required=True)
    t.add_argument("--msolve", required=True)
    t.add_argument("--scratch", required=True)
    t.add_argument("--pairs", type=int, default=5)
    t.add_argument("--row", default="mq-dense-20-s20@m31", choices=[r for r in ROWS if ROWS[r][1]])
    t.set_defaults(call=timing)
    sub.add_parser("table").set_defaults(call=table)
    args = parser.parse_args()
    args.call(args)


if __name__ == "__main__":
    sys.exit(main())
