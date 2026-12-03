#!/usr/bin/env python3
"""#1352 item 1: per-degree work for Zeebra's default F4 and msolve, at GF(32003) and 2^31 - 1.

    counts.py run --example BIN --msolve COUNTING_MSOLVE --field gf32003|m31 --row ROW...
    counts.py table [records/*.json]

`run` writes each row's msolve input with the `small_prime_work` example (Chandrasekhar-H from
`tools/m34_public_corpus.py`), runs the example for Zeebra's serial counts and the
`tools/external/msolve-count.py` copy for msolve's (`-t 1 -g 2 -v 2`), checks the two bases have
the same size, and writes `records/<row>@<field>.json`. `table` prints the note's tables.
Counts only: nothing here is timed.
"""
import argparse
import importlib.util
import json
import pathlib
import re
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RECORDS = HERE / "records"
FIELDS = {"gf32003": 32003, "m31": 2147483647}

_spec = importlib.util.spec_from_file_location(
    "msolve_count", ROOT / "tools/external/msolve-count.py")
msolve_count = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(msolve_count)

ROUND = re.compile(
    r"^\s*(\d+)\s+(\d+)\s+(\d+)\s+(\d+) x (\d+)\s+([\d.]+)%", re.M)
FINAL = re.compile(r"^reduce final basis\s+(\d+) x (\d+)\s+([\d.]+)%", re.M)
NEW = re.compile(r"^\s*(\d+) new\s+(\d+) zero", re.M)


def msolve_rounds(log):
    """msolve's rounds, shape from its verbose log and work from the counting copy's snapshots."""
    shapes = ROUND.findall(log)
    final_shape = FINAL.findall(log)
    news = NEW.findall(log)
    work = msolve_count.rounds(log)
    calls = [w for w in work if not w["final"]]
    if not (len(shapes) == len(calls) == len(news) - len(final_shape)) or len(final_shape) > 1:
        raise ValueError(
            f"{len(shapes)} round lines, {len(calls)} counted calls, {len(news)} new/zero lines")
    rounds = []
    for (deg, sel, pairs, rows, cols, density), (new, zero), w in zip(shapes, news, calls):
        rows, cols = int(rows), int(cols)
        rounds.append(dict(
            degree=int(deg), selected=int(sel), pairs=int(pairs), rows=rows, columns=cols,
            density=float(density), nonzeros_est=round(rows * cols * float(density) / 100),
            new=int(new), zero=int(zero), **{k: v for k, v in w.items() if k != "final"}))
    final = None
    if final_shape:
        rows, cols, density = final_shape[0]
        new, zero = news[len(shapes)]
        last = [w for w in work if w["final"]][0]
        final = dict(rows=int(rows), columns=int(cols), density=float(density), new=int(new),
                     zero=int(zero), final_apps=last["final_apps"],
                     final_products=last["final_products"])
    return rounds, final


def zeebra_products(batch):
    return batch["forward"]["products"], batch["backward"]["products"]


def msolve_products(round_):
    return round_["forward_products"], round_["newpiv_products"]


def by_degree(rounds, products):
    """{degree: (forward, backward)} summed over the rounds at that degree."""
    out = {}
    for r in rounds:
        f, b = products(r)
        old = out.get(r["degree"], (0, 0))
        out[r["degree"]] = (old[0] + f, old[1] + b)
    return out


def gap(zeebra_batches, msolve):
    """Batch products on each side, and how much of the excess is forward and how much backward."""
    zf = sum(b["forward"]["products"] for b in zeebra_batches)
    zb = sum(b["backward"]["products"] for b in zeebra_batches)
    mf = sum(r["forward_products"] for r in msolve)
    mb = sum(r["newpiv_products"] for r in msolve)
    excess = (zf + zb) - (mf + mb)
    return dict(zeebra=zf + zb, msolve=mf + mb, zeebra_forward=zf, zeebra_backward=zb,
                msolve_forward=mf, msolve_backward=mb,
                forward_share=(zf - mf) / excess if excess else 0.0,
                backward_share=(zb - mb) / excess if excess else 0.0)


def summary(record):
    """Zeebra over msolve, per row: the shape, the forward split, and the backward share."""
    z, m = record["zeebra"]["batches"], record["msolve"]["rounds"]
    s = lambda rows, key: sum(x[key] for x in rows)
    za = sum(b["forward"]["apps"] for b in z)
    g = gap(z, m)
    zr = g["zeebra_forward"] / za
    mr = g["msolve_forward"] / s(m, "forward_apps")
    return dict(
        basis=record["zeebra"]["basis"], rows=s(z, "rows") / s(m, "rows"),
        columns=s(z, "columns") / s(m, "columns"), forward_apps=za / s(m, "forward_apps"),
        row_length=zr / mr, forward_products=g["zeebra_forward"] / g["msolve_forward"],
        backward_share=g["zeebra_backward"] / g["zeebra"], products=g["zeebra"] / g["msolve"],
        without_backward=g["zeebra_forward"] / g["msolve"], zeebra_products=g["zeebra"])


def chandrasekhar_input(n, field):
    sys.path.insert(0, str(ROOT / "tools"))
    import campaign_manifest  # noqa: E402
    import m34_public_corpus  # noqa: E402
    p = FIELDS[field]
    record = campaign_manifest.chandrasekhar_record(
        dict(n=n, c=[51, 50], field=field, characteristic=str(p)))
    text = ",".join(record["variables"]) + f"\n{p}\n"
    text += ",\n".join(m34_public_corpus.generator_texts(record)) + "\n"
    return text, record["normalized_input_digest"]


def run_row(args, row):
    out = RECORDS / f"{row}@{args.field}.json"
    with tempfile.TemporaryDirectory() as scratch:
        path = pathlib.Path(scratch) / f"{row}.ms"
        source = dict(kind="example")
        if row.startswith("chandrasekhar-h-"):
            text, digest = chandrasekhar_input(int(row.rsplit("-", 1)[1]), args.field)
            path.write_text(text)
            zeebra_call = [args.example, "--field", args.field, "--input", str(path)]
            source = dict(kind="m34_public_corpus", c=[51, 50], normalized_input_digest=digest)
        else:
            subprocess.run([args.example, "--field", args.field, "--name", row,
                            "--write-input", str(path)], check=True)
            zeebra_call = [args.example, "--field", args.field, "--name", row]
        zeebra = json.loads(subprocess.run(zeebra_call, check=True, capture_output=True,
                                           text=True).stdout)
        default_stop = zeebra.get("stopped")
        if default_stop:
            zeebra = json.loads(subprocess.run(zeebra_call + ["--raise-matrix-caps"], check=True,
                                               capture_output=True, text=True).stdout)
            if zeebra.get("stopped"):
                raise SystemExit(f"{row}@{args.field}: stops at defaults ({default_stop}) and "
                                 f"with raised caps ({zeebra['stopped']})")
        log = subprocess.run([args.msolve, "-f", str(path), "-o", "/dev/null", "-t", "1",
                              "-g", "2", "-v", "2"], check=True, capture_output=True,
                             text=True)
        log = log.stdout + log.stderr
    rounds, final = msolve_rounds(log)
    if final is None or final["new"] != zeebra["basis"]:
        raise SystemExit(f"{row}@{args.field}: msolve basis {final and final['new']}, "
                         f"Zeebra {zeebra['basis']}")
    zeebra["row"] = row
    record = dict(row=row, field=args.field, source=source, zeebra=zeebra,
                  zeebra_default_stop=default_stop, msolve=dict(rounds=rounds, final=final))
    RECORDS.mkdir(exist_ok=True)
    out.write_text(json.dumps(record, indent=1) + "\n")
    g = gap(zeebra["batches"], rounds)
    print(f"{row}@{args.field}: basis {zeebra['basis']}, products {g['zeebra']:,} / "
          f"{g['msolve']:,} = {g['zeebra'] / g['msolve']:.2f}x")


def fmt(n):
    return f"{n:,}"


def ratio(a, b):
    return f"{a / b:.2f}x" if b else "—"


def table(paths):
    records = [json.loads(pathlib.Path(p).read_text()) for p in paths]
    records.sort(key=lambda r: (r["field"], r["row"]))
    print("| row | field | basis | rows | cols | fwd apps | products / app | fwd products "
          "| Z bwd share | **products** | without Z bwd | Z products |")
    print("|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    for r in records:
        s = summary(r)
        mark = " †" if r.get("zeebra_default_stop") else ""
        print(f"| {r['row']}{mark} | {r['field']} | {s['basis']} | {s['rows']:.2f}x | "
              f"{s['columns']:.2f}x | {s['forward_apps']:.2f}x | {s['row_length']:.2f}x | "
              f"{s['forward_products']:.2f}x | {s['backward_share']:.1%} | "
              f"**{s['products']:.2f}x** | {s['without_backward']:.2f}x | "
              f"{fmt(s['zeebra_products'])} |")
    for r in records:
        z, m = r["zeebra"], r["msolve"]["rounds"]
        print(f"\n#### {r['row']} at {r['field']}\n")
        print("| deg | pairs Z / m | rows Z / m | cols Z / m | nnz Z / m≈ | zero Z / m "
              "| fwd products Z / m | bwd products Z / m |")
        print("|---:|---:|---:|---:|---:|---:|---:|---:|")
        degrees = sorted({b["degree"] for b in z["batches"]} | {x["degree"] for x in m})
        for d in degrees:
            zb = [b for b in z["batches"] if b["degree"] == d]
            mb = [x for x in m if x["degree"] == d]
            s = lambda rows, key: sum(x[key] for x in rows)
            zf, zk = by_degree(zb, zeebra_products).get(d, (0, 0))
            mf, mk = by_degree(mb, msolve_products).get(d, (0, 0))
            print(f"| {d} | {fmt(s(zb, 'pairs'))} / {fmt(s(mb, 'selected'))} | "
                  f"{fmt(s(zb, 'rows'))} / {fmt(s(mb, 'rows'))} | "
                  f"{fmt(s(zb, 'columns'))} / {fmt(s(mb, 'columns'))} | "
                  f"{fmt(s(zb, 'initial_entries'))} / {fmt(s(mb, 'nonzeros_est'))} | "
                  f"{fmt(s(zb, 'zero_rows'))} / {fmt(s(mb, 'zero'))} | "
                  f"{fmt(zf)} / {fmt(mf)} | {fmt(zk)} / {fmt(mk)} |")


TABLES_HEADER = """# #1352 tables, regenerated by `counts.py table > tables.md`

Z is Zeebra's default conventional F4 at one worker; m is msolve 0.11.0 (`-t 1 -g 2`, exact linear
algebra) through `tools/external/msolve-count.py`. Products are coefficient products, one per pivot
entry applied, in batches; the final basis reduction is excluded on both sides. Ratios are Z / m.
† stops on F4's default 200,000-column cap and is counted with the caps raised tenfold. m≈
nonzeros are density × rows × columns from msolve's two-decimal percentage.
"""

ARMS = {"fl": ["--faugere-lachartre"], "fewest": ["--fewest-terms"],
        "fewest-fl": ["--fewest-terms", "--faugere-lachartre"]}


def run_arms(args):
    """Zeebra's counts under each opt-in arm, for every row already recorded at the field."""
    for path in sorted(RECORDS.glob(f"*@{args.field}.json")):
        record = json.loads(path.read_text())
        row = record["row"]
        if row.startswith("chandrasekhar-h-"):
            text, _ = chandrasekhar_input(int(row.rsplit("-", 1)[1]), args.field)
            scratch = tempfile.NamedTemporaryFile("w", suffix=".ms", prefix=row, delete=False)
            scratch.write(text)
            scratch.close()
            base = [args.example, "--field", args.field, "--input", scratch.name]
        else:
            base = [args.example, "--field", args.field, "--name", row]
        if record.get("zeebra_default_stop"):
            base.append("--raise-matrix-caps")
        for arm, flags in ARMS.items():
            z = json.loads(subprocess.run(base + flags, check=True, capture_output=True,
                                          text=True).stdout)
            if "stopped" not in z and z["basis"] != record["zeebra"]["basis"]:
                raise SystemExit(f"{row}@{args.field} {arm}: basis {z['basis']}")
            out = RECORDS / "arms" / arm / path.name
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_text(json.dumps(z, indent=1) + "\n")
            if "stopped" in z:
                print(f"{row}@{args.field} {arm}: stopped {z['stopped']}")
            else:
                g = gap(z["batches"], record["msolve"]["rounds"])
                print(f"{row}@{args.field} {arm}: {g['zeebra'] / g['msolve']:.2f}x")


def arms_table(field):
    """Total products over msolve's under the default and each arm, with the per-app split."""
    names = ["default"] + list(ARMS)
    print("| row | " + " | ".join(names) + " | best arm: apps / products per app |")
    print("|---|" + "---:|" * len(names) + "---|")
    for path in sorted(RECORDS.glob(f"*@{field}.json")):
        record = json.loads(path.read_text())
        m = record["msolve"]["rounds"]
        ma = sum(x["forward_apps"] for x in m)
        mr = sum(x["forward_products"] for x in m) / ma
        cells, best = [], None
        for name in names:
            z = record["zeebra"] if name == "default" else json.loads(
                (RECORDS / "arms" / name / path.name).read_text())
            if "stopped" in z:
                cells.append("stopped")
                continue
            g = gap(z["batches"], m)
            value = g["zeebra"] / g["msolve"]
            za = sum(b["forward"]["apps"] for b in z["batches"])
            split = f"{za / ma:.2f}x / {(g['zeebra_forward'] / za) / mr:.2f}x"
            if best is None or value < best[0]:
                best = (value, name, split)
            cells.append(f"{value:.2f}x")
        mark = " †" if record.get("zeebra_default_stop") else ""
        print(f"| {record['row']}{mark} | " + " | ".join(cells) +
              f" | {best[1]}: {best[2]} |")


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = parser.add_subparsers(dest="command", required=True)
    run = sub.add_parser("run")
    run.add_argument("--example", required=True)
    run.add_argument("--msolve", required=True)
    run.add_argument("--field", required=True, choices=sorted(FIELDS))
    run.add_argument("--row", required=True, nargs="+")
    arms = sub.add_parser("arms")
    arms.add_argument("--example", required=True)
    arms.add_argument("--field", required=True, choices=sorted(FIELDS))
    tab = sub.add_parser("table")
    tab.add_argument("paths", nargs="*")
    arms_tab = sub.add_parser("arms-table")
    arms_tab.add_argument("--field", required=True, choices=sorted(FIELDS))
    args = parser.parse_args()
    if args.command == "run":
        for row in args.row:
            run_row(args, row)
    elif args.command == "arms":
        run_arms(args)
    elif args.command == "arms-table":
        arms_table(args.field)
    else:
        if not args.paths:
            print(TABLES_HEADER)
        table(args.paths or sorted(RECORDS.glob("*.json")))
        if not args.paths:
            for field in sorted({p.name.split("@")[1][:-5] for p in RECORDS.glob("arms/*/*")}):
                print(f"\n### Opt-in arms at {field}\n")
                arms_table(field)


if __name__ == "__main__":
    main()
