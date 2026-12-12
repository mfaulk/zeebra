#!/usr/bin/env python3
"""tables.md from the raw TSVs of the #1364 bench-host read: `summarize.py raw > tables.md`."""

import collections
import pathlib
import re
import statistics
import sys


def load(raw):
    """{group: {(field, op, size): [(zeebra, ark, median_round_ratio) per process]}}."""
    groups = collections.defaultdict(lambda: collections.defaultdict(list))
    for path in sorted(pathlib.Path(raw).glob("*.tsv")):
        if path.stem.startswith("square"):
            continue
        # The 2^24 parallel rows were taken as separate processes (`par24-*`); they join `par-*`.
        group = re.sub(r"^par24", "par", re.sub(r"-p\d+$", "", path.stem))
        lines = path.read_text().splitlines()
        header = lines[0].split("\t")
        for line in lines[1:]:
            row = dict(zip(header, line.split("\t")))
            scale = {"us": 1e3, "ms": 1e6, "s": 1e9}.get(row.get("unit", ""), 1.0)
            zeebra = float(row.get("zeebra", row.get("zeebra_ns"))) * scale
            ark = float(row.get("ark", row.get("ark_ns"))) * scale
            key = (row["field"], row["op"], row.get("size", ""))
            groups[group][key].append((zeebra, ark, float(row["median_round_ratio"])))
    return groups


def med(cells, i):
    return statistics.median(c[i] for c in cells)


def ns(x):
    for unit, div in (("s", 1e9), ("ms", 1e6), ("µs", 1e3)):
        if x >= div:
            return f"{x / div:.3g} {unit}"
    return f"{x:.3g} ns"


def read(ratio):
    if ratio <= 0.95:
        return f"ahead, {1 / ratio:.2f}x"
    if ratio < 1.05:
        return "parity"
    text = f"behind, {ratio:.2f}x"
    return f"**{text}**" if ratio >= 1.2 else text


def ordered(keys):
    seen = []
    for k in keys:
        if k not in seen:
            seen.append(k)
    return seen


def size_key(s):
    return int(s.split("^")[1]) if "^" in s else 0


def field_table(group, title):
    print(f"## {title}\n")
    print("Median over the processes of each arm's per-process minimum; the ratio is the median of")
    print("the per-process paired ratios (`zeebra / ark`).\n")
    fields = ordered(k[0] for k in group)
    print("| Op | " + " | ".join(f"{f} Zeebra | {f} ark | {f} ratio" for f in fields) + " | Read |")
    print("|---|" + "---:|" * (3 * len(fields)) + "---|")
    for op in ordered(k[1] for k in group):
        cells, ratios = [], []
        for f in fields:
            c = group[(f, op, "")]
            ratios.append(med(c, 2))
            cells += [ns(med(c, 0)), ns(med(c, 1)), f"{med(c, 2):.2f}"]
        print(f"| `{op}` | " + " | ".join(cells) + f" | {read(statistics.geometric_mean(ratios))} |")
    print()


def asm_table(asm, noasm):
    print("## The asm pair (both binaries built with `-C target-cpu=native`)\n")
    print("`ark asm / ark` is the asm binary's ark time over the no-asm binary's: what the assembly")
    print("buys arkworks. The Zeebra ratios are each read inside one binary.\n")
    fields = ordered(k[0] for k in asm)
    print("| Op | " + " | ".join(f"{f} zeebra/ark | {f} zeebra/ark-asm | {f} ark asm/ark" for f in fields) + " |")
    print("|---|" + "---:|" * (3 * len(fields)))
    for op in ordered(k[1] for k in asm):
        cells = []
        for f in fields:
            a, n = asm[(f, op, "")], noasm[(f, op, "")]
            cells += [f"{med(n, 2):.2f}", f"{med(a, 2):.2f}", f"{med(a, 1) / med(n, 1):.2f}"]
        print(f"| `{op}` | " + " | ".join(cells) + " |")
    print()


def poly_tables(group):
    print("## Transforms and polynomials, serial (`poly_vs_arkworks`)\n")
    by_field = ordered(k[0] for k in group)
    wide = [f for f in by_field if f in ("bn254_fr", "bls12_381_fr")]
    small = [f for f in by_field if f not in wide]
    for fields, label in ((wide, "254/255-bit"), (small, "word-size")):
        ops = ordered(k[1] for k in group if k[0] in fields)
        for op in ops:
            print(f"**`{op}`** ({label})\n")
            present = [f for f in fields if any(k[0] == f and k[1] == op for k in group)]
            verdict = fields is wide  # the word-size columns are two different ark types
            print("| n | " + " | ".join(f"{f} Zeebra | {f} ark | {f} ratio" for f in present)
                  + (" | Read |" if verdict else " |"))
            print("|---|" + "---:|" * (3 * len(present)) + ("---|" if verdict else ""))
            sizes = sorted({k[2] for k in group if k[1] == op and k[0] in present}, key=size_key)
            for n in sizes:
                cells, ratios = [], []
                for f in present:
                    c = group.get((f, op, n))
                    if not c:
                        cells += ["", "", ""]
                        continue
                    ratios.append(med(c, 2))
                    cells += [ns(med(c, 0)), ns(med(c, 1)), f"{med(c, 2):.2f}"]
                tail = f" | {read(statistics.geometric_mean(ratios))} |" if verdict else " |"
                print(f"| {n} | " + " | ".join(cells) + tail)
            print()


def par_tables(groups):
    print("## `ark-poly` with `parallel` (Zeebra serial against ark at 1, 8 and 16 workers)\n")
    print("Each ratio is `zeebra / ark` inside one process; Zeebra is serial in all of them.\n")
    workers = [w for w in (1, 8, 16) if f"par-w{w}" in groups]
    base = groups[f"par-w{workers[0]}"]
    for f in ordered(k[0] for k in base):
        for op in ordered(k[1] for k in base if k[0] == f):
            print(f"**`{op}`**, {f}\n")
            print("| n | Zeebra | " + " | ".join(f"ark {w}w | ratio" for w in workers) + " |")
            print("|---|---:|" + "---:|---:|" * len(workers))
            sizes = {k[2] for w in workers for k in groups[f"par-w{w}"] if k[:2] == (f, op)}
            for n in sorted(sizes, key=size_key):
                zs = [c[0] for w in workers for c in groups[f"par-w{w}"].get((f, op, n), [])]
                cells = [ns(statistics.median(zs))]
                for w in workers:
                    c = groups[f"par-w{w}"].get((f, op, n))
                    cells += [ns(med(c, 1)), f"{med(c, 2):.2f}"] if c else ["", ""]
                print(f"| {n} | " + " | ".join(cells) + " |")
            print()


def square_table(raw):
    cells = collections.defaultdict(list)
    for path in sorted(pathlib.Path(raw).glob("square-p*.tsv")):
        for line in path.read_text().splitlines()[1:]:
            field, kernel, arm, value = line.split("\t")
            cells[(kernel, arm, field)].append(float(value))
    if not cells:
        return
    print("## The shipped squaring against `mul(a, a)` (`field_square`, ns/op)\n")
    print("Median over the processes of the per-process minimum.\n")
    fields = ordered(k[2] for k in cells)
    print("| Kernel | Arm | " + " | ".join(fields) + " |")
    print("|---|---|" + "---:|" * len(fields))
    for kernel, arm in ordered((k[0], k[1]) for k in cells):
        row = " | ".join(f"{statistics.median(cells[(kernel, arm, f)]):.5g}" for f in fields)
        print(f"| `{kernel}` | `{arm}` | {row} |")
    print()


def main():
    groups = load(sys.argv[1])
    print("<!-- generated: summarize.py raw > tables.md -->\n")
    if "field" in groups:
        field_table(groups["field"], "Field operations (`field_vs_arkworks`, ISA floor build)")
    if "asm" in groups and "noasm" in groups:
        asm_table(groups["asm"], groups["noasm"])
    if "poly" in groups:
        poly_tables(groups["poly"])
    if any(g.startswith("par-w") for g in groups):
        par_tables(groups)
    square_table(sys.argv[1])


if __name__ == "__main__":
    main()
