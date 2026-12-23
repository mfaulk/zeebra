#!/usr/bin/env python3
"""#2257: per-degree work of msolve 0.12.0 (default, and `--signature-f4 0`) and msolve 0.11.0,
beside Zeebra's default F4, on #1352's rows at GF(32003) and 2^31 - 1.

    counts.py run --example BIN --sig-study BIN --m012 COUNT_012 --m011 COUNT_011 \\
        --field gf32003|m31 --row ROW...
    counts.py table > tables.md

`run` writes each row's msolve input with the `small_prime_work` example (Chandrasekhar-H from
the campaign's generator, as #1352 did), runs the example for Zeebra's counts and each
`tools/external/msolve-count.py` copy for msolve's (`-t 1 -g 2 -v 2`), checks every arm's reduced
basis has the same size, and writes `records/<row>@<field>.json`. With `--sig-study` it also runs
Zeebra's signature engine (`sig_f4_study --engine sigf4`) on the same input, checked by digest,
and asks the opt-in entry point which route it would take. `table` regenerates `tables.md` from
the records alone.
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


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


msolve_count = load("msolve_count", ROOT / "tools/external/msolve-count.py")

# Rows and fields are #1352's. Its two held-out rows at 2^31 - 1 stay unread here as well.
ROWS = ["katsura-9", "katsura-10", "katsura-11", "cyclic-7", "cyclic-8", "eco-10", "eco-11",
        "eco-12", "mq-random-10", "mq-random-11", "mq-random-12", "chandrasekhar-h-10",
        "chandrasekhar-h-11", "chandrasekhar-h-12", "noon-8", "noon-9"]
HELD_OUT = {("katsura-10", "m31"), ("eco-11", "m31")}
# (record key, counting copy, extra flags, ZB_NO_LINEAR). The last two are isolating arms: the
# same run with the linear substitution and the tail reduction by linear elements skipped.
ARMS = [("m011", "m011", [], False),
        ("m012_f4", "m012", ["--signature-f4", "0"], False),
        ("m012", "m012", [], False),
        ("m012_f4_nolinear", "m012", ["--signature-f4", "0"], True),
        ("m012_nolinear", "m012", [], True)]
MAIN = ("m011", "m012_f4", "m012")
RC = re.compile(r"ZB_RC tries (\d+) hits (\d+) rows (\d+) bytes (\d+)")
LINEAR = re.compile(r"ZB_COUNT .* linear_substitutes (\d+) linear_tails (\d+)")

EVENT = re.compile(
    r"(?P<echelon>input in echelon form\s+(?P<er>\d+) x (?P<ec>\d+)\s+(?P<ed>[\d.]+)%)"
    r"|(?P<final>reduce final basis\s+(?P<fr>\d+) x (?P<fc>\d+)\s+(?P<fd>[\d.]+)%)"
    r"|(?:^\s*(?P<deg>\d+)\s+(?P<sel>\d+)\s+(?P<pairs>\d+)\s+(?P<rows>\d+) x (?P<cols>\d+)"
    r"\s+(?P<density>[\d.]+)%)"
    r"|(?P<new>\d+) new\s+(?P<zero>\d+) zero"
    r"|hands over to F4 \((?P<handover>[^)]*)\)", re.M)

WORK = ("forward_apps", "forward_products", "newpiv_apps", "newpiv_products", "final_apps",
        "final_products", "dense_apps", "dense_products", "sig_products")


def parse(log):
    """One msolve run: its rounds, the input's echelon form, the final reduction, the hand-over."""
    work = iter(msolve_count.rounds(log))
    rounds, echelon, final, handover, current = [], None, None, None, None
    for m in EVENT.finditer(log):
        if m["handover"] is not None:
            handover = dict(reason=m["handover"], after_rounds=len(rounds))
        elif m["new"] is not None:
            if current is None:
                raise ValueError("a new/zero line without a matrix before it")
            current.update(new=int(m["new"]), zero=int(m["zero"]))
            current = None
        else:
            if current is not None:
                raise ValueError(f"a matrix without its new/zero line before {m[0]!r}")
            w = next(work, None)
            if w is None:
                raise ValueError(f"no counted call for {m[0]!r}")
            if m["echelon"] is not None:
                shape = (m["er"], m["ec"], m["ed"])
                current = echelon = dict(kind="input-echelon")
            elif m["final"] is not None:
                shape = (m["fr"], m["fc"], m["fd"])
                current = final = dict(kind="final")
            else:
                shape = (m["rows"], m["cols"], m["density"])
                current = dict(kind="signature" if w["signature"] else "f4",
                               degree=int(m["deg"]), selected=int(m["sel"]), pairs=int(m["pairs"]))
                rounds.append(current)
            if w["final"] != (current["kind"] == "final"):
                raise ValueError(f"the counted call and the log line disagree at {m[0]!r}")
            rows, cols = int(shape[0]), int(shape[1])
            current.update(rows=rows, columns=cols, density=float(shape[2]),
                           nonzeros_est=round(rows * cols * float(shape[2]) / 100),
                           **{k: w[k] for k in WORK})
    if next(work, None) is not None or current is not None or final is None:
        raise ValueError("counted calls and log lines do not pair up")
    # A row cache reports where it is dropped: after the signature run, when a linear element
    # rewrites tails, and at the end. 0.11.0 has none.
    caches = []
    for m in RC.finditer(log):
        cache = dict(zip(("tries", "hits", "rows", "bytes"), map(int, m.groups())))
        # The signature run's cache is reported twice, once per holder of its pointer.
        if not caches or caches[-1] != cache:
            caches.append(cache)
    linear = LINEAR.search(log)
    return dict(rounds=rounds, input_echelon=echelon, final=final, handover=handover,
                row_caches=caches,
                linear_substitutes=int(linear[1]) if linear else 0,
                linear_tails=int(linear[2]) if linear else 0)


def products(call):
    """Coefficient products of one call, every phase: one per pivot entry applied."""
    return (call["forward_products"] + call["newpiv_products"] + call["final_products"]
            + call["sig_products"])


def run_products(arm):
    """An arm's products before its final reduction, the input's echelon form included."""
    extra = products(arm["input_echelon"]) if arm["input_echelon"] else 0
    return sum(products(r) for r in arm["rounds"]) + extra


def zeebra_products(z):
    return sum(b["forward"]["products"] + b["backward"]["products"] for b in z["batches"])


def zeebra_signature(args, row, digest, basis):
    """Zeebra's signature engine on the row, and the route `f4_signature`'s dispatch picks."""
    if row.startswith("chandrasekhar-h-"):
        if args.field != "m31":
            return None  # the catalog has no GF(32003) record
        name = ["--catalog", str(ROOT / "research/m34-public-corpus/catalog.json"),
                "--name", f"gen-{row}@p31"]
    else:
        seeded = f"{row}-s{row.rsplit('-', 1)[1]}" if row.startswith("mq-random-") else row
        name = ["--generate", "--name", seeded]
    call = [args.sig_study, "--field", args.field, *name, "--digest-only", "--wall-s", "900"]
    run = lambda engine: json.loads(subprocess.run(
        call + ["--engine", engine], check=True, capture_output=True, text=True).stdout)
    forced, entry = run("sigf4"), run("entry")
    if forced["digest"] != digest:
        raise SystemExit(f"{row}@{args.field}: the signature study read another input")
    out = dict(status=forced["status"], entry_route=entry["statistics"]["route"])
    if forced["status"] == "complete":
        if forced["basis_elements"] != basis:
            raise SystemExit(f"{row}@{args.field}: signature basis {forced['basis_elements']}")
        st = forced["statistics"]
        out.update({k: st[k] for k in ("batches", "zero_rows", "coefficient_products",
                                       "products_on_zero_rows", "interreduction_products")})
    return out


def run_row(args, row):
    counts_1352 = load("counts_1352", ROOT / "research/1352-small-prime-work/counts.py")
    with tempfile.TemporaryDirectory() as scratch:
        path = pathlib.Path(scratch) / f"{row}.ms"
        source = dict(kind="example")
        if row.startswith("chandrasekhar-h-"):
            text, digest = counts_1352.chandrasekhar_input(int(row.rsplit("-", 1)[1]), args.field)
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
        record = dict(row=row, field=args.field, source=source, zeebra=zeebra,
                      zeebra_default_stop=default_stop)
        for key, copy, flags, no_linear in ARMS:
            binary = pathlib.Path(getattr(args, copy))
            env = dict(LD_LIBRARY_PATH=str(binary.parents[1] / "src/neogb/.libs"),
                       PATH="/usr/bin:/bin", **(dict(ZB_NO_LINEAR="1") if no_linear else {}))
            log = subprocess.run([str(binary), "-f", str(path), "-o", "/dev/null", "-t", "1",
                                  "-g", "2", "-v", "2", *flags], check=True, capture_output=True,
                                 text=True, env=env)
            arm = parse(log.stdout + log.stderr)
            if arm["final"]["new"] != zeebra["basis"]:
                raise SystemExit(f"{row}@{args.field} {key}: basis {arm['final']['new']}, "
                                 f"Zeebra {zeebra['basis']}")
            if no_linear:
                # An isolating arm keeps its totals only.
                arm = dict(products=run_products(arm), rounds=len(arm["rounds"]),
                           zero=total(arm, "zero"), route=route(arm),
                           final_products=products(arm["final"]))
            record[key] = arm
        if args.sig_study:
            # A catalog row is identified by its normalized input, a generated one as read.
            digest = source.get("normalized_input_digest", zeebra["digest"])
            record["zeebra_signature"] = zeebra_signature(args, row, digest, zeebra["basis"])
    RECORDS.mkdir(exist_ok=True)
    (RECORDS / f"{row}@{args.field}.json").write_text(json.dumps(record, indent=1) + "\n")
    base = run_products(record["m011"])
    print(f"{row}@{args.field}: basis {zeebra['basis']}; 0.11.0 {base:,}; 0.12.0 F4 "
          f"{run_products(record['m012_f4']) / base:.2f}x; 0.12.0 default "
          f"{run_products(record['m012']) / base:.2f}x; Zeebra "
          f"{zeebra_products(zeebra) / base:.2f}x", flush=True)


def fmt(n):
    return f"{n:,}"


def ratio(a, b):
    return f"{a / b:.2f}×" if b else "—"


def route(arm):
    """Which engine did the rounds: all signature, all F4, or a hand-over and its reason."""
    kinds = {r["kind"] for r in arm["rounds"]}
    if arm["handover"]:
        return f"S→F4 ({arm['handover']['reason']}, after {arm['handover']['after_rounds']})"
    return "S" if kinds == {"signature"} else "F4"


def total(arm, key):
    return sum(r[key] for r in arm["rounds"])


def table(_args):
    records = [json.loads(p.read_text()) for p in sorted(RECORDS.glob("*.json"))]
    order = {row: i for i, row in enumerate(ROWS)}
    records.sort(key=lambda r: (r["field"], order[r["row"]]))
    print("""# msolve 0.12.0 against 0.11.0 and Zeebra: work by degree (#2257)

Generated by `counts.py table` from `records/`; do not edit by hand.

Z is Zeebra's default conventional F4 at one worker. The msolve arms are `-t 1 -g 2` (exact linear
algebra) through `tools/external/msolve-count.py`: 0.11.0, 0.12.0 with `--signature-f4 0`, and
0.12.0 as it ships. Products are coefficient products, one per pivot entry applied to a row; a
dense pivot row counts its span. Every total leaves out the final reduction of the basis and
includes 0.12.0's echelon form of the input. Route: S is the signature-based F4 to the end, F4 the
plain one, S→F4 a hand-over with msolve's stated reason and the rounds done before it. Z sig is
Zeebra's signature engine forced on the row (`sig_f4_study --engine sigf4`, its batch products
without its final interreduction), and "entry" the route `f4_signature`'s dispatch takes. † is
counted with F4's row and column caps raised tenfold.

## Totals

Every ratio is to msolve 0.11.0's products.
""")
    print("| row | field | basis | 0.11.0 products | 0.12.0 F4 | 0.12.0 default | route | Z | "
          "Z sig | entry | Z / 0.12.0 default | Z sig / 0.12.0 default |")
    print("|---|---|---:|---:|---:|---:|---|---:|---:|---|---:|---:|")
    for r in records:
        base, f4, default = (run_products(r[k]) for k in MAIN)
        z = zeebra_products(r["zeebra"])
        mark = " †" if r.get("zeebra_default_stop") else ""
        sig = r.get("zeebra_signature") or {}
        zs = sig.get("coefficient_products")
        print(f"| {r['row']}{mark} | {r['field']} | {r['zeebra']['basis']} | {fmt(base)} | "
              f"{ratio(f4, base)} | {ratio(default, base)} | {route(r['m012'])} | "
              f"{ratio(z, base)} | {ratio(zs, base) if zs else '—'} | "
              f"{sig.get('entry_route', '—')} | {ratio(z, default)} | "
              f"{ratio(zs, default) if zs else '—'} |")
    print("\n## Zero reductions, dense pivots and the final reduction\n")
    print("| row | field | zero rows 0.11.0 | F4 | default | Z | Z sig | dense share of F4's "
          "products | final reduction products 0.11.0 / F4 / default |")
    print("|---|---|---:|---:|---:|---:|---:|---:|---|")
    for r in records:
        f4 = run_products(r["m012_f4"])
        sig = r.get("zeebra_signature") or {}
        zeros = " | ".join(fmt(total(r[k], "zero")) for k in MAIN)
        print(f"| {r['row']} | {r['field']} | {zeros} | "
              f"{fmt(sum(b['zero_rows'] for b in r['zeebra']['batches']))} | "
              f"{fmt(sig['zero_rows']) if 'zero_rows' in sig else '—'} | "
              f"{total(r['m012_f4'], 'dense_products') / f4:.0%} | "
              f"{' / '.join(fmt(products(r[k]['final'])) for k in MAIN)} |")
    print("""
## The linear mechanisms and the row cache

"No linear" is the same arm with the substitution of linear generators and the tail reduction by
linear elements both skipped (`ZB_NO_LINEAR`), as a ratio to the arm with them. The cache columns
are msolve's own tries and hits: F4's row cache in the `--signature-f4 0` arm, and the signature
rounds' cache in the default arm.
""")
    print("| row | field | substitutes taken | tails rewritten (F4) | F4 no linear / F4 | "
          "default no linear / default | F4 cache tries | hits | signature cache tries | hits |")
    print("|---|---|---:|---:|---:|---:|---:|---:|---:|---:|")
    for r in records:
        f4, default = r["m012_f4"], r["m012"]
        fc = f4["row_caches"]
        sc = default["row_caches"][:1] if default["rounds"][0]["kind"] == "signature" else []
        share = lambda cs: (f"{fmt(sum(c['tries'] for c in cs))} | "
                            f"{sum(c['hits'] for c in cs) / sum(c['tries'] for c in cs):.0%}"
                            if sum(c["tries"] for c in cs) else "0 | —")
        print(f"| {r['row']} | {r['field']} | {f4['linear_substitutes']} | {f4['linear_tails']} | "
              f"{r['m012_f4_nolinear']['products'] / run_products(f4):.3f}× | "
              f"{r['m012_nolinear']['products'] / run_products(default):.3f}× | "
              f"{share(fc)} | {share(sc)} |")
    print("\n## Matrices over the run\n")
    print("| row | field | rounds 0.11.0 / F4 / default | rows 0.11.0 | rows F4 | rows default | "
          "cols F4 | nnz≈ F4 | nnz≈ default | selected 0.11.0 / F4 / default |")
    print("|---|---|---|---:|---:|---:|---:|---:|---:|---|")
    for r in records:
        arms = [r[k] for k in MAIN]
        base_rows, base_nnz = total(arms[0], "rows"), total(arms[0], "nonzeros_est")
        print(f"| {r['row']} | {r['field']} | {' / '.join(str(len(a['rounds'])) for a in arms)} | "
              f"{fmt(base_rows)} | {ratio(total(arms[1], 'rows'), base_rows)} | "
              f"{ratio(total(arms[2], 'rows'), base_rows)} | "
              f"{ratio(total(arms[1], 'columns'), total(arms[0], 'columns'))} | "
              f"{ratio(total(arms[1], 'nonzeros_est'), base_nnz)} | "
              f"{ratio(total(arms[2], 'nonzeros_est'), base_nnz)} | "
              f"{' / '.join(fmt(total(a, 'selected')) for a in arms)} |")
    for r in records:
        print(f"\n#### {r['row']} at {r['field']}\n")
        print("| deg | Z pairs | Z rows × cols | Z products | 0.11.0 rows × cols | 0.11.0 zero | "
              "0.11.0 products | F4 rows × cols | F4 zero | F4 products | default rows × cols | "
              "default zero | default products |")
        print("|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
        batches = r["zeebra"]["batches"]
        arms = [r[k] for k in MAIN]
        degrees = sorted({b["degree"] for b in batches}
                         | {x["degree"] for a in arms for x in a["rounds"]})
        for d in degrees:
            zb = [b for b in batches if b["degree"] == d]
            cells = [str(d), fmt(sum(b["pairs"] for b in zb)),
                     f"{fmt(sum(b['rows'] for b in zb))} × {fmt(sum(b['columns'] for b in zb))}",
                     fmt(zeebra_products(dict(batches=zb)))]
            for a in arms:
                rd = [x for x in a["rounds"] if x["degree"] == d]
                tag = "".join(sorted({"s" if x["kind"] == "signature" else "f" for x in rd}))
                cells += [f"{fmt(sum(x['rows'] for x in rd))} × "
                          f"{fmt(sum(x['columns'] for x in rd))}" + (f" {tag}" if rd else ""),
                          fmt(sum(x["zero"] for x in rd)), fmt(sum(products(x) for x in rd))]
            print("| " + " | ".join(cells) + " |")


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = parser.add_subparsers(dest="command", required=True)
    run = sub.add_parser("run")
    run.add_argument("--example", required=True)
    run.add_argument("--sig-study")
    run.add_argument("--m012", required=True)
    run.add_argument("--m011", required=True)
    run.add_argument("--field", required=True, choices=["gf32003", "m31"])
    run.add_argument("--row", nargs="+", required=True)
    sub.add_parser("table")
    args = parser.parse_args()
    if args.command == "table":
        return table(args)
    for row in args.row:
        if (row, args.field) in HELD_OUT:
            sys.exit(f"{row}@{args.field} is held out (#939)")
        run_row(args, row)


if __name__ == "__main__":
    main()
