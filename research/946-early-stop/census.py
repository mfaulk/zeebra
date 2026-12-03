#!/usr/bin/env python3
"""#946: when could the signature engine have stopped, and what would detecting it have cost?

    census.py run --bin SIG_F4_STUDY --out records.jsonl [--row SUBSTRING]
    census.py tables records.jsonl.gz

`run` makes one fresh process per row, one worker, and a conventional F4 run whose basis digest must
agree; `tables` prints the note's tables. Every figure is a count, so none depends on the machine.
"""

import argparse
import gzip
import json
import subprocess

# Products a side check may spend before it stops; its counts are then lower bounds.
LIMIT = 2_000_000_000

BIG = ["--live-gib", "24", "--matrix-side", "20000000"]
ROWS = [
    # The published ladder's MQ10, sparse, at its two primes; other rungs of the same generator.
    ("mq-sparse-8", "gf32003", "mq-random-8-s8", ["--generate"]),
    ("mq-sparse-9", "gf32003", "mq-random-9-s9", ["--generate"]),
    ("MQ10 (ladder)", "gf32003", "mq-random-10", []),
    ("MQ10 (ladder)", "m31", "mq-random-10", []),
    *((f"mq-sparse-10 s{k}", "m31", f"mq-random-10-s{k}", ["--generate"]) for k in range(1, 7)),
    ("mq-sparse-11", "m31", "mq-random-11-s11", ["--generate", *BIG]),
    ("mq-sparse-12", "m31", "mq-random-12-s12", ["--generate", *BIG]),
    # The wide corpus's MQ rows: n dense quadrics in n variables.
    ("MQ10 (wide)", "wide64", "mq-random-10", []),
    ("MQ11 (wide)", "wide64", "mq-random-11", []),
    ("MQ12 (wide)", "wide64", "mq-random-12", BIG),
    ("mq-dense-12 (m = 2n)", "gf32003", "mq-dense-12-s1", ["--generate"]),
    ("Katsura-9", "wide64", "katsura-9", ["--generate"]),
    ("Katsura-10", "wide64", "katsura-10", ["--generate"]),
    ("Katsura-11", "wide64", "katsura-11", ["--generate"]),
    ("Eco-10", "wide64", "eco-10", ["--generate"]),
    ("Eco-11", "wide64", "eco-11", ["--generate"]),
    ("Eco-12", "wide64", "eco-12", ["--generate"]),
    ("Cyclic-6", "goldilocks", "cyclic-6", ["--generate"]),
    ("Cyclic-7", "goldilocks", "cyclic-7", ["--generate"]),
    ("Noon-7", "wide64", "noon-7", ["--generate"]),
    ("Noon-8", "wide64", "noon-8", ["--generate"]),
    ("Bilinear 5x5", "m31", "bilinear-5x5-s1", ["--generate"]),
]


def study(binary, field, name, argv):
    command = [binary, "--field", field, "--name", name, "--digest-only", *argv]
    done = subprocess.run(command, capture_output=True, text=True)
    if done.returncode:
        raise SystemExit(f"{' '.join(command)}\n{done.stderr}")
    return json.loads(done.stdout)


def digest_of(report):
    return report["basis_m33"] or report["status"]


def run(a):
    with open(a.out, "a") as out:
        for row, field, name, argv in ROWS:
            if a.row not in f"{row}@{field}":
                continue
            sig = study(a.bin, field, name,
                        [*argv, "--engine", "sigf4", "--id-terms", "--early-stop", str(LIMIT)])
            s = sig["statistics"]
            u = s["usage"]
            split = s["split"]["batches"]
            if u["early_stop"] is None:
                # The unit ideal: the engine stops at the constant, so there is no tail to read.
                print(row, field, "unit ideal, skipped", sig["basis_elements"], flush=True)
                continue
            assert len(split) == len(u["batches"]), row
            batches = [{
                "degree": b["degree"],
                "targets": b["targets"],
                "elements": b["elements_added"],
                "essential": b["essential_added"],
                "essential_targets": b["essential_targets"],
                "reducers": x["reducers"],
                "entries": x["entries"],
                "products": x["parallel_products"] + x["serial_reducer_products"]
                + x["cascade_products"],
            } for b, x in zip(u["batches"], split)]
            assert sum(b["products"] for b in batches) == s["coefficient_products"], row
            f4_args = [x for x in argv if x == "--generate"]
            f4 = study(a.bin, field, name, [*f4_args, "--engine", "f4", "--wall-s", "600"])
            record = {
                "row": row, "field": field, "name": name, "input": sig["digest"],
                "status": sig["status"], "basis_m33": digest_of(sig), "f4_basis_m33": digest_of(f4),
                "elements": u["elements"], "essential": u["essential"],
                "reduced": s["reduced_basis_elements"],
                "interreduction_products": s["interreduction_products"],
                "pairs_visited": s["pair_work"]["visited"],
                "batches": batches, "early_stop": u["early_stop"],
            }
            out.write(json.dumps(record, separators=(",", ":")) + "\n")
            out.flush()
            print(row, field, sig["status"], flush=True)


def load(path):
    opener = gzip.open if path.endswith(".gz") else open
    with opener(path, "rt") as f:
        return [json.loads(line) for line in f]


def pct(a, b):
    return f"{100 * a / b:.1f}%" if b else "–"


def big(x):
    return f"{x / 1e6:,.2f} M" if x >= 10_000 else f"{x:,}"


def after(batches, k, key):
    """The share of `key` in the batches past the first `k`."""
    return pct(sum(b[key] for b in batches[k:]), sum(b[key] for b in batches))


def last(batches, key):
    return max((i + 1 for i, b in enumerate(batches) if b[key]), default=0)


def tables(a):
    records = load(a.records)
    print("## Checks\n")
    for r in records:
        es = r["early_stop"]
        final = es["degrees"][-1]
        assert r["status"] == "complete" and r["essential"] == r["reduced"]
        assert final["leads_complete"] and final["essential"] == r["reduced"]
        assert es["plain_check"]["nonzero"] == 0
        for d in es["degrees"]:
            fired = d["obligations"]["chain_bound"] <= d["degree"]
            assert not fired or d["leads_complete"], (r["row"], d)
            assert d["side"] is None or d["side"]["nonzero"] == 0
    agree = sum(r["basis_m33"] == r["f4_basis_m33"] for r in records)
    other = [f"{r['row']}@{r['field']}: {r['f4_basis_m33']}" for r in records
             if r["basis_m33"] != r["f4_basis_m33"]]
    print(f"{len(records)} rows. Conventional F4's basis digest agrees on {agree}; "
          f"others: {other or 'none'}.")
    print("At every chain-bound stop the minimal leads equal the final basis's, and no side check "
          "met a nonzero remainder.\n")

    print("## The tail after the last essential element\n")
    print("| Row | Field | Elements / essential | Batches | Degrees | Last essential: batch (degree) "
          "| Targets after | Reducer rows after | Matrix entries after | Products after |")
    print("|---|---|--:|--:|--:|--:|--:|--:|--:|--:|")
    for r in records:
        b = r["batches"]
        k = last(b, "essential")
        targets = f"{sum(x['targets'] for x in b[k:])} of {sum(x['targets'] for x in b)}"
        print(f"| {r['row']} | {r['field']} | {r['elements']} / {r['essential']} | {len(b)} "
              f"| {b[0]['degree']}–{b[-1]['degree']} | {k} ({b[k - 1]['degree']}) | {targets} "
              f"| {after(b, k, 'reducers')} | {after(b, k, 'entries')} "
              f"| {after(b, k, 'products')} |")

    print("\n## Criterion 1: the chain bound\n")
    print("`last E–E` is the last batch that reduced a pair of two essential elements; F5+ and "
          "Roune–Stillman's first rule cannot stop before it. `bound` is the signature degree the "
          "final elements need, `lcm` F5B's bound by lcm degree. The detection columns sum every check "
          "made with work left, up to the stop: pairs visited, lcms examined before the first open "
          "one, and the lead-mask tests those make (one per element). `F5B reading` compares the "
          "lcm bound with the finished signature degree, which is not sound here: the first degree "
          "it would stop at, and whether the leads were complete.\n")
    print("| Row | Field | Batches | Last essential | Last E–E | lcm / bound | Fires after batch "
          "| Entries saved | Products saved | Detection: pairs | lcms | mask tests "
          "| Run entries / products | F5B reading |")
    print("|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|---|")
    for r in records:
        b, degrees = r["batches"], r["early_stop"]["degrees"]
        fired = next((d for d in degrees if d["obligations"]["chain_bound"] <= d["degree"]), None)
        o = degrees[-1]["obligations"]
        saves = fired is not None and fired["batches"] < len(b)
        where = str(fired["batches"]) if saves else "never early"
        checks = [d for d in degrees if d["batches"] < len(b)
                  and (not saves or d["batches"] <= fired["batches"])]
        cost = [d["obligations"] for d in checks]
        tests = sum(d["obligations"]["examined_lcms"] * d["elements"] for d in checks)
        top_input = degrees[0]["obligations"]["chain_bound"]
        f5b = next(d for d in degrees
                   if max(d["obligations"]["lcm_bound"], top_input) <= d["degree"]
                   or d is degrees[-1])
        reading = (f"degree {f5b['degree']}, {'complete' if f5b['leads_complete'] else '**wrong**'}"
                   if f5b["batches"] < len(b) else "never early")
        print(f"| {r['row']} | {r['field']} | {len(b)} | {last(b, 'essential')} "
              f"| {last(b, 'essential_targets')} | {o['lcm_bound']} / {o['chain_bound']} | {where} "
              f"| {after(b, fired['batches'], 'entries') if saves else '0'} "
              f"| {after(b, fired['batches'], 'products') if saves else '0'} "
              f"| {big(sum(o['pairs'] for o in cost))} "
              f"| {big(sum(o['examined_lcms'] for o in cost))} | {big(tests)} "
              f"| {big(sum(x['entries'] for x in b))} / {big(sum(x['products'] for x in b))} "
              f"| {reading} |")

    print("\n## Criterion 2: the side check\n")
    print("`signature-aided` reduces only what the chain bound leaves open, at the first finished "
          "degree whose leads are complete, and its tail starts there. `plain` is Roune–Stillman "
          "B.4 on the essential elements alone; its tail is everything after the last essential "
          "element. `>` marks a check stopped at its product limit.\n")
    print("| Row | Field | Run products | Tail (aided) | S-polynomials (aided) | Products (aided) "
          "| ÷ tail | Tail (plain) | S-polynomials (plain) | Products (plain) | ÷ tail | ÷ run |")
    print("|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|")
    for r in records:
        b, es = r["batches"], r["early_stop"]
        total = sum(x["products"] for x in b)
        d = next(d for d in es["degrees"] if d["leads_complete"])
        aided_tail = sum(x["products"] for x in b[d["batches"]:])
        plain_tail = sum(x["products"] for x in b[last(b, "essential"):])
        side, plain = d["side"], es["plain_check"]

        def ratio(check, tail):
            mark = ">" if check["capped"] else ""
            return f"{mark}{check['products'] / tail:.1f}" if tail else "no tail"

        def cost(check):
            return ("> " if check["capped"] else "") + big(check["products"])

        print(f"| {r['row']} | {r['field']} | {big(total)} | {big(aided_tail)} "
              f"| {d['obligations']['open']} | {cost(side)} | {ratio(side, aided_tail)} "
              f"| {big(plain_tail)} | {es['plain']['open']} | {cost(plain)} "
              f"| {ratio(plain, plain_tail)} | {ratio(plain, total)} |")

    print("\n## MQ10 (ladder) by batch, GF(32003)\n")
    r = next(r for r in records if r["name"] == "mq-random-10" and r["field"] == "gf32003")
    by_batch = {d["batches"]: d for d in r["early_stop"]["degrees"]}
    print("| Batch | Degree | Targets (E–E) | Elements (essential) | Reducer rows | Entries "
          "| Products | Finished degree | Chain bound | Open S-polynomials |")
    print("|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|")
    for i, b in enumerate(r["batches"]):
        d = by_batch.get(i + 1)
        tail = (f"{d['degree']} | {d['obligations']['chain_bound']} | {d['obligations']['open']}"
                if d else "– | – | –")
        print(f"| {i + 1} | {b['degree']} | {b['targets']} ({b['essential_targets']}) "
              f"| {b['elements']} ({b['essential']}) | {b['reducers']:,} | {big(b['entries'])} "
              f"| {big(b['products'])} | {tail} |")


def main():
    p = argparse.ArgumentParser()
    sub = p.add_subparsers(required=True)
    r = sub.add_parser("run")
    r.add_argument("--bin", required=True)
    r.add_argument("--out", required=True)
    r.add_argument("--row", default="")
    r.set_defaults(call=run)
    t = sub.add_parser("tables")
    t.add_argument("records")
    t.set_defaults(call=tables)
    a = p.parse_args()
    a.call(a)


if __name__ == "__main__":
    main()
