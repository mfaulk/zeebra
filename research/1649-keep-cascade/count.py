"""#1649: what `keep_cascade` keeps, and what it leaves discarded. Counts, not timings.

    count.py run --matrix M34_MATRIX --catalog CATALOG --out RECORDS.jsonl [--quiet BENCH_JOB]
    count.py table RECORDS.jsonl > tables.md

`run` takes each row at 1 worker and, at 2, 4 and 8, with the switch off, on, and on with
`--band-cascade` (`m34_matrix --engine sig --stages`, built `--features research-sigf4`). It
keeps the reply's status, basis digest and counters, with every time and memory figure dropped.
`table` asserts the equalities the note states before it prints anything.
"""
import argparse
import json
import subprocess
import sys

# (id, label, in #1637's count)
ROWS = [
    ("eco-12@m31", "Eco-12, 2^31 - 1", True),
    ("eco-13@m31", "Eco-13, 2^31 - 1", True),
    ("katsura-12@m31", "Katsura-12, 2^31 - 1", True),
    ("katsura-13@m31", "Katsura-13, 2^31 - 1", False),
    ("gen-chandrasekhar-h-13@m31", "Chandrasekhar-H 13, 2^31 - 1", False),
    ("mq-full-12-s0@m31", "dense MQ-12, 2^31 - 1", False),
    ("noon-9@m31", "Noon-9, 2^31 - 1", False),
    ("eco-13@babybear", "Eco-13, BabyBear", False),
    ("eco-13@koalabear", "Eco-13, KoalaBear", False),
    ("eco-13@w59", "Eco-13, 2^64 - 59", False),
    ("katsura-13@koalabear", "Katsura-13, KoalaBear", False),
    ("katsura-12@w59", "Katsura-12, 2^64 - 59", False),
]
WORKERS = [2, 4, 8]
ARMS = [("off", ["--no-keep-cascade"]), ("keep", ["--keep-cascade"]),
        ("keep+band", ["--keep-cascade", "--band-cascade"])]
# #1637's count at `3c2dab93` (docs/research/1637-eco-abandoned.md §3, §5): abandoned batches,
# those whose promoted rows all end zero, uncounted products, and the products in those batches.
PREDICTED = {
    "eco-12@m31": (8, 6, 522_651_540, 522_620_702),
    "eco-13@m31": (9, 7, 4_335_936_311, 4_335_884_275),
    "katsura-12@m31": (5, 0, 93_598_176, 0),
}
# Counters that depend on the schedule or the team, not on the rows made.
SCHEDULE = {"claim_announcement_waits", "claim_final_waits", "claim_peak_scratch_bytes",
            "claim_promotion_fallbacks", "claim_promotion_kept", "claim_discarded_products",
            "band_rows", "nonzero_rows"}


def find(reply, key):
    if isinstance(reply, dict):
        if key in reply:
            return reply[key]
        reply = list(reply.values())
    if isinstance(reply, list):
        for value in reply:
            got = find(value, key)
            if got is not None:
                return got
    return None


def run(args):
    # A stopped run is taken up where it stopped.
    try:
        taken = {(r["id"], r["workers"], r["arm"]) for r in map(json.loads, open(args.out))}
    except FileNotFoundError:
        taken = set()
    with open(args.out, "a") as out:
        for system, _, _ in ROWS:
            attempts = [(1, "off", [])] + [(w, arm, extra) for w in WORKERS for arm, extra in ARMS]
            for workers, arm, extra in attempts:
                if (system, workers, arm) in taken:
                    continue
                if args.quiet and subprocess.run(
                        [args.quiet, "quiet-needed"], capture_output=True).returncode == 0:
                    sys.exit("a publication job needs the machine: stopped")
                argv = [args.matrix, "--catalog", args.catalog, "--id", system, "--engine", "sig",
                        "--workers", str(workers), "--stages", "--wall-s", "1800"] + extra
                done = subprocess.run(argv, capture_output=True, text=True, check=True)
                reply = json.loads(done.stdout.strip().splitlines()[-1])
                counters = {k: v for k, v in find(reply, "counters").items()
                            if not k.endswith("_ns") and "bytes" not in k}
                record = {"id": system, "workers": workers, "arm": arm,
                          "status": find(reply, "status"),
                          "basis_sha256": find(reply, "basis_sha256"), "counters": counters}
                out.write(json.dumps(record, sort_keys=True) + "\n")
                out.flush()
                print(system, workers, arm, file=sys.stderr, flush=True)


def table(args):
    by = {}
    for line in open(args.records):
        record = json.loads(line)
        assert record["status"] == "complete", record["id"]
        by[(record["id"], record["workers"], record["arm"])] = record
    needed = [(1, "off")] + [(w, arm) for w in WORKERS for arm, _ in ARMS]
    rows = [row for row in ROWS if all((row[0], w, arm) in by for w, arm in needed)]

    def rows_made(record):
        return {k: v for k, v in record["counters"].items() if k not in SCHEDULE}

    for system, _, _ in rows:
        serial = by[(system, 1, "off")]
        for workers in WORKERS:
            off = by[(system, workers, "off")]
            for arm, _ in ARMS:
                record = by[(system, workers, arm)]
                c, o = record["counters"], off["counters"]
                assert record["basis_sha256"] == serial["basis_sha256"], (system, workers, arm)
                assert rows_made(record) == rows_made(off), (system, workers, arm)
                assert (c["claim_promotion_kept"] + c["claim_promotion_fallbacks"]
                        == o["claim_promotion_fallbacks"]), (system, workers, arm)
                for key in ("targets", "zero_rows", "reductions_to_zero", "reducer_rows",
                            "pairs_created", "elements_added", "signature_basis_elements",
                            "reduced_basis_elements", "batches"):
                    assert c[key] == serial["counters"][key], (system, workers, arm, key)
            # The counts do not depend on the worker count or on the cascade's band.
            for arm, _ in ARMS:
                a, b = by[(system, workers, arm)]["counters"], by[(system, 2, arm)]["counters"]
                for key in ("claim_promotion_kept", "claim_promotion_fallbacks",
                            "claim_discarded_products", "coefficient_products"):
                    assert a[key] == b[key], (system, workers, arm, key)
            keep, band = by[(system, workers, "keep")], by[(system, workers, "keep+band")]
            for key in ("claim_promotion_kept", "claim_discarded_products"):
                assert keep["counters"][key] == band["counters"][key], (system, workers, key)

    print("# #1649: what `keep_cascade` keeps\n")
    print("Generated by `count.py table`. Every figure is the same at 2, 4 and 8 workers and with")
    print("`--band-cascade`; the basis digest and every counter of the rows made equal the")
    print("switch-off run's, and the digest the one-worker run's (asserted).\n")
    print("## Batches kept and products discarded\n")
    print("| Row | Batches | Abandoned, off | Kept | Still abandoned | Discarded, off | "
          "Discarded, on | On / off | Counted products, on = off | Counted, 1 worker |")
    print("|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|")
    for system, label, _ in rows:
        off, on = by[(system, 8, "off")]["counters"], by[(system, 8, "keep")]["counters"]
        serial = by[(system, 1, "off")]["counters"]
        share = (f"{100 * on['claim_discarded_products'] / off['claim_discarded_products']:.3f}%"
                 if off["claim_discarded_products"] else "-")
        print(f"| {label} | {off['batches']} | {off['claim_promotion_fallbacks']} | "
              f"{on['claim_promotion_kept']} | {on['claim_promotion_fallbacks']} | "
              f"{off['claim_discarded_products']:,} | {on['claim_discarded_products']:,} | "
              f"{share} | {on['coefficient_products']:,} | {serial['coefficient_products']:,} |")
    print("\n## Against #1637's prediction\n")
    print("| Row | Abandoned: #1637, here | Kept: #1637, here | Discarded with the switch off: "
          "#1637, here | Left discarded: #1637's bound, here | Of it, promoted rows tried |")
    print("|---|--:|--:|--:|--:|--:|")
    for system, label, predicted in rows:
        if not predicted:
            continue
        abandoned, zero, uncounted, in_zero = PREDICTED[system]
        off, on = by[(system, 8, "off")]["counters"], by[(system, 8, "keep")]["counters"]
        # What is left is the cascade's products in the batches still abandoned, which the
        # switch-off run also discards, and the promoted rows tried before each was given up.
        tried = on["claim_discarded_products"] - (uncounted - in_zero)
        print(f"| {label} | {abandoned}, {off['claim_promotion_fallbacks']} | "
              f"{zero}, {on['claim_promotion_kept']} | "
              f"{uncounted:,}, {off['claim_discarded_products']:,} | "
              f"{uncounted - in_zero:,}, {on['claim_discarded_products']:,} | {tried:,} |")


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    commands = parser.add_subparsers(dest="command", required=True)
    runner = commands.add_parser("run")
    runner.add_argument("--matrix", required=True)
    runner.add_argument("--catalog", required=True)
    runner.add_argument("--out", required=True)
    runner.add_argument("--quiet", help="tools/bench-job: stop when a publication job is held")
    runner.set_defaults(call=run)
    tabler = commands.add_parser("table")
    tabler.add_argument("records")
    tabler.set_defaults(call=table)
    args = parser.parse_args()
    args.call(args)


if __name__ == "__main__":
    main()
