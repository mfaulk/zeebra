#!/usr/bin/env python3
"""#1638: final interreduction and bookkeeping by part, and what each part's units wait on.

    census.py run --matrix M34_MATRIX --catalog CATALOG --out RECORDS.jsonl.gz
    census.py table RECORDS.jsonl.gz          # tables.md

`run` takes each row three times at one worker and once at eight (`m34_matrix --engine sig
--stages`, built with `research-stage-census`), and three times more at one worker with
`--interreduction-lane`, which sweeps final interreduction in the 31-bit lane (#1571, off by
default). The counts are deterministic: `table` refuses records whose counts differ between
reads, between worker counts or between the two sweeps. The clocks are a laptop's and
are used for each part's share of its stage only; a clock is the least of the three one-worker
reads.

A bound is a stage's time with its independent units on eight workers, as a fraction of its
one-thread time.
"""

import argparse
import gzip
import json
import subprocess
import sys

ROWS = [
    ("mq-full-12-s0@m31", "dense MQ-12"),
    ("gen-chandrasekhar-h-13@m31", "Chandrasekhar-H 13"),
    ("katsura-13@m31", "Katsura-13"),
    ("eco-13@m31", "Eco-13"),
]
READS = 3
W = 8

# Seconds at 8 workers on the bench host: docs/research/m39-t-scaling-attribution.md §3
# (job 88a6d46ee1f1, measured/1609-clocks): the call, final interreduction, bookkeeping. Not read here.
BENCH_AT_8 = {
    "mq-full-12-s0@m31": (2.718, 0.962, 0.069),
    "gen-chandrasekhar-h-13@m31": (9.698, 0.631, 4.458),
    "katsura-13@m31": (3.995, 0.354, 0.182),
    "eco-13@m31": (4.874, 0.254, 0.795),
}


def run(args):
    with gzip.open(args.out, "wt") as out:
        for system, _ in ROWS:
            for workers, reads, lane in ((1, READS, False), (W, 1, False), (1, READS, True)):
                for read in range(reads):
                    argv = [args.matrix, "--catalog", args.catalog, "--id", system]
                    argv += ["--engine", "sig", "--workers", str(workers), "--stages"]
                    argv += ["--interreduction-lane"] if lane else []
                    done = subprocess.run(argv, capture_output=True, text=True, check=True)
                    reply = json.loads(done.stdout)
                    record = {"id": system, "workers": workers, "read": read, "lane": lane}
                    for key in ("status", "basis_sha256", "batches", "counters", "stage_census"):
                        record[key] = reply[key]
                    out.write(json.dumps(record, sort_keys=True) + "\n")
                    print(system, workers, read, reply["status"], file=sys.stderr)


class Row:
    """One row's census: the counts, and each clock as the least of the one-worker reads."""

    def __init__(self, records):
        one = [r for r in records if r["workers"] == 1 and not r["lane"]]
        laned = [r for r in records if r["lane"]]
        assert len(one) == READS and len(laned) == READS and len(records) == 2 * READS + 1
        first = one[0]["stage_census"]
        self.fields = first["round_fields"]
        clocks = [k for k, name in enumerate(self.fields) if name.endswith("_ns")]
        counts = [k for k, name in enumerate(self.fields) if not name.endswith("_ns")]
        for record in records:
            assert record["status"] == "complete"
            assert record["basis_sha256"] == one[0]["basis_sha256"]
            census = record["stage_census"]
            same = [[r[k] for k in counts] for r in census["rounds"]]
            assert same == [[r[k] for k in counts] for r in first["rounds"]], record["id"]
            inter, base = census["interreduction"], first["interreduction"]
            for key in ("seeds", "seed_terms", "columns", "rounds", "seed_products"):
                assert inter[key] == base[key], (record["id"], key)
            calls = [index[0] for index in census["store_by_index"]]
            assert calls == [index[0] for index in first["store_by_index"]], record["id"]
        self.rounds = first["rounds"]
        self.total = {}
        for k, name in enumerate(self.fields):
            if k in counts:
                self.total[name] = sum(r[k] for r in self.rounds)
            else:
                reads = [sum(r[k] for r in rec["stage_census"]["rounds"]) for rec in one]
                self.total[name] = min(reads)
        self.inter = dict(first["interreduction"])
        self.inter_lane = dict(first["interreduction"])
        for key in ("closure_ns", "order_ns", "lane_ns", "sweep_ns", "build_ns"):
            self.inter[key] = min(rec["stage_census"]["interreduction"][key] for rec in one)
            self.inter_lane[key] = min(r["stage_census"]["interreduction"][key] for r in laned)
        assert clocks
        # Each signature index's store calls: how many, and the least of the reads' nanoseconds.
        self.by_index = [
            (index[0], min(rec["stage_census"]["store_by_index"][k][1] for rec in one))
            for k, index in enumerate(first["store_by_index"])
        ]
        assert sum(c for c, _ in self.by_index) == self.total["queries"] + self.total["inserts"]

    def column(self, name):
        k = self.fields.index(name)
        return [r[k] for r in self.rounds]

    # Final interreduction.

    def inter_parts(self, lane=False):
        i = self.inter_lane if lane else self.inter
        return [i[k] for k in ("closure_ns", "order_ns", "lane_ns", "sweep_ns", "build_ns")]

    def sweep_floor(self):
        products = self.inter["seed_products"]
        return max(1 / W, max(products) / sum(products))

    def closure_inserts(self):
        """The closure's table lookups that insert: a column is interned once, a term each time."""
        i = self.inter
        terms = i["seed_terms"] + sum(r[2] for r in i["rounds"])
        return i["columns"] / terms

    def inter_bounds(self, lane=False):
        closure, order, lane, sweep, build = self.inter_parts(lane)
        whole = closure + order + lane + sweep + build
        rest = (lane + build) / W + sweep * self.sweep_floor()
        a = closure + order + rest
        share = self.closure_inserts()
        b = closure * (share + (1 - share) / W) + order + rest
        return a / whole, b / whole

    # Bookkeeping.

    def book_parts(self):
        t = self.total
        store = t["store_serial_ns"]
        arithmetic = max(t["pair_loop_ns"] - store, 0)
        return {
            "sort": t["select_sort_ns"],
            "criteria": t["select_criteria_ns"],
            "rank": t["rank_ns"],
            "arithmetic": arithmetic,
            "store": store,
            "rest": t["insert_rest_ns"],
        }

    def book_bounds(self):
        t, p = self.total, self.book_parts()
        whole = sum(p.values())
        serial = p["sort"] + p["rank"] + p["rest"]
        team = (p["criteria"] + p["arithmetic"]) / W
        # A: the store's reads on the team, its inserts in order on one thread.
        a = serial + team + t["store_inserts_ns"]
        a += (t["store_queries_before_ns"] + t["store_recheck_ns"]) / W
        # B: an insert the starting store covers is refused by a read, on the team.
        b = serial + team + t["store_inserts_passing_ns"]
        b += (t["store_queries_before_ns"] + t["store_recheck_ns"] + t["store_insert_checks_ns"]) / W
        # C: B with the pending pairs sorted on the team.
        c = b - p["sort"] + p["sort"] / W
        # D: each index's calls in the engine's order on one worker, the indices side by side.
        # Scaled to the whole replay, which the per-index replays add up to only nearly.
        times = [ns for _, ns in self.by_index]
        d = serial + team + p["store"] * max(1 / W, max(times) / sum(times))
        return a / whole, b / whole, c / whole, d / whole


def load(path):
    by = {}
    for line in gzip.open(path, "rt"):
        record = json.loads(line)
        by.setdefault(record["id"], []).append(record)
    return {system: Row(by[system]) for system, _ in ROWS}


def pct(part, whole):
    return f"{100 * part / whole:.1f}%" if whole else "n/a"


def ms(ns):
    return f"{ns / 1e6:,.1f}"


def table(args):
    rows = load(args.records)
    out = []
    out.append("# #1638: final interreduction and bookkeeping, by part")
    out.append("")
    out.append("Generated by `census.py table records.jsonl.gz`. Do not edit.")
    out.append("")
    out.append("Counts are the same in every read, at 1 and 8 workers, and with the sweep in the lane;")
    out.append("`census.py` asserts it.")
    out.append("Milliseconds are a laptop's, the least of three one-worker reads, from a build that")
    out.append("logs every store call: they give shares, not seconds to quote.")
    out.append("")
    out.append("## 1. Final interreduction: the matrix")
    out.append("")
    out.append("| Row | Seeds | Reducer rows | Columns | Closure rounds | Terms | Lookups that insert |")
    out.append("|---|---:|---:|---:|---:|---:|---:|")
    for system, label in ROWS:
        r = rows[system]
        i = r.inter
        reducers = sum(x[1] for x in i["rounds"])
        terms = i["seed_terms"] + sum(x[2] for x in i["rounds"])
        out.append(
            f"| {label} | {i['seeds']:,} | {reducers:,} | {i['columns']:,} | {len(i['rounds'])} "
            f"| {terms:,} | {100 * r.closure_inserts():.1f}% |"
        )
    out.append("")
    out.append("## 2. Final interreduction: the parts")
    out.append("")
    out.append("| Row | Closure | Order | Lane | Sweep | Build | Stage, ms |")
    out.append("|---|---:|---:|---:|---:|---:|---:|")
    for system, label in ROWS:
        parts = rows[system].inter_parts()
        whole = sum(parts)
        out.append(f"| {label} | " + " | ".join(pct(p, whole) for p in parts) + f" | {ms(whole)} |")
    out.append("")
    out.append("## 3. Final interreduction: the sweep's seeds")
    out.append("")
    out.append("No seed's sweep reads another's result. *Largest* is the largest seed's share of the")
    out.append("sweep's products: the sweep's floor on any number of workers.")
    out.append("")
    out.append("| Row | Seeds | Products | Largest seed | Largest | Largest 8 together |")
    out.append("|---|---:|---:|---:|---:|---:|")
    for system, label in ROWS:
        products = sorted(rows[system].inter["seed_products"], reverse=True)
        whole = sum(products)
        out.append(
            f"| {label} | {len(products):,} | {whole:,} | {products[0]:,} "
            f"| {pct(products[0], whole)} | {pct(sum(products[:8]), whole)} |"
        )
    out.append("")
    out.append("## 4. Final interreduction: the bound at 8 workers")
    out.append("")
    out.append("**A**: the sweep, the lane conversion and the build on the team; the closure and the")
    out.append("column order on one thread. **B**: A, with the closure's lookups that do not insert on")
    out.append("the team as well.")
    out.append("")
    out.append("| Row | A | B | Stage at A | at B |")
    out.append("|---|---:|---:|---:|---:|")
    for system, label in ROWS:
        a, b = rows[system].inter_bounds()
        out.append(f"| {label} | {a:.3f} | {b:.3f} | {1 / a:.1f}× | {1 / b:.1f}× |")
    out.append("")
    out.append("With the sweep in the 31-bit lane (`interreduction_lane`, #1571, off by default). The")
    out.append("matrix, the seeds and their products are the same. *Stage* is over the field sweep's.")
    out.append("")
    out.append("| Row | Closure | Order | Lane | Sweep | Build | Stage, ms | Stage | A | Stage at A |")
    out.append("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    for system, label in ROWS:
        parts = rows[system].inter_parts(lane=True)
        whole = sum(parts)
        a, _ = rows[system].inter_bounds(lane=True)
        out.append(
            f"| {label} | " + " | ".join(pct(p, whole) for p in parts)
            + f" | {ms(whole)} | {whole / sum(rows[system].inter_parts()):.2f} | {a:.3f} | {1 / a:.1f}× |"
        )
    out.append("")
    out.append("## 5. Bookkeeping: the counts")
    out.append("")
    out.append("| Row | Batches | Elements | Pending pairs sorted | Distinct signatures | Rewriter calls | Pairs visited |")
    out.append("|---|---:|---:|---:|---:|---:|---:|")
    for system, label in ROWS:
        r = rows[system]
        t = r.total
        batches = sum(1 for x in r.column("targets") if x)
        out.append(
            f"| {label} | {batches} | {t['elements']:,} | {t['pending']:,} | {t['signatures']:,} "
            f"| {t['rewriter_calls']:,} | {t['pairs']:,} |"
        )
    out.append("")
    out.append("## 6. Bookkeeping: the syzygy store's calls in the pair loop")
    out.append("")
    out.append("*Before* is the store as it stood when the batch's insertion began. A query it covers")
    out.append("and an insert it covers read nothing the round writes.")
    out.append("")
    out.append("| Row | Queries | Covered before | Covered in the round | Pushed | of them covered later | Inserts | Covered before | Kept |")
    out.append("|---|---:|---:|---:|---:|---:|---:|---:|---:|")
    for system, label in ROWS:
        t = rows[system].total
        q, n = t["queries"], t["inserts"]
        out.append(
            f"| {label} | {q:,} | {pct(t['covered_before'], q)} | {pct(t['covered_in_round'], q)} "
            f"| {pct(t['pushed'], q)} | {pct(t['pushed_covered_later'], t['pushed'])} | {n:,} "
            f"| {pct(t['inserts_covered_before'], n)} | {pct(t['inserts_kept'], n)} |"
        )
    out.append("")
    out.append("## 7. Bookkeeping: the parts")
    out.append("")
    out.append("*Arithmetic* is the pair loop less the store's calls replayed alone.")
    out.append("")
    out.append("| Row | Sort | Criteria | Rank | Pair arithmetic | Store calls | Rest | Stage, ms |")
    out.append("|---|---:|---:|---:|---:|---:|---:|---:|")
    for system, label in ROWS:
        p = rows[system].book_parts()
        whole = sum(p.values())
        cells = [p[k] for k in ("sort", "criteria", "rank", "arithmetic", "store", "rest")]
        out.append(f"| {label} | " + " | ".join(pct(c, whole) for c in cells) + f" | {ms(whole)} |")
    out.append("")
    out.append("## 8. Bookkeeping: the store's calls, replayed")
    out.append("")
    out.append("Milliseconds. *Serial* is the calls in the engine's order. The others are the pieces of")
    out.append("a two-phase schedule: reads against the store before, the inserts that pass, and the")
    out.append("passing queries read again against the store after.")
    out.append("")
    out.append("| Row | Serial | Inserts alone | Queries before | Recheck | Insert checks | Inserts that pass |")
    out.append("|---|---:|---:|---:|---:|---:|---:|")
    for system, label in ROWS:
        t = rows[system].total
        keys = ("store_serial_ns", "store_inserts_ns", "store_queries_before_ns", "store_recheck_ns",
                "store_insert_checks_ns", "store_inserts_passing_ns")
        out.append(f"| {label} | " + " | ".join(ms(t[k]) for k in keys) + " |")
    out.append("")
    out.append("## 9. Bookkeeping: the store's calls by signature index")
    out.append("")
    out.append("The store is one bucket an index, and a call reads and writes its own bucket only.")
    out.append("*Sum* is every index's calls replayed alone, over the whole replay of §8.")
    out.append("")
    out.append("| Row | Indices | Largest index's calls | Largest index's time | Largest 2 | Sum / serial |")
    out.append("|---|---:|---:|---:|---:|---:|")
    for system, label in ROWS:
        r = rows[system]
        calls = sorted((c for c, _ in r.by_index), reverse=True)
        times = sorted((ns for _, ns in r.by_index), reverse=True)
        out.append(
            f"| {label} | {len(times)} | {pct(calls[0], sum(calls))} | {pct(times[0], sum(times))} "
            f"| {pct(sum(times[:2]), sum(times))} | {sum(times) / r.total['store_serial_ns']:.2f} |"
        )
    out.append("")
    out.append("## 10. Bookkeeping: the bound at 8 workers")
    out.append("")
    out.append("**A**: the criteria, the pair arithmetic and the store's reads on the team; the sort,")
    out.append("the ranks and the store's inserts on one thread. **B**: A, with an insert the store")
    out.append("before covers refused on the team. **C**: B, with the sort on the team. **D**: the")
    out.append("criteria and the pair arithmetic on the team, and each index's store calls in the")
    out.append("engine's order on one worker; the sort and the ranks on one thread.")
    out.append("")
    out.append("| Row | A | B | C | D | Stage at A | at B | at C | at D |")
    out.append("|---|---:|---:|---:|---:|---:|---:|---:|---:|")
    for system, label in ROWS:
        bounds = rows[system].book_bounds()
        out.append(
            f"| {label} | " + " | ".join(f"{b:.3f}" for b in bounds) + " | "
            + " | ".join(f"{1 / b:.1f}×" for b in bounds) + " |"
        )
    out.append("")
    out.append("## 11. The bounds on the bench host's 8-worker call")
    out.append("")
    out.append("The bench host's seconds at 8 workers (`m39-t-scaling-attribution.md` §3), with each")
    out.append("stage's seconds multiplied by a laptop bound: an estimate across two machines. The")
    out.append("gain is the call's, with that one stage at its bound and nothing else moved.")
    out.append("")
    out.append("| Row | Call | Interreduction | at A | Call gains | Bookkeeping | at A | at C | Call gains at A | at C |")
    out.append("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    for system, label in ROWS:
        call, inter, book = BENCH_AT_8[system]
        ia, _ = rows[system].inter_bounds()
        ba, _, bc, _ = rows[system].book_bounds()
        gain = lambda saved: f"{call / (call - saved):.2f}×"
        out.append(
            f"| {label} | {call:.3f} | {inter:.3f} | {inter * ia:.3f} | {gain(inter * (1 - ia))} "
            f"| {book:.3f} | {book * ba:.3f} | {book * bc:.3f} | {gain(book * (1 - ba))} "
            f"| {gain(book * (1 - bc))} |"
        )
    print("\n".join(out))


def main():
    parser = argparse.ArgumentParser()
    commands = parser.add_subparsers(dest="command", required=True)
    runner = commands.add_parser("run")
    runner.add_argument("--matrix", required=True)
    runner.add_argument("--catalog", required=True)
    runner.add_argument("--out", required=True)
    runner.set_defaults(go=run)
    tabler = commands.add_parser("table")
    tabler.add_argument("records")
    tabler.set_defaults(go=table)
    args = parser.parse_args()
    args.go(args)


if __name__ == "__main__":
    main()
