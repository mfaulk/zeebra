#!/usr/bin/env python3
"""#1636: the dependency census of the signature engine's symbolic preprocessing.

    census.py run --matrix M34_MATRIX --study SIG_F4_STUDY --catalog CATALOG --out RECORDS.jsonl.gz
    census.py table RECORDS.jsonl.gz          # tables.md

`run` takes, for each row, the census at one worker and at eight (`m34_matrix --engine sig
--symbolic-census`, built with `research-symbolic-census`) and three reads of the stage's clocks by
part (`sig_f4_study --engine sigf4 --id-terms --lane`, built with `research-sigf4-split`). The
counts are deterministic; the clocks are a laptop's and give each part's share of the stage only.

`table` prints the counts and the bounds. A bound is the stage's time with some of its units run
on eight workers, as a fraction of its one-thread time; a unit's time is its part's clock over the
part's units, the same for every unit of a part.
"""

import argparse
import gzip
import json
import statistics
import subprocess
import sys

ROWS = [
    ("eco-13@m31", "Eco-13"),
    ("katsura-13@m31", "Katsura-13"),
    ("gen-chandrasekhar-h-13@m31", "Chandrasekhar-H 13"),
    ("mq-full-12-s0@m31", "dense MQ-12"),
    ("noon-9@m31", "Noon-9"),
]
LABEL = dict(ROWS)

# The symbolic stage's seconds at 8 workers on the bench host: docs/research/m39-t-scaling-attribution.md §3
# (job 88a6d46ee1f1, measured/1609-clocks). Not read here.
BENCH_SECONDS_AT_8 = {
    "eco-13@m31": 0.846,
    "katsura-13@m31": 1.535,
    "gen-chandrasekhar-h-13@m31": 2.264,
    "mq-full-12-s0@m31": 0.730,
    "noon-9@m31": 0.427,
}

WORKERS = 8
SPLIT_READS = 3
FIELDS = ["searches", "cached", "indexed", "examined", "rows", "terms", "longest_row", "inserts", "sightings"]


def reply(command):
    done = subprocess.run(command, capture_output=True, text=True, check=True)
    start = done.stdout.index("{")
    record = json.loads(done.stdout[start:])
    if record["status"] != "complete":
        sys.exit(f"{' '.join(command)}: {record['status']}")
    return record


def run(args):
    with gzip.open(args.out, "wt") as out:
        for row, _ in ROWS:
            for workers in (1, WORKERS):
                command = [args.matrix, "--catalog", args.catalog, "--id", row, "--engine", "sig"]
                command += ["--workers", str(workers), "--stages", "--symbolic-census"]
                record = reply(command)
                census = record["symbolic_census"]
                if census["round_fields"] != FIELDS:
                    sys.exit(f"round fields {census['round_fields']}")
                line = {
                    "row": row,
                    "kind": "census",
                    "workers": workers,
                    "basis_sha256": record["basis_sha256"],
                    "counters": {k: record["counters"][k] for k in ("batches", "targets", "reducer_rows")},
                    "batches": census["batches"],
                }
                out.write(json.dumps(line, separators=(",", ":")) + "\n")
                print(row, "census", workers, file=sys.stderr)
            for read in range(SPLIT_READS):
                command = [args.study, "--catalog", args.catalog, "--name", row, "--field", "m31"]
                command += ["--engine", "sigf4", "--id-terms", "--lane", "--digest-only"]
                record = reply(command)
                split = record["statistics"]["split"]["symbolic"]
                line = {"row": row, "kind": "split", "read": read}
                line.update({k: split[k] for k in ("total_ns", "reducer_search_ns", "multiply_ns", "interning_ns", "column_sort_ns", "searches", "terms")})
                out.write(json.dumps(line, separators=(",", ":")) + "\n")
                print(row, "split", read, file=sys.stderr)


def load(path):
    census, split = {}, {}
    with gzip.open(path, "rt") as lines:
        for line in lines:
            record = json.loads(line)
            if record["kind"] == "census":
                census[(record["row"], record["workers"])] = record
            else:
                split.setdefault(record["row"], []).append(record)
    return census, split


def rounds_of(record):
    """Each batch as a list of rounds, a round a dict by field name."""
    return [[dict(zip(FIELDS, r)) for r in batch["rounds"]] for batch in record["batches"]]


def total(batches, field, first=0, last=None):
    return sum(r[field] for batch in batches for r in batch[first:last])


def pct(part, whole):
    return f"{100 * part / whole:.1f}%" if whole else "n/a"


def by_rounds(batches, field, floor):
    """The units of `field` with every round's run on WORKERS workers and the rounds in turn, over
    the units run one at a time. A round takes at least `floor(round)` units' time."""
    serial = sum(r[field] for batch in batches for r in batch)
    spread = sum(max(r[field] / WORKERS, floor(r)) for batch in batches for r in batch if r[field])
    return spread / serial


def first_round_only(batches, field, free_rounds):
    """The same with only the first `free_rounds` rounds spread and the rest one at a time."""
    serial = sum(r[field] for batch in batches for r in batch)
    spread = 0.0
    for batch in batches:
        for k, r in enumerate(batch):
            spread += r[field] / WORKERS if k < free_rounds else r[field]
    return spread / serial


def shares(reads):
    """Each part's share of the stage's clock, the median over the reads."""
    def share(key):
        return statistics.median(r[key] / r["total_ns"] for r in reads)
    parts = {
        "search": share("reducer_search_ns"),
        "multiply": share("multiply_ns"),
        "interning": share("interning_ns"),
        "sort": share("column_sort_ns"),
    }
    parts["other"] = 1 - sum(parts.values())
    return parts


def table(args):
    census, split = load(args.records)
    out = []
    say = out.append

    say("## 1. The stage's units\n")
    say("| Row | batches | target rows | reducer rows | terms | columns | terms a column |")
    say("|---|--:|--:|--:|--:|--:|--:|")
    for row, label in ROWS:
        one = census[(row, 1)]
        batches = rounds_of(one)
        terms, columns = total(batches, "terms"), sum(b["columns"] for b in one["batches"])
        targets, reducers = total(batches, "rows", 0, 1), total(batches, "rows", 1)
        assert reducers == one["counters"]["reducer_rows"]
        # The engine also counts a promoted reducer row (#961) a target; it was built a reducer.
        assert targets <= one["counters"]["targets"] and len(batches) == one["counters"]["batches"]
        assert total(batches, "searches") == columns == total(batches, "sightings")
        assert terms + reducers == sum(b["handles"] for b in one["batches"])
        say(f"| {label} | {len(batches)} | {targets:,} | {reducers:,} | {terms:,} | {columns:,} | {terms / columns:,.0f} |")
    say("")
    say("A term is one monomial product and one table lookup, and is renumbered once after the sort.")
    say("A reducer row's lead is the column that was searched: it is renumbered and not counted a term.")
    say("A column is searched once and sorted once.\n")

    say("## 2. One worker against eight\n")
    say("| Row | census at 8 workers | basis digest |")
    say("|---|---|---|")
    for row, label in ROWS:
        one, eight = census[(row, 1)], census[(row, WORKERS)]
        same = "equal, batch for batch" if one["batches"] == eight["batches"] else f"differs: {len(eight['batches'])} batches against {len(one['batches'])}"
        digest = "equal" if one["basis_sha256"] == eight["basis_sha256"] else "DIFFERS"
        say(f"| {label} | {same} | {digest} |")
    say("")

    say("## 3. Rounds: the dependency chain\n")
    say("Round 0 builds the targets. Round k searches the columns first seen in round k − 1 and builds")
    say("the reducer rows found. Rounds a batch, weighted by the batch's terms; shares are of the run's terms.\n")
    say("| Row | rounds a batch: least | weighted mean | most | terms in round 0 | round 1 | round 2 | round 3 | later |")
    say("|---|--:|--:|--:|--:|--:|--:|--:|--:|")
    for row, label in ROWS:
        batches = rounds_of(census[(row, 1)])
        terms = total(batches, "terms")
        weights = [(len(b), sum(r["terms"] for r in b)) for b in batches]
        mean = sum(n * w for n, w in weights) / terms
        cells = " | ".join(pct(total(batches, "terms", k, k + 1), terms) for k in range(4))
        later = pct(total(batches, "terms", 4), terms)
        say(f"| {label} | {min(n for n, _ in weights)} | {mean:.1f} | {max(n for n, _ in weights)} | {cells} | {later} |")
    say("")
    say("Searches by the round they fall in (round 1 searches the targets' own columns):\n")
    say("| Row | searches | round 1 | round 2 | round 3 | later | found a reducer |")
    say("|---|--:|--:|--:|--:|--:|--:|")
    for row, label in ROWS:
        batches = rounds_of(census[(row, 1)])
        searches = total(batches, "searches")
        cells = " | ".join(pct(total(batches, "searches", k, k + 1), searches) for k in range(1, 4))
        say(f"| {label} | {searches:,} | {cells} | {pct(total(batches, 'searches', 4), searches)} | {pct(total(batches, 'rows', 1), searches)} |")
    say("")

    say("## 4. Reducer search\n")
    say("| Row | searches | from the cache alone | lead index | scan | examined a search |")
    say("|---|--:|--:|--:|--:|--:|")
    for row, label in ROWS:
        batches = rounds_of(census[(row, 1)])
        searches, cached, indexed = (total(batches, f) for f in ("searches", "cached", "indexed"))
        say(f"| {label} | {searches:,} | {pct(cached, searches)} | {pct(indexed, searches)} | {pct(searches - cached - indexed, searches)} | {total(batches, 'examined') / searches:.1f} |")
    say("")

    say("## 5. The monomial table: inserts against lookups\n")
    say("A lookup is an insert (the table never held the monomial), a first sighting of a monomial an")
    say("earlier batch left in the table, or a repeat of a column this batch already holds.\n")
    say("| Row | lookups | inserts | of lookups | carried first sightings | of lookups | repeats | of lookups | inserts a batch: median | most |")
    say("|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|")
    for row, label in ROWS:
        batches = rounds_of(census[(row, 1)])
        lookups, inserts, sightings = (total(batches, f) for f in ("terms", "inserts", "sightings"))
        each = [sum(r["inserts"] for r in b) for b in batches]
        say(
            f"| {label} | {lookups:,} | {inserts:,} | {100 * inserts / lookups:.3f}% | {sightings - inserts:,} | {100 * (sightings - inserts) / lookups:.3f}% "
            f"| {lookups - sightings:,} | {100 * (lookups - sightings) / lookups:.2f}% | {statistics.median(each):,.0f} | {max(each):,} |"
        )
    say("")
    say("Inserts by round, as a share of the run's inserts:\n")
    say("| Row | round 0 | round 1 | round 2 | later |")
    say("|---|--:|--:|--:|--:|")
    for row, label in ROWS:
        batches = rounds_of(census[(row, 1)])
        inserts = total(batches, "inserts")
        cells = " | ".join(pct(total(batches, "inserts", k, k + 1), inserts) for k in range(3))
        say(f"| {label} | {cells} | {pct(total(batches, 'inserts', 3), inserts)} |")
    say("")

    say("## 6. The clocks by part (laptop, the split build)\n")
    say("| Row | stage (s) | reducer search | multiply | interning | sort and renumber | other |")
    say("|---|--:|--:|--:|--:|--:|--:|")
    for row, label in ROWS:
        reads = split[row]
        batches = rounds_of(census[(row, 1)])
        assert all(r["searches"] == total(batches, "searches") for r in reads), row
        assert all(r["terms"] == total(batches, "terms") for r in reads), row
        s = shares(reads)
        seconds = statistics.median(r["total_ns"] for r in reads) / 1e9
        say(f"| {label} | {seconds:.3f} | {pct(s['search'], 1)} | {pct(s['multiply'], 1)} | {pct(s['interning'], 1)} | {pct(s['sort'], 1)} | {pct(s['other'], 1)} |")
    say("")
    say("The split build's searches and terms equal the census's on every row and read.\n")

    say("## 7. The bounds at 8 workers\n")
    say("Each is the stage's time as a fraction of its one-thread time. The sort, the renumbering and")
    say("`other` stay on one thread in A, B and C.\n")
    say("- **A, the issue's rule:** units that need nothing the batch produces run on 8 workers, the rest")
    say("  on one. That is round 0: the targets' products and lookups. Every search needs a column.")
    say("- **B, by rounds:** every round's units run on 8 workers and the rounds run in turn. A round of")
    say("  rows takes at least its longest row; a round of searches at least one search.")
    say("- **C:** B with every insert and every carried first sighting on one thread, at a lookup's cost.")
    say("- **D:** B with the sort and the renumbering on 8 workers too, so that only `other` is serial:")
    say("  the limit a parallel sort that scaled would reach.\n")
    say("| Row | A | B | C | D | B's speedup | D's | bench-host seconds at 8 workers | under A | under B | under C | under D |")
    say("|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|")
    for row, label in ROWS:
        batches = rounds_of(census[(row, 1)])
        s = shares(split[row])
        fixed = s["sort"] + s["other"]
        terms_time = s["multiply"] + s["interning"]
        a = s["search"] + terms_time * first_round_only(batches, "terms", 1) + fixed
        search_b = by_rounds(batches, "searches", lambda _: 1)
        terms_b = by_rounds(batches, "terms", lambda r: r["longest_row"])
        b = s["search"] * search_b + terms_time * terms_b + fixed
        lookups, sightings = total(batches, "terms"), total(batches, "sightings")
        c = b + s["interning"] * (sightings / lookups) * (1 - 1 / WORKERS)
        d = b - s["sort"] * (1 - 1 / WORKERS)
        bench = BENCH_SECONDS_AT_8[row]
        say(
            f"| {label} | {a:.3f} | {b:.3f} | {c:.3f} | {d:.3f} | {1 / b:.2f}× | {1 / d:.2f}× | {bench:.3f} "
            f"| {bench * a:.3f} | {bench * b:.3f} | {bench * c:.3f} | {bench * d:.3f} |"
        )
    say("")
    say("What B's rounds cost over a perfect split in eight, by part (1.00 is no cost):\n")
    say("| Row | searches | terms | rounds held to their longest row |")
    say("|---|--:|--:|--:|")
    for row, label in ROWS:
        batches = rounds_of(census[(row, 1)])
        held = sum(1 for b in batches for r in b if r["terms"] and r["longest_row"] > r["terms"] / WORKERS)
        every = sum(1 for b in batches for r in b if r["terms"])
        say(
            f"| {label} | {WORKERS * by_rounds(batches, 'searches', lambda _: 1):.3f} | {WORKERS * by_rounds(batches, 'terms', lambda r: r['longest_row']):.3f} | {held} of {every} |"
        )
    print("\n".join(out))


def main():
    parser = argparse.ArgumentParser(description="#1636: the symbolic stage's dependency census")
    commands = parser.add_subparsers(dest="command", required=True)
    r = commands.add_parser("run")
    for name in ("--matrix", "--study", "--catalog", "--out"):
        r.add_argument(name, required=True)
    r.set_defaults(call=run)
    t = commands.add_parser("table")
    t.add_argument("records")
    t.set_defaults(call=table)
    args = parser.parse_args()
    args.call(args)


if __name__ == "__main__":
    main()
