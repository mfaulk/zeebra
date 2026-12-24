#!/usr/bin/env python3
"""Score #2258's hand-over rules from the trace records beside this script; prints `tables.md`.

Exit 0: tables printed; 1: no traced row in the record; 2: the record could not be read."""

import argparse
import math
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = next(parent for parent in HERE.parents if (parent / "tools" / "research_records").is_dir())
sys.path.insert(0, str(ROOT / "tools"))
from research_records import iter_jsonl, sha256_file  # noqa: E402

# msolve 0.12.0's `sg_probe_gate`: the probe runs from this many pending signatures on.
FLOOR = 30_000
# #2258's acceptance: the probe within this of the oracle on the mean, and of the current
# boundary on every row.
GATE = 1.10


def finished_degrees(series):
    """(degree, pending) after each batch that ends a degree with work left."""
    return [(a[0], a[2]) for a, b in zip(series, series[1:]) if b[0] > a[0]]


class Row:
    def __init__(self, record):
        trace = record["trace"]
        pure = trace["pure"]
        self.name = record["row"] + (f" (m = {record['m']})" if record.get("m") else "")
        self.variables = trace["variables"]
        self.generators = trace["generators"]
        self.wall = trace["wall_s"] * 1e9
        self.signature = min(pure["signature_ns"]) if pure["signature_status"] == "complete" else None
        self.conventional = (min(pure["conventional_ns"])
                             if pure["conventional"]["status"] == "complete" else None)
        self.entry = pure["entry_ns"] if pure["entry_status"] == "complete" else None
        self.route = pure["entry_route"]
        self.basis = pure["basis_sha256"]
        self.lead_ideal_stop = pure["lead_ideal_stop"]
        self.best = min(t for t in (self.signature, self.conventional) if t is not None)
        self.lead_fall = trace["lead_fall"]
        pending = finished_degrees(trace["signature_series"])
        self.boundaries = [b for b in trace["boundaries"] if b["status"] == "complete"]
        self.aligned = [d for d, _ in pending] == [b["degree"] for b in self.boundaries]
        for boundary, (_, waiting) in zip(self.boundaries, pending):
            leg = boundary["leg"]
            boundary["pending"] = waiting
            boundary["complete"] = leg["status"] == "complete"
            boundary["total"] = boundary["prefix_ns"] + (leg["ns"] if boundary["complete"] else self.wall)
        # A leg's basis must be the signature run's.
        self.wrong = [b["degree"] for b in self.boundaries
                      if b["complete"] and b["leg"]["basis_sha256"] != self.basis]

    def never(self, probes=0):
        return {"at": None, "ns": self.signature + probes, "bound": False}

    def at(self, index, probes=0):
        b = self.boundaries[index]
        return {"at": b["degree"], "ns": b["total"] + probes, "bound": not b["complete"]}

    def fixed(self, degree):
        for i, b in enumerate(self.boundaries):
            if b["degree"] >= degree:
                return self.at(i)
        return self.never()

    def lead_fall_replayed(self):
        most = 0
        for i, b in enumerate(self.boundaries):
            most = max(most, b["minimal_leads"])
            if b["minimal_leads"] < most:
                return self.at(i)
        return self.never()

    def ratio_rule(self, floor):
        probes = 0
        for i, b in enumerate(self.boundaries):
            if b["pending"] < floor:
                continue
            probes += b["probe"]["ns"]
            if b["pending"] >= b["probe"]["pairs_above"]:
                return self.at(i, probes)
        return self.never(probes)

    def oracle(self):
        choices = [self.never()] + [self.at(i) for i in range(len(self.boundaries))
                                    if self.boundaries[i]["complete"]]
        return min(choices, key=lambda c: c["ns"])


def seconds(ns):
    return "—" if ns is None else f"{ns / 1e9:.3f}"


def cell(row, choice):
    where = "never" if choice["at"] is None else f"@{choice['at']}"
    return f"{'>' if choice['bound'] else ''}{choice['ns'] / row.best:.2f} ({where})"


def geomean(values):
    return math.exp(sum(math.log(v) for v in values) / len(values))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", nargs="?", type=Path, default=HERE / "runs.jsonl.gz")
    args = parser.parse_args()
    try:
        records = list(iter_jsonl(args.record))
        digest = sha256_file(args.record)
    except (OSError, ValueError) as error:
        print(f"{args.record}: {error}", file=sys.stderr)
        return 2
    rows = [Row(r) for r in records if r.get("outcome") == "traced"
            and r["trace"]["pure"]["signature_status"] == "complete"]
    if not rows:
        return 1
    out = print
    commits = sorted({r["commit"] for r in records})
    binaries = sorted({r["binary_sha256"] for r in records})
    out("# #2258: the hand-over trace, scored\n")
    out(f"Generated by `summarize.py` from `{args.record.name}` (SHA-256 `{digest}`).")
    out(f"Commit {', '.join(f'`{c}`' for c in commits)}; binary "
        f"{', '.join(f'`{b}`' for b in binaries)}. Every time is a one-worker development figure.\n")
    untraced = [r for r in records if r.get("outcome") != "traced"]
    if untraced:
        out("Not traced: " + "; ".join(f"{r['row']} ({r['outcome']})" for r in untraced) + ".\n")
    for row in rows:
        if not row.aligned:
            out(f"**{row.name}: the staged run's finished degrees differ from the prefixes'.**\n")
        if row.wrong:
            out(f"**{row.name}: a leg's basis differs from the signature run's at {row.wrong}.**\n")

    out("## 1. The pure routes\n")
    out("| Row | Variables | Generators | Signature, s | Conventional F4, s | Dispatcher | Dispatcher, s | Signature ÷ F4 |")
    out("|---|---:|---:|---:|---:|---|---:|---:|")
    for row in rows:
        ratio = "—" if row.conventional is None else f"{row.signature / row.conventional:.2f}"
        out(f"| {row.name} | {row.variables} | {row.generators} | {seconds(row.signature)} | "
            f"{seconds(row.conventional)} | {row.route} | {seconds(row.entry)} | {ratio} |")

    degrees = sorted({b["degree"] for row in rows for b in row.boundaries})
    by_degree = {d: [row.fixed(d)["ns"] / row.best for row in rows] for d in degrees}
    best_degree = min(degrees, key=lambda d: geomean(by_degree[d])) if degrees else None
    rules = [
        ("`LeadFall`", lambda row: row.lead_fall_replayed()),
        (f"Fixed degree {best_degree}", lambda row: row.fixed(best_degree)),
        (f"Ratio rule, floor {FLOOR:,}", lambda row: row.ratio_rule(FLOOR)),
        ("Ratio rule, no floor", lambda row: row.ratio_rule(0)),
        ("Oracle", lambda row: row.oracle()),
    ]
    out("\n## 2. The rules, as time over the better pure route\n")
    out("A cell is the rule's time ÷ min(signature, conventional F4), and where it hands over; "
        "`never` is the signature run to its end. A ratio rule's time includes its probes. "
        "`>` marks a leg stopped at the wall, counted at the wall.\n")
    out("| Row | " + " | ".join(name for name, _ in rules) + " | `LeadFall` as built |")
    out("|---|" + "---:|" * (len(rules) + 1))
    scores = {name: [] for name, _ in rules}
    built = []
    for row in rows:
        cells = []
        for name, rule in rules:
            choice = rule(row)
            scores[name].append(choice["ns"] / row.best)
            cells.append(cell(row, choice))
        carry = row.lead_fall["carry"]
        fall = row.lead_fall["ns"] / row.best if row.lead_fall["status"] == "complete" else None
        built.append(fall)
        where = "never" if carry is None else f"@{carry['degree']}"
        cells.append("stopped" if fall is None else f"{fall:.2f} ({where})")
        out(f"| {row.name} | " + " | ".join(cells) + " |")
    finished = [v for v in built if v is not None]
    for label, reduce in (("Geometric mean", geomean), ("Arithmetic mean", lambda v: sum(v) / len(v)),
                          ("Worst row", max)):
        out(f"| **{label}** | " + " | ".join(f"{reduce(scores[name]):.2f}" for name, _ in rules)
            + (f" | {reduce(finished):.2f} |" if finished else " | — |"))
    out("\nFixed degrees, geometric mean over the rows: "
        + ", ".join(f"{d}: {geomean(by_degree[d]):.2f}" for d in degrees) + ".")

    probe, oracle, fall = scores[rules[2][0]], scores["Oracle"], scores["`LeadFall`"]
    mean = geomean(probe) / geomean(oracle)
    worse = [(row.name, p / f) for row, p, f in zip(rows, probe, fall) if p / f > GATE]
    out("\n## 3. The gate\n")
    out(f"- Ratio rule (floor {FLOOR:,}) over the oracle, geometric means: **{mean:.2f}** "
        f"(gate {GATE:.2f}); arithmetic means: "
        f"{(sum(probe) / len(probe)) / (sum(oracle) / len(oracle)):.2f}.")
    out(f"- Rows where it is more than {GATE:.2f}× its `LeadFall` time: "
        + (", ".join(f"{name} ({ratio:.2f}×)" for name, ratio in worse) if worse else "none") + ".")
    fired = sum(1 for row in rows if row.ratio_rule(FLOOR)["at"] is not None)
    probed = sum(1 for row in rows if any(b["pending"] >= FLOOR for b in row.boundaries))
    out(f"- The rule probes on {probed} of {len(rows)} rows and hands over on {fired}.")
    out(f"- **{'Go' if mean <= GATE and not worse else 'No-go'}** by #2258's rule.")

    out("\n## 4. The trace\n")
    out("Per finished signature degree with work left: pending signatures, the seed's minimal "
        "leads, the pairs F4's update forms over the seed's leads (above the degree, and at or "
        "below it), the probe's time, the prefix, the conventional leg from the seed, and their "
        "sum over the better pure route. `Seed route` is where the dispatcher would send the seed.\n")
    for row in rows:
        out(f"### {row.name}\n")
        out(f"Signature {seconds(row.signature)} s, conventional F4 {seconds(row.conventional)} s.\n")
        out("| Degree | Pending | Minimal leads | Pairs above | Pairs at or below | Pending ÷ pairs above "
            "| Probe, ms | Prefix, s | Leg, s | Signature rest, s | Total ÷ better | Seed route |")
        out("|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|")
        for b in row.boundaries:
            above = b["probe"]["pairs_above"]
            share = "∞" if above == 0 else f"{b['pending'] / above:.2f}"
            leg = seconds(b["leg"]["ns"]) if b["complete"] else f">{row.wall / 1e9:.0f}"
            out(f"| {b['degree']} | {b['pending']:,} | {b['minimal_leads']:,} | {above:,} | "
                f"{b['probe']['pairs_at_or_below']:,} | {share} | {b['probe']['ns'] / 1e6:.2f} | "
                f"{seconds(b['prefix_ns'])} | {leg} | {seconds(row.signature - b['prefix_ns'])} | "
                f"{'>' if not b['complete'] else ''}{b['total'] / row.best:.2f} | {b['seed_route']} |")
        out("")

    out("## 5. Pairs the prefix settled, reduced again by the leg\n")
    out("The leg's batches at an lcm degree at or below the finished signature degree: their "
        "pairs, the basis elements they added, and their share of every pair the leg reduced.\n")
    out("| Row | Degree | Lead-only pairs at or below | Leg batches at or below | Their pairs "
        "| Elements they added | Share of the leg's pairs |")
    out("|---|---:|---:|---:|---:|---:|---:|")
    for row in rows:
        for b in row.boundaries:
            if not b["complete"]:
                continue
            series = b["leg"]["series"]
            low = [i for i, batch in enumerate(series) if batch[0] <= b["degree"]]
            pairs = sum(series[i][1] for i in low)
            total = sum(batch[1] for batch in series)
            added = sum(series[i + 1][2] - series[i][2] for i in low if i + 1 < len(series))
            tail = "+" if low and low[-1] + 1 == len(series) else ""
            share = "—" if total == 0 else f"{pairs / total:.2f}"
            out(f"| {row.name} | {b['degree']} | {b['probe']['pairs_at_or_below']:,} | {len(low)} | "
                f"{pairs:,} | {added:,}{tail} | {share} |")
    out("\n`+`: the leg's last batch is among them, and what it added is not counted.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
