#!/usr/bin/env python3
"""#1075's hit-rate gate: census counters and timed arms, as markdown tables.

    python3 summarize.py runs.jsonl.gz > tables.md

Each row runs in three modes of the signature engine at one worker (`--adjacent`): `off` (the
engine as it ships, from the same binary), `flat` (#1232's flat buffer, its hits served) and
`flat-gated` (the same buffer behind the gate: a batch keeps its ids only after a batch that served,
or could have served, at least 5% of its terms; `AdjacentMode::FlatGated`).

The gate exists to remove the flat buffer's upkeep where there is nothing to serve, without
giving up what it saves where there is. Two rows had nothing to serve in #1232 (at most 6% reducer
hits): grid-5×5 and the Cyclic-7 control. The threshold was set from #1232's recorded per-batch
counters, before this campaign ran.

Decision rules, fixed before any run was read. Ratios are paired per repetition, 95% bootstrap
(tools/bench_stats.py), on the solve call's wall (`call_ns`). Unpinned laptop figures, so the best
outcome is a candidate for a pinned bench-host run, never an adoption:

1. **No regression where nothing repeats**: flat-gated ÷ off upper bound ≤ 1.01 on both
   nothing-to-serve rows.
2. **The gain survives the gate**: flat-gated ÷ flat upper bound ≤ 1.01 on every other development
   row.
3. **No held-out regression**: flat-gated ÷ off lower bound ≤ 1.02 on Noon-8 and both held-out rows.

- **default candidate**: 1, 2 and 3 hold. Confirm pinned on the bench host, with peak RSS and the
  16-worker symbolic share, before any default changes.
- **gate costs the gain**: 1 and 3 hold, 2 fails. The gate stays opt-in, with its threshold in
  question.
- **reject the gate**: 1 fails.
- **defer**: anything else.

Any basis digest or work counter that differs between arms, or a nonzero `mismatches`, voids the row.
"""

import gzip
import json
import pathlib
import statistics
import sys
from collections import defaultdict

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "tools"))
import bench_stats as bs  # noqa: E402

NOTHING = ("grid5x5-m31", "cyclic7-wide64")
ADVERSE = "noon8-wide64"
HELD_OUT = (ADVERSE, "mq12-goldilocks", "dmq-n14-m28-m31-s0")
ARMS = ("off", "flat", "flat-gated")
# The engine's work, which no buffer may change.
WORK = ("batches", "targets", "reducer_rows", "zero_rows", "singular_rows", "coefficient_products",
        "products_on_zero_rows", "max_matrix_rows", "max_matrix_columns",
        "signature_basis_elements")


def load(path):
    runs = defaultdict(lambda: defaultdict(dict))  # row -> arm -> rep -> record
    opener = gzip.open if str(path).endswith(".gz") else open
    for line in opener(path, "rt"):
        r = json.loads(line)
        runs[r["row"]][r["adjacent_mode"]][r["rep"]] = r
    return runs


def census(record):
    batches = record["adjacent"]
    total = lambda k: sum(b.get(k, 0) for b in batches)  # noqa: E731
    keys = ("targets", "reducers", "target_hits", "reducer_hits", "terms", "hit_terms",
            "saved_probes", "mismatches", "unbuffered")
    out = {k: total(k) for k in keys}
    out["batches"] = len(batches)
    out["kept"] = sum(1 for b in batches if b.get("kept"))
    out["kept_terms"] = sum(b["terms"] for b in batches if b.get("kept"))
    # A batch is served only from a kept predecessor.
    out["served"] = sum(b["saved_probes"] for p, b in zip(batches, batches[1:]) if p.get("kept"))
    out["retained"] = max((b["retained_bytes"] for b in batches), default=0)
    return out


def ratio(arms, arm, base, metric, seed):
    value = lambda r: r[metric] if metric == "call_ns" else r["statistics"][metric]  # noqa: E731
    pairs = bs.paired_ratios({k: value(v) for k, v in arms[arm].items()},
                             {k: value(v) for k, v in arms[base].items()})
    return bs.paired_ratio(pairs, seed=seed) if pairs else None


def fmt(ci):
    return "—" if ci is None else f"{ci.median:.3f} [{ci.lo:.3f}, {ci.hi:.3f}]"


def pct(a, b):
    return f"{100 * a / b:.1f}%" if b else "—"


def kind(row):
    return ("nothing to serve" if row in NOTHING else "adverse control" if row == ADVERSE
            else "held out" if row in HELD_OUT else "development")


def main(path):
    runs = load(path)
    order = list(runs)
    void = []
    for row in order:
        arms = runs[row]
        records = [r for a in ARMS for r in arms[a].values()]
        digests = {r.get("basis_sha256") for r in records}
        statuses = {r.get("status") for r in records}
        work = {tuple(r["statistics"][k] for k in WORK) for r in records if r.get("statistics")}
        if len(digests) != 1 or statuses != {"complete"} or len(work) != 1:
            void.append(f"{row}: digests {len(digests)}, statuses {sorted(statuses)}, "
                        f"work-count sets {len(work)}")
            continue
        for arm in ("flat", "flat-gated"):
            m = census(arms[arm][min(arms[arm])])["mismatches"]
            if m:
                void.append(f"{row}: {arm} has {m} stored rows that differ from the fresh ones")
    voided = {v.split(":")[0] for v in void}

    out = ["## Census (`flat` and `flat-gated` records; identical in every repetition)\n",
           "| row | set | batches | batches kept (gated) | terms in kept batches | "
           "probes skipped: flat | probes skipped: gated | flat peak buffer | gated peak buffer |",
           "|---|---|---:|---:|---:|---:|---:|---:|---:|"]
    for row in order:
        if row in voided:
            continue
        arms = runs[row]
        f = census(arms["flat"][min(arms["flat"])])
        g = census(arms["flat-gated"][min(arms["flat-gated"])])
        out.append(f"| {row} | {kind(row)} | {g['batches']} | {g['kept']} | "
                   f"{pct(g['kept_terms'], g['terms'])} | "
                   f"{pct(f['saved_probes'], f['terms'])} | {pct(g['served'], g['terms'])} | "
                   f"{f['retained'] / 2**20:.2f} MiB | {g['retained'] / 2**20:.2f} MiB |")

    out += ["\n## Timed arms (medians over repetitions; ratios paired per repetition, "
            "95% bootstrap; unpinned laptop)\n",
            "| row | set | n | call ms (off) | symbolic share (off) | symbolic: flat ÷ off | "
            "symbolic: gated ÷ off | call: flat ÷ off | call: gated ÷ off | call: gated ÷ flat |",
            "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|"]
    cis = {}
    for row in order:
        if row in voided:
            continue
        arms = runs[row]
        med = lambda arm, f: statistics.median(f(r) for r in arms[arm].values())  # noqa: E731
        call = med("off", lambda r: r["call_ns"]) / 1e6
        sym = med("off", lambda r: r["statistics"]["symbolic_ns"]) / 1e6
        c = {(arm, base, m): ratio(arms, arm, base, m, f"{row} {arm} {base} {m}")
             for arm, base in (("flat", "off"), ("flat-gated", "off"), ("flat-gated", "flat"))
             for m in ("symbolic_ns", "call_ns")}
        cis[row] = c
        out.append(f"| {row} | {kind(row)} | {len(arms['off'])} | {call:,.1f} | {pct(sym, call)} | "
                   f"{fmt(c[('flat', 'off', 'symbolic_ns')])} | "
                   f"{fmt(c[('flat-gated', 'off', 'symbolic_ns')])} | "
                   f"{fmt(c[('flat', 'off', 'call_ns')])} | "
                   f"{fmt(c[('flat-gated', 'off', 'call_ns')])} | "
                   f"{fmt(c[('flat-gated', 'flat', 'call_ns')])} |")

    gated_off = lambda r: cis[r][("flat-gated", "off", "call_ns")]  # noqa: E731
    gated_flat = lambda r: cis[r][("flat-gated", "flat", "call_ns")]  # noqa: E731
    dev = [r for r in cis if kind(r) == "development"]
    rule = {
        1: all(r in cis and gated_off(r).hi <= 1.01 for r in NOTHING),
        2: bool(dev) and all(gated_flat(r).hi <= 1.01 for r in dev),
        3: all(r in cis and gated_off(r).lo <= 1.02 for r in HELD_OUT),
    }
    if not dev:
        decision = "void: no development row survived validation"
    elif not rule[1]:
        decision = "**reject the gate**: a nothing-to-serve row still regresses (rule 1)"
    elif rule[2] and rule[3]:
        decision = ("**default candidate**: confirm pinned on the bench host, with peak RSS and "
                    "the 16-worker symbolic share")
    elif rule[3]:
        decision = "**gate costs the gain**: some development row loses flat's saving (rule 2)"
    else:
        decision = "**defer**: rule 3 fails"
    decision += "\n\nRules: " + ", ".join(f"{k} {'holds' if v else 'fails'}" for k, v in rule.items())
    if void:
        decision += "\n\nVoided rows: " + "; ".join(void)
    out += ["\n## Decision (rules in this script's docstring)\n", decision]
    print("\n".join(out))


if __name__ == "__main__":
    main(sys.argv[1])
