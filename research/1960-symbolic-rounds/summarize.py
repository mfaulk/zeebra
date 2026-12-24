#!/usr/bin/env python3
"""Validate and summarize the symbolic-rounds record beside this script (#1960).

    summarize.py [RECORD]        prints tables.md

Counts are exact and asserted: every repetition of a row has the same rounds, and one worker has
the rounds of eight. Times are of unpinned laptop processes beside other sessions' builds, so a
cell is read from its attempt with the shortest call, the least disturbed one, and every figure
of a cell comes from that one attempt.
"""
import argparse
import sys
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = next(parent for parent in HERE.parents if (parent / "tools" / "research_records").is_dir())
sys.path.insert(0, str(ROOT / "tools"))
from research_records import iter_jsonl, sha256_file  # noqa: E402

ROWS = ("mq-full-12", "mq-full-14", "katsura-12", "katsura-13", "eco-13")
PARTS = ("size", "spawn", "build", "allocate", "scan", "merge", "fix", "append", "serial",
         "search", "join", "order", "renumber", "columns")
# The stage's terms, as the note reports them: (label, parts).
TERMS = (
    ("team scan", ("scan",)),
    ("fix", ("fix",)),
    ("commit", ("merge",)),
    ("allocation", ("allocate",)),
    ("piece copy", ("build",)),
    ("append", ("append",)),
    ("serial rounds", ("size", "serial")),
    ("searches", ("search",)),
    ("helpers", ("spawn", "join")),
    ("column sort", ("order",)),
    ("renumber", ("renumber",)),
    ("column list", ("columns",)),
)
# What a wider team can shorten: the scan, and the fix where it ran on the team.
TEAM_TERMS = ("team scan", "fix")
CLASSES = ("team", "under_floor", "unreadable", "one_worker")


def rounds_of(run):
    return [r for b in run["batch_records"] for r in b["rounds"]]


def shape(run):
    """What must not move between repetitions or worker counts."""
    return [[(r["rows"], r["terms"], r["columns"]) for r in b["rounds"]] + [b["rows"], b["columns"]]
            for b in run["batch_records"]]


def parts(run):
    """The stage's nanoseconds by part, tails included."""
    total = dict.fromkeys(PARTS, 0)
    for batch in run["batch_records"]:
        for source in [batch["tail_ns"]] + [r["ns"] for r in batch["rounds"]]:
            for part, ns in source.items():
                total[part] += ns
    return total


def terms(run):
    by_part = parts(run)
    return {label: sum(by_part[p] for p in members) for label, members in TERMS}


def lookups(round_):
    """A round's nanoseconds outside its searches: building its rows."""
    return sum(ns for part, ns in round_["ns"].items() if part != "search")


def validate(runs):
    assert len({r["binary"] for r in runs}) == 1, "one binary"
    cells = defaultdict(list)
    for run in runs:
        cells[run["system"], run["workers"], run["armed"]].append(run)
    for name in {r["system"] for r in runs}:
        group = [r for r in runs if r["system"] == name]
        assert len({(r["input"], r["basis"]) for r in group}) == 1, f"{name}: digests"
        assert len({(r["batches"], r["reducer_rows"]) for r in group}) == 1, name
        armed = [r for r in group if r["armed"]]
        assert armed and all(shape(r) == shape(armed[0]) for r in armed), f"{name}: rounds"
        for run in group:
            assert run["floor"] in (16384, None), name
            assert bool(run["batch_records"]) == run["armed"], name
            if not run["armed"]:
                continue
            assert len(run["batch_records"]) == run["batches"], name
            stage = 0
            for batch in run["batch_records"]:
                rounds = batch["rounds"]
                ns = sum(sum(r["ns"].values()) for r in rounds) + sum(batch["tail_ns"].values())
                assert ns == batch["wall_ns"], f"{name}: a batch's parts fill its wall"
                assert sum(r["rows"] for r in rounds) == batch["rows"], name
                assert sum(r["columns"] for r in rounds) == batch["columns"], name
                stage += ns
                for r in rounds:
                    wide = r["terms"] >= run["floor"]
                    if run["workers"] == 1:
                        assert r["class"] in ("under_floor", "one_worker", "unreadable"), name
                        assert r["pieces"] == 0 and not r["team_ns"], name
                    else:
                        assert (r["class"] == "team") == (r["pieces"] > 0), name
                        assert r["class"] in ("team", "under_floor"), f"{name}: a wide round off the team"
                    assert (r["class"] == "under_floor") == (not wide), name
            assert stage == run["stage_ns"] <= run["symbolic_ns"], name
            assert sum(r["pieces"] for r in rounds_of(run)) == run["symbolic_pieces"], name
            assert sum(c["rounds"] for c in run["classes"].values()) == run["rounds"], name
    return cells


def ms(ns):
    return f"{ns / 1e6:,.1f}"


def mid(runs, value):
    """`value` of the cell's attempt with the shortest call."""
    return value(min(runs, key=lambda r: r["call_ns"]))


def table(header, rows, align=None):
    print("| " + " | ".join(header) + " |")
    marks = align or ["---"] + ["--:"] * (len(header) - 1)
    print("|" + "|".join(marks) + "|")
    for row in rows:
        print("| " + " | ".join(str(c) for c in row) + " |")
    print()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", nargs="?", type=Path, default=HERE / "runs.jsonl.gz")
    args = parser.parse_args()
    runs = list(iter_jsonl(args.record))
    cells = validate(runs)
    names = [n for n in ROWS if any(r["system"] == n for r in runs)]
    counts = sorted({r["workers"] for r in runs})
    low, high = counts[0], counts[-1]

    print("# Symbolic preprocessing by round (#1960): tables\n")
    print("Generated by `summarize.py` from `runs.jsonl.gz`; see [README.md](README.md) for the")
    print("commit, machine and method. **Development figures: unpinned laptop processes beside")
    print("other sessions' builds.** A cell is read from its attempt with the shortest call, and")
    print("every figure of a cell is that attempt's; counts are exact and asserted equal across")
    print("attempts and worker counts.\n")
    print(f"Record SHA-256 `{sha256_file(args.record)}`, {len(runs)} attempts, binary")
    print(f"`{runs[0]['binary']}`.\n")

    print("## 1. The call and the stage\n")
    print("Armed is the instrument's run; plain is the same binary unarmed, the shipped stage.")
    print("At one worker the armed run takes the round loop and the plain run the shipped serial")
    print("closure, so their ratio is what the round loop and its clocks cost.\n")
    rows = []
    for name in names:
        for w in counts:
            armed, plain = cells[name, w, True], cells[name, w, False]
            stage = mid(armed, lambda r: r["symbolic_ns"])
            call = mid(armed, lambda r: r["call_ns"])
            worst = max(r["call_ns"] for r in armed)
            row = [name, w, len(armed), f"{call / 1e9:.2f}", f"{worst / 1e9:.2f}", ms(stage),
                   f"{stage / call:.1%}"]
            if plain:
                shipped = mid(plain, lambda r: r["symbolic_ns"])
                row += [f"{mid(plain, lambda r: r['call_ns']) / 1e9:.2f}", ms(shipped),
                        f"{stage / shipped:.3f}"]
            else:
                row += ["—", "—", "—"]
            peak = max(r["peak_bytes"] for r in armed)
            rows.append(row + [f"{peak / 2**30:.2f}"])
    table(["Row", "Workers", "Attempts", "Call s", "Longest call s", "Stage ms", "Stage ÷ call", "Plain call s",
           "Plain stage ms", "Armed ÷ plain stage", "Peak GiB"], rows)

    print("## 2. Rounds, exact\n")
    print("A round is under the floor when its rows multiply fewer than 16,384 terms. Terms are")
    print("the products a round looks up; columns are the monomials it was first to hold.\n")
    rows = []
    for name in names:
        run = cells[name, high, True][0]
        rounds = rounds_of(run)
        under = [r for r in rounds if r["class"] == "under_floor"]
        team = [r for r in rounds if r["class"] == "team"]
        other = [r for r in rounds if r["class"] not in ("under_floor", "team")]
        all_terms = sum(r["terms"] for r in rounds)
        rows.append([name, run["batches"], len(rounds), len(team), f"{sum(r['terms'] for r in team):,}",
                     run["symbolic_pieces"], len(under), f"{sum(r['terms'] for r in under):,}",
                     f"{sum(r['terms'] for r in under) / all_terms:.2%}",
                     f"{sum(r['columns'] for r in under):,}", len(other),
                     f"{sum(r['columns'] for r in rounds):,}"])
    table(["Row", "Batches", "Rounds", "On the team", "Their terms", "Pieces", "Under the floor",
           "Their terms", "Share of terms", "Their columns", "Unreadable", "All columns"], rows)

    print("## 3. The stage by term, ms\n")
    print("Each term is the calling thread's wall in it, so a row sums to the stage. *Team scan*")
    print("is from a scan's start to its last helper's end. *Fix* runs on the team above 4,096")
    print("placeholders and on the calling thread below. *Commit* is the calling thread's lookups")
    print("of what a scan deferred. *Allocation* cuts a piece into chunks and allocates its rows;")
    print("*piece copy* copies a piece's ids out of the basis; *append* moves its rows into the")
    print("batch. *Serial rounds* are the rounds the calling thread builds itself, with every")
    print("round's sizing. *Helpers* is their spawn and join. Everything but the scan and the fix")
    print("is one thread at every worker count; *renumber* alone has a team of its own above")
    print("65,536 terms.\n")
    split = {}
    rows = []
    for name in names:
        for w in counts:
            runs_ = cells[name, w, True]
            by_term = {label: mid(runs_, lambda r, label=label: terms(r)[label]) for label, _ in TERMS}
            stage = mid(runs_, lambda r: r["stage_ns"])
            split[name, w] = (by_term, stage)
            rows.append([name, w, ms(stage)] + [ms(by_term[label]) for label, _ in TERMS])
    table(["Row", "Workers", "Stage"] + [label.capitalize() for label, _ in TERMS], rows)

    print(f"## 4. Shares at {high} workers, and the largest term\n")
    print("Shares are of the stage. *One thread* is everything outside the team scan and the")
    print("fix. *Named* is the issue's hypothesis: the commit, the renumbering and the rounds under")
    print("the floor together.\n")
    rows = []
    for name in names:
        by_term, _ = split[name, high]
        total = sum(by_term.values())
        alone = {k: v for k, v in by_term.items() if k not in TEAM_TERMS}
        first, a = max(by_term.items(), key=lambda kv: kv[1])
        second, b = max(alone.items(), key=lambda kv: kv[1])
        named = sum(by_term[t] for t in ("commit", "renumber", "serial rounds"))
        rows.append([name] + [f"{by_term[label] / total:.1%}" for label, _ in TERMS]
                    + [f"{sum(alone.values()) / total:.1%}", f"{named / total:.1%}",
                       f"{first} {a / total:.1%}", f"{second} {b / total:.1%}",
                       "yes" if b * 2 >= total else "no"])
    table(["Row"] + [label.capitalize() for label, _ in TERMS]
          + ["One thread", "Named", "Largest", "Largest on one thread", "It holds half"], rows,
          ["---"] + ["--:"] * (len(TERMS) + 2) + ["---", "---", "---"])

    print(f"## 5. Speedup from {low} to {high} workers, by term\n")
    print("At one worker every round is built by the shipped lookups, so the lookups of the")
    print(f"rounds the team reads at {high} are compared as a whole: at {high} they are the scan,")
    print("commit, fix, allocation, piece copy, append and the helpers' spawn and join. The")
    print("one-worker figures are the armed round loop's, which §1 shows above the shipped stage.\n")
    rows = []
    for name in names:
        def wide(run):
            keep = ("team", "one_worker")
            return sum(lookups(r) for r in rounds_of(run) if r["class"] in keep) + parts(run)["join"]

        def narrow(run):
            return sum(lookups(r) for r in rounds_of(run) if r["class"] in ("under_floor", "unreadable"))

        def part(name_):
            return lambda run: parts(run)[name_]

        cut = [("stage", lambda r: r["stage_ns"]), ("wide rounds' lookups", wide),
               ("narrow rounds' lookups", narrow), ("searches", part("search")),
               ("column sort", part("order")), ("renumber", part("renumber")),
               ("column list", part("columns"))]
        a, b = (mid(cells[name, w, False], lambda r: r["symbolic_ns"]) for w in (low, high))
        row = [name, f"{ms(a)} → {ms(b)} ({a / b:.2f}×)"]
        for _, value in cut:
            a, b = mid(cells[name, low, True], value), mid(cells[name, high, True], value)
            row.append(f"{ms(a)} → {ms(b)} ({a / b:.2f}×)" if b else "—")
        rows.append(row)
    table(["Row", "Shipped stage (plain)", "Stage", "Lookups of rounds at the floor or above", "Lookups of rounds under it",
           "Searches", "Column sort", "Renumber", "Column list"], rows)

    print(f"## 6. The team inside a scan at {high} workers\n")
    print("Thread-seconds are every worker's time inside the phase, the calling thread's")
    print("included; occupancy is thread-seconds over wall times workers. The lookups' own")
    print("speedup is the one-worker lookups of the same rounds over the scan's wall.\n")
    rows = []
    for name in names:
        runs_ = cells[name, high, True]

        def team(part):
            return lambda run: sum(r["team_ns"].get(part, 0) for r in rounds_of(run))

        scan, scan_threads = mid(runs_, lambda r: parts(r)["scan"]), mid(runs_, team("scan"))
        fix, fix_threads = mid(runs_, lambda r: parts(r)["fix"]), mid(runs_, team("fix"))
        one = mid(cells[name, low, True],
                  lambda run: sum(lookups(r) for r in rounds_of(run) if r["class"] == "one_worker"))
        rows.append([name, ms(scan), ms(scan_threads), f"{scan_threads / (scan * high):.2f}",
                     ms(one), f"{scan_threads / one:.2f}", ms(fix), ms(fix_threads)])
    table(["Row", "Scan wall ms", "Scan thread-ms", "Occupancy", f"Same rounds at {low} worker, ms",
           "Scan thread-ms ÷ that", "Fix wall ms", "Fix thread-ms"], rows)

    print("## 7. A prediction for 16 and 32 workers, not a measurement\n")
    print(f"The model: every term outside the team scan keeps its {high}-worker wall, and the scan's")
    print(f"thread-seconds at {high} are spread over the wider team without loss. Both assumptions")
    print("favour the wider team (the bench host's cores, memory and table differ), so the stage")
    print("ratio is a floor under what a wider team could reach on this machine's figures.\n")
    rows = []
    for name in names:
        by_term, _ = split[name, high]
        total = sum(by_term.values())
        scan_threads = mid(cells[name, high, True],
                           lambda run: sum(r["team_ns"].get("scan", 0) for r in rounds_of(run)))
        row = [name]
        for w in (16, 32):
            model = dict(by_term)
            model["team scan"] = scan_threads / w
            stage = sum(model.values())
            first, a = max(model.items(), key=lambda kv: kv[1])
            alone = max((v, k) for k, v in model.items() if k not in TEAM_TERMS)
            row += [f"{stage / total:.2f}", f"{first} {a / stage:.1%}",
                    f"{alone[1]} {alone[0] / stage:.1%}"]
        rows.append(row)
    table(["Row", f"Stage at 16 ÷ at {high}", "Largest term at 16", "Largest on one thread at 16",
           f"Stage at 32 ÷ at {high}", "Largest term at 32", "Largest on one thread at 32"], rows,
          ["---", "--:", "---", "---", "--:", "---", "---"])

    print("## 8. Rounds by class\n")
    print("Lookups are a round's wall outside its searches, in ms; per round in µs.\n")
    rows = []
    for name in names:
        for w in counts:
            runs_ = cells[name, w, True]
            for cls in CLASSES:
                of = [r for r in rounds_of(runs_[0]) if r["class"] == cls]
                if not of:
                    continue

                def total(run, cls=cls):
                    return sum(lookups(r) for r in rounds_of(run) if r["class"] == cls)

                def searches(run, cls=cls):
                    return sum(r["ns"].get("search", 0) for r in rounds_of(run) if r["class"] == cls)

                ns = mid(runs_, total)
                rows.append([name, w, cls.replace("_", " "), len(of), f"{sum(r['rows'] for r in of):,}",
                             f"{sum(r['terms'] for r in of):,}", f"{sum(r['columns'] for r in of):,}",
                             ms(ns), f"{ns / len(of) / 1e3:,.1f}", ms(mid(runs_, searches))])
    table(["Row", "Workers", "Class", "Rounds", "Rows", "Terms", "Columns", "Lookups ms",
           "Per round µs", "Searches ms"], rows, ["---", "--:", "---"] + ["--:"] * 7)


if __name__ == "__main__":
    main()
