#!/usr/bin/env python3
"""#2629's split of AIR chain heights 1 and 2 into dispatch, setup, the batches and finishing.

    split.py extract JOB_DIRECTORY > split.jsonl     one JSON line per attempt of the job's journal
    split.py table split.jsonl.gz [--all]            the split and msolve's, medians per cell

Zeebra's figures are the staged arm's stage clocks (`--stages`, which cost a few percent and
attribute time); the plain arm's `call_ns` is the timing. msolve's are its log: the F4 block's
`overall(elapsed)` (10 ms resolution) and `msolve computation time`, which also holds its parse
and setup. Attempts the job flagged as contaminated are left out unless `--all`.
"""
import gzip
import json
import statistics
import sys

KEEP = ("call_ns", "main_ns", "post_call_ns", "digest_ns", "basis_sha256", "basis_elements",
        "process_wall_ns", "engine_solve_ns", "status", "outcome")


def extract(directory):
    directory = directory.rstrip("/")
    manifest = json.load(open(directory + "/manifest.json"))
    commits = {arm["name"]: arm["commit"] for arm in manifest["arms"]}
    binaries = {arm["name"]: arm["sha256"] for arm in manifest["arms"]}
    job = directory.rsplit("/", 1)[-1]
    records = [json.loads(line) for line in open(directory + "/journal/journal.jsonl")]
    # The session verdict (each attempt's clock against its arm's median) is the job's own word.
    flagged = next(r["values"]["contamination"]["flagged"] for r in records if r["kind"] == "stop")
    for record in records:
        if record["kind"] != "exit":
            continue
        cell, metadata = record["cell"], record["metadata"]
        with gzip.open(directory + "/journal/blobs/" + record["stdout"] + ".gz", "rt") as blob:
            lines = blob.read().strip().splitlines()
        out = json.loads(lines[-1]) if lines else {}
        attempt = f'{job}:{record["index"]}:0'
        row = {"job": job, "index": record["index"], "instance": cell["instance"], "arm": cell["arm"],
               "rep": cell["rep"], "workers": cell["workers"], "commit": commits[cell["arm"]],
               "binary_sha256": binaries[cell["arm"]], "contaminated": attempt in flagged,
               "reasons": flagged.get(attempt, [])}
        row.update({k: out.get(k) for k in KEEP})
        for group in ("stages", "remainder_stages", "engine_stages"):
            if group in out:
                row[group] = out[group]
        print(json.dumps(row, sort_keys=True))


def split(r):
    """Zeebra's staged attempt in milliseconds: outside F4, setup, batches, finishing."""
    s, rem = r["stages"], r["remainder_stages"]
    ms = lambda ns: ns / 1e6
    call, total = ms(r["call_ns"]), ms(s["total_ns"])
    setup = ms(rem["setup_ns"])
    finishing = ms(s["interreduction_ns"]) + ms(rem["other_ns"])
    batches = total - setup - finishing
    return {"call": call, "dispatch": call - total, "setup": setup, "sort": ms(rem["setup_sort_ns"]),
            "batches": batches, "finishing": finishing,
            "symbolic": ms(s["symbolic_ns"]), "construction": ms(s["construction_ns"]),
            "elimination": ms(s["elimination_ns"]), "extraction": ms(s["extraction_ns"]),
            "pairs": ms(rem["pairs_ns"]), "update": ms(rem["update_ns"]),
            "interreduction": ms(s["interreduction_ns"])}


def table(path, everything):
    rows = [json.loads(line) for line in gzip.open(path, "rt")]
    rows = [r for r in rows if everything or not r["contaminated"]]
    cells = sorted({(r["instance"], r["workers"]) for r in rows})
    med = statistics.median
    print("| Row | w | plain call ms | dispatch | setup (sort) | batches | finishing | before the first batch | after the last | n |")
    print("|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|")
    for instance, w in cells:
        plain = [r["call_ns"] / 1e6 for r in rows if (r["instance"], r["workers"], r["arm"]) == (instance, w, "plain")]
        staged = [split(r) for r in rows if (r["instance"], r["workers"], r["arm"]) == (instance, w, "staged")]
        m = {k: med(s[k] for s in staged) for k in staged[0]}
        before = (m["dispatch"] + m["setup"]) / m["call"]
        print(f"| `{instance}` | {w} | {med(plain):.1f} ({len(plain)}) | {m['dispatch']:.1f} | {m['setup']:.1f} ({m['sort']:.1f}) "
              f"| {m['batches']:.1f} | {m['finishing']:.1f} | {100 * before:.0f}% | {100 * m['finishing'] / m['call']:.0f}% | {len(staged)} |")
    print()
    print("| Row | w | symbolic | construction | elimination | extraction | pair update | basis update | interreduction |")
    print("|---|--:|--:|--:|--:|--:|--:|--:|--:|")
    for instance, w in cells:
        staged = [split(r) for r in rows if (r["instance"], r["workers"], r["arm"]) == (instance, w, "staged")]
        m = {k: med(s[k] for s in staged) for k in staged[0]}
        print(f"| `{instance}` | {w} | " + " | ".join(f"{m[k]:.1f}" for k in
              ("symbolic", "construction", "elimination", "extraction", "pairs", "update", "interreduction")) + " |")
    print()
    print("| Row | w | msolve process ms | computation | F4 overall | before F4 (parse, setup) | output | Zeebra plain call ÷ msolve F4 | n |")
    print("|---|--:|--:|--:|--:|--:|--:|--:|--:|")
    for instance, w in cells:
        ms_rows = [r for r in rows if (r["instance"], r["workers"], r["arm"]) == (instance, w, "msolve")]
        e = lambda key: med(r["engine_stages"][key] / 1e6 for r in ms_rows)
        comp, f4, out = e("msolve/computation time"), e("f4/overall(elapsed)"), e("msolve/output time")
        plain = med(r["call_ns"] / 1e6 for r in rows if (r["instance"], r["workers"], r["arm"]) == (instance, w, "plain"))
        print(f"| `{instance}` | {w} | {med(r['process_wall_ns'] / 1e6 for r in ms_rows):.0f} | {comp:.0f} | {f4:.0f} "
              f"| {comp - f4:.0f} | {out:.0f} | {plain / f4:.3f} | {len(ms_rows)} |")


if __name__ == "__main__":
    if sys.argv[1] == "extract":
        extract(sys.argv[2])
    else:
        table(sys.argv[2], "--all" in sys.argv)
