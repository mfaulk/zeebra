#!/usr/bin/env python3
"""Replay #1807's P and #1995's attempt metrics from archived records."""
from collections import Counter, defaultdict
import importlib.util
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent / "tools"))
import point_score as score
from research_records import iter_jsonl

spec = importlib.util.spec_from_file_location("integration", ROOT / "1807-integration/tables.py")
old = importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)


def pipeline(r, budget, certified=False):
    result = r["outcome"]
    if r.get("stop") == "cancelled" and r["total_ns"] is None:
        return score.attempt({"status": "not-run"}, budget)
    status = {"failure": "process-failure", "timeout": "timeout",
              "unsupported-field": "unsupported", "verified-point": "completed-verified",
              "no-base-field-point": "completed-verified"}[result]
    check = (r.get("stages") or {}).get("check")
    return score.attempt(dict(status=status, outcome=result, accepted=r.get("accepted"),
                              certified=certified, wall_ms=r["total_ns"] / 1e6,
                              charged_ms={} if check is None else {"verification": check / 1e6}),
                         budget)


def integration():
    records = [r for r in iter_jsonl(old.HERE / "records.jsonl.gz") if r["kind"] == "T-PT1"]
    cells = old.z0t.samples(records, "T-PT1")
    panel = defaultdict(list)
    for r in records:
        panel[r["instance"], r["arm"], r["workers"]].append(pipeline(r, 1800000))

    published = (old.HERE / "tables.md").read_text().split("### P against")[1].split("###")[0]
    expected = [line.split(" | ")[:8] for line in published.splitlines() if line.startswith("| `")]
    replay = []
    rows = []
    for i in old.z0t.instances(records, "T-PT1"):
        arm, count, label = old.baseline_of(i)
        base = cells.get((i, arm, count))
        best = old.fastest(cells, i, old.FINAL)
        if not base or not best:
            continue
        seconds, w = best
        mine = old.cell_arm(cells, i, old.FINAL, w)
        paired, _ = old.ratio(mine, base, f"{i} P")
        ref = old.z0t.median(base)
        p = f"{seconds / ref:.2f}"
        replay.append([f"| `{i}`", old.split_of(i), label, f"{ref:.2f}", str(w), f"{seconds:.2f}", p, paired])
        for cell in (mine, base):
            key = (i, cell[0]["arm"], cell[0]["workers"])
            rows.append([*key, p if cell is mine else "-", paired if cell is mine else "-",
                         *score.metrics(panel.pop(key), 1800000)])
    if replay != expected or len(replay) != 12:
        raise ValueError("M42 replay differs from #1807")
    print("## M42 final and baseline (1,800 s cap)\n")
    print(score.table(["instance", "arm", "w", "P", "paired"] + score.COLUMNS, rows))
    print("\n## Other integration cells (same cap)\n")
    print(score.table(["instance", "arm", "w"] + score.COLUMNS,
                      [[*key, *score.metrics(group, 1800000)] for key, group in panel.items()]))


def z0():
    print("\n## Z0 attempts (#1804, 1,800 s cap)\n")
    panel = defaultdict(list)
    for r in iter_jsonl(ROOT / "1804-z0/records.jsonl.gz"):
        if r["kind"] == "T-PT1":
            panel[r["job"], r["instance"], r["arm"], r["workers"]].append(pipeline(r, 1800000))
    print(score.table(["job", "instance", "arm", "w"] + score.COLUMNS,
                      [[*key, *score.metrics(group, 1800000)] for key, group in panel.items()]))


def negatives():
    print("\n## KoalaBear s0, RP2 (#1799, 300 s cap, independent audit outside clock)\n")
    rows = []
    for r in iter_jsonl(ROOT / "1799-point-drivers/records.jsonl.gz"):
        if r["row"] == "pt-poseidon2-rf2-rp2-s0@koalabear":
            rows.append([r["arm"], *score.metrics([pipeline(r, 300000, certified=True)], 300000)])
    print(score.table(["arm"] + score.COLUMNS, rows))
    print("\n## Existence only (raw reports)\n")
    for name in ("1827-koalabear-seeds/records", "1804-z0/smoke"):
        counts = Counter((r["row"], r["arm"]) for r in iter_jsonl(ROOT / (name + ".jsonl.gz"))
                         if r["outcome"] == "no-base-field-point")
        for (row, arm), n in sorted(counts.items()):
            print(f"- {name} {row} {arm} × {n}")


def probe():
    print("\n## M36 solver calls (ms), no common verifier clock\n")
    rows = []
    for r in iter_jsonl(ROOT / "1327-m36-point/probe-dev.jsonl"):
        report = r.get("point") or r["error"].split()[0]
        rows.append([r["id"], r["engine"], report, f'{r["call_ns"]/1e6:.2f}'])
    print(score.table(["instance", "engine", "reported", "call ms"], rows))


if __name__ == "__main__":
    integration()
    z0()
    negatives()
    probe()
