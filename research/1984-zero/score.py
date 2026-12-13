"""Report the entire screened call including exact reruns, with negatives separate."""
import sys
from math import sqrt
from pathlib import Path
from statistics import mean

from summarize import HERE, iter_jsonl, sha256_file
from trials import REPS


def interval(hits, n):
    """Wilson score interval, 95%, as a description of sampling uncertainty."""
    z = 1.959964
    p = hits / n
    centre = p + z*z/(2*n)
    radius = z * sqrt(p*(1-p)/n + z*z/(4*n*n))
    scale = 1 + z*z/n
    return f"{max(0, (centre-radius)/scale):.0%}–{min(1, (centre+radius)/scale):.0%}"


def score(path):
    records = list(iter_jsonl(path))
    index = {(r["name"], r["seed"], r["arm"]): r for r in records}
    assert len(index) == len(records) == 2 * sum(REPS.values())
    print(f"SHA-256 of {path.name} is `{sha256_file(path)}`.\n")
    print("| Row | Answer | MC points (95% interval) | Exact reruns | Exact s | MC incl. reruns s | Ratio | Check µs exact / MC |")
    print("|---|---|---|---|---|---|---|---|")
    basis = []
    for name, n in REPS.items():
        exact, mc = [[index[name, 1984+i, arm] for i in range(n)] for arm in ("exact", "mc")]
        answer = exact[0]["answer"]
        assert answer in ("point", "none", "unit")
        assert all(r["answer"] == answer and r["ns"] > 0 for r in exact + mc)
        assert all(r["bound"] == 0 and not r["hit"] for r in exact)
        assert all(r["bound"] == 2**-32 and (not r["hit"] or answer == "point") for r in mc)
        hits = sum(r["hit"] for r in mc)
        t, u = [mean(r["ns"] for r in rows) / 1e9 for rows in (exact, mc)]
        checks = " / ".join(f'{mean(r["check_ns"] for r in rows)/1000:.1f}' for rows in (exact, mc))
        if answer == "point" and hits == n:
            a, b = [mean(r["basis_ns"] for r in rows) / 1e9 for rows in (exact, mc)]
            basis.append((name, a, b, t-a, u-b))
        if answer != "point":
            checks = "—"
        rate = f"{hits}/{n} ({interval(hits, n)})" if answer == "point" else "0 (no point)"
        print(f"| {name} | {answer} | {rate} | {n-hits} | "
              f"{t:.4f} | {u:.4f} | {u/t:.3f} | {checks} |")

    print("\n| Model | Exact basis s | MC basis s | Other exact s | Other MC s |")
    print("|---|---|---|---|---|")
    for name, *times in basis:
        print(f"| {name} | " + " | ".join(f"{v:.4f}" for v in times) + " |")


if __name__ == "__main__":
    score(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "trials.jsonl.gz")
