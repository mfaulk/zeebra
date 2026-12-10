#!/usr/bin/env python3
"""#1791 item 5: #1041's point-solving screen, counted again at GF(16) (and GF(256)), no build.

    python3 research/1791-binary-extension-fields/hybrid.py > research/1791-binary-extension-fields/hybrid.json
    python3 research/1791-binary-extension-fields/hybrid.py --table

Reuses `research/1041-point-solving/model.py` unchanged (its published-figure self-check runs
first): crossbred is #75's accounting, XL + block Wiedemann #76's. Adds one arm #1041 measured
instead of counting, **hybrid** (Bettale–Faugère–Perret): guess k variables, then a Gröbner basis
of the remaining n − k by the semi-regular model, charged in full over all q^k branches:

    log2 hybrid(k) = k·log2 q + log2 m + ω·log2 N(n − k, D_reg(n − k, m))

where N(v, D) is the number of monomials of degree ≤ D in v variables with every exponent below q
(the field equations' bound), D_reg the first non-positive coefficient of the q-semi-regular
series, and ω = 2.8074 as in model.py. k = 0 is the same model's plain Gröbner basis, so the
ratio plain ÷ hybrid is guessing's predicted gain on the model's own terms, which is what
#1041's "hybrid never pays at GF(31)" was. Underdetermined shapes (n > m) fix n − m variables at
random first and are charged #1041's expected attempts, as model.py does.

Every figure is a prediction under the semi-regular model. None is a measurement.
"""
import json
import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "1041-point-solving"))
import model  # noqa: E402

FAMILIES = {
    # Determined, the issue's first shape.
    "determined": [(n, n) for n in (10, 12, 14, 16, 18, 20, 24, 28, 32)],
    # Underdetermined, Fukuoka types IV–VI's n = 1.5 m.
    "under": [(3 * m // 2, m) for m in (8, 10, 12, 14, 16, 20)],
    # #1041's family A shape, m = 2n, for the GF(31) anchor.
    "over": [(n, 2 * n) for n in (10, 12, 14, 16, 18, 20)],
}
FIELDS = (16, 256, 31)


def plain(q, n, m, up=60):
    """The model's Gröbner basis on n variables and m equations: (D_reg, log2 ops)."""
    D = model.first_non_positive(model.semiregular_series(n, m, q, up))
    if D is None:
        return None, None
    N = model.monomials_up_to(n, q, D)
    return D, math.log2(m) + model.OMEGA * math.log2(N)


def hybrid(q, n, m):
    """Every k from 0 to n − 1 with its count; and the cheapest."""
    arms = []
    for k in range(0, n):
        D, ops = plain(q, n - k, m)
        if ops is None:
            continue
        arms.append(dict(k=k, D=D, log2_total=k * math.log2(q) + ops))
    return arms, min(arms, key=lambda a: a["log2_total"])


def rows():
    out = []
    for family, shapes in FAMILIES.items():
        for q in FIELDS:
            for n, m in shapes:
                nn, extra = (m, math.log2(model.ATTEMPTS)) if n > m else (n, 0.0)
                arms, best = hybrid(q, nn, m)
                k0 = next(a for a in arms if a["k"] == 0)
                cb = model.best_crossbred(q, nn, m) if nn <= 24 else None
                xl = model.xl_wiedemann(q, nn, m)
                for w in (cb, xl):
                    if w:
                        w["log2_total"] += extra
                out.append(dict(
                    family=family, q=q, n=n, m=m, solved_variables=nn, log2_attempts=extra,
                    plain=dict(D=k0["D"], log2_total=k0["log2_total"] + extra),
                    hybrid=dict(best, log2_total=best["log2_total"] + extra),
                    hybrid_gain_log2=k0["log2_total"] - best["log2_total"],
                    crossbred=cb, xl_wiedemann=xl))
    return out


def table(data):
    fmt = lambda v: "—" if v is None else f"{v:.1f}"
    print("| family | q | n | m | D_reg | plain log2 | hybrid log2 (k, D) | plain ÷ hybrid | "
          "crossbred log2 | XL+BW log2 |")
    print("|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|")
    for r in data:
        h = r["hybrid"]
        cb = r["crossbred"]["log2_total"] if r["crossbred"] else None
        xl = r["xl_wiedemann"]["log2_total"] if r["xl_wiedemann"] else None
        print(f"| {r['family']} | {r['q']} | {r['n']} | {r['m']} | {r['plain']['D']} | "
              f"{fmt(r['plain']['log2_total'])} | {fmt(h['log2_total'])} ({h['k']}, {h['D']}) | "
              f"2^{r['hybrid_gain_log2']:.1f} | {fmt(cb)} | {fmt(xl)} |")


if __name__ == "__main__":
    model.check()
    data = rows()
    if sys.argv[1:] == ["--table"]:
        table(data)
    else:
        sys.stdout.write("[\n" + ",\n".join(json.dumps(r) for r in data) + "\n]\n")
