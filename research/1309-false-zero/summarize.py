"""Tabulate #1309's fault-injection records (`runs.jsonl`) by outcome class.

    python3 -I research/1309-false-zero/summarize.py research/1309-false-zero/runs.jsonl

Classes, for a wrong output (not equal to the exact reduced basis):
  smaller  a Gröbner basis of an ideal strictly inside the input ideal
  partial  generates the input ideal but is not a Gröbner basis of it
  neither  generates a smaller ideal and is not a Gröbner basis of it
"""

import json
import sys
from collections import OrderedDict


def main(path):
    systems = OrderedDict()
    for line in open(path):
        r = json.loads(line)
        if "summary" in r:
            systems.setdefault(r["summary"], {})["summary"] = r
            continue
        systems.setdefault(r["system"], {}).setdefault("runs", []).append(r)
    head = (
        "| System | Order | Rows injected | Wrong | of which input rows | smaller | partial | "
        "neither | S-pair check rejects | + generators rejects | Certificate rejects |"
    )
    print(head)
    print("|" + "---|" * 2 + "---:|" * 9)
    totals = [0] * 9
    for name, data in systems.items():
        runs = data["runs"]
        order = "grevlex" if "Reverse" in data["summary"]["order"] else "grlex"
        assert all(r["finished"] and r["in_ideal"] for r in runs), name
        wrong = [r for r in runs if not r["equal"]]
        for r in wrong:
            assert not r["leads_complete"] and not r["certified"], (name, r["k"])
            assert r["random_with_inputs_reject"], (name, r["k"])
        for r in runs:
            if r["equal"]:
                assert not r["random_spairs_reject"] and not r["random_with_inputs_reject"]
        smaller = sum(r["own_basis"] and not r["generates"] for r in wrong)
        partial = sum(r["generates"] and not r["own_basis"] for r in wrong)
        neither = sum(not r["generates"] and not r["own_basis"] for r in wrong)
        assert smaller + partial + neither == len(wrong), name
        row = [
            len(runs),
            len(wrong),
            sum(r["input_row"] for r in wrong),
            smaller,
            partial,
            neither,
            sum(r["random_spairs_reject"] for r in wrong),
            sum(r["random_with_inputs_reject"] for r in wrong),
            sum(not r["certified"] for r in wrong),
        ]
        totals = [a + b for a, b in zip(totals, row)]
        print(f"| {name} | {order} | " + " | ".join(map(str, row)) + " |")
    print("| **all** | | " + " | ".join(f"**{t}**" for t in totals) + " |")

    inputs = [r for d in systems.values() for r in d["runs"] if r["input_row"]]
    print()
    print(
        f"Input rows injected: {len(inputs)}; wrong: {sum(not r['equal'] for r in inputs)}; "
        f"smaller ideal: {sum(r['own_basis'] and not r['generates'] for r in inputs if not r['equal'])}; "
        f"equal to the reduced basis of the other generators: "
        f"{sum(r['equals_basis_without_input'] for r in inputs)}"
    )
    non_input_smaller = [
        (n, r["k"])
        for n, d in systems.items()
        for r in d["runs"]
        if not r["input_row"] and not r["equal"] and r["own_basis"] and not r["generates"]
    ]
    print(f"Non-input rows giving a basis of a smaller ideal: {len(non_input_smaller)}")
    grlex_wrong = [
        (n, r["k"], r["handoff"])
        for n, d in systems.items()
        if "Reverse" not in d["summary"]["order"]
        for r in d["runs"]
        if not r["equal"]
    ]
    print(
        "grlex wrong outputs and whether the faulty run handed off: "
        + ", ".join(f"{n}#{k}:{h}" for n, k, h in grlex_wrong)
    )
    handed = [r for d in systems.values() for r in d["runs"] if r["handoff"]]
    print(
        f"Faulty runs that handed off: {len(handed)}, wrong among them: "
        f"{sum(not r['equal'] for r in handed)}"
    )


if __name__ == "__main__":
    main(sys.argv[1])
