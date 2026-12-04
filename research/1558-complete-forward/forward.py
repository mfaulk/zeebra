#!/usr/bin/env python3
"""#1558: count a forward pass that reduces each new pivot completely, against #1352's msolve rounds.

    forward.py run --example BIN --field gf32003|m31 --row ROW...
    forward.py table

`run` takes each row's msolve rounds and Zeebra default record from
`research/1352-small-prime-work/records/`, runs the `small_prime_work` example under
`--head-control` and `--complete-forward`, each with and without #1423's `--promote-first`, and
writes `records/<arm>/<row>@<field>.json`. The control rewrites the default pass inside the same
harness as the complete arm, so it must reproduce the default record's work in every batch, and
under promotion the library's promoted pass; `run` refuses a row where it does not.
`table` prints the note's table from the records alone. Counts only: nothing here is timed.
"""
import argparse
import importlib.util
import json
import pathlib
import subprocess
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RECORDS = HERE / "records"
BASE = ROOT / "research" / "1352-small-prime-work"
ARMS = {"head-control": ["--head-control"], "complete": ["--complete-forward"],
        "promote": ["--promote-first"],
        "promote-complete": ["--promote-first", "--complete-forward"]}
# The harness's control under promotion, checked against the library's own promoted pass and
# not kept: it is the same check as `head-control`'s, on the reordered rows.
PROMOTE_CONTROL = ["--promote-first", "--head-control"]
FIELDS = ("gf32003", "m31")

_spec = importlib.util.spec_from_file_location("counts", BASE / "counts.py")
counts = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(counts)

WORK = ("forward", "backward")


def work(batches):
    """Each batch's counted elimination work, the quantity the control must reproduce."""
    return [(b["degree"], b["rows"], b["columns"], b["rank"], b["zero_rows"],
             *[(b[p]["apps"], b[p]["products"]) for p in WORK]) for b in batches]


def arm_refusal(flags, record):
    """Why a record is not the arm its flags asked for, or None. The example ignores a flag it
    does not know, so a stale binary would otherwise record the default under an arm's name."""
    order = {"--head-control": "forward (harness control)",
             "--complete-forward": "complete forward"}
    wanted = next((order[f] for f in flags if f in order), "forward")
    if record.get("batch_order") != wanted:
        return f"batch_order {record.get('batch_order')!r}, not {wanted!r}"
    if record.get("promote_first") != ("--promote-first" in flags):
        return f"promote_first {record.get('promote_first')!r} under {flags}"
    return None


def control_mismatch(default, control):
    """The first batch where the control's work differs from the default's, or None."""
    a, b = work(default["batches"]), work(control["batches"])
    if len(a) != len(b):
        return f"{len(b)} batches against the default's {len(a)}"
    for index, (x, y) in enumerate(zip(a, b)):
        if x != y:
            return f"batch {index}: {y} against the default's {x}"
    if control["basis"] != default["basis"]:
        return f"basis {control['basis']} against the default's {default['basis']}"
    return None


def run_row(args, row):
    path = BASE / "records" / f"{row}@{args.field}.json"
    record = json.loads(path.read_text())
    if row.startswith("chandrasekhar-h-"):
        text, _ = counts.chandrasekhar_input(int(row.rsplit("-", 1)[1]), args.field)
        scratch = tempfile.NamedTemporaryFile("w", suffix=".ms", prefix=row, delete=False)
        scratch.write(text)
        scratch.close()
        call = [args.example, "--field", args.field, "--input", scratch.name]
    else:
        call = [args.example, "--field", args.field, "--name", row]
    if record.get("zeebra_default_stop"):
        call.append("--raise-matrix-caps")
    m = record["msolve"]["rounds"]
    produced = {}
    for arm, flags in ARMS.items():
        z = json.loads(subprocess.run(call + flags, check=True, capture_output=True,
                                      text=True).stdout)
        if "stopped" in z:
            raise SystemExit(f"{row}@{args.field} {arm}: stopped {z['stopped']}")
        refused = arm_refusal(flags, z)
        if refused:
            raise SystemExit(f"{row}@{args.field} {arm}: {refused}")
        if arm == "head-control":
            mismatch = control_mismatch(record["zeebra"], z)
            if mismatch:
                raise SystemExit(f"{row}@{args.field}: the control is not the default: {mismatch}")
        produced[arm] = z
        out = RECORDS / arm / path.name
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(json.dumps(z, indent=1) + "\n")
        g = counts.gap(z["batches"], m)
        print(f"{row}@{args.field} {arm}: {g['zeebra'] / g['msolve']:.2f}x msolve")
    control = json.loads(subprocess.run(call + PROMOTE_CONTROL, check=True, capture_output=True,
                                        text=True).stdout)
    mismatch = control_mismatch(produced["promote"], control)
    if mismatch:
        raise SystemExit(f"{row}@{args.field}: the promoted control is not promote: {mismatch}")


def rows(field):
    return sorted(p.name for p in (RECORDS / "complete").glob(f"*@{field}.json"))


COLUMNS = ("complete", "promote", "promote-complete")


def split(batches, m):
    """Forward applications and products per application, each over msolve's."""
    g = counts.gap(batches, m)
    ma = sum(x["forward_apps"] for x in m)
    za = sum(b["forward"]["apps"] for b in batches)
    return za / ma, (g["zeebra_forward"] / za) / (g["msolve_forward"] / ma)


def table_rows(field):
    """One line per row: every arm's batch products over msolve's, and the best arm's split."""
    out = []
    for name in rows(field):
        record = json.loads((BASE / "records" / name).read_text())
        m = record["msolve"]["rounds"]
        arms = {"default": record["zeebra"]["batches"]}
        fl = BASE / "records" / "arms" / "fl" / name
        if fl.exists():
            arms["FL"] = json.loads(fl.read_text())["batches"]
        for arm in COLUMNS:
            arms[arm] = json.loads((RECORDS / arm / name).read_text())["batches"]
        ratios = {arm: counts.gap(b, m)["zeebra"] / counts.gap(b, m)["msolve"]
                  for arm, b in arms.items()}
        best = min(ratios, key=ratios.get)
        out.append(dict(
            row=record["row"] + (" †" if record.get("zeebra_default_stop") else ""),
            ratios=ratios, best=best, split=split(arms[best], m),
            complete_split=split(arms["complete"], m),
            backward=counts.gap(arms["complete"], m)["zeebra_backward"] /
            counts.gap(arms["complete"], m)["zeebra"],
        ))
    return out


def table():
    print("# #1558 tables, regenerated by `forward.py table > tables.md`\n")
    print("Batch coefficient products over msolve's, final reduction excluded, as #1352 counts "
          "them; msolve's are #1352's records. FL is #1352's `BatchOrder::FaugereLachartre` arm "
          "(GF(32003) only). *complete* reduces each new pivot right of its lead against every "
          "pivot known at the time; *promote* is #1423's `promote_first`. The harness's control "
          "reproduced the default's work, and under promotion the library's promoted pass, in "
          "every batch of every row. Splits are forward applications / products per application, "
          "each over msolve's. † is counted with the matrix caps raised tenfold.")
    for field in FIELDS:
        lines = table_rows(field)
        if not lines:
            continue
        names = ["default"] + (["FL"] if "FL" in lines[0]["ratios"] else []) + list(COLUMNS)
        print(f"\n## {field}\n")
        print("| row | " + " | ".join(names) + " | complete: split | complete: bwd share "
              "| best: split |")
        print("|---|" + "---:|" * len(names) + "---:|---:|---|")
        for r in lines:
            cells = [f"**{r['ratios'][n]:.2f}x**" if n == r["best"] else f"{r['ratios'][n]:.2f}x"
                     for n in names]
            a, b = r["complete_split"]
            x, y = r["split"]
            print(f"| {r['row']} | " + " | ".join(cells) +
                  f" | {a:.2f}x / {b:.2f}x | {r['backward']:.1%} | {r['best']}: "
                  f"{x:.2f}x / {y:.2f}x |")


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = parser.add_subparsers(dest="command", required=True)
    run = sub.add_parser("run")
    run.add_argument("--example", required=True)
    run.add_argument("--field", required=True, choices=FIELDS)
    run.add_argument("--row", required=True, nargs="+")
    sub.add_parser("table")
    args = parser.parse_args()
    if args.command == "run":
        for row in args.row:
            run_row(args, row)
    else:
        table()


if __name__ == "__main__":
    main()
