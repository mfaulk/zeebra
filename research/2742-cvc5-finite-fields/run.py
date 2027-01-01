#!/usr/bin/env python3
"""#2742: Zeebra and cvc5 on the same constraint-system questions, every witness checked.

    run.py agree --zeebra BIN --cvc5 BIN [--wall 60] [--jobs 5] [--only REGEX] > agree.jsonl
    run.py time --zeebra BIN --cvc5 BIN --agree agree.jsonl [--repetitions 3] > time.jsonl
    run.py table agree.jsonl time.jsonl > tables.md

`agree` runs one process a cell, several at a time, and its seconds are not reported. `time` repeats
the cells that answered, one process at a time.

Arms: `zeebra` (the library's defaults), `cvc5-gb` (cvc5's default field solver) and `cvc5-split`
(`--ff-solver=split`).

`verdict` of a cell:
  right        the status is the constructed truth, and a `sat` came with a witness that holds on
               the original constraint rows
  closure      Zeebra's `unique_everywhere` said `false`: two solutions over the algebraic closure.
               cvc5 has no such answer, so it is not scored
  wrong        a status against the truth, or a witness that does not hold
  none         no answer: a timeout, a refusal, `unknown` or an unsupported question
"""
import argparse
import json
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ARMS = {"zeebra": None, "cvc5-gb": ["--ff-solver=gb"], "cvc5-split": ["--ff-solver=split"]}


def measured(argv, wall):
    """(stdout, stderr, wall seconds, peak RSS bytes, timed out) under macOS's /usr/bin/time."""
    start = time.perf_counter()
    try:
        # `exec` keeps the engine the child of `time`, and the alarm ends the engine itself.
        script = 'use POSIX; alarm shift; exec @ARGV or die "exec: $!"'
        done = subprocess.run(
            ["/usr/bin/time", "-l", "perl", "-e", script, str(int(wall)), *argv],
            capture_output=True, text=True, timeout=wall + 10)
    except subprocess.TimeoutExpired:
        return "", "", time.perf_counter() - start, None, True
    seconds = time.perf_counter() - start
    rss = re.search(r"(\d+)\s+maximum resident set size", done.stderr)
    return done.stdout, done.stderr, seconds, int(rss.group(1)) if rss else None, seconds >= wall


def cvc5_values(output):
    """The model's values in the order they were asked for, by name."""
    return {name: value for name, value in re.findall(r"\((x\d+|y\d+) #f(\d+)m\d+\)", output)}


def witness(row, values):
    """The values `constraint_rows check` reads: one copy, or two with the inputs shared."""
    n = row["variables"]
    first = [values[f"x{i}"] for i in range(n)]
    if row["question"] != "everywhere":
        return first
    return first + [values.get(f"y{i}", values[f"x{i}"]) for i in range(n)]


def status_of(output):
    found = re.search(r"^(sat|unsat|unknown)$", output, re.M)
    return found.group(1) if found else None


def verdict(truth, status, witness_ok):
    if status == "closure-sat":
        return "closure"
    if status not in ("sat", "unsat"):
        return "none"
    return "right" if status == truth and (status == "unsat" or witness_ok is True) else "wrong"


def run_cell(row, arm, tools, wall, directory):
    """One attempt at one question by one arm."""
    cell = {"id": row["id"], "arm": arm, "truth": row["truth"]}
    if arm == "zeebra":
        out, err, seconds, rss, late = measured([tools.zeebra, "solve", row["id"]], wall)
        answer = json.loads(out) if out.strip() else {}
        cell.update(status=answer.get("status"), said=answer.get("said"),
                    inner_s=answer.get("inner_s"), witness_ok=answer.get("witness_ok"))
    else:
        path = Path(directory) / (row["id"].replace("/", "-") + ".smt2")
        out, err, seconds, rss, late = measured([tools.cvc5, *ARMS[arm], str(path)], wall)
        cell.update(status=status_of(out), said=None, inner_s=None, witness_ok=None)
        if cell["status"] == "sat":
            values = witness(row, cvc5_values(out))
            checked = subprocess.run([tools.zeebra, "check", row["id"]], input=" ".join(values),
                                     capture_output=True, text=True, check=True)
            cell["witness_ok"] = checked.stdout.strip() == "true"
    if cell["status"] is None:
        cell["status"] = "timeout" if late else "error"
        if not late:
            # `time` appends its own report after the engine's message.
            cell["said"] = (out + err)[:300]
    cell.update(wall_s=round(seconds, 4), rss=rss, verdict=verdict(
        row["truth"], cell["status"], cell["witness_ok"]))
    return cell


def rows_of(tools):
    listed = subprocess.run([tools.zeebra, "list"], capture_output=True, text=True, check=True)
    return [json.loads(line) for line in listed.stdout.splitlines()]


def write_smt(tools, rows, directory):
    for row in rows:
        done = subprocess.run([tools.zeebra, "smt", row["id"]], capture_output=True, check=True)
        (Path(directory) / (row["id"].replace("/", "-") + ".smt2")).write_bytes(done.stdout)


def agree(tools):
    rows = [r for r in rows_of(tools) if re.search(tools.only, r["id"])]
    with tempfile.TemporaryDirectory() as directory:
        write_smt(tools, rows, directory)
        with ThreadPoolExecutor(tools.jobs) as pool:
            jobs = [(row, arm) for row in rows for arm in ARMS]
            cells = pool.map(
                lambda job: {**job[0], **run_cell(job[0], job[1], tools, tools.wall, directory)},
                jobs)
            for cell in cells:
                print(json.dumps(cell), flush=True)


def time_cells(tools):
    answered = [json.loads(line) for line in open(tools.agree, encoding="utf-8")]
    answered = [c for c in answered if c["verdict"] in ("right", "closure")]
    with tempfile.TemporaryDirectory() as directory:
        rows = list({c["id"]: c for c in answered}.values())
        write_smt(tools, rows, directory)
        for repetition in range(tools.repetitions):
            for cell in answered:
                again = run_cell(cell, cell["arm"], tools, tools.wall, directory)
                print(json.dumps({"repetition": repetition, **again}), flush=True)


def seconds(value):
    return "—" if value is None else f"{value:.3f}" if value < 10 else f"{value:.1f}"


def table(agreement, timing):
    cells = {}
    for line in open(agreement, encoding="utf-8"):
        cell = json.loads(line)
        cells.setdefault(cell["id"], {})[cell["arm"]] = cell
    times = {}
    for line in open(timing, encoding="utf-8"):
        cell = json.loads(line)
        times.setdefault((cell["id"], cell["arm"]), []).append(cell)

    print("## Verdicts by arm\n")
    print("| Arm | Questions | Right | Closure only | No answer | Wrong |\n|---|--:|--:|--:|--:|--:|")
    for arm in ARMS:
        found = [c[arm]["verdict"] for c in cells.values()]
        counts = [found.count(v) for v in ("right", "closure", "none", "wrong")]
        print(f"| `{arm}` | {len(found)} | " + " | ".join(map(str, counts)) + " |")

    print("\n## Every question\n\nProcess wall in seconds, least of the repetitions; "
          "`(inner)` is the library call alone.\n")
    print("| Question | n | Truth | Zeebra | (inner) | cvc5 gb | cvc5 split |\n"
          "|---|--:|---|--:|--:|--:|--:|")
    for name, by_arm in cells.items():
        row = by_arm["zeebra"]
        shown = []
        for arm in ARMS:
            cell, repeats = by_arm[arm], times.get((name, arm), [])
            if cell["verdict"] in ("right", "closure"):
                least = seconds(min((r["wall_s"] for r in repeats), default=None))
                shown.append(least + (" (closure)" if cell["verdict"] == "closure" else ""))
            else:
                word = cell["status"] if cell["verdict"] == "none" else "WRONG"
                shown.append(word)
            if arm == "zeebra":
                inner = [r["inner_s"] for r in repeats]
                shown.append(seconds(min(inner)) if inner else "—")
        print(f"| `{name}` | {row['variables']} | {row['truth']} | " + " | ".join(shown) + " |")


def main():
    parser = argparse.ArgumentParser()
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("agree", "time"):
        command = commands.add_parser(name)
        command.add_argument("--zeebra", required=True)
        command.add_argument("--cvc5", required=True)
        command.add_argument("--wall", type=float, default=60)
    commands.choices["agree"].add_argument("--jobs", type=int, default=5)
    commands.choices["agree"].add_argument("--only", default="")
    commands.choices["time"].add_argument("--agree", required=True)
    commands.choices["time"].add_argument("--repetitions", type=int, default=3)
    tables = commands.add_parser("table")
    tables.add_argument("agreement")
    tables.add_argument("timing")
    arguments = parser.parse_args()
    if arguments.command == "table":
        table(arguments.agreement, arguments.timing)
    else:
        {"agree": agree, "time": time_cells}[arguments.command](arguments)


if __name__ == "__main__":
    sys.exit(main())
