#!/usr/bin/env python3
"""#2007: every arm on every fixture, each answer checked against the enumerated roots.

    run.py run --fixtures DIR --zeebra BIN --sage-python PY --cms BIN --bosphorus BIN \
        --work DIR [--repetitions 3] [--wall 60] > rows.jsonl
    run.py table rows.jsonl > tables.md

Arms:
  zeebra-points      Zeebra's GF(2) enumeration, first point (BooleanQuadraticSystem)
  zeebra-points-all  the same, every point; its count is compared with the fixture's
  zeebra-f4          Zeebra's F4 with field equations, one point (solve_one)
  polybori           BRiAl through Sage: Groebner basis, then one point by fixing variables
  polybori-all       the same with Sage's variety() count
  cms-cnf            direct encoding (one AND variable a monomial, XORs cut at 4), CryptoMiniSat
  cms-xor            the same ANDs, each equation one native xor clause, CryptoMiniSat
  bosphorus-cms      Bosphorus simplification, its CNF, then the same CryptoMiniSat
  bosphorus-solve    Bosphorus simplification and its built-in solve

Checks, on every run: a `sat` answer's witness must satisfy the fixture's own equations and be one
of the enumerated roots; flipping any one bit of it must not pass unless that point is itself an
enumerated root; an `unsat` answer must be on a fixture with no root; a count must equal the
fixture's. `checked` is false if any of these fails, and the reason is in `problem`.
An `unsat` from a SAT solver or from a basis is the solver's report. What certifies absence here is
the fixture's enumeration, not the solver.
"""
import argparse
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fixtures import parse, satisfies  # noqa: E402

CUT = 4


def encode(system, n, native_xor):
    """The direct ANF-to-CNF encoding: (text, variables, clauses, xor rows, AND variables).

    x(i) is CNF variable i + 1. A monomial of degree two or more gets one Tseitin AND variable,
    shared across equations. An equation is the XOR of its monomials' variables, equal to its
    constant: one native `x` line, or cut into chains of at most CUT inputs through fresh variables,
    each piece written as its 2^(k-1) clauses.
    """
    clauses, xors, and_var = [], [], {}
    count = [n]

    def fresh():
        count[0] += 1
        return count[0]

    def literal(monomial):
        if len(monomial) == 1:
            return monomial[0] + 1
        if monomial not in and_var:
            v = fresh()
            and_var[monomial] = v
            clauses.extend([-v, u + 1] for u in monomial)
            clauses.append([v] + [-(u + 1) for u in monomial])
        return and_var[monomial]

    def parity(variables, rhs):
        """Clauses forbidding every assignment of `variables` whose parity is not `rhs`."""
        for assignment in range(1 << len(variables)):
            if bin(assignment).count("1") & 1 != rhs:
                clauses.append([-v if assignment >> i & 1 else v for i, v in enumerate(variables)])

    for poly in system:
        rhs = 1 if () in poly else 0
        variables = sorted(literal(m) for m in poly if m)
        if not variables:
            if rhs:
                clauses.append([])
            continue
        if native_xor:
            xors.append((variables, rhs))
            continue
        while len(variables) > CUT:
            link = fresh()
            parity(variables[:CUT - 1] + [link], 0)
            variables = [link] + variables[CUT - 1:]
        parity(variables, rhs)
    lines = [f"p cnf {count[0]} {len(clauses) + len(xors)}"]
    lines += [" ".join(map(str, clause + [0])) for clause in clauses]
    lines += ["x" + " ".join(map(str, ([v[0] if r else -v[0]] + v[1:]) + [0])) for v, r in xors]
    return "\n".join(lines) + "\n", count[0], len(clauses), len(xors), len(and_var)


def timed(argv, wall, env=None):
    """(seconds, stdout, timed out) of one subprocess."""
    start = time.perf_counter()
    try:
        done = subprocess.run(argv, capture_output=True, text=True, timeout=wall, env=env)
        return time.perf_counter() - start, done.stdout + done.stderr, False
    except subprocess.TimeoutExpired:
        return time.perf_counter() - start, "", True


def sat_answer(output, n):
    """A SAT solver's (status, witness) from its `s` and `v` lines."""
    if re.search(r"^s UNSATISFIABLE", output, re.M):
        return "unsat", None
    if not re.search(r"^s SATISFIABLE", output, re.M):
        return "error", None
    true = set()
    for line in re.findall(r"^v (.*)$", output, re.M):
        true.update(int(t) for t in line.split() if int(t) > 0)
    return "sat", "".join("1" if i + 1 in true else "0" for i in range(n))


def check(fixture, system, status, witness, count):
    """Why an answer is wrong, or None."""
    roots = set(fixture["roots"])
    if status == "unsat":
        return None if not roots else "reported no root on a fixture that has one"
    if status == "sat":
        point = [int(c) for c in witness]
        if not satisfies(system, point):
            return "the witness does not satisfy the equations"
        if witness not in roots:
            return "the witness is not an enumerated root"
        for i in range(len(point)):
            flipped = witness[:i] + ("0" if witness[i] == "1" else "1") + witness[i + 1:]
            if satisfies(system, [int(c) for c in flipped]) != (flipped in roots):
                return f"the check accepts the witness with x({i}) flipped"
        if count is not None and count != fixture["solutions"]:
            return f"counted {count} roots, the fixture has {fixture['solutions']}"
        return None
    return None  # not-attempted, timeout, refused: no answer to check


def cnf_size(text):
    header = re.search(r"^p cnf (\d+) (\d+)", text, re.M)
    return (int(header.group(1)), int(header.group(2))) if header else (None, None)


def run(args):
    fixtures = json.loads((args.fixtures / "fixtures.json").read_text())
    args.work.mkdir(parents=True, exist_ok=True)
    sage_env = dict(os.environ, PATH=f"{Path(args.sage_python).parent}:{os.environ['PATH']}")
    for fixture in fixtures:
        name, n = fixture["name"], fixture["variables"]
        anf = args.fixtures / f"{name}.anf"
        system = [parse(line) for line in anf.read_text().splitlines()]

        def emit(arm, runs, extra=None):
            """`runs`: (seconds, status, witness, count) a repetition."""
            problems = [check(fixture, system, s, w, c) for _, s, w, c in runs]
            statuses = sorted({s for _, s, _, _ in runs})
            record = {
                "fixture": name, "family": fixture["family"], "variables": n,
                "solutions": fixture["solutions"], "arm": arm,
                "status": statuses[0] if len(statuses) == 1 else "mixed:" + ",".join(statuses),
                "wall_s": [round(t, 6) for t, _, _, _ in runs],
                "checked": all(p is None for p in problems),
                "problem": next((p for p in problems if p), None),
                "count": runs[0][3],
            }
            record.update(extra or {})
            print(json.dumps(record), flush=True)

        def zeebra(arm):
            runs, inner = [], None
            for _ in range(args.repetitions):
                seconds, out, late = timed([args.zeebra, str(anf), str(n), arm], args.wall)
                if late:
                    runs.append((seconds, "timeout", None, None))
                    break
                lines = [line for line in out.splitlines() if line.startswith("{")]
                answer = json.loads(lines[-1]) if lines else {"status": "error"}
                inner = answer.get("wall_s")
                runs.append((seconds, answer["status"], answer.get("witness"), answer.get("count")))
                if answer["status"] not in ("sat", "unsat"):
                    break
            emit(f"zeebra-{arm}", runs, {"inner_s": inner})

        zeebra("points")
        zeebra("points-all")
        zeebra("f4")

        for arm, flags in (("polybori", []), ("polybori-all", ["--all"])):
            runs, inner = [], {}
            for _ in range(args.repetitions):
                seconds, out, late = timed(
                    [args.sage_python, str(Path(__file__).with_name("pbori_points.py")), str(anf),
                     str(n)] + flags, args.wall, sage_env)
                lines = [line for line in out.splitlines() if line.startswith("{")]
                if late or not lines:
                    runs.append((seconds, "timeout" if late else "error", None, None))
                    break
                inner = json.loads(lines[-1])
                runs.append((seconds, inner["status"], inner["witness"], inner.get("count")))
            emit(arm, runs, {k: inner.get(k) for k in (
                "basis_size", "basis_terms", "basis_zdd_nodes", "input_zdd_nodes", "basis_s",
                "point_s", "count_s")})

        for arm, native in (("cms-cnf", False), ("cms-xor", True)):
            text, variables, clauses, xors, ands = encode(system, n, native)
            cnf = args.work / f"{name}.{arm}.cnf"
            cnf.write_text(text)
            runs = []
            for _ in range(args.repetitions):
                seconds, out, late = timed([args.cms, "--verb", "0", str(cnf)], args.wall)
                status, witness = ("timeout", None) if late else sat_answer(out, n)
                runs.append((seconds, status, witness, None))
            emit(arm, runs, {"cnf_variables": variables, "cnf_clauses": clauses,
                             "xor_clauses": xors, "and_variables": ands})

        runs, extra = [], {}
        for _ in range(args.repetitions):
            cnf = args.work / f"{name}.bosphorus.cnf"
            simplify_s, log, late = timed(
                [args.bosphorus, "--anfread", str(anf), "--cnfwrite", str(cnf)], args.wall)
            if late:
                runs.append((simplify_s, "timeout", None, None))
                break
            solve_s, out, late = timed([args.cms, "--verb", "0", str(cnf)], args.wall)
            status, witness = ("timeout", None) if late else sat_answer(out, n)
            runs.append((simplify_s + solve_s, status, witness, None))
            variables, clauses = cnf_size(cnf.read_text())
            learnt = re.search(r"Learnt (\d+) fact", log)
            stats = re.search(r"\[cnf-stats\] (.*)$", log, re.M)
            extra = {"simplify_s": round(simplify_s, 6), "solve_s": round(solve_s, 6),
                     "cnf_variables": variables, "cnf_clauses": clauses,
                     "facts_learnt": int(learnt.group(1)) if learnt else None,
                     "cnf_stats": stats.group(1) if stats else None}
        emit("bosphorus-cms", runs, extra)

        runs = []
        for _ in range(args.repetitions):
            solution = args.work / f"{name}.bosphorus.sol"
            solution.unlink(missing_ok=True)
            seconds, log, late = timed(
                [args.bosphorus, "--anfread", str(anf), "--solvewrite", str(solution)], args.wall)
            if late:
                runs.append((seconds, "timeout", None, None))
                break
            text = solution.read_text() if solution.is_file() else ""
            if "UNSAT" in text:
                runs.append((seconds, "unsat", None, None))
            elif "SAT" in text:
                true = {int(t) for t in re.findall(r"^v (.*)$", text, re.M)[0].split()
                        if not t.startswith("-")}
                runs.append((seconds, "sat", "".join("1" if i in true else "0" for i in range(n)),
                             None))
            else:
                runs.append((seconds, "error", None, None))
        emit("bosphorus-solve", runs)


def table(path):
    rows = [json.loads(line) for line in Path(path).read_text().splitlines()]
    arms = []
    for row in rows:
        if row["arm"] not in arms:
            arms.append(row["arm"])
    by = {(row["fixture"], row["arm"]): row for row in rows}
    fixtures = []
    for row in rows:
        if row["fixture"] not in fixtures:
            fixtures.append(row["fixture"])

    def cell(row):
        if row is None:
            return ""
        if row["status"] in ("sat", "unsat"):
            mark = "" if row["checked"] else " WRONG"
            return f"{min(row['wall_s']):.3f}{mark}"
        return row["status"]

    print("## Process wall, seconds (least of the repetitions)\n")
    print("| Fixture | n | Roots | " + " | ".join(arms) + " |")
    print("|---|--:|--:|" + "--:|" * len(arms))
    for name in fixtures:
        first = by[(name, arms[0])]
        cells = " | ".join(cell(by.get((name, arm))) for arm in arms)
        print(f"| `{name}` | {first['variables']} | {first['solutions']} | {cells} |")

    print("\n## Encodings and preprocessing\n")
    print("| Fixture | direct CNF vars / clauses | AND vars | native xor rows | "
          "Bosphorus CNF vars / clauses | facts learnt | Bosphorus s | then CMS s |")
    print("|---|--:|--:|--:|--:|--:|--:|--:|")
    for name in fixtures:
        direct, xor, bos = (by[(name, arm)] for arm in ("cms-cnf", "cms-xor", "bosphorus-cms"))
        print(f"| `{name}` | {direct['cnf_variables']} / {direct['cnf_clauses']} | "
              f"{direct['and_variables']} | {xor['xor_clauses']} | "
              f"{bos.get('cnf_variables')} / {bos.get('cnf_clauses')} | {bos.get('facts_learnt')} | "
              f"{bos.get('simplify_s')} | {bos.get('solve_s')} |")

    print("\n## PolyBoRi\n")
    print("| Fixture | basis size | basis terms | ZDD nodes, input | ZDD nodes, basis | basis s | "
          "point s | count s |")
    print("|---|--:|--:|--:|--:|--:|--:|--:|")
    for name in fixtures:
        one, every = by[(name, "polybori")], by[(name, "polybori-all")]
        print(f"| `{name}` | {one.get('basis_size')} | {one.get('basis_terms')} | "
              f"{one.get('input_zdd_nodes')} | {one.get('basis_zdd_nodes')} | {one.get('basis_s')} | "
              f"{one.get('point_s')} | {every.get('count_s')} |")

    wrong = [row for row in rows if not row["checked"]]
    answered = [row for row in rows if row["status"] in ("sat", "unsat")]
    print(f"\n{len(answered)} of {len(rows)} runs answered; {len(wrong)} failed a check.")
    for row in wrong:
        print(f"- `{row['fixture']}` / {row['arm']}: {row['problem']}")


def main():
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="command", required=True)
    r = sub.add_parser("run")
    r.add_argument("--fixtures", type=Path, required=True)
    r.add_argument("--zeebra", required=True)
    r.add_argument("--sage-python", required=True)
    r.add_argument("--cms", required=True)
    r.add_argument("--bosphorus", required=True)
    r.add_argument("--work", type=Path, required=True)
    r.add_argument("--repetitions", type=int, default=3)
    r.add_argument("--wall", type=float, default=60.0)
    t = sub.add_parser("table")
    t.add_argument("rows")
    args = parser.parse_args()
    if args.command == "run":
        run(args)
    else:
        table(args.rows)


if __name__ == "__main__":
    main()
