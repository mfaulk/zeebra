#!/usr/bin/env python3
"""Collect machine-independent FGLM evidence on the frozen #1351 inputs."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "1351-small-prime-panel"))
import panel

FIELDS = ("gf32003", "gf1073741827", "m31")
ARMS = ("probe", "adaptive", "classical", "wiedemann")
COUNTERS = (
    "status", "error", "variables", "dimension", "route", "fallback", "attempts",
    "wiedemann_products", "wiedemann_prefix_recurrences", "operator_nonzeros",
    "operator_entries", "operators_built", "last_stored_entries",
    "last_standard_columns", "last_stored_cells", "krylov_degree", "krylov_closed", "basis_m33",
)


def requests(qualify):
    frozen = json.loads((panel.HERE / "catalog-digests.json").read_text())["records"]
    for family, row, field in panel.catalog.expand(panel.DECLARED):
        if field not in FIELDS or row in panel.DECLARED["positive_dimensional"]:
            continue
        record = panel.catalog.record(panel.DECLARED, family, row, field, qualify)
        name = record["id"]
        if record["normalized_input_digest"] != frozen[name]:
            raise ValueError(f"input digest differs for {name}")
        variables = record["variables"]
        generators = [
            panel.public.format_polynomial(
                {tuple(term["exponents"]): int(term["coefficient"][0]) for term in equation},
                variables,
            )
            for equation in record["equations"]
        ]
        yield name, dict(name=name, variables=variables, modulus=panel.prime(field),
                         generators=generators), frozen[name]
    for field in FIELDS:
        for control in ("wd-3-6", "wdns-3-6", "wdnr-3-6"):
            yield f"{control}@{field}", None, None


def run_arm(binary, source, arm, cap, budget="lifted"):
    try:
        process = subprocess.run(
            [binary, *source, "--arm", arm, "--workers", "1",
             "--wall-s", str(cap), "--budget", budget],
            capture_output=True, text=True, timeout=cap,
        )
    except subprocess.TimeoutExpired:
        return {"status": "time-stop", "wall_cap_seconds": cap}
    if process.returncode:
        raise RuntimeError(f"{source} {arm}: {process.stderr}")
    report = json.loads(process.stdout)
    return {key: report[key] for key in COUNTERS if key in report}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--qualify", required=True)
    parser.add_argument("--lex-pipeline", required=True)
    parser.add_argument("--seconds", type=int, default=120)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--budget", choices=("lifted", "shipping"), default="lifted")
    parser.add_argument("--row", action="append", help="run only this row ID (repeatable)")
    parser.add_argument("--arm", choices=ARMS, action="append", help="run only this arm (repeatable)")
    args = parser.parse_args()
    rows = [row for row in requests(args.qualify) if not args.row or row[0] in args.row]
    if args.row and set(args.row) != {name for name, _, _ in rows}:
        parser.error("unknown row ID")
    selected_arms = args.arm or ARMS
    with TemporaryDirectory(prefix="fglm-census-") as scratch:
        def run(item):
            name, request, digest = item
            if request is None:
                control, field = name.split("@")
                source = ["--family", control, "--modulus", str(panel.prime(field))]
            else:
                path = Path(scratch) / f"{name}.json"
                path.write_text(json.dumps(request))
                source = ["--input", str(path)]
            arms = {
                arm: run_arm(args.lex_pipeline, source, arm, args.seconds, args.budget)
                for arm in selected_arms
            }
            probe = arms.get("probe")
            if probe and probe["status"] == "complete":
                dimension = probe["dimension"]
                probe["krylov_sequence_steps"] = 2 * dimension - 1
                if probe["krylov_closed"]:
                    probe["shape_position"] = probe["krylov_degree"] == dimension
            dimensions = {report["dimension"] for report in arms.values() if "dimension" in report}
            if len(dimensions) > 1:
                raise ValueError(f"quotient dimension disagreement for {name}")
            bases = {report["basis_m33"] for report in arms.values() if report.get("basis_m33")}
            if len(bases) > 1:
                raise ValueError(f"lex basis disagreement for {name}")
            return dict(row=name, input_digest=digest, budget=args.budget, arms=arms)

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for result in pool.map(run, rows):
                print(json.dumps(result, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
