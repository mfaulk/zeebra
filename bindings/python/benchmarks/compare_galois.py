"""Fresh-process Zeebra/galois comparison; run with --profile laptop or workstation."""

import argparse
import json
import os
from pathlib import Path
import platform
import resource
import subprocess
import sys
import time

CASES = ("construction", "arithmetic", "matrix", "polynomial", "transform")
PROFILES = {
    "laptop": {"array": 64, "matrix": 8, "points": 32, "transform": 16, "samples": 3},
    "workstation": {"array": 4096, "matrix": 64, "points": 2048,
                    "transform": 1024, "samples": 9},
}
PRIME = 257


def _rss_bytes():
    value = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return value if sys.platform == "darwin" else value * 1024


def _measure(call, expected, samples):
    start = time.perf_counter_ns()
    first = call()
    first_ns = time.perf_counter_ns() - start
    if expected(first) is not True:
        raise AssertionError("first result disagrees with the independent integer oracle")
    times = []
    for _ in range(samples):
        start = time.perf_counter_ns()
        result = call()
        times.append(time.perf_counter_ns() - start)
        if expected(result) is not True:
            raise AssertionError("warm result disagrees with the independent integer oracle")
    return first_ns, times, first


def _child(engine, case, profile):
    config = PROFILES[profile]
    started = time.perf_counter_ns()
    try:
        import numpy as np
        if engine == "zeebra":
            import zeebra as package
        else:
            import galois as package
    except ImportError as error:
        return {"status": "unsupported", "reason": f"dependency unavailable: {error}"}
    import_ns = time.perf_counter_ns() - started
    record = {
        "engine": engine, "case": case, "profile": profile,
        "field": 998244353 if case == "transform" else PRIME,
        "numpy_version": np.__version__, "package_version": package.__version__,
        "python_version": platform.python_version(), "platform": platform.platform(),
        "import_ns": import_ns, "rss_bytes": None,
        "threads": {name: os.getenv(name) for name in (
            "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
            "NUMEXPR_NUM_THREADS", "RAYON_NUM_THREADS"
        )},
    }
    started = time.perf_counter_ns()
    modulus = record["field"]
    if engine == "zeebra":
        field = package.GF(modulus)
        F = package.field_array_class(field)
    else:
        F = package.GF(modulus)
    field_setup_ns = time.perf_counter_ns() - started
    if case == "construction":
        values = [i % PRIME for i in range(config["array"])]
        convert_ns = field_setup_ns
        call = lambda: F(values)
        expected = lambda result: np.asarray(result).tolist() == values
        shape, dtype = [len(values)], None
        variant = "field-array"
    elif case == "arithmetic":
        a = [i % PRIME for i in range(config["array"])]
        b = [(3 * i + 1) % PRIME for i in range(config["array"])]
        oracle = [(x * y + x) % PRIME for x, y in zip(a, b)]
        started = time.perf_counter_ns()
        left, right = F(a), F(b)
        convert_ns = field_setup_ns + time.perf_counter_ns() - started
        call = lambda: left * right + left
        expected = lambda result: np.asarray(result).tolist() == oracle
        shape, dtype = [len(a)], str(np.asarray(left).dtype)
        variant = "field-array"
    elif case == "matrix":
        n = config["matrix"]
        left_rows = [[(i + j + 1) % PRIME for j in range(n)] for i in range(n)]
        right_rows = [[(2 * i + j + 1) % PRIME for j in range(n)] for i in range(n)]
        oracle = [[sum(left_rows[i][k] * right_rows[k][j] for k in range(n)) % PRIME
                   for j in range(n)] for i in range(n)]
        started = time.perf_counter_ns()
        if engine == "zeebra":
            left = package.Matrix(field, left_rows)
            right = package.Matrix(field, right_rows)
            expected = lambda result: [[int(x) for x in row] for row in result.rows()] == oracle
            variant = "existing-matrix-api"
            dtype = "integer-residue"
        else:
            left, right = F(left_rows), F(right_rows)
            expected = lambda result: np.asarray(result).tolist() == oracle
            variant = "field-array"
            dtype = str(np.asarray(left).dtype)
        convert_ns = field_setup_ns + time.perf_counter_ns() - started
        call = lambda: left @ right
        shape = [n, n]
    elif case == "polynomial":
        coefficients = [3, 5, 7, 11]
        points = [i % PRIME for i in range(config["points"])]
        oracle = [sum(c * pow(x, i, PRIME) for i, c in enumerate(coefficients)) % PRIME
                  for x in points]
        started = time.perf_counter_ns()
        if engine == "zeebra":
            poly = package.Poly(field, coefficients)
            expected = lambda result: [int(value) for value in result] == oracle
            call = lambda: poly(points)
            variant = "existing-poly-api"
            dtype = "integer-residue"
        else:
            poly = package.Poly(coefficients[::-1], field=F)
            x = F(points)
            expected = lambda result: np.asarray(result).tolist() == oracle
            call = lambda: poly(x)
            variant = "field-array"
            dtype = str(np.asarray(x).dtype)
        convert_ns = field_setup_ns + time.perf_counter_ns() - started
        shape = [len(points)]
    elif case == "transform":
        n = config["transform"]
        values = [i * i % modulus for i in range(n)]
        root = pow(3, (modulus - 1) // n, modulus)
        powers = [pow(root, i, modulus) for i in range(n)]
        oracle = []
        for k in range(n):
            step, power, total = powers[k], 1, 0
            for value in values:
                total = (total + value * power) % modulus
                power = power * step % modulus
            oracle.append(total)
        started = time.perf_counter_ns()
        vector = F(values)
        convert_ns = field_setup_ns + time.perf_counter_ns() - started
        call = lambda: package.ntt(vector)
        expected = lambda result: np.asarray(result).tolist() == oracle
        shape, dtype = [n], str(np.asarray(vector).dtype)
        variant = "explicit-ntt"
    else:
        raise AssertionError(case)
    first_ns, warm_ns, first = _measure(call, expected, config["samples"])
    if dtype is None:
        dtype = str(np.asarray(first).dtype)
    return dict(record, status="measured", conversion_ns=convert_ns,
                first_call_ns=first_ns, warm_ns=warm_ns, shape=shape, dtype=dtype,
                variant=variant, rss_bytes=_rss_bytes())


def render_report(rows):
    lines = ["# Zeebra and galois local comparison", "",
             "Import, conversion and first call are separate fresh-process measurements.",
             "Warm samples are raw nanoseconds; unsupported rows have no timing claim.", "",
             "| Case | Engine | Status | Variant | Warm samples (ns) |",
             "|---|---|---|---|---|",]
    for row in rows:
        samples = ", ".join(map(str, row.get("warm_ns", []))) or "—"
        lines.append(f"| {row['case']} | {row['engine']} | {row['status']} | "
                     f"{row.get('variant', '—')} | {samples} |")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", choices=PROFILES, default="laptop")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--report", type=Path)
    parser.add_argument("--child", nargs=2, metavar=("ENGINE", "CASE"))
    args = parser.parse_args()
    if args.child:
        print(json.dumps(_child(args.child[0], args.child[1], args.profile)))
        return
    rows = []
    for case in CASES:
        for engine in ("zeebra", "galois"):
            result = subprocess.run(
                [sys.executable, __file__, "--profile", args.profile, "--child", engine, case],
                capture_output=True, text=True, check=True,
            )
            row = json.loads(result.stdout)
            row.setdefault("engine", engine)
            row.setdefault("case", case)
            row.setdefault("profile", args.profile)
            if row["status"] not in ("measured", "unsupported"):
                raise ValueError(f"unexpected status: {row['status']}")
            rows.append(row)
    payload = {"schema_version": 1, "profile": args.profile, "rows": rows}
    if args.out:
        args.out.write_text(json.dumps(payload, indent=2) + "\n")
    else:
        print(json.dumps(payload, indent=2))
    if args.report:
        args.report.write_text(render_report(rows))


if __name__ == "__main__":
    main()
