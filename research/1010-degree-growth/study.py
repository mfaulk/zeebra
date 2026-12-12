#!/usr/bin/env python3
"""Replay bounded degree-growth estimates on the M34 pilot and observed F4 work."""
from collections import Counter
import gzip
import json
from math import comb
from pathlib import Path
from statistics import median
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[1]
MAX_DEGREE = 64
MAX_VARIABLES = 24
MAX_GENERATORS = 64


def exact_columns(n, degree):
    return comb(n + degree - 1, degree) if degree >= 0 else 0


def affine_columns(n, degree):
    return comb(n + degree, degree)


def model(n, histogram):
    """First nonpositive coefficient of the conditional homogeneous Hilbert series."""
    if not 1 <= n <= MAX_VARIABLES or sum(count for _, count in histogram) > MAX_GENERATORS:
        return None, 0
    if not histogram or any(not 1 <= degree <= MAX_DEGREE for degree, _ in histogram):
        return None, 0
    series = [exact_columns(n, d) for d in range(MAX_DEGREE + 1)]
    updates = 0
    for degree, count in histogram:
        for _ in range(count):
            for k in range(MAX_DEGREE, degree - 1, -1):
                series[k] -= series[k - degree]
                updates += 1
    first = next((degree for degree, value in enumerate(series) if value <= 0), None)
    return first, updates


def estimate(features):
    n = features["variables"]
    histogram = features["degree_histogram"]
    degree, updates = model(n, histogram)
    result = {"degree": degree, "updates": updates}
    if degree is not None:
        result.update(
            exact_columns=exact_columns(n, degree),
            homogeneous_rows=sum(
                count * exact_columns(n, degree - d) for d, count in histogram
            ),
            affine_columns=affine_columns(n, degree),
        )
    return result


def main():
    catalog = json.loads((ROOT / "m34-public-corpus/catalog.json").read_text())
    with gzip.open(ROOT / "1009-feature-costs/records.jsonl.gz", "rt") as source:
        pilot = {row["id"]: row for row in map(json.loads, source)}
    with (ROOT / "1192-weight-detector/panel.jsonl").open() as source:
        observed = {row["id"]: row.get("grevlex_f4", {}) for row in map(json.loads, source)}
    for row in sorted(catalog, key=lambda entry: entry["id"]):
        name = row["id"]
        degrees = [{sum(term["exponents"]) for term in equation} for equation in row["equations"]]
        histogram = sorted(Counter(max(ds) for ds in degrees if ds).items())
        features = dict(
            variables=len(row["variables"]),
            degree_histogram=histogram,
            homogeneous=all(len(ds) <= 1 for ds in degrees),
            max_degree=max((degree for degree, _ in histogram), default=0),
        )
        if name in pilot:
            cached = pilot[name]
            if (cached["digest"] != row["normalized_input_digest"] or
                    cached["features"]["degree_histogram"] != [list(pair) for pair in histogram]):
                raise ValueError(f"frozen features disagree for {name}")
        samples = []
        for _ in range(7):
            start = perf_counter_ns()
            for _ in range(32):
                result = estimate(features)
            samples.append((perf_counter_ns() - start) // 32)
        observed_row = observed.get(name, {})
        degree = observed_row.get("max_pair_degree")
        columns = observed_row.get("max_columns")
        result.update(
            row=name,
            input_digest=row["normalized_input_digest"],
            homogeneous=features["homogeneous"],
            input_degree=features["max_degree"],
            model_ns=median(samples),
            observed_pair_degree=degree,
            observed_max_columns=columns,
            observed_error=observed_row.get("error"),
            in_cost_pilot=name in pilot,
        )
        if columns and degree is not None:
            result["affine_capacity_at_observed_degree"] = affine_columns(
                features["variables"], degree
            )
        print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
