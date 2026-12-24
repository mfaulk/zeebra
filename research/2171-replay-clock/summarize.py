#!/usr/bin/env python3
"""Tables of docs/research/2171-replay-clock.md from replay.txt and overhead.txt (#2171)."""
import gzip
import pathlib
import re
import statistics

HERE = pathlib.Path(__file__).parent


def spread(values):
    return f"{statistics.median(values):.3f} [{min(values):.3f}, {max(values):.3f}]"


def replay():
    runs, last = {}, None
    for line in gzip.open(HERE / "replay.txt.gz", "rt").read().splitlines():
        if match := re.match(r"case=(\S+)", line):
            last = {}
            runs.setdefault(match[1], []).append(last)
        for key, value in re.findall(r"(\S+?)=([0-9.]+)(?:\s|$)", line):
            last[key] = float(value)
    print("case runs engine_ms cold/engine warm/engine warm/cold")
    for case, rows in runs.items():
        engine = statistics.median(r["engine_ns"] for r in rows) / 1e6
        print(
            case,
            len(rows),
            f"{engine:.3f}",
            spread([r["first_ns"] / r["engine_ns"] for r in rows]),
            spread([r["median_ns"] / r["engine_ns"] for r in rows]),
            spread([r["median_ns"] / r["first_ns"] for r in rows]),
        )
    print("\ncase products stream_products applications pivot_bytes/product cells/product streamed_bytes/product")
    for case, rows in runs.items():
        r = rows[0]
        keys = ("products", "stream_products", "applications")
        if any(any(o[k] != r[k] for k in keys) for o in rows):
            raise SystemExit(f"{case}: the counts differ between runs")
        print(
            case,
            *(int(r[k]) for k in keys),
            r["pivot_bytes/product"],
            r["cells/product"],
            r["streamed_bytes/product"],
        )


def overhead():
    rounds, case = {}, None
    for line in gzip.open(HERE / "overhead.txt.gz", "rt").read().splitlines():
        if match := re.match(r"case=(\S+)", line):
            case = match[1]
            rounds[case] = []
            continue
        rounds[case].append({k: int(v) for k, v in re.findall(r"(\w+)_ns=(\d+)", line)})
    print("\ncase rounds plain_ms observed/plain unselected/plain")
    for case, rows in rounds.items():
        plain = statistics.median(r["plain"] for r in rows) / 1e6
        print(
            case,
            len(rows),
            f"{plain:.1f}",
            spread([r["observed"] / r["plain"] for r in rows]),
            spread([r["unselected"] / r["plain"] for r in rows]),
        )


replay()
overhead()
