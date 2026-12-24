#!/usr/bin/env python3
"""One fresh process per attempt of `signature_symbolic_rounds`; stdout is the record.

    collect.py BINARY SPEC...        SPEC: <system>/<workers>/<armed|plain>/<repetition>

Each attempt becomes one JSON line: the driver's summary, its batches with their rounds nested,
the binary's SHA-256, the one-minute load average before the attempt and the process's peak
resident bytes as `/usr/bin/time` reports them.
"""
import json
import os
import platform
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from research_records import sha256_file  # noqa: E402


def peak_bytes(stderr):
    """Peak resident bytes from `/usr/bin/time -l` (macOS, bytes) or `-v` (Linux, kB)."""
    for line in stderr.splitlines():
        if "maximum resident set size" in line:
            return int(line.split()[0])
        if "Maximum resident set size" in line:
            return int(line.split()[-1]) * 1024
    return None


def attempt(binary, digest, spec):
    system, workers, mode, repetition = spec.split("/")
    assert mode in ("armed", "plain"), spec
    flag = "-l" if platform.system() == "Darwin" else "-v"
    load = os.getloadavg()[0]
    argv = ["/usr/bin/time", flag, str(binary), system, "--workers", workers]
    result = subprocess.run(argv + ["--plain"] * (mode == "plain"), capture_output=True, text=True)
    if result.returncode:
        sys.exit(f"{spec}: {result.stderr}")
    lines = [json.loads(line) for line in result.stdout.splitlines()]
    summary = lines[-1]
    assert summary.pop("kind") == "summary", spec
    assert (summary["system"], summary["workers"]) == (system, int(workers)), spec
    batches = []
    rounds = []
    for line in lines[:-1]:
        kind = line.pop("kind")
        if kind == "round":
            assert line.pop("batch") == len(batches) and line.pop("round") == len(rounds), spec
            rounds.append(line)
        else:
            assert kind == "batch" and line.pop("batch") == len(batches), spec
            assert line.pop("rounds") == len(rounds), spec
            batches.append(dict(line, rounds=rounds))
            rounds = []
    assert not rounds, spec
    return dict(summary, repetition=int(repetition), binary=digest, load_before=round(load, 2),
                peak_bytes=peak_bytes(result.stderr), batch_records=batches)


def main():
    if len(sys.argv) < 3:
        sys.exit(__doc__)
    binary = Path(sys.argv[1]).resolve()
    digest = sha256_file(binary)
    for spec in sys.argv[2:]:
        print(spec, file=sys.stderr, flush=True)
        print(json.dumps(attempt(binary, digest, spec), separators=(",", ":")), flush=True)


if __name__ == "__main__":
    main()
