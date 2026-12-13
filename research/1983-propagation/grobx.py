"""Read the same bound chains with the one-worker exact grobx driver (#1983)."""
import json
from pathlib import Path
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/external"))
from point_pipeline import lex_points, parse_lex_basis  # noqa: E402


def measure(directory, driver, height):
    names, modulus, rows = (directory / f"{height}.ms").read_text().split("\n", 2)
    variables = names.split(",")
    p = int(modulus)
    trace = list(map(int, (directory / "poseidon2_chain.trace.txt").read_text().split()))
    expected = trace[:16] + trace[:height * 298]
    request = dict(variables=variables, modulus=p, order="lex", workers=1,
                   generators=rows.strip().split(",\n"), mode="raw", exact_reduction=True,
                   wall_ns=60_000_000_000, rss_bytes=8 * 1024**3)
    source = directory / f"{height}.json"
    source.write_text(json.dumps(request))
    for trial in range(9):
        start = time.monotonic_ns()
        out = subprocess.run([driver, source], capture_output=True, check=True, timeout=80)
        wall = time.monotonic_ns() - start
        reply = json.loads(out.stdout)
        if reply["stopped"]:
            raise RuntimeError(reply["stopped"])
        basis = parse_lex_basis(reply["basis"], variables, p)
        # Each level is linear for these two singleton ideals.
        point = next(lex_points(basis, len(variables), p, None))
        if list(point) != expected:
            raise ValueError("lex point differs from the producer trace")
        print(height, trial, reply["solve_ns"], wall, time.monotonic_ns() - start, flush=True)


if __name__ == "__main__":
    for h in (1, 2):
        measure(Path(sys.argv[1]), sys.argv[2], h)
