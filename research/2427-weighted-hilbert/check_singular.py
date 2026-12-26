#!/usr/bin/env python3
"""Recompute every instance in Singular under wp(w) and compare with Zeebra's record.

Exit 0 when every row agrees, 1 when a row disagrees, 2 when Singular could not be run.
Prints one line per instance. `wp(w)` is the spelling #624 measured for
`WeightedTieBreak::ReverseLexicographic` (tools/weighted_reference_bases.sing).
"""

import shutil
import subprocess
import sys

import records

SCRIPT = """
option(redSB);
ring R = {prime},({names}),wp({weights});
short = 0;
ideal I = {generators};
ideal G = std(I);
ideal Z = {basis};
ideal LG = lead(G);
ideal LZ = lead(Z);
intvec w = {weights};
print("member=" + string(size(reduce(Z, G))));
print("leads=" + string(size(reduce(LZ, std(LG))) + size(reduce(LG, std(LZ)))));
print("vdim=" + string(vdim(G)));
print("hilb=" + string(hilb(G, 1, w)));
quit;
"""


def check(row):
    names = ",".join(f"x{i + 1}" for i in range(row["variables"]))
    script = SCRIPT.format(
        prime=row["prime"],
        names=names,
        weights=",".join(map(str, row["weights"])),
        generators=",\n".join(row["generators"]),
        basis=",\n".join(row["weighted"]["basis"]),
    )
    done = subprocess.run(
        ["Singular", "-q"], input=script, capture_output=True, text=True, timeout=1800
    )
    if done.returncode != 0:
        raise RuntimeError(done.stderr or done.stdout)
    out = dict(
        line.split("=", 1) for line in done.stdout.splitlines() if "=" in line
    )
    # Singular appends one entry to the numerator that is not a coefficient.
    numerator = [int(v) for v in out["hilb"].split(",")][:-1]
    ours = list(row["weighted"]["numerator"])
    while ours and ours[-1] == 0:
        ours.pop()
    while numerator and numerator[-1] == 0:
        numerator.pop()
    return {
        "basis in Singular's ideal": out["member"] == "0",
        "same leading ideal": out["leads"] == "0",
        "vdim": int(out["vdim"]) == row["expected_dimension"],
        "weighted numerator": numerator == ours,
    }


def main():
    if shutil.which("Singular") is None:
        print("Singular is not on PATH", file=sys.stderr)
        return 2
    if len(sys.argv) != 2:
        print("usage: check_singular.py FULL_OUTPUT (the study's output, not runs.json.gz)",
              file=sys.stderr)
        return 2
    failed = 0
    for row in records.load(sys.argv[1]):
        try:
            verdicts = check(row)
        except (RuntimeError, KeyError, subprocess.TimeoutExpired) as error:
            print(f"SINGULAR FAILED on {row['name']}: {error}", file=sys.stderr)
            return 2
        bad = [name for name, ok in verdicts.items() if not ok]
        failed += bool(bad)
        print(row["name"], "agrees" if not bad else "DISAGREES: " + ", ".join(bad))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
