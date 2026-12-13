"""Regenerate the small pencils, then count the matrices in both Zeebra routes."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "1789-minrank"))
import smoke
from research_records import sha256_file


def staircase(leads, bound):
    """Degree histogram of the complement of the grevlex leading ideal."""
    n = len(leads[0])
    layer = {(0,) * n}
    counts = []
    while layer:
        counts.append(len(layer))
        assert sum(counts) <= bound, "staircase exceeds Singular's dimension"
        successors = set()
        for m in layer:
            for i in range(n):
                u = m[:i] + (m[i]+1,) + m[i+1:]
                if not any(all(a <= b for a, b in zip(lead, u)) for lead in leads):
                    successors.add(u)
        layer = successors
    assert sum(counts) == bound
    return counts


def collect(work, name):
    row = smoke.corpus.record(name, smoke.corpus.head(), task="T-PT1")
    p = row["field"]["characteristic"]
    n = len(row["variables"])
    binary = work / f"rows{n}"
    equations = row["equations"]
    text = "\n\n".join("\n".join(" ".join(map(str, [*t["coefficient"], *t["exponents"]]))
                                for t in poly) for poly in equations)
    output = subprocess.check_output([binary], input=f"{p}\n{text}", text=True, timeout=300)
    batches = {"f4": [], "sig": []}
    basis = []
    for line in output.splitlines():
        tag, _, rest = line.partition(" ")
        if tag in batches:
            batches[tag].append(list(map(int, rest.split())))
        elif tag == "pair":
            pair = int(rest)
        elif tag == "poly":
            basis.append({})
        else:
            assert tag == "term"
            c, exponents = rest.split(" ", 1)
            basis[-1][tuple(json.loads(exponents))] = int(c)
    digest = smoke.oracle.basis_digest(row, basis)
    entry = dict(variables=row["variables"], equations=smoke.oracle.generator_texts(row))
    singular = smoke.oracle.singular_reference(row, entry, "Singular", 300)
    with TemporaryDirectory() as tmp:
        msolve = smoke.msolve(row, tmp, "msolve")
    assert msolve["reduced_basis_digest"] == singular["reduced_basis_digest"] == digest, name
    leads = smoke.oracle.leading_exponents(basis)
    hilbert = staircase(leads, singular["vdim"])
    return dict(id=name, binary=sha256_file(binary), input=row["normalized_input_digest"],
                variables=n, equations=len(equations), degree=max(sum(t["exponents"]) for e in equations for t in e),
                singular=singular, msolve=msolve,
                dimension=smoke.predicted_vdim(name), digest=digest, hilbert=hilbert,
                basis_degree=max(map(sum, leads)), pair=pair, **batches)


if __name__ == "__main__":
    for seed in (1, 2):
        for base in smoke.ROWS:
            name = base.replace("-s1@", f"-s{seed}@")
            print(name, file=sys.stderr, flush=True)
            print(json.dumps(collect(Path(sys.argv[1]).resolve(), name)), flush=True)
