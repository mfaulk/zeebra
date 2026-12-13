"""Export both permutation models without reordering variables."""
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "tools"))
import permutation_corpus

data = Path(sys.argv[1])
data.mkdir()


def export(name, record, n):
    with (data / name).open("w") as out:
        for equation in record["equations"]:
            for term in equation:
                assert len(term["exponents"]) == n and len(term["coefficient"]) == 1
                print(*term["coefficient"], *term["exponents"], file=out)
            print(file=out)


for label, field, width in (("k", "koalabear", 18), ("g", "goldilocks", 9)):
    for partial in (2, 3):
        name = f"poseidon2-rf2-rp{partial}-s0"
        export(f"{label}{partial}", permutation_corpus.record(name, field, permutation_corpus.head(),
                                                             task="T-PT1"), width + partial)
for rounds in (7, 8, 9):
    export(f"m{rounds}", permutation_corpus.record(f"feistel-mimc-r{rounds}", "w59",
                                                  permutation_corpus.head(), task="T-PT1"), rounds)
