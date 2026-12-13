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


for label, shape, field, n in (("poseidon", "poseidon2-rf2-rp2-s0", "koalabear", 20),
                               ("mimc", "feistel-mimc-r7", "w59", 7)):
    export(label, permutation_corpus.record(shape, field, permutation_corpus.head(),
                                           task="T-PT1"), n)
