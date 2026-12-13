"""Unit checks plus an optional audit of all exported presentations."""
from collections import Counter
from io import StringIO
import unittest
import sys

from census import census, fills, graph, imported, rename_key, shift_key


class CensusTests(unittest.TestCase):
    def test_graph(self):
        self.assertEqual(graph(6, [{0, 1, 2}, {3, 4}]), (2, 2))
        self.assertEqual(graph(4, [{0, 1}, {1, 2}, {2, 3}, {3, 0}]), (1, 2))

    def test_single_pivot(self):
        # x+y+1 and x^3. Replacing x yields four terms, replacing y leaves one.
        self.assertEqual(fills([[(1, (0,)), (1, (1,)), (1, ())], [(1, (0, 0, 0))]]),
                         (1, 2, 1, 4, 0, 0))
        self.assertEqual(fills([[(1, (0,))], [(1, (0, 0)), (1, ())]])[:4], (1, 1, 1, 1))

    def test_unique_definition(self):
        row = [(1, (0,)), (1, (1, 1))]
        self.assertEqual(fills([row])[-2:], (1, 1))
        self.assertEqual(fills([row, row])[-2:], (0, 0))
        self.assertEqual(fills([row + [(1, (0, 1))]])[-2:], (0, 0))

    def test_rename(self):
        a = rename_key([(1, (0,)), (2, (1, 1))], {0, 1})
        self.assertEqual(a, rename_key([(1, (7,)), (2, (4, 4))], {4, 7}))
        self.assertNotEqual(a, rename_key([(1, (7,)), (3, (4, 4))], {4, 7}))

    def test_shift_preserves_distances_and_public_values(self):
        def key(labels):
            return shift_key([(1, (0, 1)), (2, (2,))], {0, 1, 2}, labels)
        ref = key(["t0:0", "t1:1", "p0"])
        self.assertEqual(ref, key(["t0:7", "t1:8", "p0"]))
        self.assertNotEqual(ref, key(["t0:7", "t1:9", "p0"]))
        self.assertNotEqual(ref, key(["t0:7", "t1:8", "p1"]))

    def test_empty_rows_and_unused_variables(self):
        fixture, = imported(StringIO("# acir/test v0 v1\n\n1,0 3\n"))
        self.assertEqual(census(*fixture)[:3], [2, 1, 2])
        self.assertEqual(census(*fixture)[9:12], [1, 0, 1])


def audit(stream):
    counts = {}
    for name, labels, rows in imported(stream):
        counts[name] = census(name, labels, rows)
        if name.startswith("air/poseidon2-air-chain-"):
            last = int(name.split("-")[-1]) - 1
            uses = Counter(v for row in rows for _, m in row for v in m)
            leaves = {labels[m[0]] for row in rows if any(len(t) > 1 for _, t in row)
                      for _, m in row if len(m) == 1 and uses[m[0]] == 1}
            assert leaves == {f"t{i}:{last}" for i in range(282, 298)}
            assert counts[name][8] == len(leaves)
    assert len(counts) == 23
    for h in (1, 2, 4):
        row = counts[f"air/poseidon2-air-chain-{h}"]
        assert row[:4] == [16 + 298*h, 16 + 298*h, 31 + 130212*h, 16 + 16*h]
        assert row[9:11] == [1, 59]
        assert row[14] == (314 if h == 1 else 330)
    assert counts["halo2/poseidon"][:3] == [141, 139, 2654]


if __name__ == "__main__":
    if sys.argv[1:] == ["--audit"]:
        audit(sys.stdin)
    else:
        unittest.main()
