#!/usr/bin/env python3
"""#1352: msolve's verbose rounds pair with its counted rounds, and the tables add up."""
import importlib.util
import pathlib
import unittest

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("counts", HERE / "counts.py")
counts = importlib.util.module_from_spec(spec)
spec.loader.exec_module(counts)

LOG = (HERE / "fixtures" / "msolve-mq-random-10@gf32003.log").read_text()


class MsolveRounds(unittest.TestCase):
    # Ten rounds, #737's shapes, and each round's counted work beside its shape.
    def test_rounds_carry_shapes_and_counted_work(self):
        rounds, final = counts.msolve_rounds(LOG)
        self.assertEqual(len(rounds), 10)
        self.assertEqual([r["degree"] for r in rounds], [2, 3, 4, 5, 6, 6, 6, 7, 7, 8])
        self.assertEqual((rounds[1]["rows"], rounds[1]["columns"]), (82, 178))
        self.assertEqual(rounds[7]["selected"], 733)
        self.assertEqual((rounds[7]["new"], rounds[7]["zero"]), (8, 725))
        self.assertEqual(rounds[7]["forward_products"], 262997024 - 83408065)
        self.assertEqual(sum(r["forward_products"] for r in rounds), 280568561)
        self.assertEqual(sum(r["newpiv_products"] for r in rounds), 644764)
        self.assertEqual(sum(r["zero"] for r in rounds), 1530)

    # The final basis reduction is its own record, matched to Zeebra's final pass.
    def test_final_reduction_is_separate(self):
        _, final = counts.msolve_rounds(LOG)
        self.assertEqual((final["rows"], final["columns"], final["new"]), (252, 606, 247))
        self.assertEqual((final["final_apps"], final["final_products"]), (281, 93441))

    # Nonzeros are estimated from a two-decimal percentage, as #737 did.
    def test_nonzeros_are_estimated_from_density(self):
        rounds, _ = counts.msolve_rounds(LOG)
        self.assertEqual(rounds[0]["nonzeros_est"], round(14 * 40 * 0.1804))

    # A log whose round lines and snapshots disagree in number is refused.
    def test_mismatched_log_is_refused(self):
        broken = LOG.replace("  3      14      14      82 x 178         6.65%", "", 1)
        with self.assertRaises(ValueError):
            counts.msolve_rounds(broken)


class Summary(unittest.TestCase):
    def zeebra(self):
        batch = lambda deg, fwd, bwd, zero: {
            "degree": deg, "pairs": 1, "rows": 10, "columns": 10, "initial_entries": 5,
            "rank": 9, "zero_rows": zero, "reducer_rows": 4,
            "forward": {"apps": 1, "products": fwd, "rows_zero": 0},
            "backward": {"apps": 1, "products": bwd, "rows_zero": 0},
        }
        return {"batches": [batch(2, 10, 1, 0), batch(3, 30, 3, 2), batch(3, 60, 6, 1)],
                "outside_batch": batch(0, 0, 5, 0), "basis": 3}

    # Batches are grouped by degree, so a degree with several rounds is one line.
    def test_work_by_degree_groups_rounds(self):
        by = counts.by_degree(self.zeebra()["batches"], counts.zeebra_products)
        self.assertEqual(by, {2: (10, 1), 3: (90, 9)})

    # The work ratio and its split: forward excess and backward excess as shares of the gap.
    def test_gap_split(self):
        z = self.zeebra()
        m = [{"degree": 2, "forward_products": 10, "newpiv_products": 0},
             {"degree": 3, "forward_products": 40, "newpiv_products": 1}]
        split = counts.gap(z["batches"], m)
        self.assertEqual(split["zeebra"], 110)
        self.assertEqual(split["msolve"], 51)
        self.assertAlmostEqual(split["forward_share"], 50 / 59)
        self.assertAlmostEqual(split["backward_share"], 9 / 59)


if __name__ == "__main__":
    unittest.main()
