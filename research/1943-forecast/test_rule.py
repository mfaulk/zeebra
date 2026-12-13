import unittest

from rule import forecasts


def cut(degree, live, entries, columns=1, pending=1):
    return dict(degree=degree, live=live, entries=entries, columns=columns,
                pending=pending, ns=degree * 10)


def scores(*cuts, arm="sig"):
    return list(forecasts(dict(arm=arm, cuts=cuts, budget=100, columns=50)))


class ForecastTest(unittest.TestCase):
    def test_prefix_only(self):
        prefix = [cut(1, 10, 2), cut(2, 30, 8)]
        self.assertEqual(scores(*prefix), scores(*prefix, cut(3, 80, 15))[:1])
        k, ns, ratios = scores(*prefix)[0]
        self.assertEqual((k, ns), (2, 20))
        self.assertAlmostEqual(ratios["bytes"], .9)
        self.assertAlmostEqual(ratios["entries"], 1.2)
        self.assertNotIn("columns", ratios)

    def test_same_degree_peak_and_gap(self):
        rows = scores(cut(1, 10, 1), cut(1, 5, 1), cut(3, 40, 9), cut(3, 30, 16))
        self.assertEqual(len(rows), 2)
        self.assertAlmostEqual(rows[0][2]["bytes"], .8)
        self.assertAlmostEqual(rows[1][2]["entries"], 1.6)

    def test_no_history_or_work(self):
        self.assertFalse(scores(cut(2, 10, 1), cut(1, 80, 1), cut(3, 100, 2, pending=0)))

    def test_f4_and_zero_denominators(self):
        _, _, ratios = scores(cut(1, 0, 0, 2), cut(2, 20, 10, 10), arm="f4")[0]
        self.assertEqual(ratios, dict(bytes=0, entries=0, columns=1))


class RecordedEvidenceTest(unittest.TestCase):
    def test_threshold_conflict_on_equal_budgets(self):
        from summarize import HERE, complete, iter_jsonl, status

        rows = {r["name"]: r for r in iter_jsonl(HERE / "runs.jsonl.gz") if r["arm"] == "sig"}
        air, guard = rows["air"], rows["minrank"]
        self.assertEqual(air["budget"], guard["budget"])
        self.assertEqual(status(air), "TimeBudgetExceeded")
        self.assertTrue(complete(guard))
        for signal in ("bytes", "entries"):
            air_max = max(s[signal] for _, _, s in forecasts(air))
            guard_early = max(s[signal] for _, ns, s in forecasts(guard) if 2 * ns <= guard["ns"])
            self.assertLess(air_max, guard_early)

    def test_control_digests(self):
        from summarize import HERE, complete, iter_jsonl

        def digests(path):
            return {r["name"]: r["status"] for r in iter_jsonl(path)
                    if r["arm"] == "sig" and r["name"] in ("noon", "minrank") and complete(r)}

        actual = digests(HERE / "runs.jsonl.gz")
        self.assertEqual(set(actual), {"minrank", "noon"})
        self.assertEqual(actual, digests(HERE.parent / "1944-prefix/wide.jsonl.gz"))


if __name__ == "__main__":
    unittest.main()
