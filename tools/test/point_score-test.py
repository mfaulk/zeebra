#!/usr/bin/env python3
"""Outcome accounting for #1995."""
import gzip
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import point_score as ps

GOOD = dict(status="completed-verified", outcome="verified-point", accepted=True,
            wall_ms=200, charged_ms={"verification": 10}, retries=0)


class Score(unittest.TestCase):
    def test_evidence_and_limits(self):
        for change, reason in [
            (dict(accepted=False), "rejected"), (dict(accepted=None), "unverified"),
            (dict(status="completed-unverified"), "unverified"),
            (dict(status="rss-limit"), "rss-limit"), (dict(wall_ms=1001), "timeout"),
            (dict(outcome="no-base-field-point"), "uncertified"),
        ]:
            self.assertEqual(ps.attempt(dict(GOOD, **change), 1000).result, reason)

    def test_penalties(self):
        bad = dict(status="memory-refusal", wall_ms=100)
        none = dict(GOOD, outcome="no-base-field-point", certified=True, wall_ms=400)
        rows = [ps.attempt(r, 1000) for r in (GOOD, bad, none)]
        self.assertEqual(ps.metrics(rows, 1000, True),
                         [3, 1, 1, "memory-refusal=1", "0.333 [0.061,0.792]",
                          "200", "1400", "6733.33", "700", "400", "-", "-"])
        self.assertEqual(ps.metrics(rows[1:], 1000, True)[8], "-")
        self.assertEqual(ps.metrics(rows[:1], 1000)[8:], ["-", "-", "10", 0])

    def test_fallback(self):
        first = dict(GOOD, accepted=False, fallback=GOOD)
        row = ps.policy(first, 1000)
        self.assertEqual(row, ps.Attempt("found", 400, 20, 1))
        self.assertEqual(ps.policy(first, 300).result, "timeout")
        self.assertEqual(ps.policy(GOOD, 1000), ps.attempt(GOOD, 1000))
        with self.assertRaises(ValueError):
            ps.policy(dict(GOOD, accepted=False), 1000)

    def test_cancelled(self):
        rows = [ps.attempt(r, 500) for r in (GOOD, dict(status="not-run"))]
        self.assertEqual(ps.metrics(rows, 500, True)[6:9], ["600", "2600", "-"])

    def test_jsonl(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "selection.jsonl.gz"
            with gzip.open(path, "wt") as stream:
                for status in ("timeout", "bound", "incorrect-output"):
                    print(json.dumps(dict(GOOD, status=status)), file=stream)
            rows = [ps.attempt(r, 500) for r in ps.records(path)]
            self.assertEqual(ps.metrics(rows, 500)[3], "bound=1, incorrect-output=1, timeout=1")

    def test_report(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "report.json"
            for fields, expected in [(GOOD, 0), (dict(status="completed-verified", wall_ms=1), 1),
                                     (dict(GOOD, wall_ms=-1), 2)]:
                path.write_text(json.dumps({"selection": [dict(fields, instance="i", workers=1, arm="a")]}))
                proc = subprocess.run([sys.executable, ps.__file__, str(path), "--budget-ms", "500"],
                                      capture_output=True, text=True)
                self.assertEqual(proc.returncode, expected, proc.stderr)
                if expected != 2:
                    self.assertIn("PAR-10", proc.stdout)


if __name__ == "__main__":
    unittest.main()
