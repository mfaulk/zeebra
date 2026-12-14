#!/usr/bin/env python3
"""Check team accounting against the retired instrument's independent tables."""
import json
from pathlib import Path
import runpy
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
TOOL = ROOT / "tools/bench_team.py"
RECORDS = ROOT / "research/1806-team-idle"
account = runpy.run_path(str(TOOL))["account"]
causes = runpy.run_path(str(ROOT / "research/1798-team-idle/table.py"))["causes"]


def attempt():
    return json.loads((RECORDS / "records.jsonl").read_text().splitlines()[0])


class TeamTest(unittest.TestCase):
    def test_archives(self):
        for path, expected in [(ROOT / "research/1798-team-idle/records.jsonl", 18),
                               (RECORDS / "records.jsonl", 36), (RECORDS / "adaptive.jsonl", 12)]:
            rows = list(map(json.loads, path.read_text().splitlines()))
            self.assertEqual(len(rows), expected)
            for row in rows:
                result = account(row)
                for old, new in zip(row["team_idle"]["stages"], result["stages"]):
                    waits = causes(old, result["team"])
                    self.assertEqual(new["empty_ns"], waits.pop("empty seats"))
                    self.assertEqual(new["waiting_ns"], sum(waits.values()))
                    self.assertEqual(new["seats_ns"], old["busy_ns"] + old["idle_ns"])

    def test_all_attempts_including_outliers(self):
        proc = subprocess.run([sys.executable, str(TOOL), "--check", str(RECORDS / "records.jsonl"),
                               str(RECORDS / "adaptive.jsonl")], capture_output=True, text=True)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        rows = list(map(json.loads, proc.stdout.splitlines()))
        self.assertEqual(len(rows), 48)
        self.assertEqual([(r["id"], r["rep"]) for r in rows if not r["cpu_ok"]],
                         [("mq-full-14-s0@babybear", 1), ("mq-full-13-s0@goldilocks", 1)])

    def test_corruption(self):
        for key in ("busy_ns", "idle_ns", "spinning_ns", "wall_ns", "workers"):
            row = attempt()
            row["team_idle"][key] += 1
            with self.assertRaises(ValueError):
                account(row)
        for key in ("seated_ns", "busy_ns", "barrier_wait_ns", "join_wait_ns"):
            row = attempt()
            row["team_idle"]["stages"][0][key] += 1
            with self.assertRaises(ValueError):
                account(row)

    def test_threshold_and_join_overlap(self):
        row = attempt()
        idle = row["team_idle"]
        row["call_cpu_ns"] = 100
        row["team"] = idle["workers"] = 2
        for busy, expected in [(97, False), (98, True), (102, True), (103, False)]:
            # Two workers plus a caller joining for the full wall. Only the
            # workers' barrier wait consumes seats, and it does not spin.
            stage = dict.fromkeys(idle["stages"][0], 0)
            stage.update(stage="test", wall_ns=60, seated_ns=120, join_wait_ns=60,
                         busy_ns=busy, idle_ns=120 - busy, barrier_wait_ns=120 - busy)
            idle.update(stages=[stage], wall_ns=60, busy_ns=busy, idle_ns=120 - busy, spinning_ns=0)
            result = account(row)
            self.assertIs(result["cpu_ok"], expected)
            self.assertEqual(result["totals"]["waiting_ns"], 120 - busy)
        stage["join_wait_ns"] -= 1
        with self.assertRaises(ValueError):
            account(row)

    def test_unavailable_cpu(self):
        for cpu in (None, 0):
            result = account(dict(attempt(), call_cpu_ns=cpu))
            self.assertIsNone(result["cpu_ratio"])
            self.assertIsNone(result["cpu_ok"])


if __name__ == "__main__":
    unittest.main()
