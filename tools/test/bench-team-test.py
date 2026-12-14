#!/usr/bin/env python3
"""Check team accounting against the retired instrument's independent tables."""
import gzip
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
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

    def test_conventional_team(self):
        for arm in ("f4", "cap16"):
            row = dict(attempt(), engine=arm, team=None)
            self.assertEqual(account(row)["team"], row["workers"])
            with self.assertRaises(ValueError):
                account(dict(row, workers=row["workers"] + 1))
        with self.assertRaises(ValueError):
            account(dict(attempt(), engine="sig", team=None))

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



class ComparisonTest(unittest.TestCase):
    def compare(self, *args):
        return subprocess.run([sys.executable, str(TOOL.with_name("bench_team_compare.py")),
                               *map(str, args)], capture_output=True, text=True)

    def test_archived_shares(self):
        ref = RECORDS / "records.jsonl"
        same = self.compare(ref, ref)
        self.assertEqual(same.returncode, 0, same.stderr)
        rows = list(map(json.loads, same.stdout.splitlines()))
        self.assertEqual(len(rows), 18)
        self.assertTrue(all(not any(r["delta_pp"].values()) for r in rows))
        adaptive = RECORDS / "adaptive.jsonl"
        self.assertEqual(self.compare(ref, adaptive).returncode, 2)
        check = self.compare(ref, adaptive, "--workers", 32)
        self.assertEqual(check.returncode, 1, check.stderr)
        rows = list(map(json.loads, check.stdout.splitlines()))
        self.assertEqual(len(rows), 6)
        self.assertEqual(sum(bool(r["cpu_failures"]) for r in rows), 2)
        self.assertTrue(all(r["shares_ok"] for r in rows))
        self.assertAlmostEqual(max(abs(d) for r in rows for d in r["delta_pp"].values()), 1.11678, 5)

    def test_conventional_comparison(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "on"
            source.write_text(json.dumps(dict(attempt(), engine="f4", team=None)))
            result = self.compare(source, source)
            self.assertEqual(result.returncode, 0, result.stderr)

    def test_share_boundary(self):
        with tempfile.TemporaryDirectory() as tmp:
            ref, on = Path(tmp) / "ref", Path(tmp) / "on"
            row = attempt()
            row["team"] = row["workers"] = 2
            idle = row["team_idle"]
            stage = dict.fromkeys(idle["stages"][0], 0)
            stage.update(stage="test", wall_ns=50, seated_ns=50)
            for busy, code in [(90, 0), (92, 0), (87, 1)]:
                stage.update(busy_ns=busy, idle_ns=100 - busy, barrier_wait_ns=100 - busy)
                idle.update(stages=[stage], workers=2, wall_ns=50, busy_ns=busy,
                            idle_ns=100 - busy, spinning_ns=0)
                row["call_cpu_ns"] = busy
                if busy == 90:
                    ref.write_text(json.dumps(row))
                on.write_text(json.dumps(row))
                proc = self.compare(ref, on)
                self.assertEqual(proc.returncode, code, proc.stderr)
                self.assertEqual(json.loads(proc.stdout)["delta_pp"]["busy"], busy - 90)

    def test_extract_off(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            blobs = root / "journal/blobs"
            blobs.mkdir(parents=True)
            arm = dict(name="off", commit="abc", sha256="f" * 64)
            (root / "manifest.json").write_text(json.dumps(dict(arms=[arm], run=dict(cpus="0-7"))))
            line = dict(kind="exit", cell=dict(arm="off", rep=0), stdout="reply", metadata={})
            (root / "journal/journal.jsonl").write_text(json.dumps(line))
            command = [sys.executable, str(RECORDS / "extract.py"), tmp, "--arm", "off"]
            for reply, expected in [({}, 1), (attempt(), 1), (dict(attempt(), team_idle=None), 0)]:
                (blobs / "reply.gz").write_bytes(gzip.compress(json.dumps(reply).encode()))
                proc = subprocess.run(command + ["--off"], capture_output=True, text=True)
                self.assertEqual(proc.returncode, expected, proc.stderr)
            self.assertEqual(subprocess.run(command, capture_output=True).returncode, 1)

    def test_paired_cost(self):
        with tempfile.TemporaryDirectory() as tmp:
            on, off = Path(tmp) / "on", Path(tmp) / "off"
            row = attempt()
            row["call_ns"] = 201_000_000_000
            on.write_text(json.dumps(row))
            control = dict(row, arm="off", team_idle=None, call_ns=200_000_000_000)
            off.write_text(json.dumps(control))
            proc = self.compare(on, on, "--off", off)
            self.assertEqual(proc.returncode, 1, proc.stderr)
            self.assertEqual(json.loads(proc.stdout)["overhead_pct"], 0.5)
            control["call_ns"] += 1
            off.write_text(json.dumps(control))
            self.assertEqual(self.compare(on, on, "--off", off).returncode, 0)
            for change in (dict(rep=2), dict(job="other"), dict(basis_sha256="a" * 64),
                           dict(flagged=True), dict(team_idle=row["team_idle"]), dict(status="timeout")):
                with self.subTest(change=list(change)):
                    off.write_text(json.dumps(dict(control, **change)))
                    self.assertEqual(self.compare(on, on, "--off", off).returncode, 2)
            off.write_text((json.dumps(control) + "\n") * 2)
            self.assertEqual(self.compare(on, on, "--off", off).returncode, 2)


if __name__ == "__main__":
    unittest.main()
