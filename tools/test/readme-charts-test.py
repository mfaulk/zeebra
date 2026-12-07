#!/usr/bin/env python3
"""Tests for tools/readme-charts.py: the ratios it charts and the committed SVGs."""
import importlib.util
import subprocess
import sys
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent.parent / 'readme-charts.py'
spec = importlib.util.spec_from_file_location('readme_charts', SCRIPT)
charts = importlib.util.module_from_spec(spec)
spec.loader.exec_module(charts)


def rec(arm, workers, ns, row='r', read='m40-i-guard', **kw):
    base = {'read': read, 'field': 'w59', 'arm': arm, 'workers': workers, 'row': row, 'ns': ns,
            'complete': True, 'flagged': False, 'session_void': False}
    base.update(kw)
    return base


class RatioTest(unittest.TestCase):
    def test_ratio_is_zeebra_median_over_grobx_median(self):
        """A row's ratio at a count is the median Zeebra time over the median grobx time."""
        records = [rec('zeebra-exact', 8, ns) for ns in (1, 2, 9)] + \
                  [rec('grobx-exact-t8', 8, ns) for ns in (4, 4, 4)]
        self.assertAlmostEqual(charts.ratios(records, charts.PANELS[1])['r'][8], 0.5)

    def test_flagged_incomplete_and_void_attempts_are_dropped(self):
        """Only complete, unflagged attempts from a non-void session enter a median."""
        records = [rec('zeebra-exact', 1, 1), rec('grobx-exact-t1', 1, 1),
                   rec('zeebra-exact', 1, 100, flagged=True),
                   rec('zeebra-exact', 1, 100, complete=False),
                   rec('zeebra-exact', 1, 100, session_void=True)]
        self.assertAlmostEqual(charts.ratios(records, charts.PANELS[1])['r'][1], 1.0)

    def test_babybear_panel_reads_the_confirm_job_arm_names(self):
        """The BabyBear panel pairs zeebra-exact with grobx-exact at one thread, as M40's confirm job names it."""
        records = [rec('zeebra-exact', 1, 3, read='m40-i-confirm', field='babybear'),
                   rec('grobx-exact', 1, 2, read='m40-i-confirm', field='babybear')]
        self.assertAlmostEqual(charts.ratios(records, charts.PANELS[0])['r'][1], 1.5)


class CommittedDataTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.records = charts.load(charts.RECORDS)

    def test_every_measured_row_is_charted(self):
        """No row is left off a panel: 13 BabyBear rows and 11 rows at 2^64 - 59."""
        self.assertEqual(len(charts.ratios(self.records, charts.PANELS[0])), 13)
        self.assertEqual(len(charts.ratios(self.records, charts.PANELS[1])), 11)
        for panel in charts.PANELS:
            for row, rs in charts.ratios(self.records, panel).items():
                self.assertEqual(sorted(rs), list(charts.COUNTS), row)

    def test_ratios_match_the_m40_report_medians(self):
        """Ratios agree with the median seconds in docs/MILESTONE-SERIAL-STAGES.md section 13.4."""
        bb = charts.ratios(self.records, charts.PANELS[0])
        w59 = charts.ratios(self.records, charts.PANELS[1])
        self.assertAlmostEqual(bb['katsura-13'][8], 1.630 / 1.657, places=2)
        self.assertAlmostEqual(w59['noon-10'][8], 4.415 / 23.155, places=2)
        self.assertAlmostEqual(w59['katsura-13'][1], 18.649 / 35.761, places=2)

    def test_svgs_name_every_row_and_the_commit(self):
        """Each rendered chart labels every row and states the commit it was measured at."""
        for theme in charts.THEMES:
            svg = charts.render(self.records, theme)
            self.assertIn(charts.COMMIT, svg)
            for panel in charts.PANELS:
                for row in charts.ratios(self.records, panel):
                    self.assertIn(f'>{row}<', svg)

    def test_committed_svgs_are_current(self):
        """The SVGs in the repository are exactly what the script renders from the records."""
        done = subprocess.run([sys.executable, str(SCRIPT), '--check'], capture_output=True, text=True)
        self.assertEqual(done.returncode, 0, done.stderr)


if __name__ == '__main__':
    unittest.main()
