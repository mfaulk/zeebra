#!/usr/bin/env python3
"""Tests for tools/readme-charts.py: the ratios, README table and committed SVGs."""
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


class SummaryTest(unittest.TestCase):
    def test_speedups_include_losses_and_invert_each_ratio_before_the_median(self):
        # Three wins and one loss. The two middle speedups are 2 and 4.
        self.assertEqual(charts.summary([0.125, 0.25, 0.5, 2]), ('Zeebra', '3 of 4', '3.00×'))
        self.assertEqual(charts.summary([8, 4, 2, 0.5]), ('grobx', '3 of 4', '3.00×'))

    def test_only_strict_wins_count_before_rounding(self):
        self.assertEqual(charts.summary([1, 0.9999, 1]), ('Zeebra', '1 of 3', '1.00×'))
        self.assertEqual(charts.summary([0.5, 3]), ('Tie', '1 of 2', '—'))


TABLE = """| Field | Threads | Faster engine | Systems won | Median speedup |
|---|---:|---|---:|---:|
| GF(2⁶⁴ − 59) | 1 | **Zeebra** | 10 of 11 | 1.48× |
| GF(2⁶⁴ − 59) | 8 | **Zeebra** | 10 of 11 | 1.78× |
| BabyBear (31-bit) | 1 | **grobx** | 10 of 13 | 1.16× |
| BabyBear (31-bit) | 8 | **grobx** | 11 of 13 | 1.35× |
"""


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

    def test_readme_compares_cells_without_emphasis_or_spacing(self):
        styled = TABLE.replace('**Zeebra**', '_Zeebra_').replace('10 of', '**10**   of')
        self.assertFalse(charts.summary_diff(self.records, styled))

    def test_diff_shows_the_wrong_and_correct_cells(self):
        changed = TABLE.replace('**Zeebra** | 10 of 11 | 1.48×', 'grobx | 9 of 11 | 0.68×')
        self.assertEqual(charts.summary_diff(self.records, changed),
                         '- GF(2⁶⁴ − 59) | 1 | grobx | 9 of 11 | 0.68×\n'
                         '+ GF(2⁶⁴ − 59) | 1 | Zeebra | 10 of 11 | 1.48×')

    def test_missing_or_duplicate_table_row_is_a_finding(self):
        row = TABLE.splitlines(keepends=True)[2]
        self.assertIn('+ GF(2⁶⁴', charts.summary_diff(self.records, TABLE.replace(row, '')))
        with self.assertRaisesRegex(ValueError, 'duplicate'):
            charts.summary_diff(self.records, TABLE + row.replace('**Zeebra**', 'grobx'))

    def test_missing_system_or_worker_arm_is_a_finding(self):
        for arm in ('grobx-exact-t8', 'zeebra-exact', None):
            records = [r for r in self.records if not (
                r['row'] == 'eco-12' and r['field'] == 'w59' and (arm is None or r['arm'] == arm))]
            with self.subTest(arm=arm), self.assertRaisesRegex(ValueError, 'w59'):
                charts.summary_diff(records, TABLE)

    def test_absent_worker_count_is_not_dropped(self):
        records = [r for r in self.records if r['workers'] != 8]
        with self.assertRaisesRegex(ValueError, '8 threads'):
            charts.summary_diff(records, TABLE)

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
