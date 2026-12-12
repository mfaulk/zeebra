#!/usr/bin/env python3
"""Tests for tools/research-index.py over a synthetic repository."""
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent.parent / 'research-index.py'

FILES = {
    'docs/MILESTONE-BANDS.md': '# M39 — Bands and row reuse\n\n**Status:** reported 2026-12-05. More.\n',
    'docs/MILESTONE-OLD.md': '# Milestone: Sparse F4\n\nBranch `x`.\nStatus: complete. Baseline `abc`.\n',
    'docs/research/1652-parallel-symbolic.md':
        '# Symbolic rounds on the team (#1652, package S)\n\n'
        '**Verdict:** adopted. On by default.\n'
        '**Status:** adopted 2026-12-06. Three families take 1.20–1.27× on the\n8-worker call.\n'
        '**Measured at:** `abc`\n',
    'docs/research/old-note.md':
        '# Cached degrees | a table-breaking title\n\n'
        'Issue [#317](https://example.invalid/317), M27-A.\n\n'
        '**Status:** the stage gate **rejects** adoption (see [x](y.md))\nand nothing ships.\n\nBody #999.\n',
    'tools/research-index-legacy.txt': '# Notes older than the verdict rule.\nold-note.md\n',
}


class ResearchIndexTest(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(os.path.realpath(scratch.name))
        for name, text in FILES.items():
            self.write(name, text)

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def run_tool(self, *args):
        return subprocess.run([sys.executable, str(SCRIPT), '--root', str(self.root), *args],
                              capture_output=True, text=True, check=False)

    def index(self):
        return (self.root / 'docs/research/README.md').read_text()

    def test_each_row_is_read_from_the_document_header(self):
        result = self.run_tool()
        self.assertEqual(result.returncode, 0, result.stderr)
        index = self.index()
        self.assertIn('| [Symbolic rounds on the team (#1652, package S)](1652-parallel-symbolic.md) '
                      '| #1652 | adopted. On by default. | adopted 2026-12-06. |', index)
        self.assertIn('| [Cached degrees \\| a table-breaking title](old-note.md) | #317 |  '
                      '| the stage gate rejects adoption (see x) and nothing ships. |', index)
        # No count in the header: two merges that each add a note would leave it one short (#1856).
        self.assertIn('\n## Notes\n', index)
        self.assertNotIn('Notes (', index)

    def test_milestones_are_listed_newest_first_with_unnumbered_ones_last(self):
        self.run_tool()
        index = self.index()
        numbered = index.index('| M39 | [Bands and row reuse](../MILESTONE-BANDS.md) | reported 2026-12-05. |')
        unnumbered = index.index('| — | [Sparse F4](../MILESTONE-OLD.md) | complete. |')
        self.assertLess(numbered, unnumbered)

    def test_the_index_declares_its_figures_as_quoted(self):
        self.run_tool()
        self.assertIn('**Measured at:** not measured here', '\n'.join(self.index().splitlines()[:40]))

    def test_check_passes_on_a_fresh_index_and_names_a_stale_one(self):
        self.assertEqual(self.run_tool('--check').returncode, 2)  # no index yet: cannot compare
        self.run_tool()
        self.assertEqual(self.run_tool('--check').returncode, 0)
        self.write('docs/research/1652-parallel-symbolic.md',
                   FILES['docs/research/1652-parallel-symbolic.md'].replace('adopted. On', 'rejected. Off'))
        result = self.run_tool('--check')
        self.assertEqual(result.returncode, 1)
        self.assertIn('out of date', result.stderr)

    def test_a_new_note_without_a_valid_verdict_is_a_finding(self):
        for header in ('', '**Verdict:** promising\n', '**Verdict:** adoptedish\n'):
            with self.subTest(header=header):
                self.write('docs/research/new-note.md', f'# A new study (#5)\n\n{header}Text.\n')
                result = self.run_tool()
                self.assertEqual(result.returncode, 1)
                self.assertIn('docs/research/new-note.md', result.stderr)

    def test_every_verdict_word_is_accepted(self):
        for verdict in ('adopted', 'rejected: the gate fails', 'pending the bench-host read',
                        'superseded by [x](1652-parallel-symbolic.md)', 'reference'):
            with self.subTest(verdict=verdict):
                self.write('docs/research/new-note.md', f'# A new study (#5)\n\n**Verdict:** {verdict}\n')
                self.assertEqual(self.run_tool().returncode, 0)

    def test_a_verdict_below_the_header_does_not_count(self):
        self.write('docs/research/new-note.md', '# A new study (#5)\n' + 'line\n' * 45 + '**Verdict:** adopted\n')
        self.assertEqual(self.run_tool().returncode, 1)

    def test_the_legacy_list_only_shrinks(self):
        self.write('docs/research/old-note.md', FILES['docs/research/old-note.md'] + '')
        self.write('tools/research-index-legacy.txt', 'old-note.md\ngone.md\n1652-parallel-symbolic.md\n')
        result = self.run_tool()
        self.assertEqual(result.returncode, 1)
        self.assertIn('gone.md is not a note', result.stderr)
        self.assertIn('1652-parallel-symbolic.md now states a verdict', result.stderr)

    def test_a_note_without_a_title_or_a_missing_legacy_list_cannot_run(self):
        self.write('docs/research/untitled.md', 'no heading here\n')
        self.assertEqual(self.run_tool().returncode, 2)
        (self.root / 'docs/research/untitled.md').unlink()
        (self.root / 'tools/research-index-legacy.txt').unlink()
        self.assertEqual(self.run_tool().returncode, 2)

    def test_the_repository_index_is_up_to_date(self):
        repo = SCRIPT.parent.parent
        result = subprocess.run([sys.executable, str(SCRIPT), '--root', str(repo), '--check'],
                                capture_output=True, text=True, check=False)
        self.assertEqual(result.returncode, 0, result.stderr)


if __name__ == '__main__':
    unittest.main()
