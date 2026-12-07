#!/usr/bin/env python3
"""Tests for tools/changelog.py over a synthetic repository."""
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent.parent / 'changelog.py'

CHANGELOG = """# Changelog

Intro.

## [Unreleased]

## [0.2.0] - 2026-01-02

### Added

- An old entry (#1).

[0.2.0]: https://example.invalid/v0.2.0
"""


class ChangelogTest(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(os.path.realpath(scratch.name))
        (self.root / 'changelog.d').mkdir()
        (self.root / 'changelog.d' / 'README.md').write_text('How to write a fragment.\n')
        (self.root / 'CHANGELOG.md').write_text(CHANGELOG)

    def fragment(self, name, text):
        (self.root / 'changelog.d' / name).write_text(text)

    def run_tool(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), '--root', str(self.root), *args],
            capture_output=True, text=True, check=False)

    def changelog(self):
        return (self.root / 'CHANGELOG.md').read_text()

    def test_no_fragments_is_a_clean_check_and_an_unchanged_changelog(self):
        self.assertEqual(self.run_tool('check').returncode, 0)
        result = self.run_tool('assemble')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.changelog(), CHANGELOG)

    def test_assemble_groups_fragments_by_section_newest_issue_first(self):
        self.fragment('12-lanes.md', '### Added\n\n- Lanes (#12).\n\n### Fixed\n\n- A crash (#12).\n')
        self.fragment('30.md', '### Added\n\n- Bands (#30): two\n  lines.\n')
        result = self.run_tool('assemble')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.changelog(), CHANGELOG.replace(
            '## [Unreleased]\n',
            '## [Unreleased]\n\n### Added\n\n- Bands (#30): two\n  lines.\n- Lanes (#12).\n\n'
            '### Fixed\n\n- A crash (#12).\n'))
        self.assertEqual(sorted(p.name for p in (self.root / 'changelog.d').iterdir()), ['README.md'])

    def test_assemble_puts_fragments_ahead_of_entries_already_under_unreleased(self):
        (self.root / 'CHANGELOG.md').write_text(CHANGELOG.replace(
            '## [Unreleased]\n', '## [Unreleased]\n\n### Changed\n\n- By hand (#5).\n'))
        self.fragment('9.md', '### Changed\n\n- From a fragment (#9).\n\n### Added\n\n- New (#9).\n')
        self.assertEqual(self.run_tool('assemble').returncode, 0)
        unreleased = self.changelog().split('## [0.2.0]')[0]
        self.assertIn('### Added\n\n- New (#9).\n\n### Changed\n\n- From a fragment (#9).\n- By hand (#5).\n',
                      unreleased)

    def test_assemble_is_idempotent(self):
        self.fragment('9.md', '### Added\n\n- New (#9).\n')
        self.run_tool('assemble')
        once = self.changelog()
        self.assertEqual(self.run_tool('assemble').returncode, 0)
        self.assertEqual(self.changelog(), once)

    def test_check_names_each_malformed_fragment_and_assemble_refuses_them(self):
        cases = {
            'notes.md': '### Added\n\n- No issue number in the name.\n',
            '7.txt': '### Added\n\n- Wrong extension.\n',
            '8.md': '### Improved\n\n- Not a Keep a Changelog section.\n',
            '9.md': '- A bullet before any section.\n',
            '10.md': '### Added\n',
            '11.md': '### Added\n\nProse that is not a bullet.\n',
            '12.md': '### Added\n\n- ' + 'x' * 120 + '\n',
            '13.md': '### Added\n\n- one\n  two\n  three\n  four\n  five\n',
        }
        for name, text in cases.items():
            with self.subTest(name=name):
                self.fragment(name, text)
                result = self.run_tool('check')
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn(name, result.stderr)
                before = self.changelog()
                self.assertEqual(self.run_tool('assemble').returncode, 1)
                self.assertEqual(self.changelog(), before)
                self.assertTrue((self.root / 'changelog.d' / name).exists())
                (self.root / 'changelog.d' / name).unlink()

    def test_a_changelog_without_an_unreleased_section_is_a_failure_not_a_no_op(self):
        (self.root / 'CHANGELOG.md').write_text(CHANGELOG.replace('## [Unreleased]\n\n', ''))
        self.fragment('9.md', '### Added\n\n- New (#9).\n')
        result = self.run_tool('assemble')
        self.assertEqual(result.returncode, 2)
        self.assertTrue((self.root / 'changelog.d' / '9.md').exists())

    def test_the_repository_fragments_are_well_formed(self):
        repo = SCRIPT.parent.parent
        result = subprocess.run([sys.executable, str(SCRIPT), '--root', str(repo), 'check'],
                                capture_output=True, text=True, check=False)
        self.assertEqual(result.returncode, 0, result.stderr)


if __name__ == '__main__':
    unittest.main()
