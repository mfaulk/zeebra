#!/usr/bin/env python3
"""Tests for tools/check-research-imports.py over synthetic trees."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent.parent / 'check-research-imports.py'

HEADER = """import pathlib
import sys
HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
"""


class CheckResearchImportsTest(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        self.write('tools/ci-research.sh', 'python3 research/a/run.py --self-test | diff - x.md\n')
        self.write('tools/helper.py', 'import json\n')

    def write(self, path, text):
        target = self.root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text)

    def run_check(self):
        return subprocess.run([sys.executable, str(SCRIPT), '--root', str(self.root)],
                              capture_output=True, text=True)

    # A script whose imports are the standard library, a sibling and a module on an inserted path passes.
    def test_resolved_imports_pass(self):
        self.write('research/a/sibling.py', '')
        self.write('research/a/run.py', HEADER + "sys.path.insert(0, str(ROOT / 'tools'))\n"
                   'import helper  # noqa: E402\nimport sibling\nfrom os import path\n')
        result = self.run_check()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('3 files', result.stdout)

    # A module-level import of a module the tree does not hold is a finding naming the file and line.
    def test_removed_module_is_a_finding(self):
        self.write('research/a/run.py', HEADER + 'import removed_generator\n')
        result = self.run_check()
        self.assertEqual(result.returncode, 1)
        self.assertIn('research/a/run.py:5: imports removed_generator', result.stderr)

    # A removed module is found through a file the set's script loads by path, not only by import.
    def test_file_loaded_by_path_is_followed(self):
        self.write('research/b/manifest.py', 'import removed_generator\n')
        self.write('research/a/run.py', HEADER + "def rows():\n"
                   "    return load('m', ROOT / 'research/b/manifest.py').PANEL\n")
        result = self.run_check()
        self.assertEqual(result.returncode, 1)
        self.assertIn('research/b/manifest.py:1: imports removed_generator', result.stderr)

    # A removed module is found through an imported module on a path the script inserts.
    def test_imported_module_is_followed(self):
        self.write('research/b/manifest.py', 'import removed_generator\n')
        self.write('research/a/run.py', HEADER + "sys.path.insert(0, str(ROOT / 'research' / 'b'))\n"
                   'import manifest\n')
        result = self.run_check()
        self.assertEqual(result.returncode, 1)
        self.assertIn('research/b/manifest.py:1', result.stderr)

    # An import deferred into a function, or guarded by try, is the script's own and is not a finding.
    def test_deferred_and_guarded_imports_are_not_read(self):
        self.write('research/a/run.py', 'def build():\n    import removed_generator\n'
                   'try:\n    import optional_extra\nexcept ImportError:\n    optional_extra = None\n')
        self.assertEqual(self.run_check().returncode, 0)

    # The test files of a `unittest discover` line are entries like a named script.
    def test_unittest_discover_is_an_entry(self):
        self.write('tools/ci-research.sh', "python3 -m unittest discover -s research/a -p 'test_*.py'\n")
        self.write('research/a/test_rows.py', 'import removed_generator\n')
        result = self.run_check()
        self.assertEqual(result.returncode, 1)
        self.assertIn('research/a/test_rows.py:1', result.stderr)

    # A script the set runs that is not in the tree is a finding.
    def test_missing_entry_is_a_finding(self):
        result = self.run_check()
        self.assertEqual(result.returncode, 1)
        self.assertIn('research/a/run.py: ci-research.sh runs it and it does not exist', result.stderr)

    # No set script, or one naming no Python script, is status 2 and not a pass.
    def test_nothing_to_read_cannot_run(self):
        self.write('tools/ci-research.sh', 'cargo test --example x\n')
        self.assertEqual(self.run_check().returncode, 2)
        (self.root / 'tools/ci-research.sh').unlink()
        self.assertEqual(self.run_check().returncode, 2)

    # The repository's own research sets pass.
    def test_repository_passes(self):
        result = subprocess.run([sys.executable, str(SCRIPT)], capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)


if __name__ == '__main__':
    unittest.main()
