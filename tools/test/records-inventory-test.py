#!/usr/bin/env python3
"""Tests for tools/records-inventory.py over a synthetic repository."""
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent.parent / 'records-inventory.py'


class RecordsInventoryTest(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(os.path.realpath(scratch.name))
        files = {
            'research/a/README.md': 'prose',
            'research/a/opened.jsonl': 'x' * 10,
            'research/a/untouched.gz': 'y' * 20,
            'research/b/big.log': 'z' * (4 * 1024 * 1024 + 1),
            'research/c/cases.json': ' ' * (256 * 1024 + 1),
            'research/c/summary.json': ' ' * (256 * 1024 + 1),
            'tests/t.rs': '// research/b/big.log\nconst C: &str = include_str!("../research/c/cases.json");\n',
            'tools/split.py': 'P = ROOT / "research" / "a"\n# docs/research/b.md\nQ = "docs/research/b"\n',
            'tools/ci-research.sh': 'python3 research/b/check.py\n',
            'docs/note.md': 'see research/a/README.md\n',
        }
        for name, text in files.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        shutil.copy(SCRIPT, self.root / 'tools/records-inventory.py')
        self.git('init', '-q')
        self.git('add', '-A')
        self.git('-c', 'user.name=t', '-c', 'user.email=t@example.invalid', 'commit', '-q', '-m', 'x')

    def git(self, *args):
        subprocess.run(['git', '-C', str(self.root), *args], check=True, capture_output=True)

    def run_script(self, *args):
        return subprocess.run([sys.executable, str(self.root / 'tools/records-inventory.py'), *map(str, args)],
                              capture_output=True, text=True, cwd=self.root)

    def fates(self, *args):
        result = self.run_script('files', *args)
        self.assertEqual(result.returncode, 0, result.stderr)
        rows = [line.split('\t') for line in result.stdout.splitlines()]
        return {path.removeprefix('research/'): fate for fate, _, path in rows}

    def trace(self, code):
        log = self.root / 'trace.log'
        result = self.run_script('trace', log, '--', sys.executable, '-c', code)
        return log, result

    def test_without_a_trace_every_raw_file_moves_unless_rust_names_it(self):
        self.assertEqual(self.fates(), {
            'a/README.md': 'stay', 'a/opened.jsonl': 'move', 'a/untouched.gz': 'move',
            'b/big.log': 'move', 'c/cases.json': 'fixture', 'c/summary.json': 'stay'})

    def test_a_traced_read_makes_a_small_record_a_fixture_and_leaves_a_large_one_moving(self):
        log, _ = self.trace('import pathlib\nfor p in ("a/opened.jsonl", "b/big.log"):\n'
                            '    pathlib.Path("research", p).read_bytes()')
        fates = self.fates('--trace', log)
        self.assertEqual((fates['a/opened.jsonl'], fates['b/big.log']), ('fixture', 'move'))

    def test_trace_sees_subprocesses_writes_listings_and_passes_on_the_status(self):
        log, result = self.trace(
            'import os, subprocess, sys\n'
            'subprocess.run([sys.executable, "-c", "open(\'research/a/README.md\').read()"])\n'
            'open("research/c/new.json", "w").close()\nos.listdir("research/b")\n'
            'subprocess.run(["true", "research/c/cases.json"])\nsys.exit(3)')
        self.assertEqual(result.returncode, 3)
        self.assertLessEqual({'read\tresearch/a/README.md', 'write\tresearch/c/new.json', 'list\tresearch/b',
                              'argv\tresearch/c/cases.json'}, set(log.read_text().splitlines()))

    def test_table_finds_split_paths_and_skips_comments_and_docs_research(self):
        rows = {line.split(' | ')[0][2:]: line for line in self.run_script('table').stdout.splitlines()[2:]}
        self.assertIn('`tools/split.py:1`', rows['a'])
        self.assertIn('`tools/ci-research.sh:1`', rows['b'])
        self.assertNotIn('tools/split.py', rows['b'])
        self.assertNotIn('tests/t.rs', rows['b'])
        self.assertIn('`tests/t.rs:2`', rows['c'])
        self.assertIn('b\tcomment\ttests/t.rs:1', self.run_script('readers').stdout.splitlines())

    def test_an_unreadable_repository_is_a_failure_and_not_an_empty_inventory(self):
        shutil.rmtree(self.root / '.git')
        result = self.run_script('summary')
        self.assertEqual((result.returncode, result.stdout), (2, ''))
        self.assertIn('READ FAILED', result.stderr)


if __name__ == '__main__':
    unittest.main()
