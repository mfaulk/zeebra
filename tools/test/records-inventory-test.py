#!/usr/bin/env python3
"""Tests for tools/records-inventory.py over a synthetic repository."""
import hashlib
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

    def test_sparse_checkout_preserves_reader_locations_and_move_list(self):
        commit = self.snapshot()
        before = self.run_script('preview', '.', commit)
        self.assertEqual(before.returncode, 0, before.stderr)
        self.git('sparse-checkout', 'set', '--cone', 'tools')
        self.assertFalse((self.root / 'tests/t.rs').exists())
        self.assertEqual(self.fates()['c/cases.json'], 'fixture')
        self.assertIn('c\tRust\ttests/t.rs:2', self.run_script('readers').stdout.splitlines())
        after = self.run_script('preview', '.', commit)
        self.assertEqual(after.returncode, 0, after.stderr)
        self.assertEqual(after.stdout, before.stdout)

    def test_scan_switches_readers_only_when_the_commit_changes(self):
        reader = self.root / 'tests/t.rs'
        reader.write_text('const A: &str = include_str!("../research/a/untouched.gz");\n')
        self.git('add', 'tests/t.rs')
        reader.unlink()
        fates = self.fates()
        self.assertEqual((fates['c/cases.json'], fates['a/untouched.gz']), ('fixture', 'move'))
        self.git('-c', 'user.name=t', '-c', 'user.email=t@example.invalid', 'commit', '-qm', 'reader')
        fates = self.fates()
        self.assertEqual((fates['c/cases.json'], fates['a/untouched.gz']), ('move', 'fixture'))

    def test_missing_reader_blob_fails_before_printing_a_manifest(self):
        blob = subprocess.check_output(['git', '-C', self.root, 'rev-parse', 'HEAD:tests/t.rs'],
                                       text=True).strip()
        (self.root / '.git/objects' / blob[:2] / blob[2:]).unlink()
        result = self.run_script('preview', '.', self.snapshot())
        self.assertEqual((result.returncode, result.stdout), (2, ''))
        self.assertIn('READ FAILED', result.stderr)

    def test_a_traced_read_makes_a_small_record_a_fixture_and_leaves_a_large_one_moving(self):
        log, _ = self.trace('import pathlib\nfor p in ("a/opened.jsonl", "b/big.log"):\n'
                            '    pathlib.Path("research", p).read_bytes()')
        fates = self.fates('--trace', log)
        self.assertEqual((fates['a/opened.jsonl'], fates['b/big.log']), ('fixture', 'move'))

    def test_trace_keeps_concurrent_reads_while_appending_to_the_log(self):
        # Hold the first thread inside the audit hook until the second open finishes.
        log, result = self.trace("""
import os, sys, threading
logging = threading.Event()
release = threading.Event()
def pause(event, args):
    if event == 'open' and args[0] == os.environ['ZB_TRACE_LOG'] and not logging.is_set():
        logging.set()
        if not release.wait(10):
            raise RuntimeError('timed out waiting for second open')
sys.addaudithook(pause)
worker = threading.Thread(target=lambda: open('research/a/README.md').close())
worker.start()
try:
    if not logging.wait(10):
        raise RuntimeError('worker never entered the trace hook')
    open('research/a/opened.jsonl').close()
finally:
    release.set()
    worker.join()
""")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertCountEqual(log.read_text().splitlines(),
                              ['read\tresearch/a/README.md', 'read\tresearch/a/opened.jsonl'])
        self.assertEqual(self.fates('--trace', log)['a/opened.jsonl'], 'fixture')

    def test_trace_distinguishes_update_inputs_from_truncated_outputs(self):
        log, result = self.trace(
            'import os\n'
            'fd = os.open("research/a/opened.jsonl", os.O_RDWR)\n'
            'os.read(fd, 1)\nos.close(fd)\n'
            'open("research/a/untouched.gz", "w+b").close()')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertCountEqual(log.read_text().splitlines(),
                              ['read\tresearch/a/opened.jsonl', 'write\tresearch/a/opened.jsonl',
                               'write\tresearch/a/untouched.gz'])
        fates = self.fates('--trace', log)
        self.assertEqual((fates['a/opened.jsonl'], fates['a/untouched.gz']), ('fixture', 'move'))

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

    def snapshot(self):
        return subprocess.check_output(['git', '-C', self.root, 'rev-parse', 'HEAD'], text=True).strip()

    def test_preview_hashes_committed_bytes_and_respects_fixtures(self):
        commit = self.snapshot()
        (self.root / 'research/a/untouched.gz').write_bytes(b'local edit')
        log, _ = self.trace('open("research/a/opened.jsonl").read()')
        result = self.run_script('preview', '.', commit, '--trace', log, '--directory', 'a')
        self.assertEqual(result.returncode, 0, result.stderr)
        digest = hashlib.sha256(b'y' * 20).hexdigest()
        self.assertEqual(result.stdout, f'# zeebra-records v1\n# commit {commit}\n{digest}\t20\tuntouched.gz\n')
        self.assertEqual((self.root / 'research/a/untouched.gz').read_bytes(), b'local edit')
        self.assertFalse((self.root / 'research/a/records.tsv').exists())
        result = self.run_script('preview', '.', commit, '--trace', log)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('2 manifests, 2 records, 2 distinct blobs', result.stdout)

    def test_preview_sorts_nested_paths_and_reuses_blobs(self):
        nested = self.root / 'research/a/nested'
        nested.mkdir()
        (nested / 'copy.gz').write_bytes(b'y' * 20)
        (nested / 'empty.gz').touch()
        self.git('add', '-A')
        self.git('-c', 'user.name=t', '-c', 'user.email=t@example.invalid', 'commit', '-qm', 'nested')
        result = self.run_script('preview', '.', self.snapshot(), '--directory', 'a')
        self.assertEqual(result.returncode, 0, result.stderr)
        rows = [line.split('\t') for line in result.stdout.splitlines()[2:]]
        self.assertEqual([row[2] for row in rows],
                         ['nested/copy.gz', 'nested/empty.gz', 'opened.jsonl', 'untouched.gz'])
        self.assertEqual(rows[0][:2], rows[-1][:2])
        self.assertEqual(rows[1][:2], [hashlib.sha256(b'').hexdigest(), '0'])
        result = self.run_script('preview', '.', self.snapshot())
        self.assertIn('2 manifests, 5 records, 4 distinct blobs', result.stdout)

    def test_preview_refuses_changed_missing_or_nonregular_records(self):
        commit = self.snapshot()
        for change in ('changed', 'missing', 'symlink'):
            path = self.root / 'research/a/untouched.gz'
            path.unlink(missing_ok=True)
            if change == 'changed':
                path.write_bytes(b'z' * 20)
            elif change == 'symlink':
                path.symlink_to('y' * 20)
            self.git('add', '-A')
            self.git('-c', 'user.name=t', '-c', 'user.email=t@example.invalid', 'commit', '-qm', change)
            mirror = self.snapshot()
            self.git('checkout', '-q', '--detach', commit)
            result = self.run_script('preview', '.', mirror)
            self.assertEqual((result.returncode, result.stdout), (2, ''), change)
            self.assertIn('research/a/untouched.gz', result.stderr)

    def test_preview_rejects_empty_selection_bad_pin_and_whitespace(self):
        for args in [('HEAD',), (self.snapshot(), '--directory', 'c')]:
            result = self.run_script('preview', '.', *args)
            self.assertEqual((result.returncode, result.stdout), (2, ''))
        (self.root / 'research/a/bad name.log').touch()
        self.git('add', '-A')
        self.git('-c', 'user.name=t', '-c', 'user.email=t@example.invalid', 'commit', '-qm', 'space')
        result = self.run_script('preview', '.', self.snapshot())
        self.assertEqual((result.returncode, result.stdout), (2, ''))
        self.assertIn('cannot be represented', result.stderr)

    def test_an_unreadable_repository_is_a_failure_and_not_an_empty_inventory(self):
        shutil.rmtree(self.root / '.git')
        result = self.run_script('summary')
        self.assertEqual((result.returncode, result.stdout), (2, ''))
        self.assertIn('READ FAILED', result.stderr)


if __name__ == '__main__':
    unittest.main()
