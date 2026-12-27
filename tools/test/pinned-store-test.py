import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

TOOLS = Path(__file__).resolve().parents[1]
SCRIPT = TOOLS / 'pinned_store.py'
_spec = importlib.util.spec_from_file_location('pinned_store', SCRIPT)
ps = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(ps)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def writable(root):
    """Objects are read-only directories; hand them back to `rmtree` and to a test that damages one."""
    for d, _, files in os.walk(root):
        os.chmod(d, 0o755)
        for f in files:
            os.chmod(os.path.join(d, f), 0o644)


def scratch(prefix):
    """A temporary directory the store guard accepts. TMPDIR may sit where it refuses a store, as
    `$CARGO_TARGET_DIR/tmp` does for doctests; /tmp then (#2505)."""
    base = tempfile.gettempdir()
    if ps.refusal(Path(base) / prefix):
        base = '/tmp'
    return Path(tempfile.mkdtemp(prefix=prefix, dir=base)).resolve()


class PinnedStoreTest(unittest.TestCase):
    def setUp(self):
        self.tmp = scratch('pinned-store-test-')
        self.root = self.tmp / 'store'
        self.env = dict(os.environ, ZEEBRA_PINNED_STORE=str(self.root))
        self.driver = self.tmp / 'build' / 'grobx-driver'
        self.driver.parent.mkdir()
        self.driver.write_text('#!/bin/sh\necho driver\n')
        self.driver.chmod(0o755)
        self.record = self.tmp / 'build' / 'record.json'
        self.record.write_text('{"id":"r"}\n')

    def tearDown(self):
        writable(self.tmp)
        shutil.rmtree(self.tmp)

    def cli(self, *args, env=None):
        return subprocess.run([sys.executable, str(SCRIPT), *args], env=env or self.env, capture_output=True,
                              text=True, timeout=60)

    def put(self, path, *args):
        r = self.cli('put', str(path), *args)
        self.assertEqual(r.returncode, 0, r.stderr)
        return r.stdout.split()

    # put stores a file under its SHA-256 with its name and mode, and prints the digest and the path.
    def test_put_stores_by_digest(self):
        digest, path = self.put(self.driver)
        self.assertEqual(digest, sha(self.driver))
        self.assertEqual(Path(path), self.root / 'sha256' / digest / 'grobx-driver')
        self.assertEqual(sha(path), digest)
        self.assertTrue(os.access(path, os.X_OK))
        _, data = self.put(self.record)
        self.assertFalse(os.access(data, os.X_OK))

    # An object and its directory are read-only, so a stray `rm -rf` by its owner does not remove it.
    def test_objects_are_read_only(self):
        _, path = self.put(self.driver)
        self.assertEqual(os.stat(path).st_mode & 0o222, 0)
        self.assertEqual(os.stat(Path(path).parent).st_mode & 0o222, 0)
        if os.geteuid() != 0:
            subprocess.run(['rm', '-rf', str(Path(path).parent)], capture_output=True)
            self.assertEqual(sha(path), sha(self.driver))

    # Putting the same bytes again is a no-op that prints the same path, whatever the file is called.
    def test_put_is_idempotent(self):
        first = self.put(self.driver)
        other = self.tmp / 'renamed'
        shutil.copy2(self.driver, other)
        self.assertEqual(self.put(other), first)
        self.assertEqual(len(ps.entries(self.root)), 1)

    # put --sha256 refuses a file that is not the one expected, and stores nothing.
    def test_put_checks_an_expected_digest(self):
        r = self.cli('put', str(self.driver), '--sha256', '0' * 64)
        self.assertEqual(r.returncode, 2)
        self.assertIn('does not match', r.stderr)
        self.assertEqual(self.cli('list').returncode, 2)

    # get prints the object's path for a digest or a unique prefix: rc 0 found, rc 1 absent.
    def test_get_three_outcomes(self):
        digest, path = self.put(self.driver)
        r = self.cli('get', digest)
        self.assertEqual((r.returncode, r.stdout.strip()), (0, path))
        self.assertEqual(self.cli('get', digest[:12]).stdout.strip(), path)
        r = self.cli('get', 'f' * 64)
        self.assertEqual((r.returncode, r.stdout), (1, ''))

    # A store that does not exist is a failed read (rc 2), never an empty one: that is how a deleted store looks.
    def test_a_missing_store_is_a_failed_read(self):
        for command in (('get', 'a' * 64), ('list',), ('verify',)):
            r = self.cli(*command)
            self.assertEqual(r.returncode, 2, command)
            self.assertIn('no pinned store', r.stderr)

    # get refuses an object whose bytes no longer hash to its name (rc 2), and a malformed digest.
    def test_get_refuses_a_corrupt_object(self):
        digest, path = self.put(self.driver)
        writable(self.root)
        Path(path).write_text('tampered\n')
        r = self.cli('get', digest)
        self.assertEqual((r.returncode, r.stdout), (2, ''))
        self.assertIn('does not match', r.stderr)
        self.assertEqual(self.cli('get', 'not-hex').returncode, 2)

    # get --to copies the object out, verified, with its mode.
    def test_get_copies_out(self):
        digest, _ = self.put(self.driver)
        out = self.tmp / 'out' / 'driver'
        out.parent.mkdir()
        r = self.cli('get', digest, '--to', str(out))
        self.assertEqual((r.returncode, r.stdout.strip()), (0, str(out)))
        self.assertEqual(sha(out), digest)
        self.assertTrue(os.access(out, os.X_OK))

    # list prints one line per object: rc 0 with data, rc 1 for a store that holds nothing.
    def test_list_three_outcomes(self):
        (self.root / 'sha256').mkdir(parents=True)
        (self.root / 'store.json').write_text(json.dumps(dict(schema=ps.SCHEMA)))
        self.assertEqual(self.cli('list').returncode, 1)
        digest, _ = self.put(self.driver, '--note', 'grobx 0.202.1 driver, #2151')
        self.put(self.record)
        r = self.cli('list')
        self.assertEqual(r.returncode, 0)
        self.assertEqual(len(r.stdout.splitlines()), 2)
        row = next(e for e in json.loads(self.cli('list', '--json').stdout) if e['sha256'] == digest)
        self.assertEqual((row['name'], row['executable'], row['note'], row['size']),
                         ('grobx-driver', True, 'grobx 0.202.1 driver, #2151', self.driver.stat().st_size))

    # verify re-hashes every object: rc 0 all intact, rc 1 naming a changed, missing or absent one.
    def test_verify_three_outcomes(self):
        good, _ = self.put(self.record)
        bad, path = self.put(self.driver)
        self.assertEqual(self.cli('verify').returncode, 0)
        writable(self.root)
        Path(path).write_text('tampered\n')
        r = self.cli('verify')
        self.assertEqual(r.returncode, 1)
        self.assertIn(f'MISMATCH {bad}', r.stdout)
        self.assertIn(f'ok {good}', r.stdout)
        self.assertEqual(self.cli('verify', good).returncode, 0)
        Path(path).unlink()
        self.assertIn(f'MISSING {bad}', self.cli('verify').stdout)
        r = self.cli('verify', 'e' * 64)
        self.assertEqual(r.returncode, 1)
        self.assertIn('ABSENT', r.stdout)

    # verify of a store with no objects checked nothing, which is rc 1 and not clean.
    def test_verify_of_an_empty_store_is_not_clean(self):
        self.put(self.driver)
        writable(self.root)
        shutil.rmtree(self.root / 'sha256')
        (self.root / 'sha256').mkdir()
        self.assertEqual(self.cli('verify').returncode, 1)

    # put replaces an object whose bytes were damaged, so the store can be repaired from a good copy.
    def test_put_repairs_a_corrupt_object(self):
        digest, path = self.put(self.driver)
        writable(self.root)
        Path(path).write_text('tampered\n')
        self.assertEqual(self.put(self.driver), [digest, path])
        self.assertEqual(self.cli('verify').returncode, 0)

    # The store may not live where a sweep or `cargo clean` reaches: a cargo target directory, $HOME, the checkout.
    def test_the_store_refuses_a_swept_home(self):
        for root in (self.tmp / 'cargo-target' / 'zeebra-1' / 'pinned', self.tmp / 'target' / 'pinned',
                     Path.home() / 'pinned-should-not-exist', TOOLS.parent / 'pinned-should-not-exist'):
            r = self.cli('put', str(self.driver), env=dict(self.env, ZEEBRA_PINNED_STORE=str(root)))
            self.assertEqual(r.returncode, 2, root)
            self.assertFalse(root.exists(), root)

    # lookup is the library read bench-job uses: the path, None when absent, StoreError when the read failed.
    def test_lookup(self):
        with self.assertRaises(ps.StoreError):
            ps.lookup('a' * 64, self.root)
        digest, path = self.put(self.driver)
        self.assertEqual(ps.lookup(digest, self.root), Path(path))
        self.assertIsNone(ps.lookup('a' * 64, self.root))


if __name__ == '__main__':
    unittest.main()
