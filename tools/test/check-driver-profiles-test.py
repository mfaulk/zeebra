#!/usr/bin/env python3
"""Tests for tools/check-driver-profiles.py over synthetic trees, then over this repository."""
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

TOOLS = Path(__file__).resolve().parent.parent
CHECK = TOOLS / 'check-driver-profiles.py'

ROOT = '''[package]
name = "zeebra"

[profile.release]
lto = "thin"
codegen-units = 16

[profile.release-fat]
inherits = "release"
lto = "fat"
codegen-units = 1

[profile.ci-release]
inherits = "release"
lto = "off"
'''

DRIVER = '''[package]
name = "a-driver"

[profile.release]
opt-level = 3
lto = "thin"
codegen-units = 16

[profile.release-fat]
inherits = "release"
lto = "fat"
codegen-units = 1
'''


class CheckDriverProfilesTest(unittest.TestCase):
    def setUp(self):
        self.root = Path(tempfile.mkdtemp(prefix='check-driver-profiles-test-'))
        self.write_root(ROOT)

    def tearDown(self):
        shutil.rmtree(self.root)

    def write_root(self, text):
        (self.root / 'Cargo.toml').write_text(text)

    def driver(self, name, text):
        directory = self.root / 'tools' / 'external' / name
        directory.mkdir(parents=True)
        (directory / 'Cargo.toml').write_text(text)

    def check(self, root=None):
        return subprocess.run([sys.executable, str(CHECK), '--root', str(root or self.root)],
                              capture_output=True, text=True)

    # Drivers that restate both profiles exactly pass, and each is named in the output.
    def test_matching_drivers_pass(self):
        self.driver('a-driver', DRIVER)
        self.driver('b-driver', DRIVER)
        r = self.check()
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertIn('a-driver', r.stdout)
        self.assertIn('b-driver', r.stdout)

    # A driver left on the old release profile fails, naming the driver, the profile and the key.
    def test_a_stale_release_profile_fails(self):
        self.driver('a-driver', DRIVER)
        self.driver('b-driver', DRIVER.replace('lto = "thin"\ncodegen-units = 16', 'lto = "fat"\ncodegen-units = 1'))
        r = self.check()
        self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
        self.assertIn('b-driver', r.stderr)
        self.assertIn('[profile.release] lto', r.stderr)
        self.assertIn('[profile.release] codegen-units', r.stderr)
        self.assertNotIn('a-driver', r.stderr)

    # A driver with no release-fat profile fails: a head-to-head could not match that build.
    def test_a_missing_release_fat_fails(self):
        self.driver('a-driver', DRIVER.split('[profile.release-fat]')[0])
        r = self.check()
        self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
        self.assertIn('no [profile.release-fat]', r.stderr)

    # A release-fat that differs from the root's fails even when release matches.
    def test_a_drifted_release_fat_fails(self):
        self.driver('a-driver', DRIVER.replace('codegen-units = 1\n', 'codegen-units = 4\n'))
        r = self.check()
        self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
        self.assertIn('[profile.release-fat] codegen-units', r.stderr)

    # Profiles compare as cargo resolves them: defaults, `inherits` and `lto = true` are not drift.
    def test_equivalent_spellings_pass(self):
        self.driver('a-driver', '''[profile.release]
lto = "thin"

[profile.release-fat]
inherits = "release"
opt-level = 3
lto = true
codegen-units = 1
''')
        r = self.check()
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

    # A setting the root inherits is still compared: a driver overriding opt-level has drifted.
    def test_an_inherited_setting_is_compared(self):
        self.driver('a-driver', DRIVER.replace('opt-level = 3', 'opt-level = 2'))
        r = self.check()
        self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
        self.assertIn('[profile.release] opt-level', r.stderr)
        self.assertIn('[profile.release-fat] opt-level', r.stderr)

    # A tree with no driver, or a root without the profiles, is a failed read (2), not a pass.
    def test_nothing_to_check_is_an_error(self):
        self.assertEqual(self.check().returncode, 2)
        self.driver('a-driver', DRIVER)
        self.write_root('[package]\nname = "zeebra"\n')
        r = self.check()
        self.assertEqual(r.returncode, 2, r.stdout + r.stderr)
        self.assertIn('has no [profile.release]', r.stderr)

    # This repository's four drivers match its root manifest.
    def test_this_repository_passes(self):
        r = self.check(TOOLS.parent)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        for name in ('sagebrush-driver', 'groebner-driver', 'grobx-driver', 'sylvester-driver'):
            self.assertIn(name, r.stdout)


if __name__ == '__main__':
    unittest.main()
