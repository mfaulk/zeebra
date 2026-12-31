#!/usr/bin/env python3
"""Tests for tools/ci-other-targets.py over synthetic metadata and a stub `cargo`."""
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent.parent / 'ci-other-targets.py'


def target(kind, name, test=True, needs=()):
    out = {'kind': [kind], 'name': name, 'test': test}
    if needs:
        out['required-features'] = list(needs)
    return out


class CiOtherTargetsTest(unittest.TestCase):
    def run_script(self, targets, status=0):
        with tempfile.TemporaryDirectory() as scratch:
            package = {'name': 'zeebra', 'targets': targets,
                       'features': {'default': ['a'], 'a': ['b'], 'b': [], 'research-x': []}}
            Path(scratch, 'metadata').write_text(json.dumps({'packages': [package]}))
            stub = Path(scratch, 'cargo')
            stub.write_text(f'#!/bin/sh\ncat "{scratch}/metadata"\nexit {status}\n')
            stub.chmod(0o755)
            env = dict(os.environ, PATH=f'{scratch}:{os.environ["PATH"]}')
            return subprocess.run([sys.executable, SCRIPT], env=env, capture_output=True, text=True)

    def test_names_each_tested_target_but_the_library(self):
        run = self.run_script([
            target('lib', 'zeebra'), target('bin', 'zeebra'), target('test', 'cli'),
            target('example', 'untested', test=False), target('bench', 'ntt', test=False),
            target('example', 'tested'), target('custom-build', 'build-script-build')])
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(run.stdout, '--bin zeebra --test cli --example tested\n')

    def test_required_features_must_be_on_by_default(self):
        run = self.run_script([
            target('example', 'on', needs=['b']), target('example', 'off', needs=['b', 'research-x'])])
        self.assertEqual(run.stdout, '--example on\n')

    def test_no_target_is_an_error_not_an_empty_list(self):
        run = self.run_script([target('lib', 'zeebra')])
        self.assertEqual((run.returncode, run.stdout), (2, ''))

    def test_a_failed_read_is_status_two(self):
        run = self.run_script([target('test', 'cli')], status=101)
        self.assertEqual((run.returncode, run.stdout), (2, ''))


if __name__ == '__main__':
    unittest.main()
