#!/usr/bin/env python3
"""Tests for tools/check-research-features.py over synthetic manifests."""
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent.parent / 'check-research-features.py'

MANIFEST = """[package]
name = "x"

[features]
default = []

# A study's census.
# Owner: #10
research-census = []

# Two studies share it.
# Owner: #10, #11
research-shared = ["research-census"]

# Standing: the counters every nightly set reads.
research-work = []

# Not a research feature, so no owner is asked of it.
other = []

[dependencies]
"""


class CheckResearchFeaturesTest(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(os.path.realpath(scratch.name))

    def run_tool(self, manifest, *args, states=None):
        if manifest is not None:
            (self.root / 'Cargo.toml').write_text(manifest)
        if states is not None:
            (self.root / 'states.json').write_text(json.dumps(states))
            args = (*args, '--states', str(self.root / 'states.json'))
        return subprocess.run([sys.executable, str(SCRIPT), '--root', str(self.root), *args],
                              capture_output=True, text=True, check=False)

    def test_owned_and_standing_features_pass_offline(self):
        result = self.run_tool(MANIFEST)
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_a_feature_without_an_owner_is_named(self):
        result = self.run_tool(MANIFEST.replace('# Owner: #10\n', ''))
        self.assertEqual(result.returncode, 1)
        self.assertIn('research-census', result.stderr)
        self.assertNotIn('research-shared', result.stderr)

    def test_a_blank_line_ends_the_comment_that_counts(self):
        result = self.run_tool(MANIFEST.replace('# Owner: #10\nresearch-census', '# Owner: #10\n\nresearch-census'))
        self.assertEqual(result.returncode, 1)
        self.assertIn('research-census', result.stderr)

    def test_malformed_owner_lines_are_findings(self):
        for bad in ('# Owner: 10', '# Owner: the census study', '# Owner: #10\n# Owner: #12',
                    '# Owner: #10\n# Standing: also this'):
            with self.subTest(bad=bad):
                result = self.run_tool(MANIFEST.replace('# Owner: #10\nresearch-census', bad + '\nresearch-census'))
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertIn('research-census', result.stderr)

    def test_a_missing_manifest_or_features_table_cannot_run(self):
        self.assertEqual(self.run_tool(None).returncode, 2)
        self.assertEqual(self.run_tool('[package]\nname = "x"\n').returncode, 2)

    def test_a_feature_is_live_while_any_owner_is_open(self):
        result = self.run_tool(MANIFEST, states={'10': 'CLOSED', '11': 'OPEN'})
        self.assertEqual(result.returncode, 1)
        self.assertIn('research-census', result.stderr)
        self.assertNotIn('research-shared', result.stderr)
        self.assertIn('| `research-shared` | #10, #11 | closed, open | live |', result.stdout)
        self.assertIn('| `research-work` | - | - | standing:', result.stdout)

    def test_a_kept_reason_excuses_a_closed_owner(self):
        manifest = MANIFEST.replace('# Owner: #10\nresearch-census',
                                    '# Owner: #10\n# Kept: #12 replays it\nresearch-census')
        result = self.run_tool(manifest, states={'10': 'CLOSED', '11': 'OPEN'})
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('kept: #12 replays it', result.stdout)

    def test_an_unread_issue_state_cannot_run(self):
        self.assertEqual(self.run_tool(MANIFEST, states={'10': 'CLOSED'}).returncode, 2)
        self.assertEqual(self.run_tool(MANIFEST, states={'10': 'CLOSED', '11': 'MERGED'}).returncode, 2)

    def test_the_repository_manifest_names_an_owner_for_every_research_feature(self):
        repo = SCRIPT.parent.parent
        result = subprocess.run([sys.executable, str(SCRIPT), '--root', str(repo)],
                                capture_output=True, text=True, check=False)
        self.assertEqual(result.returncode, 0, result.stderr)


if __name__ == '__main__':
    unittest.main()
