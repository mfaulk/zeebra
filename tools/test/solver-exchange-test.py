#!/usr/bin/env python3
"""Offline exchange fixtures. Set ZEEBRA_BIN to include real CLI round trips."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import solver_exchange as exchange

REVISION = '1' * 40


class ExchangeTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)

    def test_reproducible_public_files(self):
        for name in ('sparse', 'dense'):
            a, b = self.root / name, self.root / (name + '-again')
            for path in (a, b):
                exchange.export(name, path, REVISION)
                exchange.validate(path, REVISION)
            self.assertEqual({f.name: f.read_bytes() for f in a.iterdir()},
                             {f.name: f.read_bytes() for f in b.iterdir()})
            self.assertEqual({f.name for f in a.iterdir()},
                             {'input.ms', 'manifest.json', 'expected.json', 'README.md', 'grobx.json'})
            request = json.loads((a / 'grobx.json').read_text())
            text = (a / 'input.ms').read_text().split('\n', 2)[2]
            self.assertEqual(request['generators'], text.strip().split(',\n'))
        with self.assertRaises(ValueError):
            exchange.export('private', self.root / 'other', REVISION)

    def test_reject_changed_files(self):
        path = self.root / 'case'
        exchange.export('sparse', path, REVISION)
        for filename, old, new in [('input.ms', 'x^2+6', 'x^2+5'), ('input.ms', 'x,y', 'y,x'),
                                   ('input.ms', '\n7\n', '\n4\n'), ('manifest.json', REVISION, '2' * 40),
                                   ('expected.json', 'x^2+6', 'x^2+5')]:
            with self.subTest(filename=filename, old=old):
                file = path / filename
                original = file.read_text()
                self.assertIn(old, original)
                file.write_text(original.replace(old, new))
                with self.assertRaises(ValueError):
                    exchange.validate(path, REVISION)
                file.write_text(original)

    def test_sparse_golden_reply(self):
        reply = """#Reduced Groebner basis data
#---
#field characteristic: 7
#variable order:       x, y
#monomial order:       graded reverse lexicographical
#length of basis:      2 elements sorted by increasing leading monomials
#---
[1*y^2+6,
1*x^2+6]:
"""
        expected = json.loads(exchange.files('sparse', REVISION)['expected.json'])['sha256']
        self.assertEqual(exchange.reply_digest(reply), expected)
        # (1,1) solves the original system but fails x² = 2.
        self.assertNotEqual(exchange.reply_digest(reply.replace('x^2+6', 'x^2+5')), expected)
        for changed in (reply.replace('x, y', 'y, x'), reply.replace('characteristic: 7', 'characteristic: 4'),
                        '#answer: probabilistic\n' + reply):
            with self.assertRaises(ValueError):
                exchange.reply_digest(changed)

    @unittest.skipUnless(os.getenv('ZEEBRA_BIN'), 'requires the built Zeebra CLI')
    def test_real_solver_and_mutation(self):
        for name in ('sparse', 'dense'):
            path = self.root / name
            exchange.export(name, path, REVISION)
            exchange.check(path, REVISION, os.environ['ZEEBRA_BIN'])
        path = self.root / 'sparse'
        changed = (path / 'input.ms').read_text().replace('x^2+6', 'x^2+5')
        reply = subprocess.check_output([os.environ['ZEEBRA_BIN'], '-f', '-'], input=changed, text=True)
        expected = json.loads((path / 'expected.json').read_text())
        self.assertNotEqual(exchange.reply_digest(reply), expected['sha256'])


if __name__ == '__main__':
    unittest.main()
