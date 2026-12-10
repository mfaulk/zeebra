#!/usr/bin/env python3
"""tools/minrank_corpus.py and tools/minrank_pencil.py: three modellings of one planted pencil."""
from math import comb
from pathlib import Path
import json
import random
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import corpus_lineage  # noqa: E402
import m34_public_corpus as oracle  # noqa: E402
import minrank_corpus as mc  # noqa: E402
import minrank_pencil as mp  # noqa: E402

REVISION = '0' * 40
PENCILS = ['m4-n4-k3-r2-s1@gf31', 'm5-n4-k4-r2-s7@gf32003', 'm4-n5-k2-r1-s3@m31', 'm5-n5-k4-r3-s2@gf31']


def evaluate(equation, values, p):
    total = 0
    for term in equation:
        product = int(term['coefficient'][0])
        for value, exponent in zip(values, term['exponents']):
            if exponent:
                product = product * pow(value, exponent, p) % p
        total += product
    return total % p


def degrees(record):
    return {max(sum(t['exponents']) for t in e) for e in record['equations']}


class Pencil(unittest.TestCase):
    # M(x*) has rank exactly r, and the verifier takes x* and refuses every one-coordinate move.
    def test_planted_point_is_accepted_and_its_mutations_rejected(self):
        for name in PENCILS:
            instance = mp.pencil(name)
            self.assertEqual(mp.rank(mp.evaluate(instance, instance['x']), instance['p']), instance['r'], name)
            self.assertTrue(mp.accepts(instance, instance['x']), name)
            self.assertTrue(mp.mutations_rejected(instance, instance['x']), name)

    # A random point of an overdetermined pencil is not a solution.
    def test_random_points_are_rejected(self):
        rng = random.Random(1789)
        instance = mp.pencil('m6-n6-k4-r2-s5@gf32003')
        for _ in range(20):
            self.assertFalse(mp.accepts(instance, [rng.randrange(instance['p']) for _ in range(4)]))

    # The pencil depends on its name only: seeds and fields give different matrices.
    def test_name_fixes_the_pencil(self):
        a, b = mp.pencil('m4-n4-k3-r2-s1@gf31'), mp.pencil('m4-n4-k3-r2-s1@gf31')
        self.assertEqual(a, b)
        self.assertNotEqual(a['matrices'], mp.pencil('m4-n4-k3-r2-s2@gf31')['matrices'])
        self.assertNotEqual(a['matrices'], mp.pencil('m4-n4-k3-r2-s1@gf32003')['matrices'])

    # Shapes past the smallest MinRank signature, degenerate ranks and unknown fields are refused.
    def test_refusals(self):
        for name in ('m15-n6-k4-r2-s1@gf31', 'm6-n15-k4-r2-s1@gf31', 'm4-n4-k3-r4-s1@gf31',
                     'm4-n4-k0-r2-s1@gf31', 'm4-n4-k3-r2-s1@gf16', 'm4-n4-k3-r0-s1@gf31', 'm4n4@gf31'):
            with self.assertRaises(ValueError, msg=name):
                mp.pencil(name)

    # The command-line verifier's exit statuses: 0 accepted, 1 rejected, 2 unreadable.
    def test_verify_command(self):
        name = 'm4-n4-k3-r2-s1@gf31'
        x = mp.pencil(name)['x']
        bad = [(x[0] + 1) % 31] + x[1:]

        def run(point):
            return subprocess.run([sys.executable, str(ROOT / 'tools/minrank_pencil.py'), 'verify', '--pencil',
                                   name, '--point', point], capture_output=True, text=True).returncode
        self.assertEqual(run(','.join(map(str, x))), 0)
        self.assertEqual(run(','.join(map(str, bad))), 1)
        self.assertEqual(run('1,2'), 2)


class Modellings(unittest.TestCase):
    # The planted assignment of every modelling satisfies every equation it generates.
    def test_planted_point_satisfies_every_equation(self):
        for name in PENCILS:
            for model in mc.MODELS:
                row = f'minrank-{model}-{name}'
                record = mc.record(row, REVISION)
                p = int(record['field']['characteristic'])
                values = mc.planted(row)
                self.assertEqual(len(values), len(record['variables']), row)
                self.assertEqual([evaluate(e, values, p) for e in record['equations']],
                                 [0] * len(record['equations']), row)
                self.assertEqual(mc.point(row, values), mp.pencil(name)['x'], row)

    # Moving one x coordinate of the planted assignment breaks some equation of every modelling.
    def test_mutated_point_fails_some_equation(self):
        for name in PENCILS:
            for model in mc.MODELS:
                row = f'minrank-{model}-{name}'
                record = mc.record(row, REVISION)
                p = int(record['field']['characteristic'])
                values = mc.planted(row)
                for i in range(mp.parse(name)['k']):
                    moved = values[:i] + [(values[i] + 1) % p] + values[i + 1:]
                    self.assertTrue(any(evaluate(e, moved, p) for e in record['equations']), (row, i))

    # The minors vanish at x exactly when the verifier accepts x.
    def test_minors_agree_with_the_rank_verifier(self):
        rng = random.Random(1789)
        name = 'm4-n4-k3-r2-s1@gf31'
        record, instance = mc.record(f'minrank-minors-{name}', REVISION), mp.pencil(name)
        for _ in range(50):
            x = [rng.randrange(31) for _ in range(3)]
            vanish = not any(evaluate(e, x, 31) for e in record['equations'])
            self.assertEqual(vanish, mp.accepts(instance, x), x)

    # Variables, equations and degrees as each modelling's convention states.
    def test_shapes(self):
        m, n, k, r = 5, 4, 4, 2
        name = f'm{m}-n{n}-k{k}-r{r}-s7@gf32003'
        ks = mc.record(f'minrank-ks-{name}', REVISION)
        self.assertEqual((len(ks['variables']), len(ks['equations'])), (k + r * (n - r), m * (n - r)))
        self.assertEqual(degrees(ks), {2})
        minors = mc.record(f'minrank-minors-{name}', REVISION)
        self.assertEqual((len(minors['variables']), len(minors['equations'])),
                         (k, comb(m, r + 1) * comb(n, r + 1)))
        self.assertEqual(degrees(minors), {r + 1})
        sm = mc.record(f'minrank-sm-{name}', REVISION)
        self.assertEqual((len(sm['variables']), len(sm['equations'])), (k + comb(n, r) - 1, m * comb(n, r + 1)))
        self.assertEqual(degrees(sm), {2})
        for record in (ks, minors, sm):
            corpus_lineage.validate_record(record)
            self.assertEqual(record['variables'][:k], [f'x{i + 1}' for i in range(k)])

    # The three modellings of one pencil share their formulation, so a split keeps them together.
    def test_lineage_groups_a_pencil(self):
        name = 'm4-n4-k3-r2-s1@gf31'
        records = [mc.record(f'minrank-{model}-{name}', REVISION) for model in mc.MODELS]
        self.assertEqual(len({r['lineage']['formulation_id'] for r in records}), 1)
        self.assertEqual(len({r['lineage']['source_id'] for r in records}), 3)
        self.assertEqual(len({r['normalized_input_digest'] for r in records}), 3)
        for record in records:
            self.assertEqual(record['generator']['parameters']['planted_x'], [str(v) for v in mp.pencil(name)['x']])

    # The same row gives byte-identical output, and the digests are pinned across machines.
    def test_reproducible(self):
        rows = [f'minrank-{model}-m4-n4-k3-r2-s1@gf31' for model in mc.MODELS]
        first = json.dumps([mc.record(row, REVISION) for row in rows])
        self.assertEqual(first, json.dumps([mc.record(row, REVISION) for row in rows]))
        out = subprocess.run([sys.executable, str(ROOT / 'tools/minrank_corpus.py'), 'catalog', '--revision',
                              REVISION, *rows], capture_output=True, text=True, check=True).stdout
        self.assertEqual(out, first + '\n')
        self.assertEqual({row: mc.record(row, REVISION)['normalized_input_digest'][:16] for row in rows}, PINNED)
        other = mc.record('minrank-ks-m4-n4-k3-r2-s2@gf31', REVISION)
        self.assertNotEqual(other['normalized_input_digest'], mc.record(rows[0], REVISION)['normalized_input_digest'])

    # The msolve input reads back as the record's equations.
    def test_msolve_text(self):
        record = mc.record('minrank-sm-m4-n4-k3-r2-s1@gf31', REVISION)
        lines = mc.ms_text(record).rstrip('\n').split('\n')
        self.assertEqual(lines[0], ','.join(record['variables']))
        self.assertEqual(lines[1], '31')
        texts = [t.rstrip(',') for t in lines[2:]]
        self.assertEqual(len(texts), len(record['equations']))
        for text, equation in zip(texts, record['equations']):
            parsed = {k: c % 31 for k, c in oracle.parse_integer_polynomial(text, record['variables']).items()}
            self.assertEqual(parsed, {tuple(t['exponents']): int(t['coefficient'][0]) for t in equation})

    # Unknown modellings are refused, and a T-PT1 row says so.
    def test_rows(self):
        with self.assertRaises(ValueError):
            mc.record('minrank-xl-m4-n4-k3-r2-s1@gf31', REVISION)
        self.assertEqual(mc.record('minrank-ks-m4-n4-k3-r2-s1@gf31', REVISION, task='T-PT1')['task'], 'T-PT1')


# The generator's output at its first revision: a change here is a change to every row's identity.
PINNED = {
    'minrank-ks-m4-n4-k3-r2-s1@gf31': '116b786a5c092ed0',
    'minrank-minors-m4-n4-k3-r2-s1@gf31': '2e3a981bf3faebb7',
    'minrank-sm-m4-n4-k3-r2-s1@gf31': 'ee70cbb897a1ab2d',
}


if __name__ == '__main__':
    unittest.main()
