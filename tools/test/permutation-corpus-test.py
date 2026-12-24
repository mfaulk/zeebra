#!/usr/bin/env python3
"""tools/permutation_corpus.py: the equations model the verifier's permutation, below the frontier."""
from pathlib import Path
import random
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import corpus_lineage  # noqa: E402
import permutation_corpus as pc  # noqa: E402
import permutation_models as pm  # noqa: E402

REVISION = '0' * 40


def evaluate(equation, values, p):
    total = 0
    for term in equation:
        product = int(term['coefficient'][0])
        for value, exponent in zip(values, term['exponents']):
            if exponent:
                product = product * pow(value, exponent, p) % p
        total += product
    return total % p


def forward(record, free, constrained, rng):
    """Random values for the free variables, each auxiliary variable solved from the equation that
    defines it, and then the values of the trailing constraint equations."""
    p = int(record['field']['characteristic'])
    values = [rng.randrange(p) for _ in range(free)] + [0] * (len(record['variables']) - free)
    definitions = record['equations'][:len(record['equations']) - constrained]
    for index, equation in enumerate(definitions, start=free):
        # The equation is `v - g(earlier variables)`: with v at zero it evaluates to -g.
        values[index] = -evaluate(equation, values, p) % p
    return values, [evaluate(e, values, p) for e in record['equations'][len(definitions):]]


class PermutationCorpus(unittest.TestCase):
    # On random inputs the Poseidon2 equations give the verifier's constrained outputs.
    def test_poseidon2_equations_agree_with_the_independent_permutation(self):
        rng = random.Random(1731)
        for field, name in [('goldilocks', 'poseidon2-rf2-rp0-s0'), ('goldilocks', 'poseidon2-rf2-rp2-s1'),
                            ('goldilocks', 'poseidon2-rf4-rp1-s1')]:
            record = pc.record(name, field, REVISION)
            statement, zero = pc.statement(name, field), pm.FIELDS[field]['zero']
            for _ in range(3):
                values, outputs = forward(record, len(zero), len(zero), rng)
                point = pc.point(name, field, values)
                self.assertEqual(outputs, [pm.permute(statement, point)[i] for i in zero], name)

    # On random inputs the Feistel-MiMC equations give the verifier's constrained output.
    def test_feistel_mimc_equations_agree_with_the_independent_permutation(self):
        rng = random.Random(1731)
        for rounds in (2, 3, 6):
            name = f'feistel-mimc-r{rounds}'
            record = pc.record(name, 'w59', REVISION)
            values, outputs = forward(record, 1, 1, rng)
            self.assertEqual(outputs, [pm.permute(pc.statement(name, 'w59'), values[:1])[1]])

    # A seeded Feistel-MiMC row fixes the second input to its seed, as the verifier's statement does (#1854).
    def test_seeded_feistel_mimc_equations_agree_with_the_independent_permutation(self):
        rng = random.Random(1854)
        for rounds, seed in ((2, 1), (3, 7), (6, 2), (6, pm.W59 - 1)):
            name = f'feistel-mimc-r{rounds}-s{seed}'
            record = pc.record(name, 'w59', REVISION, task='T-PT1')
            self.assertEqual(pc.statement(name, 'w59'), f'feistel-mimc-w59-r{rounds}-s{seed}')
            self.assertEqual((record['generator']['seed'], len(record['variables'])), (seed, rounds))
            values, outputs = forward(record, 1, 1, rng)
            point = pc.point(name, 'w59', values)
            self.assertEqual(outputs, [pm.permute(pc.statement(name, 'w59'), point)[1]], name)

    # The seeds of a Feistel-MiMC rung are one family and different inputs; seed 0 is the bounty row's alone.
    def test_feistel_mimc_seeds_are_one_family_and_the_unseeded_row_is_unchanged(self):
        plain = pc.record('feistel-mimc-r6', 'w59', REVISION)
        one, two = (pc.record(f'feistel-mimc-r6-s{s}', 'w59', REVISION) for s in (1, 2))
        self.assertEqual(plain['normalized_input_digest'],
                         '8ec790960a1e49ba19bc553c52ba08aa5ef38bf67b9b5700d7250f30d2f17dde')
        self.assertIsNone(plain['generator']['seed'])
        self.assertNotIn('seed', plain['lineage']['family_parameters'])
        self.assertEqual(len({r['normalized_input_digest'] for r in (plain, one, two)}), 3)
        self.assertEqual({r['lineage']['family_id'] for r in (plain, one, two)}, {'zb/feistel-mimc-cico'})
        self.assertEqual(len({r['lineage']['formulation_id'] for r in (plain, one, two)}), 3)
        self.assertEqual(one['transformations'][0]['kind'], 'input-restriction')
        for name in ('feistel-mimc-r6-s0', 'feistel-mimc-r6-s01', f'feistel-mimc-r6-s{pm.W59}'):
            with self.assertRaises(ValueError):
                pc.record(name, 'w59', REVISION)
        self.assertIn('not attempted here', pc.refusal('feistel-mimc-r17-s1', 'w59'))

    # A record is a valid lineage record of the declared shape: k + t(R_F/2 - 1 + 1) + R_P unknowns.
    def test_records_validate_with_the_declared_shape(self):
        record = pc.record('poseidon2-rf2-rp3-s0', 'goldilocks', REVISION)
        corpus_lineage.validate_record(record)
        self.assertEqual((len(record['variables']), len(record['equations'])), (12, 12))
        self.assertEqual({max(sum(t['exponents']) for t in e) for e in record['equations']}, {7})
        self.assertEqual(record['lineage']['family_parameters']['rounds'], 5)
        self.assertEqual(record['task'], 'T-GB')
        mimc = pc.record('feistel-mimc-r6', 'w59', REVISION, task='T-PT1')
        corpus_lineage.validate_record(mimc)
        self.assertEqual((len(mimc['variables']), len(mimc['equations']), mimc['task']), (6, 6, 'T-PT1'))
        self.assertEqual(mimc['source']['revision'], pm.REFERENCES['feistel-mimc']['revision'])

    # Two seeds of a rung are different inputs of one family, and a build is reproducible.
    def test_seeds_differ_and_builds_repeat(self):
        a = pc.record('poseidon2-rf2-rp1-s0', 'goldilocks', REVISION)
        b = pc.record('poseidon2-rf2-rp1-s1', 'goldilocks', REVISION)
        self.assertNotEqual(a['normalized_input_digest'], b['normalized_input_digest'])
        self.assertEqual(a['lineage']['family_id'], b['lineage']['family_id'])
        self.assertNotEqual(a['lineage']['formulation_id'], b['lineage']['formulation_id'])
        self.assertEqual(a, pc.record('poseidon2-rf2-rp1-s0', 'goldilocks', REVISION))
        self.assertEqual(a['normalized_input_digest'],
                         '2c0c944d8e3ddab765c740bb3adb6e473dcd49ab5df6522494f331597b0bcf0e')

    # The frontier rule: a rung at or past the published attack is refused, and so is a model
    # with no reference at its field.
    def test_rungs_at_or_past_the_frontier_are_not_generated(self):
        self.assertIsNone(pc.refusal('poseidon2-rf2-rp7-s0', 'koalabear'))
        self.assertIsNone(pc.refusal('feistel-mimc-r16', 'w59'))
        for name, field in [('poseidon2-rf6-rp4-s0', 'koalabear'), ('poseidon2-rf2-rp8-s0', 'koalabear'),
                            ('poseidon2-rf8-rp0-s0', 'koalabear'), ('poseidon2-rf6-rp10-s0', 'goldilocks'),
                            ('feistel-mimc-r17', 'w59'), ('feistel-mimc-r22', 'w59')]:
            self.assertIn('not attempted here', pc.refusal(name, field), name)
            with self.assertRaisesRegex(ValueError, 'not attempted here'):
                pc.record(name, field, REVISION)
        for name, field in [('poseidon2-rf2-rp0-s0', 'babybear'), ('poseidon2-rf2-rp0-s0', 'bn254'),
                            ('feistel-mimc-r4', 'goldilocks'), ('anemoi-r3', 'koalabear')]:
            self.assertIn('not admitted', pc.refusal(name, field), name)

    # Every frontier entry names its instance, its source and how the citation was checked.
    def test_every_frontier_names_its_source(self):
        for key, frontier in pc.FRONTIER.items():
            self.assertTrue(frontier['source'].startswith('http') and frontier['checked'], key)
            self.assertGreater(frontier['rounds'], 0)


if __name__ == '__main__':
    unittest.main()
