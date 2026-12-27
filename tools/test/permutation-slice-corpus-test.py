#!/usr/bin/env python3
"""tools/permutation_slice_corpus.py: the pair is the slice of the verifier's permutation, below the frontier."""
import json
import random
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import corpus_lineage  # noqa: E402
import permutation_corpus as corpus  # noqa: E402
import permutation_models as models  # noqa: E402
import permutation_slice_corpus as slices  # noqa: E402

REVISION = '0' * 40
FIXTURES = json.loads((ROOT / 'tools/test/fixtures/permutation-slice-points.json').read_text())


def record_equations(record, point):
    """Both equations of `record` evaluated at `point`, as residues."""
    p = int(record['field']['characteristic'])
    values = []
    for equation in record['equations']:
        total = 0
        for term in equation:
            product = int(term['coefficient'][0])
            for value, exponent in zip(point, term['exponents']):
                if exponent:
                    product = product * pow(value, exponent, p) % p
            total += product
        values.append(total % p)
    return values


class PermutationSliceCorpus(unittest.TestCase):
    # A committed point of the slice vanishes on the pair, and its lift solves the statement.
    def test_the_committed_points_vanish_and_lift_to_the_statement(self):
        for fixture in FIXTURES:
            name, field = fixture['row'].rsplit('@', 1)
            record = slices.record(name, field, REVISION)
            self.assertEqual(len(record['equations']), 2, fixture['row'])
            point = [int(x) for x in fixture['point']]
            self.assertEqual(record_equations(record, point), [0, 0], fixture['row'])
            ok, note = slices.accepts(name, field, point)
            self.assertTrue(ok, (fixture['row'], note))
            statement = corpus.statement(name, field)
            kept = 1 if slices.slice_spec(name, field)['kind'] == 'cico-1' else 2
            self.assertTrue(models.accepts(statement, corpus.point(name, field, point[:kept])),
                            fixture['row'])

    # As M41 package K did: any single coordinate moved is rejected. For CICO-1 the y-coordinate
    # is a reconstructed output, so moving it is rejected by the slice while the lifted statement
    # is unchanged; moving an input coordinate is rejected by both.
    def test_each_one_coordinate_mutation_is_rejected(self):
        for fixture in FIXTURES:
            name, field = fixture['row'].rsplit('@', 1)
            point = [int(x) for x in fixture['point']]
            p = int(models.parse(corpus.statement(name, field))[1])
            kept = 1 if slices.slice_spec(name, field)['kind'] == 'cico-1' else 2
            for index in range(len(point)):
                moved = point[:index] + [(point[index] + 1) % p] + point[index + 1:]
                ok, _ = slices.accepts(name, field, moved)
                self.assertFalse(ok, (fixture['row'], index))
                statement = corpus.statement(name, field)
                lifted = models.accepts(statement, corpus.point(name, field, moved[:kept]))
                if index < kept:
                    self.assertFalse(lifted, (fixture['row'], index, 'input mutation'))
                else:
                    self.assertTrue(lifted, (fixture['row'], index, 'output mutation'))

    # On random inputs the pair gives the independent permutation's constrained outputs.
    def test_random_inputs_agree_with_the_independent_permutation(self):
        rng = random.Random(2478)
        for name, field, index in [('poseidon2-slice-rf2-rp0-s0', 'koalabear', 14),
                                   ('poseidon2-slice-rf2-rp1-s0', 'm31', 14),
                                   ('poseidon2-slice-rf2-rp1-s0', 'goldilocks', 7),
                                   ('feistel-mimc-slice-r4', 'w59', 1),
                                   ('feistel-mimc-slice-r4-s2', 'w59', 1)]:
            p = models.parse(corpus.statement(name, field))[1]
            f, g = slices.polynomials(name, field)
            statement = corpus.statement(name, field)
            cico_1 = slices.slice_spec(name, field)['kind'] == 'cico-1'
            kept = 1 if cico_1 else 2
            for _ in range(2):
                x = [rng.randrange(p) for _ in range(kept)]
                out = models.permute(statement, x + corpus.fixed_inputs(name, field))
                point = tuple(x + [0] * (2 - kept))
                self.assertEqual(slices.evaluate(f, point, p), out[index], name)
                if cico_1:
                    # g = y1 - out1: it vanishes at the reconstructed output, and only there.
                    self.assertEqual(slices.evaluate(g, tuple(x + [out[0]]), p), 0, name)
                else:
                    self.assertEqual(slices.evaluate(g, point, p), out[index + 1], name)

    # The slice's choice of survivors is a parameter: any two free inputs for CICO-2, any free
    # input and free output for CICO-1, with the same fixed values assigned positionally.
    def test_other_survivor_choices_agree_with_the_independent_permutation(self):
        rng = random.Random(2478)
        name, field = 'poseidon2-slice-rf2-rp0-s0', 'koalabear'
        p = models.FIELDS[field]['p']
        f, g = slices.polynomials(name, field, survivors=(3, 5))
        statement = corpus.statement(name, field)
        for _ in range(2):
            x = [rng.randrange(p), rng.randrange(p)]
            inputs = [0] * 14
            values = corpus.fixed_inputs(name, field)
            for index in range(14):
                inputs[index] = x[[3, 5].index(index)] if index in (3, 5) else values.pop(0)
            out = models.permute(statement, inputs)
            self.assertEqual(slices.evaluate(f, tuple(x), p), out[14], name)
            self.assertEqual(slices.evaluate(g, tuple(x), p), out[15], name)
        name, field = 'poseidon2-slice-rf2-rp1-s0', 'goldilocks'
        p = models.FIELDS[field]['p']
        f, g = slices.polynomials(name, field, survivors=(2, 3))
        statement = corpus.statement(name, field)
        x = rng.randrange(p)
        inputs = [0] * 7
        values = corpus.fixed_inputs(name, field)
        for index in range(7):
            inputs[index] = x if index == 2 else values.pop(0)
        out = models.permute(statement, inputs)
        self.assertEqual(slices.evaluate(f, (x, 0), p), out[7], name)
        self.assertEqual(slices.evaluate(g, (x, out[3]), p), 0, name)
        for bad in [(3, 3), (0, 15), (0,)]:
            with self.assertRaises(ValueError):
                slices.polynomials('poseidon2-slice-rf2-rp0-s0', 'koalabear', survivors=bad)
        with self.assertRaises(ValueError):
            slices.polynomials('feistel-mimc-slice-r4', 'w59', survivors=(0, 1))

    # The frontier rule refuses a slice id at or past the published attack, and the build budget
    # refuses a row whose dense pair is past this generator's term budget.
    def test_the_frontier_and_the_build_budget_refuse_slice_ids(self):
        self.assertIsNone(corpus.refusal('poseidon2-slice-rf2-rp3-s0', 'koalabear'))
        self.assertIsNone(corpus.refusal('feistel-mimc-slice-r16', 'w59'))
        for name, field, message in [
                ('poseidon2-slice-rf6-rp4-s0', 'koalabear', 'not attempted here'),
                ('poseidon2-slice-rf2-rp8-s0', 'koalabear', 'not attempted here'),
                ('poseidon2-slice-rf8-rp0-s0', 'koalabear', 'not attempted here'),
                ('poseidon2-slice-rf6-rp10-s0', 'goldilocks', 'not attempted here'),
                ('feistel-mimc-slice-r17', 'w59', 'not attempted here'),
                ('poseidon2-slice-rf2-rp0-s0', 'babybear', 'not admitted'),
                ('feistel-mimc-slice-r4', 'goldilocks', 'not admitted')]:
            reason = corpus.refusal(name, field)
            self.assertIsNotNone(reason, name)
            self.assertIn(message, reason, name)
            self.assertIn(message, slices.refusal(name, field), name)
            with self.assertRaisesRegex(ValueError, message):
                slices.record(name, field, REVISION)
        # The build budget is the slice generator's: the frontier rule admits these rungs.
        for name, field in [('poseidon2-slice-rf2-rp4-s0', 'koalabear'),
                            ('poseidon2-slice-rf2-rp2-s0', 'm31'),
                            ('poseidon2-slice-rf2-rp4-s0', 'goldilocks'),
                            ('feistel-mimc-slice-r11', 'w59')]:
            self.assertIsNone(corpus.refusal(name, field), name)
            reason = slices.refusal(name, field)
            self.assertIsNotNone(reason, name)
            self.assertIn('not built here', reason, name)
            with self.assertRaisesRegex(ValueError, 'not built here'):
                slices.record(name, field, REVISION)

    # The model corpus builds the model rows only: a slice id is refused with a pointer.
    def test_the_model_corpus_points_at_the_slice_generator(self):
        with self.assertRaisesRegex(ValueError, 'permutation_slice_corpus'):
            corpus.record('feistel-mimc-slice-r4', 'w59', REVISION)
        with self.assertRaisesRegex(ValueError, 'not a slice row id'):
            slices.parse('feistel-mimc-r4', 'w59')

    # A record is a valid lineage record of the declared shape: two variables, the two
    # polynomials, the model's source, and the slice in the transformations and the parameters.
    def test_records_validate_with_the_declared_shape(self):
        record = slices.record('feistel-mimc-slice-r4', 'w59', REVISION)
        corpus_lineage.validate_record(record)
        self.assertEqual((len(record['variables']), len(record['equations']), record['order']),
                         (2, 2, 'grevlex'))
        self.assertEqual(record['variables'], ['x1', 'y1'])
        self.assertEqual(record['lineage']['family_id'], 'zb/feistel-mimc-cico-slice')
        self.assertEqual(record['lineage']['formulation_id'], 'zb/feistel-mimc-cico-slice/feistel-mimc-slice-r4@w59')
        self.assertEqual(record['source']['revision'], models.REFERENCES['feistel-mimc']['revision'])
        self.assertEqual([t['kind'] for t in record['transformations']],
                         ['input-restriction', 'substitution', 'output-parameterisation'])
        self.assertEqual(record['generator']['parameters']['statement'], 'feistel-mimc-w59-r4')
        self.assertEqual(record['normalized_input_digest'],
                         '1b60635db0d6a93d427eb8c7859aa18ee245f848633dc46bcab0a5876abff9fe')
        poseidon = slices.record('poseidon2-slice-rf2-rp2-s0', 'koalabear', REVISION)
        self.assertEqual(poseidon['variables'], ['x1', 'x2'])
        self.assertEqual([t['kind'] for t in poseidon['transformations']],
                         ['input-restriction', 'substitution'])
        self.assertEqual(poseidon['generator']['parameters']['statement'],
                         'poseidon2-koalabear-rf2-rp2')
        # The degrees are alpha^rounds, dense: 3^2 = 9 in each variable, (10*11)/2 terms.
        degrees = json.loads(subprocess.run(
            [sys.executable, str(ROOT / 'tools/permutation_slice_corpus.py'), 'degrees',
             '--row', 'poseidon2-slice-rf2-rp0-s0@koalabear'],
            capture_output=True, text=True, check=True).stdout)
        self.assertEqual(degrees['f'], dict(degree_in={'x1': 9, 'x2': 9}, total=9, terms=55))
        self.assertEqual(degrees['g'], dict(degree_in={'x1': 9, 'x2': 9}, total=9, terms=55))

    # Seeds are one family, different inputs: a seeded Feistel-MiMC slice fixes the second input
    # to its seed, and seed 0 is the bounty row's alone.
    def test_seeds_differ_and_builds_repeat(self):
        plain = slices.record('feistel-mimc-slice-r4', 'w59', REVISION)
        seeded = slices.record('feistel-mimc-slice-r4-s2', 'w59', REVISION)
        self.assertEqual(corpus.statement('feistel-mimc-slice-r4-s2', 'w59'),
                         'feistel-mimc-w59-r4-s2')
        self.assertNotEqual(plain['normalized_input_digest'], seeded['normalized_input_digest'])
        self.assertEqual(plain['lineage']['family_id'], seeded['lineage']['family_id'])
        self.assertNotEqual(plain['lineage']['formulation_id'], seeded['lineage']['formulation_id'])
        self.assertIsNone(plain['generator']['seed'])
        self.assertEqual(seeded['generator']['seed'], 2)
        self.assertEqual(plain, slices.record('feistel-mimc-slice-r4', 'w59', REVISION))
        for name in ('feistel-mimc-slice-r4-s0', 'feistel-mimc-slice-r4-s01',
                     f'feistel-mimc-slice-r4-s{models.W59}'):
            with self.assertRaises(ValueError):
                slices.record(name, 'w59', REVISION)

    # The verifier command exits 0 for a slice point, 1 for a mutation, and 2 on a request it
    # cannot read.
    def test_the_verifier_command_exits_0_1_2(self):
        tool = [sys.executable, str(ROOT / 'tools/permutation_slice_corpus.py'), 'verify']
        name, field, point = FIXTURES[0]['row'].rsplit('@', 1)[0], FIXTURES[0]['row'].rsplit('@', 1)[1], FIXTURES[0]['point']
        ok = subprocess.run(tool + ['--row', f'{name}@{field}', '--point', ','.join(point)],
                            capture_output=True, text=True)
        self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)
        p = int(models.parse(corpus.statement(name, field))[1])
        moved = [str((int(point[0]) + 1) % p)] + point[1:]
        bad = subprocess.run(tool + ['--row', f'{name}@{field}', '--point', ','.join(moved)],
                             capture_output=True, text=True)
        self.assertEqual(bad.returncode, 1)
        for argv in (tool + ['--row', 'bogus@w59', '--point', '1,2'],
                     tool + ['--row', f'{name}@{field}', '--point', '1,x'],
                     tool + ['--row', 'feistel-mimc-r4@w59', '--point', '1,2']):
            self.assertEqual(subprocess.run(argv, capture_output=True, text=True).returncode, 2, argv)


if __name__ == '__main__':
    unittest.main()
