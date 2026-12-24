#!/usr/bin/env python3
"""tools/permutation_models.py: the parameters are the published ones, and the verifier decides."""
import json
from pathlib import Path
import random
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import permutation_models as pm  # noqa: E402

POINTS = json.loads((ROOT / 'tools/test/fixtures/permutation-points.json').read_text())


class PermutationModels(unittest.TestCase):
    # The Grain port yields HorizenLabs' published Goldilocks t = 8 round constants and diagonal.
    def test_poseidon2_parameters_are_the_published_goldilocks_tables(self):
        alpha, external, internal, constants = pm.poseidon2_parameters(pm.GOLDILOCKS, 8, 8, 22)
        self.assertEqual(alpha, 7)
        self.assertEqual(constants[0][:3], [0xdd5743e7f2a5a5d9, 0xcb3a864e58ada44b, 0xffa2449ed32f8cdc])
        self.assertEqual([len(c) for c in constants], [8] * 4 + [1] * 22 + [8] * 4)
        self.assertEqual([(internal[i][i] - 1) % pm.GOLDILOCKS for i in range(8)], [
            0xa98811a1fed4e3a5, 0x1cc48b54f377e2a0, 0xe40cd4f6c5609a26, 0x11de79ebca97a4a3,
            0x9177c73d8b7e929c, 0x2a6fe8085797e791, 0x3de6e93329f8d5ad, 0x3f7af9125da962fe])
        self.assertEqual(external[0][:8], [10, 14, 2, 6, 5, 7, 1, 3])

    # The one-test form of the minimal polynomial condition decides as the script's literal form.
    def test_the_minimal_polynomial_condition_matches_the_reference_form(self):
        rng, accepted = random.Random(3), 0
        for p, t in [(13, 4), (101, 4), (13, 6), (31, 8)]:
            for _ in range(25):
                m = [[rng.randrange(p) if i == j else 1 for j in range(t)] for i in range(t)]
                fast = pm._minpoly_condition(m, p)
                self.assertEqual(fast, pm._minpoly_condition_by_powers(m, p), (p, m))
                accepted += fast
        self.assertTrue(0 < accepted < 100)
        self.assertTrue(pm._irreducible([1, 1, 0, 1], 2))
        self.assertFalse(pm._irreducible([1, 0, 0, 1], 2))

    # The permutation reproduces HorizenLabs' known answer for Goldilocks at t = 12.
    def test_poseidon2_matches_the_published_known_answer(self):
        out = pm.poseidon2(list(range(12)), pm.GOLDILOCKS, 8, 22)
        self.assertEqual((out[0], out[5], out[11]),
                         (0x01eaef96bdf1c0c1, 0x1b942dd5023156ab, 0x6a50450ddf85a6ed))

    # Feistel-MiMC reproduces the five known answers of the 2021 bounty's reference code.
    def test_feistel_mimc_matches_the_bounty_known_answers(self):
        for rounds, left, right in [(22, 0xf874e35bbaf92376, 0x72af6f65901ac3f1),
                                    (25, 0x85bd8eb1f92bfb9a, 0x49d9875c885a962c),
                                    (30, 0x6f069da7d13eeac0, 0xf99209102b0f4e3b),
                                    (35, 0x1017818eae881aee, 0x7e7025221ea192b6),
                                    (40, 0x095c81195f93fa60, 0x41c45da5e1655eb6)]:
            self.assertEqual(pm.feistel_mimc([0, 1], rounds), [left, right])

    # Every committed point is accepted, and the same point with one coordinate moved is not.
    def test_the_verifier_accepts_a_valid_point_and_rejects_a_mutated_one(self):
        self.assertGreaterEqual({p['model'].split('-')[0] for p in POINTS}, {'poseidon2', 'feistel'})
        for entry in POINTS:
            model, point = entry['model'], [int(x) for x in entry['point']]
            _, p, _ = pm.parse(model)
            self.assertTrue(pm.accepts(model, point), model)
            for index in range(len(point)):
                moved = list(point)
                moved[index] = (moved[index] + 1) % p
                self.assertFalse(pm.accepts(model, moved), f'{model} coordinate {index}')

    # A seeded Feistel-MiMC statement is Perm(X, seed) = (Y, 0); seed 0 is the bounty's and takes no suffix (#1854).
    def test_a_seeded_feistel_mimc_statement_fixes_the_second_input(self):
        for rounds in (2, 6):
            for x, seed in ((0, 1), (5, 9), (pm.W59 - 1, pm.W59 - 1)):
                self.assertEqual(pm.permute(f'feistel-mimc-w59-r{rounds}-s{seed}', [x]),
                                 pm.feistel_mimc([x, seed], rounds))
            self.assertEqual(pm.permute(f'feistel-mimc-w59-r{rounds}', [5]), pm.feistel_mimc([5, 0], rounds))
        self.assertEqual(pm.free_inputs('feistel-mimc-w59-r6-s3'), 1)
        seeded = next(p for p in POINTS if p['model'] == 'feistel-mimc-w59-r6-s1')
        self.assertFalse(pm.accepts('feistel-mimc-w59-r6', [int(seeded['point'][0])]))
        self.assertFalse(pm.accepts('feistel-mimc-w59-r6-s2', [int(seeded['point'][0])]))
        for model in ('feistel-mimc-w59-r6-s0', 'feistel-mimc-w59-r6-s', f'feistel-mimc-w59-r6-s{pm.W59}'):
            with self.assertRaises(ValueError):
                pm.parse(model)

    # The command line exits 0 on a valid point, 1 on an invalid one and 2 on an unreadable request.
    def test_verify_exits_by_the_three_outcomes(self):
        entry = POINTS[0]

        def run(model, point):
            return subprocess.run([sys.executable, str(ROOT / 'tools/permutation_models.py'), 'verify',
                                   '--model', model, '--point', point], capture_output=True).returncode
        good = ','.join(entry['point'])
        self.assertEqual(run(entry['model'], good), 0)
        self.assertEqual(run(entry['model'], ','.join(['1'] * len(entry['point']))), 1)
        self.assertEqual(run(entry['model'], '1'), 2 if len(entry['point']) > 1 else 1)
        self.assertEqual(run('poseidon2-bn254-rf2-rp0', good), 2)
        self.assertEqual(run(entry['model'], 'x'), 2)

    # Malformed ids, unknown fields, odd round counts and out-of-range coordinates are refused.
    def test_malformed_requests_are_refused(self):
        for model in ['poseidon2-babybear-rf2-rp0', 'feistel-mimc-w59-r1', 'anemoi-koalabear-r3']:
            with self.assertRaises(ValueError):
                pm.parse(model)
        with self.assertRaises(ValueError):
            pm.poseidon2_parameters(pm.GOLDILOCKS, 8, 3, 0)
        with self.assertRaises(ValueError):
            pm.permute('feistel-mimc-w59-r4', [pm.W59])


if __name__ == '__main__':
    unittest.main()
