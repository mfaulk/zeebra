#!/usr/bin/env python3
"""tools/campaign_record.py: a generated `--input-only` row as a valid corpus-instance-v1 record."""
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
spec = importlib.util.spec_from_file_location('campaign_record', ROOT / 'tools/campaign_record.py')
campaign = importlib.util.module_from_spec(spec)
spec.loader.exec_module(campaign)

REVISION = '0' * 40


def signed(row):
    return dict(row, digest=campaign.contract_digest(row))


ROW = signed(dict(field='gf31', name='mq-dense-2-s7', modulus='31', variables=['x1', 'x2'],
                  generators=['x1^2 + 30*x1*x2 + 3', '-x2^2 + x1', 'x1*x2 - 2*x2']))
# `sig_f4_study --generate --engine f4 --field wide64 --name katsura-4 --input-only`, verbatim.
KATSURA_4 = dict(
    field='wide64', name='katsura-4', modulus='18446744073709551263',
    digest='7aee6fa10897552f34d152b446cbacca4855044c66ccfaac394db77d69512347',
    variables=['x1', 'x2', 'x3', 'x4'],
    generators=['x1^2+2*x2^2+2*x3^2+2*x4^2+18446744073709551262*x1',
                '2*x1*x2+2*x2*x3+2*x3*x4+18446744073709551262*x2',
                'x2^2+2*x1*x3+2*x2*x4+18446744073709551262*x3',
                'x1+2*x2+2*x3+2*x4+18446744073709551262'])


class CampaignRecord(unittest.TestCase):
    def test_row_becomes_a_valid_record(self):
        r = campaign.record(ROW, 'sig_f4_study', REVISION)
        self.assertEqual(r['id'], 'mq-dense-2-s7@gf31')
        self.assertEqual(r['field']['characteristic'], '31')
        self.assertEqual(r['generator']['seed'], 7)
        self.assertEqual(r['generator']['parameters'], dict(n=2, seed=7))
        self.assertEqual(r['lineage']['family_id'], 'zb/mq-dense')
        self.assertIn('--generate', r['generator']['call'])
        # Negative coefficients become residues, and each term keeps its exponents.
        self.assertIn(dict(exponents=[0, 2], coefficient=['30']), r['equations'][1])
        self.assertIn(dict(exponents=[0, 1], coefficient=['29']), r['equations'][2])
        self.assertEqual(r['normalized_input_digest'], campaign.corpus_lineage.input_digest(r))

    def test_bilinear_row_carries_its_block_split(self):
        row = signed(dict(ROW, name='bilinear-1x1-s3'))
        r = campaign.record(row, 'sig_f4_study', REVISION)
        self.assertEqual(r['generator']['parameters'], dict(n=2, x=1, y=1, seed=3))
        self.assertEqual(r['lineage']['family_id'], 'zb/bilinear')
        with self.assertRaises(ValueError):
            campaign.parameters('bilinear-1x1')

    def test_unseeded_classical_row(self):
        r = campaign.record(KATSURA_4, 'm33_qualify', REVISION)
        self.assertEqual(r['id'], 'katsura-4@wide64')
        self.assertEqual(r['generator']['seed'], None)
        self.assertEqual(r['generator']['parameters'], dict(n=4, seed=None))
        self.assertNotIn('--generate', r['generator']['call'])
        self.assertIn(dict(exponents=[0, 0, 0, 0], coefficient=['18446744073709551262']),
                      r['equations'][3])

    def test_contract_digest_is_the_generators_identity(self):
        self.assertEqual(campaign.contract_digest(KATSURA_4), KATSURA_4['digest'])
        edited = dict(KATSURA_4, generators=KATSURA_4['generators'][:3] + ['x1+2*x2+2*x3+2*x4'])
        with self.assertRaises(ValueError):
            campaign.record(edited, 'sig_f4_study', REVISION)

    def test_transformation_is_covered_and_recorded(self):
        row = signed(dict(ROW, transformation='seeded dense generation (#945): seed 7'))
        r = campaign.record(row, 'sig_f4_study', REVISION)
        self.assertEqual(r['transformations'],
                         [dict(kind='generation', description='seeded dense generation (#945): seed 7')])
        with self.assertRaises(ValueError):
            campaign.record(dict(row, transformation=None), 'sig_f4_study', REVISION)

    def test_refuses_what_it_cannot_record(self):
        with self.assertRaises(ValueError):
            campaign.record(signed(dict(ROW, name='bivium')), 'sig_f4_study', REVISION)
        with self.assertRaises(ValueError):
            campaign.record(signed(dict(ROW, generators=['x3 + 1'])), 'sig_f4_study', REVISION)
        with self.assertRaises(ValueError):
            campaign.record(ROW, 'sig_f4_study', 'not-a-sha')

    # The gamba format, written by hand: trailing commas, spaces and a final generator without one.
    FIXTURE = b'a, b, \n31,\n2*a^2 - 2*b^2 - 1,\n-a*b^3 + 40*b,\n'

    def test_gamba_fixture_becomes_a_valid_record(self):
        r = campaign.gamba_record(self.FIXTURE, 'examples/toy_d_2_q_13-15.txt', REVISION)
        self.assertEqual(r['id'], 'gamba/toy_d_2_q_13-15')
        self.assertEqual(r['variables'], ['a', 'b'])
        self.assertEqual(r['field']['characteristic'], '31')
        self.assertEqual(r['equations'][1], [dict(exponents=[1, 3], coefficient=['30']),
                                             dict(exponents=[0, 1], coefficient=['9'])])
        self.assertEqual(r['lineage']['family_parameters'], dict(d=2, q=13))
        self.assertEqual(r['source']['revision'], REVISION)
        self.assertTrue(r['source']['url'].endswith(f'{REVISION}/examples/toy_d_2_q_13-15.txt'))
        self.assertEqual([t['description'] for t in r['transformations']],
                         ['gamba fixture, file sha256 ' + hashlib.sha256(self.FIXTURE).hexdigest()])

    def test_gamba_fixture_equal_to_a_known_row_takes_its_lineage(self):
        known = campaign.record(signed(dict(ROW, name='toy-2', generators=[
            '30*x1*x2^3+9*x2', '2*x1^2+29*x2^2+30'])), 'm33_qualify', REVISION)
        r = campaign.gamba_record(self.FIXTURE, 'toy-15.txt', REVISION, same_as=[known])
        for key in ('formulation_id', 'family_id', 'support_id', 'family_parameters'):
            self.assertEqual(r['lineage'][key], known['lineage'][key])
        self.assertIn('toy-2@gf31', r['transformations'][1]['description'])
        # One coefficient apart is a different row.
        other = self.FIXTURE.replace(b'40', b'41')
        r = campaign.gamba_record(other, 'toy-15.txt', REVISION, same_as=[known])
        self.assertEqual(r['lineage']['formulation_id'], 'gamba/toy')

    def test_gamba_refusals(self):
        for data, name, revision in [
                (self.FIXTURE.replace(b'31', b'0'), 'toy-0.txt', REVISION),
                (self.FIXTURE.replace(b'31', b'33'), 'toy-33.txt', REVISION),
                (self.FIXTURE.replace(b'a*b^3', b'c*b^3'), 'toy-15.txt', REVISION),
                (self.FIXTURE.replace(b'-a*b', b',a*b'), 'toy-15.txt', REVISION),
                (self.FIXTURE, 'reimer3-15.txt', REVISION),
                (b'a, b\n31\n', 'toy-15.txt', REVISION),
                (self.FIXTURE, 'toy-15.txt', 'f18c2db3')]:
            with self.assertRaises(ValueError, msg=(data, name, revision)):
                campaign.gamba_record(data, name, revision)

    def test_command_line_reads_back_to_back_rows(self):
        text = json.dumps(ROW, indent=2) + '\n' + json.dumps(signed(dict(ROW, name='mq-dense-2-s8')))
        out = subprocess.run([sys.executable, str(ROOT / 'tools/campaign_record.py'), '--tool',
                              'sig_f4_study', '--revision', REVISION], input=text,
                             capture_output=True, text=True, check=True)
        self.assertEqual([r['id'] for r in json.loads(out.stdout)],
                         ['mq-dense-2-s7@gf31', 'mq-dense-2-s8@gf31'])


if __name__ == '__main__':
    unittest.main()
