"""Tests for fixtures.py and run.py over synthetic input: the frozen manifest regenerates, the basis
checks accept the planted point's ideal and refuse each kind of wrong basis, the ladder stops at the
first stop, and the summary reads its records. One live attempt runs when EXTFIELD_ARM names a
built extfield_arm (skipped otherwise).

    python3 -B -m unittest discover -s research/2010-extension-field-compare -p 'test_*.py'
"""
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import fixtures  # noqa: E402
import run  # noqa: E402

MANIFEST = fixtures.load_manifest()
FIELDS = fixtures.fields_of(MANIFEST)


def cell(row, label):
    family, size = ('mq', int(row.split('-')[1][1:])) if row.startswith('mq') else \
        ('bilinear', int(row.split('-')[1].split('x')[0]))
    return {'family': family, 'size': size, 'field': label, 'row': row, 'cell': f'{row}@{label}'}


def planted_basis(field, point):
    """The reduced basis of the planted point's ideal: x_i - a_i, one a line."""
    return '\n'.join(f'1*x{i + 1} + {field.neg(a)}' for i, a in enumerate(point)) + '\n'


def system(row, label):
    field = FIELDS[label]
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / 'cell.sys'
        path.write_text(fixtures.render(MANIFEST, cell(row, label)))
        variables, point, generators = run.read_fixture(path, field)
    return field, variables, point, generators


class Manifest(unittest.TestCase):
    def test_the_fields_are_the_admitted_irreducible_moduli(self):
        self.assertEqual(fixtures.check_fields(MANIFEST), [])
        self.assertEqual(fixtures.bits_of('t^8+t^4+t^3+t+1'), 0x11B)
        self.assertFalse(fixtures.irreducible(0b10101, 4))  # (t^2+t+1)^2

    def test_every_cell_regenerates_its_frozen_digest(self):
        cells = fixtures.cells(MANIFEST)
        self.assertEqual(len(cells), len(MANIFEST['digests']))
        with tempfile.TemporaryDirectory() as d:
            fixtures.write(MANIFEST, d)
            self.assertEqual(fixtures.check(MANIFEST, d), [])
            target = Path(d) / f'{cells[0]["cell"]}.sys'
            target.write_text(target.read_text().replace('g ', 'g 1*x1 + ', 1))
            self.assertEqual(len(fixtures.check(MANIFEST, d)), 1)

    def test_the_held_out_seed_is_not_the_development_seed(self):
        self.assertNotEqual(MANIFEST['seeds']['held_out'], MANIFEST['seeds']['development_excluded'])

    def test_the_stream_is_fixed_bytes(self):
        # Pinned so a port of the generator to another language can be checked against it.
        stream = fixtures.Stream('2010/mq-n8-m16/gf16')
        self.assertEqual([stream.below(15) for _ in range(4)], [3, 13, 14, 8])


class Checks(unittest.TestCase):
    def test_the_planted_ideal_passes_every_check(self):
        for label in ('gf16', 'gf256-0x11b', 'gf31'):
            field, variables, point, generators = system('mq-n8-m16', label)
            out = run.check_basis(field, variables, point, generators, planted_basis(field, point))
            self.assertTrue(out['checked'], (label, out))

    def test_a_wrong_coefficient_fails(self):
        field, variables, point, generators = system('bilinear-4x4-m10', 'gf16')
        text = planted_basis(field, point).splitlines()
        text[0] = f'1*x1 + {point[0] ^ 1}'
        out = run.check_basis(field, variables, point, generators, '\n'.join(text))
        self.assertFalse(out['checked'])
        self.assertFalse(out['generators_reduce_to_zero'])
        self.assertFalse(out['point_is_a_zero'])

    def test_a_basis_over_the_other_modulus_fails(self):
        # The mismatched-encoding control: the 0x11b cell's point and basis, read over 0x11d.
        field, variables, point, generators = system('mq-n8-m16', 'gf256-0x11b')
        other = FIELDS['gf256-0x11d']
        _, _, _, relabelled = system('mq-n8-m16', 'gf256-0x11b')
        gens = [run.parse_polynomial(run.fixtures.polynomial_text(g), other, variables) for g in relabelled]
        out = run.check_basis(other, variables, point, gens, planted_basis(field, point))
        self.assertFalse(out['generators_reduce_to_zero'])

    def test_unreduced_and_non_monic_bases_fail(self):
        field, variables, point, generators = system('mq-n8-m16', 'gf31')
        lines = planted_basis(field, point).splitlines()
        doubled = [f'2*x1 + {field.mul(2, field.neg(point[0]))}'] + lines[1:]
        self.assertFalse(run.check_basis(field, variables, point, generators, '\n'.join(doubled))['monic'])
        extra = lines + [f'1*x1 + 1*x2 + {field.neg(field.add(point[0], point[1]))}']
        self.assertFalse(run.check_basis(field, variables, point, generators, '\n'.join(extra))['reduced'])

    def test_the_unit_ideal_is_not_a_planted_zero(self):
        field, variables, point, generators = system('mq-n8-m16', 'gf16')
        out = run.check_basis(field, variables, point, generators, '1\n')
        self.assertFalse(out['checked'])

    def test_a_groebner_failure_is_seen(self):
        # {x1^2 + x2, x1*x2 + 1} over GF(31) is not a Groebner basis: its S-pair leaves x2^2 + 30*x1.
        field = FIELDS['gf31']
        out = run.check_basis(field, ['x1', 'x2'], [1, 30], [], 'x1^2 + x2\nx1*x2 + 1\n')
        self.assertFalse(out['spairs_reduce_to_zero'])

    def test_parsing_reads_signs_and_refuses_unreduced_elements(self):
        gf31, gf16 = FIELDS['gf31'], FIELDS['gf16']
        self.assertEqual(run.parse_polynomial('x1 - 3 - x1', gf31, ['x1']), {(0,): 28})
        self.assertEqual(run.parse_polynomial('2*x1^2*x2 + 2*x1^2*x2', gf31, ['x1', 'x2']), {(2, 1): 4})
        self.assertEqual(run.parse_polynomial('3*x1 + 3*x1', gf16, ['x1']), {})
        with self.assertRaises(ValueError):
            run.parse_polynomial('16*x1', gf16, ['x1'])
        with self.assertRaises(ValueError):
            run.parse_polynomial('x10', gf16, ['x1'])


class Ladder(unittest.TestCase):
    def test_the_climb_stops_at_the_first_stop(self):
        self.assertTrue(run.climb_outcomes(['completed', 'refused']))
        for stop in ('timeout', 'memory', 'tool-cap', 'error', 'unattributed'):
            self.assertFalse(run.climb_outcomes(['completed', stop]))

    def test_the_plan_bounds_the_sizes(self):
        climbs = run.ladder(MANIFEST, run.PLANS['laptop'], ['mq'], ['gf16'], ['zeebra'], [1], None)
        self.assertEqual([c['size'] for c in climbs[0]['cells']], [8, 10, 12, 14, 16, 18, 20])
        climbs = run.ladder(MANIFEST, run.PLANS['bench'], ['mq', 'bilinear'], MANIFEST['field_order'],
                            list(run.ENGINES), [1, 8], None)
        self.assertEqual(len(climbs), 2 * 4 * 3 * 2)
        self.assertEqual(climbs[0]['cells'][-1]['size'], 22)

    def test_a_parent_kill_is_a_time_stop_only_for_zeebra(self):
        self.assertEqual(run.killed_outcome('zeebra'), 'timeout')
        self.assertEqual(run.killed_outcome('openf4'), 'unattributed')

    def test_a_resumed_stream_keeps_its_stops(self):
        base = {'record': 'attempt', 'engine': 'singular', 'workers': 1}
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / 'attempts.jsonl'
            path.write_text(''.join(json.dumps(r) + '\n' for r in [
                {**base, 'cell': 'a', 'outcome': 'completed'},
                {**base, 'cell': 'b', 'outcome': 'timeout'},
                {**base, 'cell': 'b', 'outcome': 'completed'},
            ]))
            done = run.resumed(path)
        self.assertEqual(done[('a', 'singular', 1)], 'completed')
        self.assertEqual(done[('b', 'singular', 1)], 'timeout')
        self.assertFalse(run.climb_outcomes(list(done.values())))

    def test_an_unchecked_rung_is_not_the_frontier(self):
        base = {'record': 'attempt', 'family': 'mq', 'field': 'gf16', 'engine': 'openf4', 'workers': 1}
        records = [
            {**base, 'size': 8, 'outcome': 'completed', 'check': {'checked': True}},
            {**base, 'size': 10, 'outcome': 'completed', 'check': {'checked': False}},
            {**base, 'size': 12, 'outcome': 'timeout'},
        ]
        self.assertEqual(run.largest_completed(records), {('mq', 'gf16', 'openf4', 1): 8})


class Summary(unittest.TestCase):
    def test_agreement_and_tables(self):
        header = {'record': 'header', 'plan': 'laptop', 'commit': 'a' * 40, 'dirty': False,
                  'machine': 'test', 'limits': {'wall_s': 1, 'rss_bytes': 2}, 'memory_cap': 'not enforced',
                  'started': 'now'}

        def attempt(engine, digest, cell_name='mq-n8-m16@gf16'):
            return {'record': 'attempt', 'cell': cell_name, 'family': 'mq', 'size': 8, 'field': 'gf16',
                    'engine': engine, 'workers': 1, 'outcome': 'completed', 'engine_wall_s': 0.5,
                    'process_wall_s': 0.6, 'process_maxrss_bytes': 1 << 21, 'effective_parallelism': 1.0,
                    'check': {'checked': True, 'basis_sha256': digest}}
        records = [header, attempt('zeebra', 'x'), attempt('openf4', 'x'), attempt('singular', 'y'),
                   {'record': 'attempt', 'cell': 'mq-n10-m20@gf16', 'family': 'mq', 'size': 10,
                    'field': 'gf16', 'engine': 'singular', 'workers': 1, 'outcome': 'timeout'}]
        self.assertEqual(run.agreement(records)['mq-n8-m16@gf16']['agree'], False)
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / 'attempts.jsonl'
            path.write_text(''.join(json.dumps(r) + '\n' for r in records))
            text = run.summarize([path])
        self.assertIn('| mq | gf16 | singular | 1 | mq-n8-m16 | mq-n10-m20: timeout |', text)
        self.assertIn('1 disagreeing (mq-n8-m16@gf16)', text)


@unittest.skipUnless(os.environ.get('EXTFIELD_ARM'), 'EXTFIELD_ARM names no built extfield_arm')
class Live(unittest.TestCase):
    def test_one_attempt_completes_and_checks(self):
        with tempfile.TemporaryDirectory() as d:
            fixtures.write(MANIFEST, d)

            class Args:
                arm = os.environ['EXTFIELD_ARM']
                fixtures = d
                manifest = MANIFEST
            plan = {'wall_s': 60.0, 'rss_bytes': None, 'cgroup': False}
            for engine in ('zeebra', 'openf4'):
                record = run.attempt(Args, plan, cell('mq-n8-m16', 'gf256-0x11b'), engine, 1, Path(d))
                self.assertEqual(record['outcome'], 'completed', record)
                self.assertTrue(record['check']['checked'], record)


if __name__ == '__main__':
    unittest.main()
