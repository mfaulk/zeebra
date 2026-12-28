#!/usr/bin/env python3
"""`tools/external/point_pipeline.py` (#1799): each arm's route to a verified point, its outcome
classes and its stage table.

The pure half runs everywhere: the capability bounds, the root finder, msolve's parametrization
and grobx's lex basis turned into points, the verifiers, and whole attempts against stand-in
executables that print what msolve and grobx print, so every outcome class is reached. The live
half runs the provisioned msolve, grobx driver, FLINT roots driver and `m34_matrix` on rows that
finish in seconds; each is skipped when its binary is absent, and `ZEEBRA_REQUIRE_POINT_DRIVERS=1`
makes an absent binary a failure.
"""
import importlib.util
import json
import os
import random
import re
import shutil
import stat
import sys
import tempfile
import types
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location('point_pipeline', ROOT / 'tools/external/point_pipeline.py')
pp = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pp)

REQUIRE = os.environ.get('ZEEBRA_REQUIRE_POINT_DRIVERS') == '1'
PREFIX = Path(os.environ.get('ZEEBRA_EXT_PREFIX', Path.home() / '.local/opt/zeebra-ext'))


def binary(env, *candidates):
    for c in [os.environ.get(env)] + list(candidates):
        if c and (shutil.which(c) or Path(c).is_file()):
            return shutil.which(c) or c
    return None


MSOLVE = binary('ZEEBRA_MSOLVE', str(PREFIX / 'bin/msolve'), 'msolve')
GROBX = binary('ZEEBRA_GROBX_DRIVER', str(PREFIX / 'bin/grobx-driver'))
ROOTS = binary('ZEEBRA_FLINT_PRIMITIVES', str(PREFIX / 'bin/flint-primitives-driver'))
EXAMPLES = os.environ.get('ZEEBRA_EXAMPLES')  # a release `examples` directory holding m34_matrix
ZEEBRA = binary('ZEEBRA_M34_MATRIX', *([str(Path(EXAMPLES) / 'm34_matrix')] if EXAMPLES else []))


def live(tool, name):
    if tool:
        return lambda f: f
    if REQUIRE:
        raise AssertionError(f'ZEEBRA_REQUIRE_POINT_DRIVERS=1 and {name} is absent')
    return unittest.skip(f'{name} is absent')


def record(p, variables, equations, ident='toy@p'):
    """A `corpus-instance-v1`-shaped record of {exponents: coefficient} equations."""
    return dict(schema='corpus-instance-v1', id=ident, variables=variables, order='grevlex',
                field=dict(characteristic=str(p), extension_degree=1, defining_polynomial=[]),
                equations=[[dict(exponents=list(e), coefficient=[str(c % p)]) for e, c in eq.items()]
                           for eq in equations], generator=dict(path='test'))


def planted(n, p, seed):
    """A planted dense MQ system, m = 2n: random quadratics shifted to vanish at a random root."""
    rng = random.Random(seed)
    root = [rng.randrange(p) for _ in range(n)]
    monomials = [tuple(int(k == i) + int(k == j) for k in range(n)) for i in range(n) for j in range(i, n)]
    monomials += [tuple(int(k == i) for k in range(n)) for i in range(n)]
    equations = []
    for _ in range(2 * n):
        # No zero coefficient: msolve 0.11.0 misreads a `0*x1*x2` term (one is refused, others give [1]).
        eq = {m: c for m in monomials if (c := rng.randrange(p))}
        eq[(0,) * n] = -pp.evaluate_multivariate(eq, root, p) % p
        equations.append(eq)
    return record(p, [f'x{i + 1}' for i in range(n)], equations, f'planted-{n}@{p}'), root


def args(**kw):
    a = dict(catalog=None, bin=None, gamba=None, air=None, workers=1, wall_s=60.0, rss=None, tier='discovery',
             engine='adaptive', msolve='msolve', grobx='grobx-driver', zeebra=None, roots=ROOTS, scratch=None)
    a.update(kw)
    return types.SimpleNamespace(**a)


def stub(directory, name, body):
    """An executable Python script standing in for a comparand."""
    path = Path(directory) / name
    path.write_text(f'#!{sys.executable}\nimport json, sys, time\n{body}\n')
    path.chmod(path.stat().st_mode | stat.S_IEXEC)
    return str(path)


def grobx_stub(directory, basis, extra=''):
    reply = dict(basis=basis, report=' ran number=1 role=call time=0.25\n fglm verdict=change staircase=2 '
                 'find=0.01 change=0.02\n', version='stub', stopped=None)
    return stub(directory, 'grobx-driver', f'{extra}\nprint(json.dumps({reply!r}))')


def msolve_stub(directory, output):
    return stub(directory, 'msolve', f'open(sys.argv[sys.argv.index("-o") + 1], "w").write({output!r})\n'
                'print("overall(elapsed)        0.50 sec\\noverall(elapsed)        0.20 sec", file=sys.stderr)')


# x^2 - 4, y - 2x - 1, z^2 - xy - 3 over GF(31): msolve 0.11.0's parametrization, captured.
TOY = record(31, ['x', 'y', 'z'], [{(2, 0, 0): 1, (0, 0, 0): -4}, {(0, 1, 0): 1, (1, 0, 0): -2, (0, 0, 0): -1},
                                   {(0, 0, 2): 1, (1, 1, 0): -1, (0, 0, 0): -3}])
TOY_PARAMETRIZATION = ("[0, [31, \n3, \n4, \n['x', 'y', 'z'],\n[0, 0, 1],\n[1,\n[[4,\n[24, 0, 9, 0, 1]],\n"
                       "[0,\n[1]],\n[\n[[2,\n[11, 0, 30]]],\n[[2,\n[21, 0, 29]]]\n]]]]]:\n")
# x^2 - 1, y^2 - 1 over GF(31): not in shape position, so msolve adds a variable A.
SQUARES = record(31, ['x', 'y'], [{(2, 0): 1, (0, 0): -1}, {(0, 2): 1, (0, 0): -1}])
SQUARES_PARAMETRIZATION = ("[0, [31, \n3, \n4, \n['x', 'y', 'A'],\n[1,2,1],\n[1,\n[[4,\n[9, 0, 21, 0, 1]],\n"
                           "[0,\n[1]],\n[\n[[3,\n[0, 4, 0, 26]]],\n[[3,\n[0, 14, 0, 18]]]\n]]]]]:\n")


class Capabilities(unittest.TestCase):
    def test_the_bounds_are_the_adapters(self):
        source = (ROOT / 'src/grobner/external/msolve.rs').read_text()
        self.assertIn('pub const MAX_CHARACTERISTIC: u64 = 1 << 62;', source)
        self.assertEqual(pp.MSOLVE_BASIS_BELOW, 1 << 62)
        found = re.search(r'pub const MAX_CHARACTERISTIC_ELIMINANT: u64 = ([0-9_]+);', source)
        self.assertEqual(pp.MSOLVE_PARAMETRIZATION_BELOW, int(found[1].replace('_', '')))

    def test_msolve_runs_a_point_row_only_below_its_parametrization_bound(self):
        table = {(r['field'], r['arm']): r for r in pp.capabilities()}
        for field in ('goldilocks', 'koalabear', 'w59', 'babybear', 'm31'):
            self.assertEqual(table[(field, 'msolve')]['outcome'], 'unsupported-field', field)
            self.assertIsNone(table[(field, 'msolve')]['answer'])
            self.assertEqual(table[(field, 'grobx')]['answer'], 'a reduced lex basis')
        # #2256: below 2^15 msolve 0.12.0's default output is the lex basis, a parametrization above.
        self.assertEqual(table[('gf31', 'msolve')]['answer'], 'a reduced lex basis')
        self.assertEqual(pp.support('msolve', 1073741827)[0], 'a rational parametrization')
        self.assertIn('basis runs', table[('koalabear', 'msolve')]['reason'])
        for field in ('w59', 'goldilocks'):
            self.assertIn('2^62', table[(field, 'msolve')]['reason'])

    def test_an_unsupported_field_is_a_record_not_a_skip(self):
        out = pp.attempt(args(arm='msolve', row='pt-feistel-mimc-r3@w59'))
        self.assertEqual(out['outcome'], 'unsupported-field')
        self.assertIn('2^62', out['reason'])
        self.assertIn('construction', out['stages'])


class Extraction(unittest.TestCase):
    def test_python_roots(self):
        p = 31
        f = [1]
        for r in (3, 7, 7, 30):
            f = pp.trim([(a - r * b) % p for a, b in zip([0] + f, f + [0])])
        f = pp.trim([(a + b) % p for a, b in zip([0, 0] + f, f + [0, 0])])  # times (x^2 + 1), no root mod 31
        self.assertEqual(pp.python_roots(f, p), [3, 7, 30])
        self.assertEqual(pp.python_roots([1, 0, 1], p), [])

    @live(ROOTS, 'flint-primitives-driver')
    def test_flint_roots_agree_with_python_roots(self):
        p, rng = pp.field_constants.W59, random.Random(5)
        f = [1]
        for r in [rng.randrange(p) for _ in range(5)]:
            f = pp.trim([(a - r * b) % p for a, b in zip([0] + f, f + [0])])
        f = pp.trim([(a * 3 + b * 5) % p for a, b in zip([0, 0] + f, f + [0, 0])])
        with tempfile.TemporaryDirectory() as scratch:
            self.assertEqual(pp.flint_roots(f, p, ROOTS, scratch), pp.python_roots(f, p))

    def test_msolve_parametrizations_give_the_points(self):
        # TOY has four points over the closure and two over GF(31): z^2 = 13 has no root there.
        for system, text, count in ((TOY, TOY_PARAMETRIZATION, 2), (SQUARES, SQUARES_PARAMETRIZATION, 4)):
            parsed = pp.parse_parametrization(text)
            self.assertEqual(parsed[0], 'zero')
            self.assertEqual(parsed[6], 4)
            points = list(pp.parametrization_points(parsed, system['variables'], 31, lambda f: pp.python_roots(f, 31)))
            self.assertEqual(len(points), count)
            _, accepts, _ = pp.verifier(system)
            self.assertTrue(all(accepts(x) for x in points), points)
        # #2256: msolve 0.12.0's default output for SQUARES at GF(31), the lex basis and no added variable.
        lex = pp.parse_parametrization("[0, [31, \n2, \n4, \n['x', 'y'],\n[0,1],\n[1*y^2+30,\n1*x^2+30]]]:\n")
        self.assertEqual(lex[:3] + lex[4:], ('lex', ['x', 'y'], [0, 1], 4))
        points = pp.lex_points(pp.parse_lex_basis(lex[3], ['x', 'y'], 31), 2, 31, lambda f: pp.python_roots(f, 31))
        self.assertEqual(sorted(map(tuple, points)), [(1, 1), (1, 30), (30, 1), (30, 30)])
        self.assertEqual(pp.parse_parametrization('[-1]:'), ('none',))
        self.assertEqual(pp.parse_parametrization('[1, 3, -1, []]:'), ('positive-dimensional',))
        with self.assertRaises(ValueError):
            pp.parse_parametrization(TOY_PARAMETRIZATION.rstrip()[:-2])

    def test_lex_points_back_substitute_outside_shape_position(self):
        p, roots = 31, lambda f: pp.python_roots(f, 31)
        basis = pp.parse_lex_basis('[y^2+30,\nx^2+30]:', ['x', 'y'], p)
        self.assertEqual(sorted(map(tuple, pp.lex_points(basis, 2, p, roots))), [(1, 1), (1, 30), (30, 1), (30, 30)])
        # y^2 - 4 and 2x - y: the second level is linear in x, with a leading coefficient to divide by.
        basis = pp.parse_lex_basis('[y^2+27,\n2*x+30*y]:', ['x', 'y'], p)
        self.assertEqual(sorted(map(tuple, pp.lex_points(basis, 2, p, roots))), [(1, 2), (30, 29)])
        self.assertEqual(list(pp.lex_points(pp.parse_lex_basis('[1]:', ['x', 'y'], p), 2, p, roots)), [])
        self.assertEqual(list(pp.lex_points(pp.parse_lex_basis('[y^2+1,\nx+y]:', ['x', 'y'], p), 2, p, roots)), [])
        with self.assertRaises(ValueError):
            list(pp.lex_points(pp.parse_lex_basis('[y^2+30]:', ['x', 'y'], p), 2, p, roots))


class Verifiers(unittest.TestCase):
    def test_the_equation_verifier_accepts_a_frozen_permutation_row_point(self):
        # #2532: point verification for a frozen row is evaluation of the catalog's own equations.
        # The point is the committed one recorded with the slice verifier before it moved out
        # (#2533, `permutation-slice-points.json`, feistel-mimc-slice-r3@w59), in model coordinates.
        catalog = ROOT / 'research/1442-campaign/catalog'
        record = json.loads((catalog / 'feistel-mimc-slice-r3@w59.json').read_text())
        point = [1193016076841983358, 17772803192855824721]
        name, accepts, statement = pp.verifier(record)
        self.assertEqual(name, 'original equations')
        self.assertTrue(accepts(statement(point)))
        self.assertTrue(pp.mutations_rejected(accepts, point, pp.field_constants.W59))

    def test_the_equation_verifier(self):
        system, root = planted(5, 31, 1)
        name, accepts, statement = pp.verifier(system)
        self.assertEqual(name, 'original equations')
        self.assertTrue(accepts(statement(root)))
        self.assertTrue(pp.mutations_rejected(accepts, root, 31))


class Attempts(unittest.TestCase):
    """Whole attempts against stand-ins, one per outcome class."""

    def run_catalog(self, system, **kw):
        with tempfile.TemporaryDirectory() as scratch:
            catalog = Path(scratch) / 'catalog.json'
            catalog.write_text(json.dumps([system]))
            return pp.attempt(args(catalog=str(catalog), row=system['id'], scratch=scratch, roots=None, **kw))

    def test_grobx_verified_point(self):
        with tempfile.TemporaryDirectory() as d:
            out = self.run_catalog(SQUARES, arm='grobx', grobx=grobx_stub(d, '[y^2+30,\nx^2+30]:\n'))
        self.assertEqual(out['outcome'], 'verified-point', out)
        self.assertTrue(out['accepted'] and out['mutations_rejected'])
        self.assertEqual(out['stages']['basis'], 250_000_000)
        self.assertEqual(out['stages']['conversion'], 30_000_000)
        self.assertEqual(out['quotient_dimension'], 2)
        for stage in ('construction', 'solve', 'extraction', 'reconstruction', 'check'):
            self.assertIn(stage, out['stages'])
        self.assertGreaterEqual(out['total_ns'], out['stages']['solve'])

    def test_msolve_verified_point(self):
        with tempfile.TemporaryDirectory() as d:
            out = self.run_catalog(TOY, arm='msolve', msolve=msolve_stub(d, TOY_PARAMETRIZATION))
        self.assertEqual(out['outcome'], 'verified-point', out)
        self.assertEqual(out['stages']['basis'], 500_000_000)
        self.assertEqual(out['stages']['conversion'], 200_000_000)

    def test_no_base_field_point(self):
        with tempfile.TemporaryDirectory() as d:
            out = self.run_catalog(SQUARES, arm='grobx', grobx=grobx_stub(d, '[y^2+1,\nx+y]:\n'))
            self.assertEqual(out['outcome'], 'no-base-field-point', out)
            out = self.run_catalog(TOY, arm='msolve', msolve=msolve_stub(d, '[-1]:\n'))
            self.assertEqual(out['outcome'], 'no-base-field-point', out)

    def test_a_wrong_answer_is_a_rejected_point(self):
        with tempfile.TemporaryDirectory() as d:
            out = self.run_catalog(SQUARES, arm='grobx', grobx=grobx_stub(d, '[y^2+27,\nx+30]:\n'))
        self.assertEqual(out['outcome'], 'rejected-point', out)

    def test_positive_dimensional(self):
        with tempfile.TemporaryDirectory() as d:
            out = self.run_catalog(SQUARES, arm='grobx', grobx=grobx_stub(d, '[y^2+30]:\n'))
            self.assertEqual(out['outcome'], 'positive-dimensional', out)
            out = self.run_catalog(TOY, arm='msolve', msolve=msolve_stub(d, '[1, 3, -1, []]:\n'))
            self.assertEqual(out['outcome'], 'positive-dimensional', out)

    def test_timeout(self):
        with tempfile.TemporaryDirectory() as d:
            out = self.run_catalog(TOY, arm='msolve', wall_s=1.0, msolve=stub(d, 'msolve', 'time.sleep(30)'))
        self.assertEqual(out['outcome'], 'timeout', out)
        self.assertLess(out['stages']['solve'], 10e9)

    def test_memory_stop(self):
        body = 'block = bytearray(400 * 2**20)\nfor i in range(0, len(block), 4096): block[i] = 1\ntime.sleep(30)'
        with tempfile.TemporaryDirectory() as d:
            out = self.run_catalog(TOY, arm='msolve', rss=100 * 2**20, msolve=stub(d, 'msolve', body))
        self.assertEqual(out['outcome'], 'memory-stop', out)

    def test_an_absent_comparand_is_a_failure(self):
        out = self.run_catalog(TOY, arm='msolve', msolve='/nonexistent/msolve')
        self.assertEqual(out['outcome'], 'failure')
        self.assertIn('absent', out['reason'])

    def test_the_stage_table_reads_every_arm(self):
        records = [
            dict(row='r@p', arm='grobx', workers=1, outcome='verified-point', total_ns=2e9, peak_rss_bytes=2**20,
                 stages=dict(construction=1e6, basis=1e9, conversion=5e8, solve=1.6e9, extraction=1e8,
                             reconstruction=1e7, check=1e6)),
            dict(row='r@p', arm='zeebra', workers=8, outcome='verified-point', total_ns=1e9,
                 stages=dict(basis=5e8, conversion=2e8, operators=1e8, sequence=5e7, dependence=2e7, extraction=1e7)),
            dict(row='r@p', arm='msolve', workers=1, outcome='unsupported-field', total_ns=1e6,
                 stages=dict(construction=1e6)),
        ]
        lines = pp.table(records).splitlines()
        self.assertEqual(len(lines), 5)
        self.assertEqual([line.split('|')[2].strip() for line in lines[2:]], ['zeebra', 'msolve', 'grobx'])
        self.assertIn('| 0.100 | 0.050 | 0.020 |', lines[2])
        self.assertIn('unsupported-field', lines[3])

    def test_zeebra_stage_clocks_are_read_as_the_reply_has_them(self):
        reply = dict(grevlex_ns=5, fglm_ns=4, search_ns=3,
                     fglm=dict(operator_construction_ns=2, scalar_sequence_ns=1, dependence_ns=0, quotient_dimension=9))
        self.assertEqual(pp.zeebra_stages(reply), dict(basis=5, conversion=4, extraction=3, operators=2, sequence=1,
                                                      dependence=0, quotient_dimension=9))
        reply['point_stages'] = dict(sequence=7, check=1)
        self.assertEqual(pp.zeebra_stages(reply)['sequence'], 7)


class Live(unittest.TestCase):
    """Small rungs through the real comparands; seconds each."""

    def attempt(self, **kw):
        with tempfile.TemporaryDirectory() as scratch:
            return pp.attempt(args(scratch=scratch, **kw))

    def assert_verified(self, out):
        self.assertEqual(out['outcome'], 'verified-point', out)
        self.assertTrue(out['accepted'])
        self.assertTrue(out['mutations_rejected'])

    @live(GROBX, 'grobx-driver')
    def test_grobx_feistel_mimc_and_poseidon2(self):
        for row in ('pt-feistel-mimc-r3@w59', 'pt-poseidon2-rf2-rp1-s0@goldilocks', 'pt-poseidon2-rf2-rp0-s3@koalabear'):
            self.assert_verified(self.attempt(arm='grobx', row=row, grobx=GROBX))

    @live(MSOLVE, 'msolve')
    def test_msolve_planted_mq_at_gf31(self):
        system, _ = planted(6, 31, 7)
        with tempfile.TemporaryDirectory() as scratch:
            catalog = Path(scratch) / 'catalog.json'
            catalog.write_text(json.dumps([system]))
            out = pp.attempt(args(arm='msolve', row=system['id'], catalog=str(catalog), msolve=MSOLVE,
                                  scratch=scratch))
        self.assert_verified(out)
        self.assertIn('basis', out['stages'])

    @live(MSOLVE, 'msolve')
    def test_msolve_refuses_koalabear_without_running(self):
        out = self.attempt(arm='msolve', row='pt-poseidon2-rf2-rp0-s3@koalabear', msolve=MSOLVE)
        self.assertEqual(out['outcome'], 'unsupported-field')

    @live(ZEEBRA, 'm34_matrix (set ZEEBRA_EXAMPLES)')
    def test_zeebra_on_the_same_rows(self):
        for row in ('pt-feistel-mimc-r3@w59', 'pt-poseidon2-rf2-rp1-s0@goldilocks'):
            out = self.attempt(arm='zeebra', row=row, zeebra=ZEEBRA, workers=2)
            self.assert_verified(out)
            self.assertIn('basis', out['stages'])
            self.assertIn('operators', out['stages'])


if __name__ == '__main__':
    unittest.main()
