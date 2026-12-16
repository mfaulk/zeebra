"""Run with python3 -B test_minors.py /path/to/pivot."""
from collections import Counter
import gzip
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import numpy as np

from affine import additional, affine_span, certified_union, dropped_leads, restrictions
from all_columns import all_columns
from collect import EXTENSIONS, fixtures, parse
from dense import dense
from extension import packed_pivots, products
from joint import coordinates, joint
from joint_triples import combined
from kernel import certify, rank as map_rank, restrictions as map_restrictions
from ks_blocks import resolve
from linear import counts as linear_counts, linear
from minors import classify, determinants, leads, matrix, order, pivots
from multiples import linear_pairs, load, multiples, span
from report import counts
from triples import triples
from upper import POINTS, affine_degree, degree_bounds, screen, verified_y


class Census(unittest.TestCase):
    def test_degree_bounds(self):
        data = {'products': {'2': 8, '3': 30, '4': 17},
                'zeros': [(0, 7, [2, 2]), (1, 5, [2, 1]), (2, 9, [1, 2])]}
        rows = [(False, True, 7), (True, True, 5), (False, False, 9)]
        direct, divisible = degree_bounds(data, rows)
        self.assertEqual(direct, [(2, [0, 0, 0, 0, 0, 8]),
                                  (3, [2, 1, 5, 0, 0, 30]),
                                  (4, [1, 0, 0, 0, 0, 17])])
        self.assertEqual(divisible[:2], direct[:2])
        self.assertEqual(divisible[2], (4, [1, 1, 7, 0, 0, 17]))
        del data['products']['3']
        with self.assertRaisesRegex(ValueError, 'missing product total'):
            list(degree_bounds(data, rows))

    def test_two_group_full_degree_kernel(self):
        # Three columns for the same y cubed map to (1, c). Only
        # the third can lead a relation. A term in the other group
        # has no earlier column with the same output monomial.
        system = [[[1, [1, 1-i%2, i%2]], [i+1, [0, 1-i%2, i%2]]] for i in range(6)]
        zeros = [(i, 1, [1, 3, 0]) for i in (0, 2, 4)] + [(1, 1, [1, 0, 3])]
        data = dict(k=1, n=3, system=system, zeros=zeros, products={'4': 4})
        self.assertEqual([hit for hit, _, _ in screen(binary, data, 2)],
                         [False, False, True, False])

    def test_sparse_pivots_match_dense(self):
        # Include empty columns, dependence across tile boundaries, and
        # a final partial tile. Compare every pivot index, not just rank.
        rng = np.random.default_rng(1987)
        columns = rng.integers(0, 31, (180, 137), dtype=np.uint8)
        columns[rng.random(columns.shape) < 0.94] = 0
        columns[0] = 0
        columns[15] = (columns[1] + columns[2]) % 31
        columns[70] = columns[5]
        sparse = bytearray()
        for column in columns:
            indices = np.flatnonzero(column)
            sparse.append(len(indices))
            for j in indices:
                sparse.extend(struct.pack('<IB', j, column[j]))
        args = [binary, str(columns.shape[1])]
        self.assertEqual(subprocess.check_output([*args, '--sparse31'], input=sparse),
                         subprocess.check_output(args, input=columns.tobytes()))

    def test_affine_height_includes_evaluation_rows(self):
        data = load('ks-m7-n7-k4-r5-s1')
        self.assertEqual(affine_degree(data, evaluation=True), 7)
        with patch('upper.SPARSE_ROWS', 40040):
            self.assertEqual(affine_degree(data), 6)
            self.assertEqual(affine_degree(data, evaluation=True), 5)

    def test_kernel_candidates_in_ascending_order(self):
        # At y degree one, each group has three columns (1, c) with
        # distinct c. Only its last column is dependent. At y0*y1 all
        # six share the same two rows, so the last four are dependent.
        system, zeros = [], []
        for i in range(6):
            y = [1 - i % 2, i % 2]
            system.append([[1, [1, *y]], [i+1, [0, *y]]])
            zeros.extend([(i, 1, [1, *y]), (i, 2, [1, 1, 1])])
        zeros.append((4, 3, [2, 1, 0]))
        data = dict(n=3, k=1, system=system, zeros=zeros, products={'4': 1})
        expected = []
        for i in range(6):
            expected.extend([(i >= 4, i >= 4, 1), (i >= 2, i >= 2, 2)])
        # A further x shift costs one degree beyond this constant span.
        expected.append((False, True, 3))
        for field in ('gf31', 'gf16', 'gf256'):
            data['field'] = field
            for groups in (1, 2):
                self.assertEqual(screen(binary, data, groups), expected)
        system[0].append([1, [0, 0, 1]])
        with self.assertRaisesRegex(ValueError, 'spans kernel'):
            screen(binary, data, 2)

    def test_affine_kernel_couples_different_degrees(self):
        # The first two generators span xy and y. The third has a
        # constant tail that cannot be cancelled at multiplier degree
        # zero. Multiplying by y makes that tail cancellable.
        system = [[[1, [1, 1, 0]], [c, [0, 1, 0]]] for c in (1, 2, 3)]
        system[2].append([1, [0, 0, 0]])
        zeros = [(2, 7, [1, 1, 0]), (2, 9, [1, 2, 0])]
        for field in ('gf31', 'gf16', 'gf256'):
            data = dict(n=3, k=1, field=field, system=system, zeros=zeros, products={'4': 16})
            self.assertEqual(screen(binary, data, 1), [(True, True, 7), (True, True, 9)])
            self.assertEqual(screen(binary, data, 1, affine=True),
                             [(False, False, 7), (True, True, 9)])

    def test_point_constraints_on_kernel_leads(self):
        # The three generators have a constant dependence, but that
        # vector cannot vanish at the origin. Its y multiple can.
        system = [[[1, [1, 1, 0]], [c, [0, 1, 0]]] for c in (1, 2, 3)]
        zeros = [(2, 7, [1, 1, 0]), (2, 9, [1, 2, 0])]
        data = dict(n=3, k=1, system=system, zeros=zeros, products={'4': 16})
        self.assertEqual(screen(binary, data, 1, affine=True),
                         [(True, True, 7), (True, True, 9)])
        self.assertEqual(screen(binary, data, 1, affine=True, point=(0, 0, 0)),
                         [(False, False, 7), (True, True, 9)])
        with self.assertRaisesRegex(ValueError, 'does not solve'):
            screen(binary, data, 1, affine=True, point=(0, 1, 0))
        with self.assertRaisesRegex(ValueError, 'GF'):
            verified_y(dict(data, field='gf16'), (0, 0, 0))

    def test_stored_minrank_points(self):
        for name, point in POINTS.items():
            data = load(name)
            y = verified_y(data, point)
            a, _ = matrix(data, True, True, homogenize=True)
            x = (*point[:data['k']], 1)
            self.assertFalse(np.any((x @ (a @ y)) % 31), name)

    def test_kernel_rejects_opposite_degree_drop(self):
        data = load('ks-m7-n7-k4-r5-s1')
        with patch('upper.span', return_value=({(0, (1,) * 14): 13}, [1])):
            with self.assertRaisesRegex(ValueError, 'overlap'):
                screen(binary, data, 2)

    def test_top_map_rank(self):
        # (x f + y g, x g + y h) vanishes for linear f,g,h only
        # when all three vanish. Repeating the first component instead
        # gives just the three quadratic monomials.
        a = np.array([[[1, 0], [0, 1], [0, 0]],
                      [[0, 0], [1, 0], [0, 1]]])
        self.assertEqual(map_rank(binary, a), (6, 6))
        # The first restriction loses one variable. The second
        # recovers the injective map above.
        padded = np.pad(a, ((0, 0), (0, 0), (1, 0)))
        self.assertEqual(map_restrictions(binary, padded), [4, 6])
        a[1] = a[0]
        self.assertEqual(map_rank(binary, a), (6, 3))

    def test_dense_certificate_against_recorded_totals(self):
        name = '5x5-a'
        data = load(name)
        maps, hits, products = certify(binary, name, data)
        self.assertEqual(maps, [[1260], [1260]])
        self.assertEqual((hits, products), (240, 25120378))
        with patch('kernel.rank', return_value=(6, 5)):
            with self.assertRaisesRegex(ValueError, 'singular'):
                certify(binary, name, data)
        with patch('kernel.classify', return_value=['miss'] * len(data['zeros'])):
            with self.assertRaisesRegex(ValueError, 'witnesses'):
                certify(binary, name, data)
        with self.assertRaisesRegex(ValueError, 'overlap'):
            certify(binary, name, dict(data, products={'14': 1}))

    def test_homogeneous_multiplier_degrees_against_padded_basis(self):
        data = load('5x5-h')
        lm = leads(data['system'])
        for left in (True, False):
            a, y = matrix(data, left, False)
            # An unused variable set to one pads every multiplier to
            # degree two. This eliminates all three degrees at once.
            padded = np.pad(a, ((0, 0), (0, 0), (0, 1)))
            expected = multiples(binary, padded, y, lm, 2)
            got, ranks = span(binary, data, left, 9, affine=False)
            self.assertEqual(sum(ranks), len(expected))
            x = set(range(data['n'])) - set(y)
            pure = {(i, e) for i, e in got if sum(e[v] for v in x) == 1}
            self.assertEqual(pure, expected)
            self.assertTrue(all(sum(e) == bound for (_, e), bound in got.items()))

    def test_dense_affine_rank_increments_from_top_parts(self):
        data = load('5x5-a')
        lm = leads(data['system'])
        for left in (True, False):
            # Keep the augmented column but discard all constant terms
            # in the coefficient matrix. Each degree now stands alone.
            a, y = matrix(data, left, True)
            ranks = [len(multiples(binary, a, y, lm, d)) for d in range(4)]
            self.assertEqual(ranks, [120, 330, 660, 1144])

    def test_dense_census_preserves_baseline(self):
        name = '5x5-h'
        data = load(name)
        _, _, _, drops, rows = dense(binary, name, data)
        self.assertEqual(drops, 0)
        self.assertEqual(sum(row['previous'] for row in rows.values()), 56)
        self.assertEqual(sum(row['zeros'] for row in rows.values()), len(data['zeros']))

    def test_affine_multiples_against_direct_expansion(self):
        # Expand all 2x2 determinants directly, then multiply in all
        # three variables together. The probe separates the two blocks.
        forms = [([1, 0, 1], [0, 0, 1]), ([0, 1, 0], [0, 0, 1]),
                 ([1, 1, 0], [0, 0, 1]), ([1, 0, 0], [1, 1, 1])]
        units = [(0, 1, 0), (0, 0, 1), (0, 0, 0)]
        system = [[[c, [1-j, y, z]] for j, form in enumerate(pair)
                   for c, (_, y, z) in zip(form, units) if c] for pair in forms]
        lm = leads(system)
        expected = {}
        basis = {}
        for degree in range(3):
            for factor in combinations_with_replacement(range(3), degree):
                for subset in combinations(range(4), 3):
                    row = Counter()
                    for j, i in enumerate(subset):
                        u, v = subset[:j] + subset[j+1:]
                        for a, b in product(range(3), repeat=2):
                            c = (forms[u][0][a] * forms[v][1][b]
                                 - forms[u][1][a] * forms[v][0][b])
                            e = tuple(lm[i][w] + units[a][w] + units[b][w]
                                      + factor.count(w) for w in range(3))
                            row[i, e] += (-1)**j * c
                    while True:
                        row = Counter({k: v % 31 for k, v in row.items() if v % 31})
                        if not row:
                            break
                        lead = max(row, key=lambda q: (order(q[1]), q[0]))
                        if lead not in basis:
                            basis[lead] = row
                            expected[lead] = degree + 4
                            break
                        scale = row[lead] * pow(basis[lead][lead], -1, 31)
                        for key, value in basis[lead].items():
                            row[key] -= scale * value
        got, _ = span(binary, dict(n=3, k=1, system=system), True, 6)
        self.assertEqual(got, expected)
        self.assertTrue(any(sum(e) < bound for (_, e), bound in got.items()))

    def histogram_fixture(self, q):
        # Four equations and two y variables per group. The unsplit
        # calculation uses just one homogenizer for all three groups.
        rng = np.random.default_rng(1987)
        system = []
        for i in range(12):
            equation = []
            for u in range(4):
                for v in (i % 3, 3 + i % 3, 6):
                    e = [int(j == u) for j in range(3)] + [int(j == v) for j in range(6)]
                    equation.append([int(rng.integers(1, q)), e])
            system.append(equation)
        return dict(n=9, k=3, system=system)

    def test_affine_histograms_against_unsplit_elimination(self):
        data = self.histogram_fixture(31)
        system = data['system']
        a, y = matrix(data, True, True, homogenize=True)
        expected = pivots(binary, a, y, leads(system))
        total, union, extra = all_columns(binary, data, 3)
        self.assertTrue(extra)
        self.assertGreater(total, len(expected))
        self.assertEqual(union | extra, expected)
        system[0].append([1, [0, 0, 0, 0, 1, 0, 0, 0, 0]])
        with self.assertRaisesRegex(ValueError, 'spans kernel columns'):
            all_columns(binary, data, 3)

    def test_five_column_triples_against_direct_elimination(self):
        # With k=1 every cofactor uses three equations, hence at most
        # three kernel columns. An unsplit run gives the actual joint rank.
        rng = np.random.default_rng(1987)
        system = []
        for i in range(10):
            equation = []
            for x in (1, 0):
                for v in (i % 5, 5):
                    e = [x] + [int(j == v) for j in range(5)]
                    equation.append([int(rng.integers(1, 31)), e])
            system.append(equation)
        data = dict(n=6, k=1, system=system)
        a, y = matrix(data, True, True, homogenize=True)
        lm = leads(system)
        ranks, terms, gap = triples(binary, data, 5)
        expected = set()
        for piece, rank in zip(combinations(range(5), 3), ranks, strict=True):
            indices = [i for i in range(10) if i % 5 in piece]
            local = pivots(binary, a[:, indices], y, [lm[i] for i in indices])
            self.assertEqual(rank, len(local))
            expected.update((indices[i], e) for i, e in local)
        self.assertEqual(terms, expected)
        full = pivots(binary, a, y, lm)
        self.assertTrue(terms <= full)
        self.assertLessEqual(len(full), len(terms) + gap)
        witnessed, extra = combined(binary, data, 5)
        self.assertEqual(witnessed, terms)
        self.assertEqual(witnessed | extra, full)
        self.assertLess(len(terms) + gap, sum(ranks))

    def test_cross_triple_cancellations(self):
        # Keep all four-equation subsets except those using all four
        # groups. Eliminate them together without any histogram split.
        rng = np.random.default_rng(1987)
        system = []
        for i in range(12):
            equation = []
            for u in range(3):
                for v in (i % 4, 4 + i % 4, 8):
                    e = [int(j == u) for j in range(2)] + [int(j == v) for j in range(8)]
                    equation.append([int(rng.integers(1, 31)), e])
            system.append(equation)
        data = dict(n=10, k=2, system=system)
        a, y = matrix(data, True, True, homogenize=True)
        subsets = [s for s in combinations(range(12), 4) if len({i % 4 for i in s}) <= 3]
        expected = pivots(binary, a, y, leads(system), subsets=subsets)
        union, extra = combined(binary, data, 4)
        self.assertEqual(len(extra), 6)
        self.assertEqual(union | extra, expected)

    def test_binary_histograms_against_unsplit_elimination(self):
        # The unsplit reference uses one homogenizer, the packed Python
        # elimination and a determinant expansion independent of histograms.
        for field in ('gf16', 'gf256'):
            table = products(field)
            data = self.histogram_fixture(len(table))
            data['field'] = field
            a, y = matrix(data, True, True, homogenize=True)
            expected = pivots(binary, a, y, leads(data['system'], table=table), table=table)
            total, union, extra = all_columns(binary, data, 3)
            self.assertTrue(extra, field)
            self.assertGreater(total, len(expected), field)
            self.assertEqual(union | extra, expected, field)

    def test_linear_matches_at_and_above_constant_degree(self):
        terms = {(0, (1, 6)), (0, (1, 7))}
        rows = [(0, 11, (1, 6), False), (0, 13, (1, 7), False),
                (0, 17, (2, 6), True), (1, 19, (1, 7), False)]
        result = linear_counts(rows, terms)
        self.assertEqual(result[7]['extra_cost'], 11)
        self.assertEqual(result[8]['added'], 1)
        self.assertEqual(result[8]['extra_cost'], 13)
        self.assertEqual(result[8]['cost'], 30)

    def test_shifted_bases_against_unsplit_elimination(self):
        data = load('ks-m5-n5-k4-r3-s1')
        a, y = matrix(data, True, True, homogenize=True)
        lm = leads(data['system'])
        expected = multiples(binary, a, y, lm, 1)
        total, union, extra = linear(binary, data)
        self.assertGreater(total, len(union))
        self.assertTrue(extra)
        self.assertEqual(union | extra, expected)
        with self.assertRaisesRegex(ValueError, 'GF'):
            linear(binary, dict(data, field='gf16'))

    def test_linear_pairs_include_outside_variables(self):
        # Compare with independent eliminations retaining all three y
        # variables in each pair, including the unused variable.
        system = []
        for i in range(9):
            y = [0, 0, 0]
            y[i % 3] = 1
            system.append([[1, [1, *y]], [i+1, [0, *y]], [i*i % 31 + 1, [0]*4]])
        data = dict(n=4, k=1, system=system, products={'5': 1})
        expected = set()
        rank_sum = 0
        for pair in combinations(range(3), 2):
            indices = [i for i in range(9) if i % 3 in pair]
            sub = dict(data, system=[system[i] for i in indices])
            terms, _ = span(binary, sub, True, 5)
            rank_sum += len(terms)
            expected.update((indices[i], e) for i, e in terms)
        self.assertGreater(rank_sum, len(expected))
        total, witnessed, extra = linear_pairs(binary, data, 3)
        self.assertEqual((total, witnessed), (rank_sum, expected))
        # Expand the two-column minors directly and stack all allowed
        # triples before elimination. Include 1, x and every y multiplier.
        rows = []
        lm = leads(system)
        for triple in combinations(range(9), 3):
            if len({i % 3 for i in triple}) == 3:
                continue
            for factor in range(5):
                row = Counter()
                for j, i in enumerate(triple):
                    u, v = triple[:j] + triple[j+1:]
                    a, b = 1 + u % 3, 1 + v % 3
                    for c, variables in [(v-u, (a, b)), (v*v % 31 + 1, (a,)),
                                         (-(u*u % 31 + 1), (b,))]:
                        e = tuple(lm[i][k] + variables.count(k) + (k == factor)
                                  for k in range(4))
                        row[i, e] += (-1)**j * c
                rows.append(row)
        terms = sorted(set().union(*rows), key=lambda q: (order(q[1]), q[0]), reverse=True)
        stream = bytes(row[t] % 31 for t in terms for row in rows)
        ids = subprocess.check_output([binary, str(len(rows))], input=stream)
        self.assertEqual(witnessed | extra, {terms[int(i)] for i in ids.split()})

    def test_joint_after_local_full_rank(self):
        # All three blocks pivot in the same column and are already full.
        # The second column cancels, the third and fourth expose new leads.
        terms = [(0, (i,)) for i in reversed(range(4))]
        with tempfile.TemporaryDirectory() as tmp:
            blocks = []
            for j, row in enumerate([[2, 4, 0, 1], [3, 6, 1, 2], [1, 2, 0, 0]]):
                path = Path(tmp) / str(j)
                ids = subprocess.check_output([binary, '1', path], input=bytes(row))
                self.assertEqual(ids.split(), [b'0'])
                blocks.append((terms, [0], coordinates(path, 4, [0])))
            expected = (3, {terms[0]}, set(terms[2:]))
            self.assertEqual(joint(binary, blocks), expected)
            with self.assertRaisesRegex(ValueError, 'residual matrix'):
                joint(binary, blocks, residual_budget=5)
            self.assertEqual(joint(binary, blocks, residual_budget=6), expected)
            # Three binary32 entries fit one coordinate at a time.
            self.assertEqual(joint(binary, blocks, image_budget=12), expected)

    def test_affine_dropped_lead(self):
        # For xy+1, xz+1, x(y+z)+1 the signed cofactors are -y, z, y-z.
        # The first and third shifted leads tie at xy². Index 2 wins.
        xy, xz, one = [1, 1, 0], [1, 0, 1], [0, 0, 0]
        data = dict(n=3, k=1, system=[[[1, e] for e in terms] for terms in
                                    ((xy, one), (xz, one), (xy, xz, one))])
        pieces, drops = dropped_leads(binary, data, 1)
        self.assertEqual(pieces, [(0,)])
        self.assertEqual(drops, {2: {(1, 2, 0)}})
        # Only the first two rows qualify. Reject the wrong index and
        # multiples that already meet either full-degree threshold.
        data['zeros'] = [[2, 3, [1, 2, 0]], [2, 4, [2, 2, 0]], [0, 5, [1, 2, 0]],
                         [2, 6, [1, 2, 1]], [2, 7, [4, 2, 0]]]
        self.assertEqual(list(additional(data, drops)), [(3, 3), (4, 4)])
        with self.assertRaises(ValueError):
            dropped_leads(binary, dict(data, field='gf16'), 1)

    def test_joint_rank_from_common_subsets(self):
        # Each pair has one private lead and two from singleton subsets.
        # The last pair needs witnesses from both earlier pairs.
        pieces = [(0, 1), (0, 2), (1, 2)]
        spaces = {(i,): {i} for i in range(3)}
        spaces.update({piece: {*piece, j} for j, piece in enumerate(pieces, 3)})
        for sequence in permutations(pieces):
            self.assertEqual(certified_union(sequence, spaces.__getitem__), (9, set(range(6))))

    def test_shared_lead_without_common_witness(self):
        # Rows (1, 0) and (1, 1) share their first pivot but span two.
        spaces = {(0, 1): {0}, (1, 2): {0}, (1,): set()}
        with self.assertRaisesRegex(ValueError, 'joint elimination'):
            certified_union([(0, 1), (1, 2)], spaces.__getitem__)

    def test_disjoint_leads_need_no_intersection_elimination(self):
        spaces = {(0, 1): {0}, (1, 2): {1}}
        self.assertEqual(certified_union(spaces, spaces.__getitem__), (2, {0, 1}))

    def test_kernel_column_restrictions(self):
        self.assertEqual(restrictions(18, 3, 3, 6), [(0, 1), (0, 2), (1, 2)])
        self.assertEqual(restrictions(16, 2, 6, 5), [(0, 1)])
        with self.assertRaises(ValueError):
            restrictions(4, 2, 2, 5)

    def test_affine_pair_budgets(self):
        # Both eight-row fixtures fit 11,440 cofactors per pair.
        for groups, width in [(3, 3), (4, 4)]:
            self.assertEqual(restrictions(8*groups, groups, width, 6),
                             list(combinations(range(groups), 2)))
        # A pair exceeds the packed binary helper's 1,024-row limit.
        self.assertEqual(restrictions(16, 2, 4, 6, extension=True), [(0,), (1,)])
        # 18,564 rows fit pivot.rs and the determinant arrays fit in RAM,
        # but 18,564 x 78,624 bytes exceeds the temporary file budget.
        with self.assertRaises(ValueError):
            restrictions(18, 1, 11, 5)

    def test_extension_traces_match_dispatch_panel(self):
        here = Path(__file__).parent
        with gzip.open(here.parent / '1850-minrank-dispatch/runs.jsonl.gz') as stream:
            rows = [json.loads(line) for line in stream]
        panel = {f"{r['row']}-{r['field']}": r for r in rows
                 if r['kind'] == 'features' and r['row'].startswith('ks-')
                 and r['field'] in ('gf16', 'gf256')}
        self.assertEqual(set(panel), set(EXTENSIONS))
        for name, row in panel.items():
            self.assertEqual(list(fixtures()).count(name), 1)
            with gzip.open(here / 'traces' / f'{name}.json.gz') as stream:
                data = json.load(stream)
            self.assertEqual(data['field'], row['field'])
            self.assertEqual(data['n'], row['variables_n'])
            self.assertEqual(len(data['system']), row['generators'])
            self.assertEqual(sum(map(len, data['system'])), row['terms'])
            self.assertTrue(data['zeros'])
            self.assertEqual(set(classify(None, name, data)), {'miss'})

    def test_binary_products_and_determinants(self):
        for name, modulus in [('gf16', 0x13), ('gf256', 0x11d)]:
            table = products(name)
            # Independent carryless convolution and polynomial long division.
            for a in range(len(table)):
                for b in range(len(table)):
                    raw = 0
                    for j in range(b.bit_length()):
                        if (b >> j) & 1:
                            raw ^= a << j
                    while raw.bit_length() >= modulus.bit_length():
                        raw ^= modulus << (raw.bit_length() - modulus.bit_length())
                    self.assertEqual(table[a, b], raw)
            # In characteristic two the alternating signs coincide.
            # Equal rows cancel even when their coefficients exceed one.
            matrix = np.array([[[3, 7], [3, 7], [0, 1]],
                               [[8, 2], [8, 2], [0, 0]]])
            rows, powers, values = determinants(matrix, table=table)
            self.assertFalse(values[rows[0, 1]].any())
            self.assertEqual(values[rows[0, 2], powers[0, 1]], 8)
            self.assertEqual(values[rows[0, 2], powers[1, 1]], 2)

    def test_binary_rank_matches_bit_expansion(self):
        for field in ('gf16', 'gf256'):
            table = products(field)
            rng = np.random.default_rng(1987)
            columns = rng.integers(len(table), size=(14, 11), dtype=np.uint8)
            columns[2] = table[9, columns[0]] ^ table[7, columns[1]]
            columns[4] = 0
            basis, expected = {}, []
            for j, column in enumerate(columns):
                before = len(basis)
                for bit in range(len(table).bit_length() - 1):
                    x = int.from_bytes(table[1 << bit, column].tobytes(), 'little')
                    while x and x.bit_length() in basis:
                        x ^= basis[x.bit_length()]
                    if x:
                        basis[x.bit_length()] = x
                if len(basis) > before:
                    expected.append(j)
            self.assertNotIn(2, expected)
            self.assertNotIn(4, expected)
            self.assertEqual(list(packed_pivots(columns, 11, table)), expected)
            ids = subprocess.check_output([binary, '11', '--binary', str(len(table))],
                                          input=table.tobytes() + columns.tobytes())
            self.assertEqual(list(map(int, ids.split())), expected)

    def test_binary_affine_spans(self):
        for name, field in EXTENSIONS.items():
            with gzip.open(Path(__file__).parent / 'traces' / f'{name}.json.gz') as stream:
                data = json.load(stream)
            pieces, drops, rank_sum, rank = affine_span(None, data, 3, field=field)
            self.assertEqual((len(pieces), rank_sum, rank), (3, 2214, 2214))
            k = data['k']
            degrees = Counter((sum(e[:k]), sum(e[k:])) for terms in drops.values() for e in terms)
            self.assertEqual(degrees, {(1, 6): 630})
            self.assertEqual(list(additional(data, drops)), [])

    def test_extension_degree_bound(self):
        # k=2, l=1. Include signatures exactly at both shifted thresholds.
        # 31 is a nonzero polynomial bit pattern in GF(256).
        name = 'ks-m6-n6-k5-r3-s1-gf256'
        data = dict(n=3, k=2, field='gf256', system=[[[31, [1, 0, 1]]]],
                    zeros=[[0, 1, e] for e in ([2, 0, 3], [1, 0, 4], [1, 2, 1])])
        self.assertEqual(classify(None, name, data), ['miss', 'unresolved', 'unresolved'])
        with self.assertRaises(ValueError):
            classify(None, name.removesuffix('-gf256'), data)
        with self.assertRaises(ValueError):
            classify(None, name, dict(data, field='gf31'))
        with self.assertRaises(ValueError):
            classify(None, name, dict(data, system=[[[1, [2, 0, 0]]]]))

    def test_grouped_matches_unsplit(self):
        # Compare all queried signatures, including misses and both orientations.
        name = 'ks-m5-n5-k4-r3-s1'
        with gzip.open(Path(__file__).parent / 'traces' / f'{name}.json.gz') as stream:
            data = json.load(stream)
        data['zeros'] = [z for z in data['zeros'] if sum(z[2][data['k']:]) <= data['k'] + 2]
        baseline = classify(binary, 'unsplit-a', data)
        self.assertIn('hit', baseline)
        self.assertNotIn('unresolved', baseline)
        self.assertEqual(classify(binary, name, data), baseline)

    def test_linear_multipliers(self):
        # Construct the whole map independently, from 2x2 determinants.
        # Four equations, two kernel columns, two variables per column.
        a = np.zeros((2, 4, 4), dtype=np.int32)
        for i in range(4):
            a[:, i, i % 2::2] = [[1, i+1], [i+2, 1]]
        y = range(1, 5)
        lm = [(1, 1, 0, 0, 0), (1, 0, 1, 0, 0)] * 2

        def term(i, p):
            e = list(lm[i])
            for v in p:
                e[y[v]] += 1
            return i, tuple(e)

        terms = [term(i, p) for i in range(4) for p in combinations_with_replacement(range(4), 3)]
        terms.sort(key=lambda x: (order(x[1]), x[0]), reverse=True)
        expected = {}
        for subset in combinations(range(4), 3):
            for multiplier in range(4):
                row = np.zeros(len(terms), dtype=int)
                for j, i in enumerate(subset):
                    u, v = subset[:j] + subset[j+1:]
                    for x, z in product(range(4), repeat=2):
                        c = a[0, u, x]*a[1, v, z] - a[1, u, x]*a[0, v, z]
                        row[terms.index(term(i, (x, z, multiplier)))] += (-1)**j * c
                row %= 31
                for col in range(len(terms)):
                    if not row[col]:
                        continue
                    if col not in expected:
                        expected[col] = row * pow(int(row[col]), -1, 31) % 31
                        break
                    row = (row - row[col] * expected[col]) % 31
        got = resolve(binary, a, lm, y, 2, dict(enumerate(terms)), order)
        self.assertEqual(got, {i: 'hit' if i in expected else 'miss' for i in range(len(terms))})

        with patch('ks_blocks.MAX_LINEAR_ROWS', 1), patch('ks_blocks.SAMPLE_ROWS', 1):
            partial = resolve(binary, a, lm, y, 2, dict(enumerate(terms)), order)
        self.assertLess(len(partial), len(got))
        self.assertIn('hit', partial.values())
        self.assertTrue(partial.items() <= got.items())

    def test_oversized_block_retains_early_queries(self):
        # Three linear forms give three cofactor rows. In the first
        # power the columns at indices 2 and 1 span the column at 0.
        a = np.array([[[1, 0], [1, 1], [1, 2]]], dtype=np.int32)
        lm = [(1, 1, 0)] * 3
        y = range(1, 3)
        targets = {0: (2, (1, 2, 0)), 1: (0, (1, 2, 0)), 2: (2, (1, 1, 1))}
        full = resolve(binary, a, lm, y, 1, targets, order)
        self.assertEqual(full, {0: 'hit', 1: 'miss', 2: 'hit'})
        with patch('ks_blocks.MAX_CONSTANT_ROWS', 2), patch('ks_blocks.SAMPLE_ROWS', 3), \
                patch('ks_blocks.MAX_SAMPLE_COLUMNS', 3), patch('ks_blocks.MAX_RETRY_COLUMNS', 3):
            # The non-query at index 1 must still participate. A later
            # hit and a sampled non-pivot both remain undecided.
            self.assertEqual(resolve(binary, a, lm, y, 1, targets, order), {0: 'hit'})
            self.assertEqual(resolve(None, a, lm, y, 1, {2: targets[2]}, order), {})

            with patch('ks_blocks.MAX_RETRY_COLUMNS', 4):
                self.assertEqual(resolve(binary, a, lm, y, 1, targets, order),
                                 {0: 'hit', 2: 'hit'})

        # A fixed one-row projection could witness only one pivot.
        # Growing to the query prefix (capped at three available rows)
        # recovers both hits without declaring a sampled miss.
        with patch('ks_blocks.MAX_CONSTANT_ROWS', 2), patch('ks_blocks.SAMPLE_ROWS', 1):
            partial = resolve(binary, a, lm, y, 1, targets, order)
            self.assertEqual(partial, {0: 'hit', 2: 'hit'})
            self.assertTrue(partial.items() <= full.items())

    def test_large_linear_block_height(self):
        # Exercise the largest census block with pivots at both ends
        # and a dependent column between them.
        height = 30576
        columns = np.zeros((4, height), dtype=np.uint8)
        columns[0, [0, -1]] = [30, 12]
        columns[1, [0, -1]] = [29, 24]
        columns[2, -1] = 1
        columns[3, height // 2] = 7
        answer = subprocess.check_output([binary, str(height)], input=columns.tobytes())
        self.assertEqual(answer.split(), [b'0', b'2', b'3'])

    def test_wide_rank_profile_with_dependent_columns(self):
        # Independent columns form a triangular matrix with non-unit
        # diagonal. Interleave dense dependent columns to exercise the
        # wide accumulator while the pivot rows use one byte per entry.
        n = 321
        rng = np.random.default_rng(1987)
        independent = np.triu(rng.integers(31, size=(n, n), dtype=np.int32))
        np.fill_diagonal(independent, 30)
        weights = np.tril(rng.integers(31, size=(n, n), dtype=np.int32))
        dependent = (weights @ independent) % 31
        columns = np.stack((independent, dependent), axis=1).astype(np.uint8)
        answer = subprocess.check_output([binary, str(n)], input=columns.tobytes())
        self.assertEqual(list(map(int, answer.split())), list(range(0, 2*n, 2)))

    def test_rank_profile(self):
        # Cancellation of two equal leads exposes the third column.
        columns = bytes([2, 3, 4, 6, 5, 7, 0, 0])
        answer = subprocess.check_output([binary, '2'], input=columns)
        self.assertEqual(answer.split(), [b'0', b'2'])

    def test_minors_by_evaluation(self):
        a = np.random.default_rng(1987).integers(31, size=(3, 5, 2), dtype=np.int32)
        rows, powers, values = determinants(a)
        for point in product(range(4), repeat=2):
            b = a @ point
            as_values = [np.prod([point[i] for i in p]) for p in powers]
            for s, i in rows.items():
                expected = 0
                for perm in permutations(s):
                    parity = sum(u > v for j, u in enumerate(perm) for v in perm[j+1:])
                    expected += (-1)**parity * np.prod([b[j, u] for j, u in enumerate(perm)])
                self.assertEqual(values[i] @ as_values % 31, expected % 31)

    def test_affine_column(self):
        # xy+1 and xz have no derivative-only relation (the residual is z).
        # Adding xy+y gives a genuine augmented relation with leading term y² on the second coordinate.
        data = dict(n=3, k=1, system=[
            [[1, [1, 1, 0]], [1, [0, 0, 0]]],
            [[1, [1, 0, 1]]],
            [[1, [1, 1, 0]], [1, [0, 1, 0]]],
        ], zeros=[[1, 1, [1, 1, 1]], [1, 2, [1, 2, 1]], [1, 3, [2, 2, 1]]])
        self.assertEqual(matrix(data, True, True)[0][-1].tolist(), [[0, 0], [0, 0], [1, 0]])
        self.assertEqual(classify(binary, 'toy-a', data), ['miss', 'hit', 'hit'])

    def test_reconciliation_and_denominator(self):
        lines = ['input 2 1', 'p 2 11', 'z 0 4 [1, 1]']
        with self.assertRaises(ValueError):
            parse(lines + ['end 1 1 4 14'])
        data = parse(lines + ['end 1 1 4 15'])
        self.assertEqual(list(counts(data, ['hit'])), [(2, [1, 1, 4, 0, 0, 15])])


if __name__ == '__main__':
    binary = sys.argv.pop()
    unittest.main()
