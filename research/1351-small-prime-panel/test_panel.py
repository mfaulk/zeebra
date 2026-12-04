#!/usr/bin/env python3
"""#1351: the small-prime panel's declaration, its honest rows, its answer digests and its scores."""
import importlib.machinery
import importlib.util
import json
import os
import stat
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import panel  # noqa: E402

ROWS = panel.rows()
DIGESTS = json.loads((HERE / 'catalog-digests.json').read_text())['records']
P = 32003
# Katsura-3 at GF(32003), the shape every engine's answer is checked in below.
K3 = dict(field=dict(characteristic=str(P), extension_degree=1, defining_polynomial=[]),
          variables=['x1', 'x2', 'x3'], order='grevlex')
# msolve 0.11.0 `-c 0 -l 2` on Katsura-3 at GF(32003): its rational parametrization.
MSOLVE_PARAM = '''[0, [32003, \n3, \n4, \n['x1', 'x2', 'x3'],\n[0, 0, 1],\n[1,\n[[4,\n[0, 381, 381, 16763, 1]],
[0,\n[1]],\n[\n[[3,\n[32002, 4573, 18310, 31943]]],\n[[3,\n[0, 13716, 22848, 30]]]\n]]]]]:\n'''
ZEEBRA_ELIMINANT = '''#Univariate eliminant data\n#---\n#field characteristic: 32003\n#variable:             x3
#degree:               4\n#---\n[1*x3^4+16763*x3^3+381*x3^2+381*x3^1]:\n'''
SINGULAR_ELIMINANT = 'ZB-SOLVE-US 812\nBEGIN\nx3^4-15240*x3^3+381*x3^2+381*x3\nEND\n'
ZEEBRA_POINTS = '''#Solutions over the base field\n#---\n#field characteristic: 32003
#variable order:       x1, x2, x3\n#number of solutions:  2\n#---\n[[1, 0, 0],\n[10668, 0, 10668]]:\n'''
SINGULAR_POINTS = 'ZB-SOLVE-US 1500\nBEGIN\n2\n10668,0,10668\n1,0,0\nEND\n'
ZEEBRA_BASIS = '''#Reduced Groebner basis data\n#---\n#field characteristic: 32003\n#---
[1*x1^1+2*x2^1+2*x3^1+32002,\n1*x2^1*x3^1+19203*x3^2+22402*x2^1+25602*x3^1,
1*x2^2+6400*x3^2+12801*x2^1+19202*x3^1,\n1*x3^3+26364*x3^2+13868*x2^1+19659*x3^1]:\n'''
SINGULAR_BASIS = '''ZB-SOLVE-US 300\nBEGIN\n4\nx3^3-5639*x3^2+13868*x2-12344*x3\nx2^2+6400*x3^2+12801*x2-12801*x3
x2*x3-12800*x3^2-9601*x2-6401*x3\nx1+2*x2+2*x3-1\nEND\n'''


UNTOUCHED = {'gf1073741827', 'gf40009'}


def field(rid):
    return rid.split('@')[1]


class Declaration(unittest.TestCase):
    # The four fields of the issue and #1588's fresh 16-bit prime: three of them 16-bit.
    def test_the_fields_are_the_issues(self):
        self.assertEqual({k: int(v['characteristic']) for k, v in panel.DECLARED['fields'].items()},
                         {'gf32003': 32003, 'gf40009': 40009, 'gf65521': 65521, 'gf1073741827': 2**30 + 3,
                          'm31': 2**31 - 1})
        for name, spec in panel.DECLARED['fields'].items():
            self.assertEqual(spec['width'], 16 if int(spec['characteristic']) < 2**16 else 31, name)

    # Twelve rows at each field, every family at every field.
    def test_every_family_is_at_every_field(self):
        self.assertEqual(len(ROWS), 60)
        for name in panel.DECLARED['fields']:
            self.assertEqual(sum(field(r['id']) == name for r in ROWS), 12, name)

    # S5-field: every row at 2^30 + 3 and at 40009 is untouched and every other row is development.
    def test_the_split_is_by_field(self):
        for r in ROWS:
            self.assertEqual(r['split'], 'untouched' if field(r['id']) in UNTOUCHED else 'development', r['id'])

    # Each width has an untouched field (#1588), and the 16-bit one is in the small lane, as GF(32003) is.
    def test_each_width_has_untouched_support(self):
        for bits in (16, 31):
            splits = {r['split'] for r in ROWS if panel.width(field(r['id'])) == bits}
            self.assertEqual(splits, {'development', 'untouched'}, bits)
        self.assertLessEqual(panel.prime('gf40009'), 46_337)

    # No other panel or record in the repository holds a row at an untouched field.
    def test_untouched_fields_have_no_row_elsewhere(self):
        for path in ROOT.glob('research/*/catalog-digests.json'):
            if path.parent != HERE:
                ids = json.loads(path.read_text())['records']
                self.assertFalse([i for i in ids if i.rsplit('@', 1)[-1] in UNTOUCHED], path)

    # The committed split file is the rule, and covers every catalog record.
    def test_the_split_file_is_the_rule(self):
        committed = json.loads((HERE / 'split-s5-field.json').read_text())
        self.assertEqual(committed, panel.split_record())
        self.assertEqual({a['id'] for a in committed['assignments']}, set(DIGESTS))

    # package G's GF(65521) column is four declared development rows with G's input digests.
    def test_gs_column_is_declared(self):
        g = json.loads((ROOT / 'research/1566-m38-g/gf65521-digests.json').read_text())
        splits = {r['id']: r['split'] for r in ROWS}
        for rid, entry in g.items():
            self.assertEqual(splits[rid], 'development', rid)
            self.assertEqual(DIGESTS[rid], entry['normalized_input_digest'], rid)

    # A row M37 also holds is the same input.
    def test_shared_rows_have_m37s_digests(self):
        m37 = json.loads((ROOT / 'research/1424-m37-panel/catalog-digests.json').read_text())['records']
        shared = set(DIGESTS) & set(m37)
        self.assertEqual(len(shared), 8)
        self.assertEqual({k: DIGESTS[k] for k in shared}, {k: m37[k] for k in shared})

    # No untouched input digest appears in any other panel's digest file.
    def test_untouched_inputs_are_unexposed(self):
        untouched = {DIGESTS[r['id']] for r in ROWS if r['split'] == 'untouched'}
        for path in ROOT.glob('research/*/catalog-digests.json'):
            if path.parent != HERE:
                self.assertFalse(untouched & set(json.loads(path.read_text())['records'].values()), path)

    # Every catalog record has its five input files digested, and no other id does.
    def test_the_input_digests_cover_the_catalog(self):
        inputs = json.loads((HERE / 'input-digests.json').read_text())
        self.assertEqual(set(inputs), set(DIGESTS))
        self.assertTrue(all(set(v) == {'record.json', 'in.ms', 't1.sing', 't2.sing', 't3.sing'}
                            for v in inputs.values()))

    # The development counts cover every panel row, and the declared rung rule holds on them.
    def test_counts_support_the_rungs(self):
        counts = json.loads((HERE / 'counts.json').read_text())
        for family in panel.DECLARED['families']:
            for row in family['rows']:
                self.assertIn(row, counts)
        self.assertEqual(counts['cyclic-8']['krull_dimension'], 1)
        self.assertEqual(counts['katsura-12']['quotient_dimension'], 2048)
        self.assertEqual(counts['eco-13']['quotient_dimension'], 2048)
        self.assertGreater(counts['eco-14']['quotient_dimension'], 2048)
        self.assertEqual(panel.DECLARED['positive_dimensional'],
                         sorted(r for r, c in counts.items() if c['krull_dimension'] and c['krull_dimension'] > 0))


class HonestRows(unittest.TestCase):
    # msolve's eliminant stops at its sparse-FGLM bound: refused at 2^31 - 1, run at 2^30 + 3.
    def test_msolve_eliminant_bound(self):
        self.assertIsNotNone(panel.refusal('msolve-exact', 'T2', 'katsura-12@m31'))
        self.assertIsNone(panel.refusal('msolve-exact', 'T2', 'katsura-12@gf1073741827'))
        self.assertIsNone(panel.refusal('msolve-prob-44', 'T1', 'katsura-12@m31'))

    # #1593: where libc's rand() is the Park-Miller generator, `-l 42` at 2^31 - 1 draws proportional
    # combinations and returns a smaller ideal's basis. Refused there, and only there.
    def test_msolve_l42_at_mersenne31_is_refused_under_a_lehmer_rand(self):
        with mock.patch.object(panel, 'libc_rand_is_lehmer', return_value=True):
            self.assertIn('#1593', panel.refusal('msolve-prob-42', 'T1', 'katsura-12@m31'))
            self.assertIsNone(panel.refusal('msolve-prob-42', 'T1', 'katsura-12@gf1073741827'))
            self.assertIsNone(panel.refusal('msolve-prob-44', 'T1', 'katsura-12@m31'))
            self.assertIsNone(panel.refusal('msolve-exact', 'T1', 'katsura-12@m31'))
        with mock.patch.object(panel, 'libc_rand_is_lehmer', return_value=False):
            self.assertIsNone(panel.refusal('msolve-prob-42', 'T1', 'katsura-12@m31'))

    def test_the_lehmer_probe_reads_the_recurrence(self):
        def generator(step):
            state = [12345]

            def draw():
                state[0] = step(state[0])
                return state[0]
            return draw
        self.assertTrue(panel.libc_rand_is_lehmer(generator(lambda r: 16807 * r % (2**31 - 1))))
        self.assertFalse(panel.libc_rand_is_lehmer(generator(lambda r: (1103515245 * r + 12345) % 2**31)))

    # msolve gives no point list, and Zeebra's probabilistic route has no route to every point.
    def test_no_points_route(self):
        for arm in ('msolve-exact', 'msolve-prob-42', 'msolve-prob-44', 'zeebra-prob'):
            self.assertIsNotNone(panel.refusal(arm, 'T3', 'katsura-11@gf32003'), arm)

    # Singular's factorize stops above 2^29, so its point route runs at the 16-bit fields only.
    def test_singular_points_bound(self):
        self.assertIsNone(panel.refusal('singular', 'T3', 'noon-9@gf65521'))
        self.assertIsNone(panel.refusal('singular', 'T3', 'noon-9@gf40009'))
        for f in ('gf1073741827', 'm31'):
            self.assertIsNotNone(panel.refusal('singular', 'T3', f'noon-9@{f}'))
        self.assertIsNone(panel.refusal('singular', 'T1', 'noon-9@m31'))

    # A positive-dimensional row is a basis row only, for every arm.
    def test_positive_dimensional_rows(self):
        for arm in panel.ARMS:
            for task in ('T2', 'T3'):
                self.assertIsNotNone(panel.refusal(arm, task, 'cyclic-8@gf32003'), arm)
        self.assertIsNone(panel.refusal('singular', 'T1', 'cyclic-8@gf32003'))


class Scores(unittest.TestCase):
    # A score never pairs an exact arm with a probabilistic one, and Singular is scored at one worker.
    def test_exact_is_never_scored_against_probabilistic(self):
        for cell in panel.DECLARED['scores']['cells']:
            zeebra = panel.ARMS[cell['zeebra']]['guarantee']
            theirs = {panel.ARMS[a]['guarantee'] for a in panel.DECLARED['scores']['comparands'][cell['comparand']]}
            self.assertEqual(zeebra == 'exact', cell['class'] == 'exact', cell)
            self.assertEqual(theirs == {'exact'}, cell['class'] == 'exact', cell)
            if cell['comparand'] == 'singular':
                self.assertEqual(cell['workers'], [1])
            self.assertTrue(set(cell['workers']) <= set(panel.ARMS[cell['zeebra']]['workers']))

    # Every task has an exact score against each comparand that offers it.
    def test_every_task_is_scored(self):
        have = {(c['task'], c['comparand']) for c in panel.DECLARED['scores']['cells']}
        self.assertEqual(have, {('T1', 'msolve'), ('T1', 'singular'), ('T1', 'msolve-prob'), ('T2', 'msolve'),
                                ('T2', 'singular'), ('T2', 'msolve-prob'), ('T3', 'singular')})

    def attempt(self, inst, task, arm, workers, wall, digest='d'):
        return dict(instance=inst, task=task, arm=arm, workers=workers, status='ok', ns=wall,
                    process_wall_ns=wall, digest=digest, contaminated=False)

    # The geometric mean over rows both answered; disagreements, floors and one-sided rows are counted.
    def test_the_score_arithmetic(self):
        s = 10**9
        records = [
            self.attempt('gf32003/katsura-11', 'T1', 'zeebra-f4', 1, 2 * s),
            self.attempt('gf32003/katsura-11', 'T1', 'msolve-exact', 1, 1 * s),
            self.attempt('gf32003/katsura-12', 'T1', 'zeebra-f4', 1, 1 * s),
            self.attempt('gf32003/katsura-12', 'T1', 'msolve-exact', 1, 2 * s),
            self.attempt('gf32003/eco-12', 'T1', 'zeebra-f4', 1, 1 * s),
            self.attempt('gf32003/eco-12', 'T1', 'msolve-exact', 1, 1 * s, digest='other'),
            self.attempt('gf32003/eco-13', 'T1', 'zeebra-f4', 1, 1 * s),
            self.attempt('gf32003/noon-8', 'T1', 'zeebra-f4', 1, 10**6),
            self.attempt('gf32003/noon-8', 'T1', 'msolve-exact', 1, 10**6),
        ]
        cell = next(c for c in panel.scores(records) if c['task'] == 'T1' and c['zeebra'] == 'zeebra-f4'
                    and c['comparand'] == 'msolve' and c['workers'] == 1 and c['split'] == 'development'
                    and c['width'] == 16)
        self.assertEqual(cell['rows'], 2)
        self.assertEqual(cell['wins'], 1)
        self.assertAlmostEqual(cell['geomean'], 1.0)
        self.assertEqual(cell['answers disagree'], 1)
        self.assertEqual(cell['Zeebra only'], 1)
        self.assertEqual(cell['below floor'], 1)

    # The probabilistic comparand is the faster of msolve's two probabilistic arms on each row.
    def test_msolve_probabilistic_is_its_faster_arm(self):
        s = 10**9
        records = [self.attempt('gf32003/katsura-11', 'T1', 'zeebra-prob', 1, 2 * s),
                   self.attempt('gf32003/katsura-11', 'T1', 'msolve-prob-42', 1, 4 * s),
                   self.attempt('gf32003/katsura-11', 'T1', 'msolve-prob-44', 1, 1 * s)]
        cell = next(c for c in panel.scores(records) if c['comparand'] == 'msolve-prob' and c['workers'] == 1
                    and c['split'] == 'development' and c['width'] == 16 and c['task'] == 'T1')
        self.assertAlmostEqual(cell['geomean'], 2.0)

    # A verdict needs the untouched rows: development alone never reads as ahead or behind.
    def test_the_reading_rule(self):
        def c(split, g):
            return dict(task='T1', guarantee='exact', zeebra='zeebra-f4', comparand='msolve', workers=1,
                        split=split, width=31, geomean=g)
        key = ('T1', 'exact', 'zeebra-f4', 'msolve', 1)
        self.assertEqual(panel.verdict([c('development', 0.5)])[key], 'development only')
        self.assertEqual(panel.verdict([c('development', 0.5), c('untouched', 0.8)])[key], 'ahead')
        self.assertEqual(panel.verdict([c('development', 1.5), c('untouched', 1.2)])[key], 'behind')
        self.assertEqual(panel.verdict([c('development', 0.5), c('untouched', 1.2)])[key], 'mixed')

    # A claim about one width reads that width's rows alone, and needs its untouched ratio (#1588).
    def test_the_reading_rule_per_width(self):
        def c(split, bits, g):
            return dict(task='T3', guarantee='exact', zeebra='zeebra-f4', comparand='singular', workers=1,
                        split=split, width=bits, geomean=g)
        key = ('T3', 'exact', 'zeebra-f4', 'singular', 1)
        cells = [c('development', 16, 0.5), c('untouched', 16, 0.8), c('development', 31, 1.5),
                 c('untouched', 31, 1.2)]
        self.assertEqual(panel.verdict(cells)[key], 'mixed')
        self.assertEqual(panel.verdict(cells, per_width=True), {key + (16,): 'ahead', key + (31,): 'behind'})
        self.assertEqual(panel.verdict(cells[:3], per_width=True)[key + (31,)], 'development only')


class Answers(unittest.TestCase):
    # The three engines' eliminants of Katsura-3 digest alike: msolve's parametrization, Zeebra's
    # polynomial and Singular's symmetric residues.
    def test_eliminants_agree(self):
        m = panel.text_answer('T2', MSOLVE_PARAM, K3)
        z = panel.text_answer('T2', ZEEBRA_ELIMINANT, K3)
        s, note = panel.singular_answer('T2', SINGULAR_ELIMINANT, K3)
        self.assertIsNone(note)
        self.assertIsNotNone(m)
        self.assertEqual(m, z)
        self.assertEqual(m, s)

    # A parametrization in another variable order or another separating form is no answer.
    def test_msolve_answering_another_question_is_refused(self):
        self.assertIsNone(panel.text_answer('T2', MSOLVE_PARAM.replace("['x1', 'x2', 'x3']", "['x2', 'x1', 'x3']"), K3))
        self.assertIsNone(panel.text_answer('T2', MSOLVE_PARAM.replace('[0, 0, 1]', '[1, 0, 1]'), K3))

    # Points digest alike whatever their order and residue representation.
    def test_points_agree(self):
        z = panel.text_answer('T3', ZEEBRA_POINTS, K3)
        s, _ = panel.singular_answer('T3', SINGULAR_POINTS, K3)
        self.assertEqual(z, s)
        self.assertEqual(panel.points_digest([[1, 0, 0], [-21335, 0, 10668]], K3), z)
        self.assertNotEqual(panel.points_digest([[1, 0, 0]], K3), z)

    # Zeebra's basis in msolve's layout and Singular's printed basis digest alike.
    def test_bases_agree(self):
        z = panel.text_answer('T1', ZEEBRA_BASIS, K3)
        s, _ = panel.singular_answer('T1', SINGULAR_BASIS, K3)
        self.assertEqual(z, s)

    # Singular exits 0 after an error: an error line, or no END marker, is no answer.
    def test_singular_completion_needs_its_marker(self):
        self.assertIsNone(panel.singular_answer('T1', SINGULAR_BASIS.replace('END\n', ''), K3)[0])
        self.assertIsNone(panel.singular_answer('T1', '   ? error occurred\n' + SINGULAR_BASIS, K3)[0])
        self.assertEqual(panel.singular_answer('T2', 'ZB-POSITIVE-DIMENSIONAL\nEND\n', K3),
                         (None, 'positive-dimensional'))

    # Each arm's own clock.
    def test_engine_clocks(self):
        self.assertEqual(panel.engine_clock('zeebra-f4', 'T2', '', '[zeebra] basis: 1.5 ms\n[zeebra] total: 2.5 ms'),
                         2_500_000)
        self.assertEqual(panel.engine_clock('zeebra-f4', 'T3', '', '[zeebra] solve: 4.000 ms\n[zeebra] total: 4.000 ms'),
                         4_000_000)
        log = 'overall(elapsed)        0.25 sec\nmsolve overall time           0.75 sec (elapsed) /  0.70 sec (cpu)'
        self.assertEqual(panel.engine_clock('msolve-exact', 'T1', '', log), 250_000_000)
        self.assertEqual(panel.engine_clock('msolve-exact', 'T2', '', log), 750_000_000)
        self.assertEqual(panel.engine_clock('singular', 'T3', SINGULAR_POINTS, ''), 1_500_000)


class Inputs(unittest.TestCase):
    # Each task's Singular script declares the field, the order and its markers.
    def test_singular_scripts(self):
        record = dict(K3, equations=[[{'exponents': [1, 0, 0], 'coefficient': ['1']},
                                      {'exponents': [0, 0, 0], 'coefficient': ['32002']}]])
        for task in panel.TASKS:
            script = panel.singular_script(record, task)
            self.assertIn('ring r = 32003,(x1,x2,x3),dp;', script)
            self.assertIn('ZB-SOLVE-US', script)
            self.assertIn('print("END"); quit;', script)
            self.assertEqual('fglm(r, g)' in script, task != 'T1')
            self.assertEqual('factorize' in script, task == 'T3')


class Manifest(unittest.TestCase):
    # A manifest per task runs each arm only on the rows it can answer, and bench-job accepts it.
    def test_manifests_validate(self):
        loader = importlib.machinery.SourceFileLoader('bench_job', str(ROOT / 'tools' / 'bench-job'))
        spec = importlib.util.spec_from_loader('bench_job', loader)
        bench_job = importlib.util.module_from_spec(spec)
        loader.exec_module(bench_job)
        with tempfile.TemporaryDirectory() as tmp:
            binaries = {}
            for name in ('zeebra', 'msolve', 'Singular'):
                path = Path(tmp, name)
                path.write_text(f'#!/bin/sh\necho {name}\n')
                path.chmod(path.stat().st_mode | stat.S_IEXEC)
                binaries[name] = str(path)
            for r in ROWS:
                d = Path(tmp, 'inputs', field(r['id']), r['id'].split('@')[0])
                d.mkdir(parents=True)
                for f in ('record.json', 'in.ms', 't1.sing', 't2.sing', 't3.sing'):
                    (d / f).write_text(r['id'] + f)
            args = type('A', (), dict(inputs=str(Path(tmp, 'inputs')), cli=binaries['zeebra'], cli_commit='abcdef1',
                                      msolve=binaries['msolve'], singular=binaries['Singular'], agent='test',
                                      repetitions=3))
            # #1593: a host whose rand() is the Park-Miller generator runs `-l 42` on no row at 2^31 - 1.
            with mock.patch.object(panel, 'libc_rand_is_lehmer', return_value=True):
                lehmer = {a['name']: a for a in panel.manifest('T1', args)['arms']}
            self.assertEqual(len(lehmer['msolve-prob-42']['instances']), 48)
            self.assertFalse([i for i in lehmer['msolve-prob-42']['instances'] if i.startswith('m31/')])
            self.assertEqual(len(lehmer['msolve-prob-44']['instances']), 60)
            # The declared manifests are the bench host's, whose rand() is not that generator.
            patch = mock.patch.object(panel, 'libc_rand_is_lehmer', return_value=False)
            patch.start()
            self.addCleanup(patch.stop)
            for task in panel.TASKS:
                m = panel.manifest(task, args)
                m['mode'] = 'dev'
                bench_job.validate(m)
                arms = {a['name']: a for a in m['arms']}
                if task == 'T3':
                    self.assertEqual(set(arms), {'zeebra-f4', 'zeebra-adaptive', 'singular'})
                    # The 11 zero-dimensional rows at the three 16-bit fields, 11 of them untouched.
                    self.assertEqual(len(arms['singular']['instances']), 33)
                    self.assertEqual(sum(i.startswith('gf40009/') for i in arms['singular']['instances']), 11)
                if task == 'T2':
                    self.assertFalse([i for i in arms['msolve-exact']['instances'] if i.startswith('m31/')])
                    self.assertEqual(len(arms['msolve-exact']['instances']), 44)
                if task == 'T1':
                    self.assertEqual(len(arms), 7)
                    self.assertTrue(all(len(a['instances']) == 60 for a in arms.values()))


if __name__ == '__main__':
    os.environ.setdefault('PYTHONHASHSEED', '0')
    unittest.main()
