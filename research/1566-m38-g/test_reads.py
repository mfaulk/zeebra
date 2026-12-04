#!/usr/bin/env python3
"""Tests for `reads.py`: rows, manifests and reply parsing on synthetic inputs (#1566)."""
import argparse
import contextlib
import gzip
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import reads  # noqa: E402

RECORD = {'variables': ['x', 'y'], 'field': {'characteristic': '65521', 'extension_degree': 1,
                                                 'defining_polynomial': []}, 'order': 'grevlex'}


class Rows(unittest.TestCase):
    def test_the_threads_rows_are_those_where_sixteen_did_not_pay(self):
        rows = reads.threads_rows()
        self.assertEqual(len(rows), 17)
        self.assertEqual(sum(r.startswith('m31/') for r in rows), 11)
        # 16 threads paid on both arms here (#1549 §2): 0.79 and 0.51 of one thread.
        self.assertNotIn('w59/katsura-12', rows)
        self.assertIn('w59/eco-13', rows)  # exact_reduction 1.03


class Replies(unittest.TestCase):
    def test_msolve_and_cli_text_digest_like_the_same_basis_from_grobx(self):
        msolve = b'#Reduced Groebner basis data\n#---\n#field characteristic: 65521\n[x^2+65520,\ny-x]:\n'
        grobx = json.dumps({'solve_ns': 5, 'basis_reduced_v1': reads.text_basis_digest('[y-x,\nx^2-1]:', RECORD),
                            'guarantee': reads.UNSTATED}).encode()
        _, a, _ = reads.parse_reply('msolve-exact', msolve, RECORD)
        _, b, _ = reads.parse_reply('zeebra-cli', msolve, RECORD)
        ns, c, extra = reads.parse_reply('grobx-0202', grobx, RECORD)
        self.assertEqual(a, b)
        self.assertEqual(a, c)
        self.assertEqual(ns, 5)
        self.assertEqual(extra['reply_guarantee'], reads.UNSTATED)
        self.assertIsNone(reads.parse_reply('msolve-exact', b'killed', RECORD)[1])
        full = json.dumps({'solve_ns': 5, 'basis': '[x^2-1,\ny-x]:\n'}).encode()
        self.assertEqual(reads.parse_reply('grobx-0202', full, RECORD)[1], a)

    def test_the_text_arms_clocks_are_read_from_standard_error(self):
        zeebra = b'[zeebra] basis: 572.216 ms\n[zeebra] total: 572.216 ms\n'
        msolve = b'overall(elapsed)        5.20 sec\noverall(cpu)            5.19 sec\n'
        self.assertEqual(reads.parse_reply('zeebra-cli', b'', RECORD, zeebra)[0], 572216000)
        self.assertEqual(reads.parse_reply('msolve-prob-44', b'', RECORD, msolve)[0], 5200000000)
        self.assertIsNone(reads.parse_reply('msolve-exact', b'', RECORD, b'')[0])

    def test_the_probabilistic_arms_carry_their_bound(self):
        zeebra = json.dumps({'status': 'complete', 'call_ns': 7, 'basis_sha256': 'd',
                             'failure_bound': '2.3283064365386963e-10'}).encode()
        ns, digest, extra = reads.parse_reply('zeebra-prob', zeebra, RECORD)
        self.assertEqual((ns, digest), (7, 'd'))
        self.assertEqual(extra['failure_bound'], 2.0 ** -32)
        self.assertEqual(reads.GUARANTEE['grobx-0202-checker'], reads.GUARANTEE['zeebra-prob'])
        self.assertEqual(reads.GUARANTEE['grobx-0202-checker'], reads.STATED)


class Ratios(unittest.TestCase):
    # A ratio is a ratio of medians over clean, complete attempts; a stopped attempt gives none.
    def test_a_ratio_is_of_medians_and_skips_stopped_attempts(self):
        rec = lambda arm, ns, **kw: dict(instance='m31/x', arm=arm, ns=ns, status='ok',  # noqa: E731
                                         contaminated=False, digest='d', **kw)
        rows = [rec('a', 2e9), rec('a', 4e9), rec('b', 6e9), rec('b', 1e9, stopped=True),
                dict(rec('c', 1e9), digest=None)]
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp, 'r.jsonl.gz')
            path.write_bytes(gzip.compress(''.join(json.dumps(r) + '\n' for r in rows).encode()))
            with contextlib.redirect_stdout(io.StringIO()):
                out = reads.ratios([path], 'a')
        self.assertEqual(out, {'m31/x': {'b': 2.0}})

    # A void session's flagged attempts are read only when asked for, never by default.
    def test_flagged_attempts_are_read_only_on_request(self):
        rec = lambda arm, ns, flag: dict(instance='m31/x', arm=arm, ns=ns, status='ok',  # noqa: E731
                                         contaminated=flag, digest='d')
        rows = [rec('a', 2e9, False), rec('b', 6e9, True)]
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp, 'r.jsonl.gz')
            path.write_bytes(gzip.compress(''.join(json.dumps(r) + '\n' for r in rows).encode()))
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(reads.ratios([path], 'a'), {'m31/x': {}})
                self.assertEqual(reads.ratios([path], 'a', flagged=True), {'m31/x': {'b': 3.0}})


class Manifests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        root = Path(self.tmp.name)
        self.binary = root / 'bin'
        self.binary.write_bytes(b'binary')
        self.m37 = root / 'm37'
        for field in reads.FIELDS:
            for row in reads.CHECKER_ROWS:
                d = self.m37 / field / row
                d.mkdir(parents=True)
                (d / 'record.json').write_text('[]')
                (d / 'grobx.json').write_text(json.dumps(dict(workers=1, mode='raw', digest_only=True)))
        self.inputs = root / 'inputs'
        for _, _, _, row in reads.GF65521_ROWS:
            d = self.inputs / 'gf65521' / row
            d.mkdir(parents=True)
            for name in ('record.json', 'in.ms', 'grobx.json', 'grobx_exact.json'):
                (d / name).write_text(name)

    def tearDown(self):
        self.tmp.cleanup()

    def args(self, **kw):
        base = dict(source=self.m37, inputs=self.inputs, driver=self.binary, driver_commit='c' * 40,
                    zeebra=self.binary, zeebra_commit='z' * 40, cli=self.binary, cli_commit='z' * 40,
                    msolve=self.binary, agent='test', repetitions=3)
        return argparse.Namespace(**dict(base, **kw))

    def test_every_arm_states_a_guarantee_and_every_manifest_is_publication(self):
        for job in ('threads', 'checker', 'gf65521'):
            m = reads.manifest(job, self.args())
            self.assertEqual(m['mode'], 'publication')
            for arm in m['arms']:
                self.assertIn(arm['guarantee'], (reads.EXACT, reads.STATED, reads.UNSTATED), arm['name'])
                self.assertEqual(arm['build']['profile'], 'release')
                self.assertTrue(set(arm['workers']) <= set(m['run']['workers']), arm['name'])

    def test_the_threads_requests_differ_from_m37s_only_in_threads_and_reduction(self):
        m = reads.manifest('threads', self.args())
        by = {a['name']: a for a in m['arms']}
        self.assertEqual(by['grobx-0202-exact-t8']['workers'], [8])
        self.assertEqual(m['run']['workers'], [1, 4, 8, 16])
        inst = m['instances'][0]
        request = json.loads(Path(inst['inputs']['grobx_exact_t4']['path']).read_text())
        self.assertEqual(request, dict(workers=4, mode='raw', digest_only=True, exact_reduction=True))

    # --threads narrows the threads read to the counts named, keeping one thread as the anchor.
    def test_the_threads_read_can_leave_out_a_count_already_read(self):
        m = reads.manifest('threads', self.args(threads=(1, 4, 8)))
        self.assertEqual(m['run']['workers'], [1, 4, 8])
        self.assertEqual([a['name'] for a in m['arms']],
                         ['grobx-0202', 'grobx-0202-exact', 'grobx-0202-t4', 'grobx-0202-exact-t4',
                          'grobx-0202-t8', 'grobx-0202-exact-t8'])
        self.assertNotIn('grobx_t16', m['instances'][0]['inputs'])
        with self.assertRaises(SystemExit):
            reads.manifest('threads', self.args(threads=(4, 8)))

    def test_the_checker_request_is_bounded_without_cofactors(self):
        m = reads.manifest('checker', self.args())
        self.assertEqual(len(m['instances']), 22)
        request = json.loads(Path(m['instances'][0]['inputs']['grobx_checker']['path']).read_text())
        self.assertEqual(request['mode'], 'certified')
        self.assertEqual(request['checker_error'], 2.0 ** -32)
        self.assertIs(request['cofactors'], False)
        zeebra = next(a for a in m['arms'] if a['name'] == 'zeebra-prob')
        self.assertIn('mc', zeebra['argv'])

    def test_the_gf65521_column_runs_the_dispatcher_at_one_worker(self):
        m = reads.manifest('gf65521', self.args())
        self.assertEqual([i['name'] for i in m['instances']],
                         [f'gf65521/{row}' for *_, row in reads.GF65521_ROWS])
        cli = next(a for a in m['arms'] if a['name'] == 'zeebra-cli')
        self.assertEqual(cli['argv'][2:4], ['--engine', 'adaptive'])
        self.assertEqual(cli['workers'], [1])
        self.assertEqual({a['name'] for a in m['arms']},
                         {'zeebra-cli', 'grobx-0202', 'grobx-0202-exact', *reads.MSOLVE})


if __name__ == '__main__':
    unittest.main()
