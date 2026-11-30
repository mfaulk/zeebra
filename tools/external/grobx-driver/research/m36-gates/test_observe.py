#!/usr/bin/env python3
"""#1332: the observed-mode check on synthetic driver replies."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import observe  # noqa: E402


def report(*runs):
    head = '0.000005 call entry=groebner order=grevlex seed=0 threads=1 signatures=on\n'
    return head + ''.join(f'0.0002 run number={i + 1} role=call {r} why=start\n' for i, r in enumerate(runs))


SIG_TESTS = 'engine=signature engine-by=signatures field=gf31 reduce=tests handover=on'
SIG_GATED = 'engine=signature engine-by=signatures field=gf31 reduce=rows reduce-by=research-gate handover=on'
PLAIN_COMB = 'engine=plain engine-by=handover field=gf31 reduce=combinations'
PLAIN_OFF = 'engine=plain engine-by=signatures-off field=gf31 reduce=combinations'


def gated(*runs, draws=0, random=False, modified=True):
    reply = dict(report=report(*runs), research_gates=dict(random_tests=random, draws=draws))
    if modified:
        reply['configuration'] = 'modified'
    return reply


class Observed(unittest.TestCase):
    def test_a_gated_reply_with_deterministic_runs_and_no_draw_passes(self):
        self.assertIsNone(observe.observed('grobx-gated', gated(SIG_GATED)))

    def test_a_gated_reply_is_refused_on_any_sign_of_a_random_test(self):
        self.assertEqual(observe.observed('grobx-gated', gated(SIG_GATED, PLAIN_COMB)), 'run took combinations')
        self.assertEqual(observe.observed('grobx-gated', gated(SIG_GATED, draws=3)), '3 random draws')
        self.assertEqual(observe.observed('grobx-gated', gated(SIG_GATED, random=True)), 'random tests not closed')
        self.assertEqual(observe.observed('grobx-gated', gated(SIG_GATED, modified=False)), 'not the modified build')
        self.assertEqual(observe.observed('grobx-gated', dict(report='')), 'no run line in the report')

    def test_stock_arms_refuse_the_modified_build(self):
        self.assertIsNone(observe.observed('grobx', dict(report=report(SIG_TESTS, PLAIN_COMB))))
        self.assertEqual(observe.observed('grobx', gated(SIG_GATED)), 'a modified build on a stock arm')

    def test_plain_only_is_every_run_plain_with_signatures_off(self):
        self.assertIsNone(observe.observed('grobx-plain', dict(report=report(PLAIN_OFF))))
        self.assertEqual(observe.observed('grobx-plain', dict(report=report(SIG_TESTS, PLAIN_COMB))),
                         'a run that is not plain-only')


if __name__ == '__main__':
    unittest.main()
