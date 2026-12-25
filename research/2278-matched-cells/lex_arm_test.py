#!/usr/bin/env python3
"""Tests for lex_arm.py over stand-in drivers: `python3 research/2278-matched-cells/lex_arm_test.py`."""
import argparse
import json
import pathlib
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import lex_arm  # noqa: E402

STARTED = """echo '{"event":"solve_started"}' >&2\n"""
RETURNED = """echo '{"event":"solve_returned","solve_ns":5,"stopped":null}' >&2\n"""


class LexArm(unittest.TestCase):
    def run_arm(self, body, wall=1, grace=1, rss=1 << 40, **request):
        with tempfile.TemporaryDirectory() as d:
            d = pathlib.Path(d)
            driver = d / 'driver.sh'
            driver.write_text('#!/bin/sh\n' + body)
            driver.chmod(0o755)
            fields = dict(order='lex', workers=2, wall_ns=wall * 10**9, rss_bytes=rss, announce_solve=True,
                          mode='raw', exact_reduction=True, modulus=7, variables=['x'], digest_only=True)
            fields.update(request)
            (d / 'request.json').write_text(json.dumps(fields))
            return lex_arm.attempt(argparse.Namespace(
                request=str(d / 'request.json'), driver=str(driver), id='x@p7', workers=2, wall_s=wall,
                output_grace_s=grace, rss_bytes=rss, tier='selected', work_dir=str(d / 'work')))

    # A reply without a stop is a completion carrying the driver's clock and digest.
    def test_a_reply_is_a_completion(self):
        r = self.run_arm(STARTED + RETURNED + """echo '{"solve_ns":5,"stopped":null,"basis_reduced_v1":"ab","version":"v"}'\n""")
        self.assertEqual((r['outcome'], r['engine_solve_ns'], r['basis_sha256'], r['solve_returned']),
                         ('completed', 5, 'ab', True))
        self.assertEqual(r['selection_outcome'], 'complete')

    # A driver killed at the wall inside an announced solve is a time stop.
    def test_a_kill_inside_the_solve_is_a_timeout(self):
        r = self.run_arm(STARTED + 'sleep 30\n')
        self.assertEqual((r['outcome'], r['solve_returned'], r['limit']), ('timeout', False, 'wall_seconds=1'))
        self.assertLess(r['process_wall_ns'], 3 * 10**9)

    # A solve that returned inside the wall and never replied is output-unfinished, not a stop.
    def test_a_returned_solve_killed_after_the_grace_is_output_unfinished(self):
        r = self.run_arm(STARTED + RETURNED + 'sleep 30\n')
        self.assertEqual((r['outcome'], r['solve_returned'], r['engine_solve_ns']), ('output-unfinished', True, 5))
        self.assertGreater(r['process_wall_ns'], 2 * 10**9)

    # A kill with no announcement cannot be attributed and is an error.
    def test_a_kill_without_an_announcement_is_an_error(self):
        self.assertEqual(self.run_arm('sleep 30\n')['outcome'], 'error')

    # The driver's own deadline and budget are the typed stops.
    def test_the_drivers_own_stops_are_typed(self):
        r = self.run_arm(STARTED + """echo '{"solve_ns":9,"stopped":"deadline"}'\n""")
        self.assertEqual((r['outcome'], r['solve_returned'], r['engine_solve_ns']), ('timeout', False, None))
        self.assertEqual(self.run_arm(STARTED + """echo '{"stopped":"memory"}'\n""")['outcome'], 'memory')

    # A resident set over the ceiling is the supervisor's memory stop.
    def test_the_ceiling_is_a_memory_stop(self):
        r = self.run_arm(STARTED + 'sleep 30\n', wall=20, rss=4096)
        self.assertEqual((r['outcome'], r['limit']), ('memory', 'rss_bytes=4096'))

    # A non-zero exit, and a request that states another arm, are errors and never stops.
    def test_failures_are_errors(self):
        self.assertEqual(self.run_arm('echo bad >&2; exit 3\n')['outcome'], 'error')
        self.assertEqual(self.run_arm('true\n', order='grevlex')['outcome'], 'error')

    # The announcement stream is read for the last word on the solve.
    def test_announcements_are_read(self):
        self.assertEqual(lex_arm.solve_seen('{"event":"solve_started"}\nnoise\n'), (True, False, None))
        stopped = '{"event":"solve_returned","solve_ns":4,"stopped":"deadline"}'
        self.assertEqual(lex_arm.solve_seen(stopped), (False, True, None))


if __name__ == '__main__':
    unittest.main()
