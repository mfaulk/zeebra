#!/usr/bin/env python3
"""Tests of `race.py`'s logic over stand-in children (a sleep, then a reply), no solver.

    python3 research/1946-bounded-race/race_test.py

What a race must get right whatever the engines do: who wins, when the loser is killed, what the
whole attempt is charged, how one memory ceiling and one worker count are split, and that no child
outlives the attempt on any path, an interrupt included.
"""
import json
import os
import pathlib
import signal
import sys
import tempfile
import time
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import race  # noqa: E402

DONE = json.dumps(dict(status='complete', call_ns=1, basis_sha256='d'))
STOPPED = json.dumps(dict(status='stopped', error='TooManyLiveBytes'))


def child(name, seconds, reply=DONE, workers=4, tag=None):
    """A contestant that sleeps, then prints a reply carrying its own name. One process, so a
    kill leaves nothing behind (a shell's `sleep` would outlive the shell)."""
    text = json.dumps(dict(json.loads(reply), who=tag or name))
    code = f'import time; time.sleep({seconds}); print({text!r})'
    return dict(name=name, workers=workers, argv=[sys.executable, '-I', '-c', code])


def alive(pid):
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    return True


class Race(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)

    def run_race(self, contestants, **kw):
        kw.setdefault('wall_s', 20)
        kw.setdefault('memory_kb', 1 << 30)
        kw.setdefault('static', lambda: contestants[0]['name'])
        return race.race(contestants, workdir=self.tmp.name, **kw)

    def assert_reaped(self, result):
        for c in result['children']:
            self.assertFalse(alive(c['pid']), c)
            self.assertIsNotNone(c['end_s'], c)

    def test_first_to_finish_inside_the_probe_wins_and_the_loser_is_killed(self):
        r = self.run_race([child('f4', 5), child('sig', 0.3)], probe_s=2, variant='continue',
                          static=lambda: 'f4')
        self.assertEqual((r['status'], r['winner'], r['decided_by']), ('complete', 'sig', 'finished-in-probe'))
        self.assertEqual(r['reply']['who'], 'sig')
        loser = next(c for c in r['children'] if c['name'] == 'f4')
        self.assertTrue(loser['killed'])
        self.assertEqual(loser['signal'], signal.SIGKILL)
        self.assertLess(r['elapsed_s'], 1.9)            # not the probe's 2 s, and not f4's 5 s
        self.assertGreaterEqual(r['elapsed_s'], 0.3)
        self.assertGreaterEqual(r['elapsed_s'], loser['end_s'])   # the clock stops after the join
        self.assert_reaped(r)

    def test_no_finisher_keeps_the_static_choice_and_kills_the_other_at_the_probe(self):
        r = self.run_race([child('f4', 1.2), child('sig', 30)], probe_s=0.4, variant='continue',
                          static=lambda: 'f4')
        self.assertEqual((r['status'], r['winner'], r['decided_by']), ('complete', 'f4', 'static'))
        sig = next(c for c in r['children'] if c['name'] == 'sig')
        self.assertTrue(sig['killed'])
        self.assertAlmostEqual(sig['end_s'], 0.4, delta=0.25)   # killed at the probe's end
        self.assertAlmostEqual(r['elapsed_s'], 1.2, delta=0.8)  # the survivor was not restarted
        self.assertEqual(len(r['children']), 2)
        self.assert_reaped(r)

    def test_a_finish_after_the_probe_by_the_route_not_chosen_does_not_count(self):
        # sig would finish first, but after the probe: by then it is dead and f4 is the survivor.
        r = self.run_race([child('f4', 1.5), child('sig', 0.9)], probe_s=0.3, variant='continue',
                          static=lambda: 'f4')
        self.assertEqual((r['winner'], r['decided_by'], r['reply']['who']), ('f4', 'static', 'f4'))
        self.assert_reaped(r)

    def test_restart_kills_both_and_runs_the_choice_again_at_full_width(self):
        restart = {'f4': dict(child('f4', 0.5, workers=8, tag='f4-restarted'), name='f4'),
                   'sig': dict(child('sig', 9, workers=8), name='sig')}
        r = self.run_race([child('f4', 30), child('sig', 30)], probe_s=0.4, variant='restart',
                          static=lambda: 'f4', restart=restart)
        self.assertEqual((r['status'], r['winner'], r['decided_by']), ('complete', 'f4', 'static'))
        self.assertEqual(r['reply']['who'], 'f4-restarted')
        phases = [(c['name'], c['phase'], c['workers'], c['killed']) for c in r['children']]
        self.assertEqual(phases, [('f4', 'probe', 4, True), ('sig', 'probe', 4, True),
                                  ('f4', 'restart', 8, False)])
        self.assertAlmostEqual(r['elapsed_s'], 0.9, delta=0.8)   # the probe and the restart both
        again = r['children'][2]
        # The restart begins only when both probe children are reaped: never more than 8 at once.
        self.assertGreaterEqual(again['start_s'], max(c['end_s'] for c in r['children'][:2]))
        self.assertEqual(r['peak_workers'], 8)
        self.assert_reaped(r)

    def test_a_finisher_inside_the_probe_is_not_restarted(self):
        restart = {'f4': child('f4', 9, workers=8), 'sig': child('sig', 9, workers=8)}
        r = self.run_race([child('f4', 0.2), child('sig', 30)], probe_s=2, variant='restart',
                          static=lambda: 'sig', restart=restart)
        self.assertEqual((r['winner'], r['decided_by'], len(r['children'])), ('f4', 'finished-in-probe', 2))
        self.assert_reaped(r)

    def test_the_footprint_charges_every_child_for_the_workers_it_held(self):
        restart = {'f4': child('f4', 0.5, workers=8), 'sig': child('sig', 9, workers=8)}
        r = self.run_race([child('f4', 30), child('sig', 30)], probe_s=0.4, variant='restart',
                          static=lambda: 'f4', restart=restart)
        held = [(c['workers'], c['end_s'] - c['start_s']) for c in r['children']]
        self.assertAlmostEqual(r['thread_seconds'], sum(w * s for w, s in held), places=6)
        self.assertGreater(r['thread_seconds'], 4 * 0.4 + 4 * 0.4 + 8 * 0.5 - 0.01)
        self.assertLess(r['thread_seconds'], 4 * 0.4 + 4 * 0.4 + 8 * 0.5 + 4.0)
        self.assertAlmostEqual(r['cpu_seconds'], sum(c['cpu_s'] for c in r['children']), places=6)
        # The loser's time is inside the footprint and inside the clock.
        self.assertGreaterEqual(r['elapsed_s'], r['children'][2]['end_s'])
        self.assertEqual(race.thread_seconds([dict(workers=4, start_s=0.0, end_s=2.0),
                                              dict(workers=4, start_s=0.0, end_s=0.5),
                                              dict(workers=8, start_s=2.0, end_s=3.0)]), 18.0)
        self.assertEqual(race.peak_workers([dict(workers=4, start_s=0.0, end_s=2.0),
                                            dict(workers=4, start_s=0.0, end_s=0.5),
                                            dict(workers=8, start_s=2.0, end_s=3.0)]), 8)
        self.assertEqual(race.peak_workers([dict(workers=4, start_s=0.0, end_s=2.1),
                                            dict(workers=8, start_s=2.0, end_s=3.0)]), 12)

    def test_the_static_choice_is_inside_the_clock(self):
        def slow_choice():
            time.sleep(0.3)
            return 'f4'
        r = self.run_race([child('f4', 0.2), child('sig', 30)], probe_s=2, variant='continue',
                          static=slow_choice)
        self.assertGreaterEqual(r['route_s'], 0.3)
        self.assertGreaterEqual(r['elapsed_s'], 0.5)
        self.assertGreaterEqual(min(c['start_s'] for c in r['children']), 0.3)

    def test_a_route_that_stops_is_out_and_the_other_is_the_survivor(self):
        r = self.run_race([child('f4', 1.0), child('sig', 0.2, reply=STOPPED)], probe_s=0.5,
                          variant='continue', static=lambda: 'sig')
        self.assertEqual((r['status'], r['winner'], r['decided_by']), ('complete', 'f4', 'sole-survivor'))
        sig = next(c for c in r['children'] if c['name'] == 'sig')
        self.assertFalse(sig['killed'])
        self.assertEqual(sig['reply']['status'], 'stopped')
        self.assert_reaped(r)

    def test_a_stop_is_not_a_finish(self):
        # sig stops inside the probe while f4 finishes later inside it: f4 wins by finishing.
        r = self.run_race([child('f4', 0.6), child('sig', 0.1, reply=STOPPED)], probe_s=3,
                          variant='continue', static=lambda: 'sig')
        self.assertEqual((r['winner'], r['decided_by']), ('f4', 'finished-in-probe'))

    def test_both_routes_stopping_is_a_stopped_race(self):
        r = self.run_race([child('f4', 0.2, reply=STOPPED), child('sig', 0.3, reply=STOPPED)],
                          probe_s=2, variant='continue')
        self.assertEqual((r['status'], r['winner'], r['reply']), ('stopped', None, None))
        self.assertLess(r['elapsed_s'], 1.5)
        self.assert_reaped(r)

    def test_a_crash_is_out_too(self):
        crash = dict(name='sig', workers=4, argv=['/bin/sh', '-c', 'exit 3'])
        r = self.run_race([child('f4', 0.4), crash], probe_s=0.2, variant='continue', static=lambda: 'sig')
        self.assertEqual((r['status'], r['winner'], r['decided_by']), ('complete', 'f4', 'sole-survivor'))
        self.assertEqual(next(c for c in r['children'] if c['name'] == 'sig')['exit'], 3)

    def test_the_wall_stops_the_whole_race(self):
        r = self.run_race([child('f4', 30), child('sig', 30)], probe_s=0.2, variant='continue',
                          wall_s=0.8)
        self.assertEqual((r['status'], r['winner']), ('timeout', None))
        self.assertAlmostEqual(r['elapsed_s'], 0.8, delta=0.6)
        self.assertTrue(all(c['killed'] for c in r['children']))
        self.assert_reaped(r)

    def test_the_wall_binds_inside_the_probe_and_on_a_restart(self):
        r = self.run_race([child('f4', 30), child('sig', 30)], probe_s=10, variant='continue', wall_s=0.5)
        self.assertEqual(r['status'], 'timeout')
        self.assert_reaped(r)
        restart = {'f4': child('f4', 30, workers=8), 'sig': child('sig', 30, workers=8)}
        r = self.run_race([child('f4', 30), child('sig', 30)], probe_s=0.2, variant='restart',
                          restart=restart, wall_s=0.8)
        self.assertEqual((r['status'], len(r['children'])), ('timeout', 3))
        self.assert_reaped(r)

    def test_the_memory_ceiling_is_one_sum_over_both_children(self):
        # Each child is under the ceiling alone; their sum is over it.
        r = self.run_race([child('f4', 30), child('sig', 30)], probe_s=5, variant='continue',
                          memory_kb=1000, rss=lambda pids: {p: 600 for p in pids}, rss_every_s=0.05)
        self.assertEqual((r['status'], r['winner']), ('memory-stop', None))
        self.assertEqual(r['peak_rss_kb'], 1200)
        self.assertLess(r['elapsed_s'], 2)
        self.assert_reaped(r)
        r = self.run_race([child('f4', 0.4), child('sig', 30)], probe_s=5, variant='continue',
                          memory_kb=1300, rss=lambda pids: {p: 600 for p in pids}, rss_every_s=0.05)
        self.assertEqual((r['status'], r['peak_rss_kb']), ('complete', 1200))

    def test_one_contestant_is_a_solo_attempt_on_the_same_clock(self):
        r = self.run_race([child('f4', 0.3, workers=8)], probe_s=None, variant=None)
        self.assertEqual((r['status'], r['winner'], r['decided_by']), ('complete', 'f4', 'solo'))
        self.assertAlmostEqual(r['thread_seconds'], 8 * r['children'][0]['end_s'], delta=0.2)
        r = self.run_race([child('f4', 0.2, workers=8, reply=STOPPED)], probe_s=None, variant=None)
        self.assertEqual(r['status'], 'stopped')

    def test_both_children_are_reaped_when_the_harness_is_interrupted(self):
        for error in (KeyboardInterrupt, RuntimeError, SystemExit):
            seen = []

            def interrupt(children, elapsed):
                seen[:] = [c['pid'] for c in children]
                if elapsed > 0.2:
                    raise error()
            with self.assertRaises(error):
                self.run_race([child('f4', 30), child('sig', 30)], probe_s=5, variant='continue',
                              on_poll=interrupt)
            self.assertEqual(len(seen), 2)
            for pid in seen:
                self.assertFalse(alive(pid), (error, pid))

    def test_a_spawn_failure_reaps_the_child_already_started(self):
        seen = []
        missing = dict(name='sig', workers=4, argv=['/nonexistent/binary'])
        with self.assertRaises(OSError):
            self.run_race([child('f4', 30), missing], probe_s=5, variant='continue',
                          on_spawn=lambda c: seen.append(c['pid']))
        self.assertEqual(len(seen), 1)
        self.assertFalse(alive(seen[0]))

    def test_sigterm_to_the_harness_unwinds_like_an_interrupt(self):
        previous = signal.getsignal(signal.SIGTERM)
        race.install_term_handler()
        try:
            seen = []

            def term_self(children, elapsed):
                seen[:] = [c['pid'] for c in children]
                if elapsed > 0.2:
                    os.kill(os.getpid(), signal.SIGTERM)
            with self.assertRaises(SystemExit):
                self.run_race([child('f4', 30), child('sig', 30)], probe_s=5, variant='continue',
                              on_poll=term_self)
            self.assertTrue(seen and not any(alive(p) for p in seen))
        finally:
            signal.signal(signal.SIGTERM, previous)


class Plan(unittest.TestCase):
    def test_the_decision_at_the_probe(self):
        self.assertEqual(race.decide(['f4', 'sig'], 'sig'), ('sig', 'static'))
        self.assertEqual(race.decide(['f4'], 'sig'), ('f4', 'sole-survivor'))
        self.assertEqual(race.decide([], 'sig'), (None, 'none-left'))
        with self.assertRaises(ValueError):
            race.decide(['f4', 'sig'], 'adaptive')

    def test_the_workers_and_the_ceiling_are_halved_for_the_probe_and_whole_for_a_restart(self):
        probe, restart = race.commands('/bin/m34', '/r/x.json', 'x@f', workers=8, memory_bytes=16 << 30,
                                       wall_s=120)
        self.assertEqual([c['name'] for c in probe], ['f4', 'sig'])
        for c in probe:
            argv = c['argv']
            self.assertEqual(c['workers'], 4)
            self.assertEqual(argv[argv.index('--workers') + 1], '4')
            self.assertEqual(argv[argv.index('--memory-ceiling') + 1], str(8 << 30))
            self.assertEqual(argv[argv.index('--engine') + 1], c['name'])
        self.assertEqual(sum(int(c['argv'][c['argv'].index('--memory-ceiling') + 1]) for c in probe), 16 << 30)
        for name in ('f4', 'sig'):
            argv = restart[name]['argv']
            self.assertEqual(restart[name]['workers'], 8)
            self.assertEqual(argv[argv.index('--workers') + 1], '8')
            self.assertEqual(argv[argv.index('--memory-ceiling') + 1], str(16 << 30))
        with self.assertRaises(ValueError):
            race.commands('/bin/m34', '/r/x.json', 'x@f', workers=7, memory_bytes=16 << 30, wall_s=120)

    def test_the_probe_contestants_take_disjoint_halves_of_a_cpu_mask(self):
        self.assertEqual(race.split_cpus({8, 9, 10, 11, 0, 1, 2, 3}), ([0, 1, 2, 3], [8, 9, 10, 11]))
        for bad in ((), (0, 1, 2)):
            with self.assertRaises(ValueError):
                race.split_cpus(bad)
        probe, restart = race.commands('/bin/m34', '/r/x.json', 'x@f', workers=8, memory_bytes=16 << 30,
                                       wall_s=120, cpus=range(16))
        self.assertEqual([c['cpus'] for c in probe], [list(range(8)), list(range(8, 16))])
        self.assertFalse(set(probe[0]['cpus']) & set(probe[1]['cpus']))
        self.assertNotIn('cpus', restart['f4'])     # a restart takes the whole mask again
        with self.assertRaises(ValueError):
            race.commands('/bin/m34', '/r/x.json', 'x@f', workers=8, memory_bytes=16 << 30, wall_s=120,
                          cpus=range(4))

    def test_a_solo_arm_gets_the_whole_budget(self):
        c = race.solo('/bin/m34', '/r/x.json', 'x@f', 'adaptive', workers=8, memory_bytes=16 << 30, wall_s=120)
        argv = c['argv']
        self.assertEqual((c['name'], c['workers']), ('adaptive', 8))
        self.assertEqual(argv[argv.index('--memory-ceiling') + 1], str(16 << 30))
        self.assertEqual(argv[argv.index('--wall-s') + 1], '120')

    def test_the_route_names_an_engine(self):
        self.assertEqual(race.route_engine('Signature'), 'sig')
        self.assertEqual(race.route_engine('Shipping(SparseCubic)'), 'f4')
        self.assertEqual(race.route_engine('Shipping'), 'f4')
        with self.assertRaises(ValueError):
            race.route_engine(None)

    def test_a_reply_is_complete_only_with_a_basis(self):
        self.assertTrue(race.complete(json.loads(DONE)))
        self.assertFalse(race.complete(json.loads(STOPPED)))
        self.assertFalse(race.complete({}))
        self.assertFalse(race.complete(dict(status='complete')))
        self.assertEqual(race.parse_reply('noise\n' + DONE + '\n')['status'], 'complete')
        self.assertEqual(race.parse_reply(''), {})
        self.assertEqual(race.parse_reply('not json'), {})

    def test_a_typed_stop_is_classified(self):
        self.assertEqual(race.stop_status(dict(status='stopped', error='TimeBudgetExceeded { .. }')), 'timeout')
        self.assertEqual(race.stop_status(dict(status='stopped', stop_class='timeout')), 'timeout')
        self.assertEqual(race.stop_status(dict(status='stopped', error='TooManyLiveBytes { .. }')), 'memory-stop')
        self.assertEqual(race.stop_status(dict(status='stopped', error='Budget(TimeBudgetExceeded { .. })')), 'timeout')
        self.assertEqual(race.stop_status(dict(status='stopped', error='TooManyNonzeros { nonzeros: 2, limit: 1 }')),
                         'memory-stop')
        self.assertEqual(race.stop_status(dict(status='refused', error='Unsupported: x')), 'stopped')
        self.assertEqual(race.stop_status({}), 'stopped')

    def test_the_schedule_rotates_the_arms_and_names_every_cell_once(self):
        cells = race.schedule(['a@f', 'b@f'], ks=(1, 3), repetitions=3)
        arms = [c['arm'] for c in cells if c['row'] == 'a@f' and c['rep'] == 0]
        self.assertEqual(len(arms), 3 + 2 * 2)
        self.assertEqual(sorted(arms), sorted(c['arm'] for c in cells if c['row'] == 'a@f' and c['rep'] == 1))
        self.assertNotEqual(arms, [c['arm'] for c in cells if c['row'] == 'a@f' and c['rep'] == 1])
        keys = [(c['row'], c['arm'], c['rep']) for c in cells]
        self.assertEqual(len(keys), len(set(keys)))
        self.assertEqual(len(cells), 2 * 3 * 7)

    def test_the_held_out_families_are_declared_and_are_families_of_the_plan(self):
        families = {row['family'] for row in race.ROWS}
        self.assertTrue(set(race.HELD_OUT) <= families)
        roles = {row['family']: row['role'] for row in race.ROWS}
        self.assertEqual({roles[f] for f in race.HELD_OUT}, {'failure', 'control'})
        for role in ('failure', 'control'):
            self.assertTrue([f for f, r in roles.items() if r == role and f not in race.HELD_OUT], role)


if __name__ == '__main__':
    unittest.main()
