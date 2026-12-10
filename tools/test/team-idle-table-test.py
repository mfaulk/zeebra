#!/usr/bin/env python3
"""Tests for research/1798-team-idle/table.py over synthetic replies."""
import importlib.util
import json
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[2] / 'research/1798-team-idle/table.py'
_spec = importlib.util.spec_from_file_location('team_idle_table', SCRIPT)
table = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(table)

S = 1_000_000_000


def stage(name, wall, seated, workers, **waits):
    st = dict(stage=name, wall_ns=wall, seated_ns=seated)
    for k in table.WAITS:
        st[f'{k}_wait_ns'] = waits.get(k, 0)
    st['busy_ns'] = wall + seated - sum(waits.values())
    st['idle_ns'] = wall * workers - st['busy_ns']
    unused = wall * (workers - 1) - seated + waits.get('work', 0)
    st['one_thread_ns'] = max(0, unused) // (workers - 1)
    return st


def record(row, workers, stages, call=None, **extra):
    wall = sum(st['wall_ns'] for st in stages)
    idle = dict(workers=workers, wall_ns=wall, busy_ns=sum(st['busy_ns'] for st in stages),
                idle_ns=sum(st['idle_ns'] for st in stages), spinning_ns=0, stages=stages)
    return dict(id=row, engine='sig', workers=workers, call_ns=call or wall,
                call_cpu_ns=idle['busy_ns'], basis_sha256='x', team_idle=idle, **extra)


def row(name, workers, select, search, team):
    return record(name, workers, [
        stage('select', select, 0, workers),
        stage('insert', select, 0, workers),
        stage('symbolic_search', search, (workers - 1) * search, workers,
              work=(workers - 1) * search),
        stage('phase_a', team, (workers - 1) * team, workers, barrier=team),
    ])


class TeamIdleTableTest(unittest.TestCase):
    def test_a_term_is_a_stage_clock(self):
        """Bookkeeping's two stages and the symbolic stages each count as one term."""
        terms = dict(table.terms(row('a', 32, S, 2 * S, 6 * S)['team_idle']))
        self.assertEqual(terms, {'bookkeeping': 2 * S, 'symbolic': 2 * S, 'phase_a': 0})

    def test_the_go_rule_names_a_term_on_each_row_it_holds(self):
        """A term holding a fifth of the 32-worker call is listed with every such row."""
        read = table.cells([row('a', 32, S, 2 * S, 6 * S),    # bookkeeping 20%, symbolic 20%
                            row('b', 32, S, 0, 18 * S),       # bookkeeping 10%
                            row('c', 32, 3 * S, S, 13 * S),   # bookkeeping 30%, symbolic 5%
                            row('a', 8, 5 * S, 0, S)])        # not a 32-worker call
        self.assertEqual(table.go_rule(read), {'bookkeeping': ['a', 'c'], 'symbolic': ['a']})

    def test_idle_seat_seconds_count_every_cause(self):
        """A team stage whose seats wait on each other holds its wall by idle-seat seconds only."""
        chained = stage('cascade', 5 * S, 31 * 5 * S, 32, final=31 * 5 * S)
        read = table.cells([record('a', 32, [stage('select', S, 0, 32), chained,
                                             stage('phase_a', 4 * S, 31 * 4 * S, 32)])])
        self.assertEqual(table.go_rule(read), {})
        self.assertEqual(table.go_rule(read, any_cause=True), {'cascade': ['a']})
        self.assertEqual(dict(table.terms(read[('a', 32)]['team_idle'], any_cause=True)),
                         {'cascade': 5 * S, 'bookkeeping': S, 'phase_a': 0})

    def test_a_joined_full_team_has_no_idle_cause(self):
        """A team of every worker beside a caller that only joins nets its join wait against the seats."""
        full = stage('prereduce', 2 * S, 32 * 2 * S, 32, join=2 * S)
        self.assertEqual(set(table.causes(full, 32).values()), {0})
        self.assertEqual(full['idle_ns'], 0)

    def test_a_cell_reads_its_median_attempt(self):
        """Of three attempts of a cell the tables read the one with the median call."""
        attempts = [row('a', 8, S, S, S) | dict(call_ns=c, tag=c) for c in (9 * S, 3 * S, 5 * S)]
        self.assertEqual(table.cells(attempts)[('a', 8)]['tag'], 5 * S)

    def test_collect_keeps_what_the_tables_read(self):
        """`collect` reads a reply behind a wrapper's lines, labels an arm, and `table` prints from it."""
        with tempfile.TemporaryDirectory() as scratch:
            reply = Path(scratch) / 'reply.json'
            full = dict(row('a', 32, S, 2 * S, 6 * S), unread='x')
            reply.write_text('wrapper line\n' + json.dumps(full, indent=2))
            lines = table.collect([f'arm=recording:{reply}', str(reply)])
        records = [json.loads(line) for line in lines]
        self.assertEqual(records[0]['arm'], 'recording')
        self.assertNotIn('arm', records[1])
        self.assertNotIn('unread', records[0])
        text = '\n'.join(table.table(records))
        self.assertIn('| a | 32 | 40% | bookkeeping 2.00 (20%) | symbolic 2.00 (20%) |', text)
        self.assertIn('- `bookkeeping`: a', text)

    def test_cost_compares_each_arm_with_the_first(self):
        """`cost` reports each arm's median call against the first arm's."""
        calls = {'off': (10 * S, 12 * S, 11 * S), 'recording': (11 * S, 13 * S, 12 * S)}
        records = [dict(id='a', workers=8, arm=arm, call_ns=c) for arm, cs in calls.items() for c in cs]
        lines = table.cost(records)
        self.assertIn('| a | 8 | off | 3 | 11.00 | 1.000 |', lines)
        self.assertIn('| a | 8 | recording | 3 | 12.00 | 1.091 |', lines)


if __name__ == '__main__':
    unittest.main()
