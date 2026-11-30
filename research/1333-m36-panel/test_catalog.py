#!/usr/bin/env python3
"""#1333: the M36 panel's split, its scoreboard rows and the guard on untouched rows."""
import json
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / 'research' / 'm36-scoreboard'))
import catalog  # noqa: E402
import scoreboard  # noqa: E402

DECLARED = catalog.panel()


class Split(unittest.TestCase):
    def split(self, rid):
        row, field = rid.split('@')
        family = next(f for f in DECLARED['families'] if row in f['rows'] + f.get('candidates', []))
        return catalog.split_of(DECLARED, family, row, field)

    # M35's confirmation set stays untouched; the 2^64 - 353 support is untouched for every regime.
    def test_m35_untouched_rows_stay_untouched(self):
        for rid in ('gen-chandrasekhar-h-11@wide64', 'gen-chandrasekhar-h-13@wide64', 'katsura-12@wide64',
                    'eco-12@wide64', 'eco-13@wide64', 'gen-chandrasekhar-h-14@w59', 'katsura-13@w59',
                    'eco-14@w59', 'mq-full-11-s0@wide64', 'noon-10@wide64'):
            self.assertEqual(self.split(rid), 'untouched', rid)
        for rid in ('gen-chandrasekhar-h-13@w59', 'katsura-12@w59', 'eco-13@goldilocks', 'mq-full-11-s0@goldilocks',
                    'gen-chandrasekhar-h-14@m31'):
            self.assertEqual(self.split(rid), 'development', rid)

    # Every regime keeps development rows and untouched rows of its own.
    def test_every_regime_has_both_splits(self):
        rows = catalog.scoreboard_rows(DECLARED)
        for regime in {r['regime'] for r in rows}:
            splits = {r['split'] for r in rows if r['regime'] == regime}
            self.assertEqual(splits, {'development', 'untouched'}, regime)


class Rows(unittest.TestCase):
    # The scored rows are the scoreboard's panel shape, with no candidate among them.
    def test_scoreboard_reads_the_rows(self):
        rows = catalog.scoreboard_rows(DECLARED)
        with tempfile.NamedTemporaryFile('w', suffix='.json') as f:
            json.dump(dict(rows=rows), f)
            f.flush()
            self.assertEqual(scoreboard.load_panel(f.name)['rows'], rows)
        candidates = {c for f in DECLARED['families'] for c in f.get('candidates', [])}
        self.assertFalse({r['id'].split('@')[0] for r in rows} & candidates)
        self.assertEqual({r['bits'] for r in rows if r['id'].endswith('@m31')}, {31})
        self.assertEqual({r['bits'] for r in rows if not r['id'].endswith('@m31')}, {64})

    # panel.json's expanded rows are its families' rows, so the two cannot drift apart.
    def test_panel_rows_match_families(self):
        self.assertEqual(DECLARED.get('rows'), catalog.scoreboard_rows(DECLARED))

    # A read in this directory refuses an untouched row.
    def test_untouched_rows_are_refused(self):
        records = [dict(id='a@w59', lineage=dict(split='development')),
                   dict(id='b@wide64', lineage=dict(split='untouched'))]
        with tempfile.NamedTemporaryFile('w', suffix='.json') as f:
            json.dump(records, f)
            f.flush()
            self.assertEqual([r['id'] for r in catalog.catalog_records(f.name, ['a@w59'])], ['a@w59'])
            with self.assertRaises(SystemExit):
                catalog.catalog_records(f.name, None)


if __name__ == '__main__':
    unittest.main()
