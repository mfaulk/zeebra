#!/usr/bin/env python3
"""#1424: the M37 panel's split rule, its reported field and its agreement with M36's panel."""
import json
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
M36 = ROOT / 'research' / '1333-m36-panel'
sys.path.insert(0, str(M36))
import catalog  # noqa: E402

DECLARED = catalog.panel(HERE)
ROWS = catalog.scoreboard_rows(DECLARED)
SCORED = [r for r in ROWS if r.get('scored', True)]


def field(row):
    return row['id'].split('@')[1]


class Fields(unittest.TestCase):
    # The panel holds the plan's five primes and no Goldilocks.
    def test_the_fields_are_the_plans(self):
        self.assertEqual({k: int(v['characteristic']) for k, v in DECLARED['fields'].items()},
                         {'w59': 2**64 - 59, 'wide64': 2**64 - 353, 'm31': 2**31 - 1,
                          'babybear': 2013265921, 'koalabear': 2130706433})
        self.assertEqual({r['bits'] for r in ROWS if field(r) in ('w59', 'wide64')}, {64})
        self.assertEqual({r['bits'] for r in ROWS if field(r) in ('m31', 'babybear', 'koalabear')}, {31})

    # The families, their rungs, regimes and frontier rows are M36's.
    def test_the_families_are_m36s(self):
        keys = ('regime', 'lineage', 'generator', 'rows', 'frontier')
        mine = [{k: f.get(k) for k in keys} for f in DECLARED['families']]
        theirs = [{k: f.get(k) for k in keys} for f in catalog.panel(M36)['families']]
        self.assertEqual(mine, theirs)


class Split(unittest.TestCase):
    # Every row at 2^64 - 353 and at BabyBear is untouched; every row at 2^31 - 1 and KoalaBear is development.
    def test_the_split_follows_the_field(self):
        for name, split in (('wide64', 'untouched'), ('babybear', 'untouched'),
                            ('m31', 'development'), ('koalabear', 'development')):
            rows = [r for r in ROWS if field(r) == name]
            self.assertEqual(len(rows), 13, name)
            self.assertEqual({r['split'] for r in rows}, {split}, name)

    # At 2^64 - 59 only M36's three confirmation rows are untouched.
    def test_w59_keeps_three_untouched_rows(self):
        untouched = {r['id'] for r in ROWS if field(r) == 'w59' and r['split'] == 'untouched'}
        self.assertEqual(untouched, {'gen-chandrasekhar-h-14@w59', 'katsura-13@w59', 'eco-14@w59'})

    # A row both panels hold has the same split in each, so no M36 untouched row became development.
    def test_shared_rows_keep_m36s_split(self):
        theirs = {r['id']: r['split'] for r in catalog.scoreboard_rows(catalog.panel(M36))}
        mine = {r['id']: r['split'] for r in ROWS}
        shared = set(theirs) & set(mine)
        self.assertEqual(len(shared), 39)
        self.assertEqual({rid: mine[rid] for rid in shared}, {rid: theirs[rid] for rid in shared})
        self.assertEqual(sum(theirs[rid] == 'untouched' for rid in shared), 16)

    # Among scored rows, every regime has development and untouched rows at 31 bits and at 64 bits.
    def test_every_regime_has_both_splits_at_each_width(self):
        for regime in {r['regime'] for r in SCORED}:
            for bits in (31, 64):
                splits = {r['split'] for r in SCORED if r['regime'] == regime and r['bits'] == bits}
                self.assertEqual(splits, {'development', 'untouched'}, (regime, bits))

    # A frontier row takes its field's split too, so the catalog cannot leak an untouched frontier input.
    def test_frontier_rows_follow_the_same_rule(self):
        family = next(f for f in DECLARED['families'] if f['lineage'] == 'noon')
        self.assertEqual(catalog.split_of(DECLARED, family, 'noon-11', 'babybear'), 'untouched')
        self.assertEqual(catalog.split_of(DECLARED, family, 'noon-11', 'koalabear'), 'development')


class Reported(unittest.TestCase):
    # KoalaBear rows are marked unscored, and no other row carries the mark.
    def test_koalabear_is_reported_and_nothing_else_is(self):
        self.assertEqual({field(r) for r in ROWS if r.get('scored') is False}, {'koalabear'})
        self.assertTrue(all('scored' not in r for r in ROWS if field(r) != 'koalabear'))

    # The scored set excludes every reported row: 52 rows, 26 at each width.
    def test_reported_rows_are_outside_the_scored_set(self):
        self.assertEqual(len(ROWS), 65)
        self.assertEqual(len(SCORED), 52)
        self.assertFalse([r for r in SCORED if field(r) == 'koalabear'])
        self.assertEqual({bits: sum(r['bits'] == bits for r in SCORED) for bits in (31, 64)}, {31: 26, 64: 26})


class Rows(unittest.TestCase):
    # panel.json's expanded rows are its families' rows, so the two cannot drift apart.
    def test_panel_rows_match_families(self):
        self.assertEqual(DECLARED.get('rows'), ROWS)

    # Every catalog record, frontier rows included, has a committed digest, and no other id does.
    def test_the_digest_file_covers_the_catalog(self):
        digests = json.loads((HERE / 'catalog-digests.json').read_text())
        ids = {f'{row}@{name}' for _, row, name in catalog.expand(DECLARED)}
        self.assertEqual(set(digests['records']), ids)
        self.assertEqual(len(ids), 80)

    # A record both panels hold is the same input: its digest ignores the panel it was built for.
    def test_shared_records_have_m36s_digests(self):
        mine = json.loads((HERE / 'catalog-digests.json').read_text())['records']
        theirs = json.loads((M36 / 'catalog-digests.json').read_text())['records']
        shared = set(mine) & set(theirs)
        self.assertEqual(len(shared), 48)
        self.assertEqual({rid: mine[rid] for rid in shared}, {rid: theirs[rid] for rid in shared})


if __name__ == '__main__':
    unittest.main()
