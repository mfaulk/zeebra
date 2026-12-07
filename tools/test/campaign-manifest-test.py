#!/usr/bin/env python3
"""tools/campaign_manifest.py: the frozen campaign manifest validates, and a changed one does not."""
import copy
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
spec = importlib.util.spec_from_file_location('campaign_manifest', ROOT / 'tools/campaign_manifest.py')
cm = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cm)


class CampaignManifest(unittest.TestCase):
    def setUp(self):
        self.m = json.loads(cm.MANIFEST.read_text())

    def test_the_committed_manifest_checks(self):
        r = subprocess.run([sys.executable, str(ROOT / 'tools/campaign_manifest.py'), 'check'],
                           capture_output=True, text=True)
        self.assertEqual((r.returncode, r.stdout), (0, f'{len(self.m["rows"])} rows valid\n'), r.stderr)

    def test_changed_manifests_are_refused(self):
        def edit(change):
            m = copy.deepcopy(self.m)
            change(m)
            return m
        row = next(i for i, r in enumerate(self.m['rows']) if r['role'] == 'quoted')
        for change in [
                lambda m: m['rows'].append(m['rows'][0]),
                lambda m: m['rows'][0].pop('identity'),
                lambda m: m['rows'][0].update(issue=1441),
                lambda m: m['rows'][row].update(tier='discovery'),
                lambda m: m['rows'][0]['identity'].update(equations=1),
                lambda m: m.update(rows=[r for r in m['rows'] if (r['issue'], r['role']) != (1448, 'initial')]),
                lambda m: m['tiers']['selected']['admission'].update(live_budget_mb=64_000),
                lambda m: m['tiers']['default']['admission'].update(matrix_side=1),
                lambda m: m['tiers']['discovery'].update(solver_wall_seconds=1800)]:
            with self.assertRaises(ValueError):
                cm.validate(edit(change))

    # #1729: the 384 GiB tier is `selected` with a higher ceiling, labelled apart, and never a row's first tier.
    def test_the_384_gib_tier_is_a_separate_retry(self):
        selected, retry = self.m['tiers']['selected'], self.m['tiers']['selected-384']
        self.assertEqual((selected['rss_bytes'], retry['rss_bytes']), (256 << 30, 384 << 30))
        self.assertEqual(retry['retry_of'], 'selected')
        self.assertEqual((retry['wall_seconds'], retry['solver_wall_seconds']),
                         (selected['wall_seconds'], selected['solver_wall_seconds']))
        self.assertEqual({r['tier'] for r in self.m['rows']} & set(cm.RETRY_TIERS), set())
        self.assertEqual(cm.flags(self.m, 'selected-384', 'adaptive')[4:6], ['--live-budget-mb', '412317'])
        for change in [
                lambda m: m['rows'][0].update(tier='selected-384'),
                lambda m: m['tiers']['selected-384'].pop('retry_of'),
                lambda m: m['tiers']['selected-384'].update(rss_bytes=256 << 30),
                lambda m: m['tiers']['selected-384'].update(wall_seconds=28800),
                lambda m: m['tiers']['selected'].update(retry_of='discovery')]:
            m = copy.deepcopy(self.m)
            change(m)
            with self.assertRaises(ValueError):
                cm.validate(m)

    # The job limits of a tier: its wall, its RSS guard, and a cgroup cap 1/16 above the guard.
    def test_job_limits_carry_the_cgroup_cap(self):
        self.assertEqual(cm.job_limits(self.m, 'discovery'),
                         dict(wall_seconds=1800, rss_bytes=64 << 30, memory_max_bytes=68 << 30))
        self.assertEqual(cm.job_limits(self.m, 'selected-384')['memory_max_bytes'], 408 << 30)
        r = subprocess.run([sys.executable, str(ROOT / 'tools/campaign_manifest.py'), 'flags', '--tier',
                            'selected-384'], capture_output=True, text=True)
        self.assertEqual(json.loads(r.stdout.splitlines()[1])['rss_bytes'], 384 << 30, r.stderr)

    def test_a_row_that_regenerates_differently_is_refused(self):
        row = next(r for r in self.m['rows'] if r['id'] == 'chandrasekhar-h-6@wide64')
        cm.check_identity(row, cm.build(row))
        moved = copy.deepcopy(row)
        moved['source']['c'] = [1, 2]
        with self.assertRaisesRegex(ValueError, 'normalized_input_digest'):
            cm.check_identity(row, cm.build(moved))

    # #1731: a permutation row rebuilds to its frozen identity with no binary, a row at or past its
    # model's best published attack is refused, and so is a split outside the two declared sides.
    def test_permutation_rows_rebuild_and_respect_the_frontier(self):
        row = next(r for r in self.m['rows']
                   if r['source']['kind'] == 'permutation' and r['role'] == 'smoke')
        cm.check_identity(row, cm.build(row))
        self.assertIn(row['split'], cm.SPLITS)
        for change, message in [
                (dict(id='past@koalabear', source=dict(kind='permutation', field='koalabear',
                                                       name='poseidon2-rf6-rp4-s0')), 'not attempted here'),
                (dict(id='none@babybear', source=dict(kind='permutation', field='babybear',
                                                      name='poseidon2-rf2-rp0-s0')), 'not admitted'),
                (dict(id='side@goldilocks', split='holdout'), 'split')]:
            m = copy.deepcopy(self.m)
            m['rows'].append(dict(copy.deepcopy(row), **change))
            with self.assertRaisesRegex(ValueError, message):
                cm.validate(m)

    # The H rows are the M34 panel's construction: at the panel's field the digests agree.
    def test_chandrasekhar_rows_follow_the_panel(self):
        catalog = json.loads((ROOT / 'research/m34-public-corpus/catalog.json').read_text())
        want = next(r for r in catalog if r['id'] == 'gen-chandrasekhar-h-6@p31')
        got = cm.chandrasekhar_record(dict(n=6, c=[51, 50], field='p31', characteristic='2147483647'))
        self.assertEqual(got, want)

    def test_flags_and_field_equations(self):
        self.assertEqual(cm.flags(self.m, 'default', 'f4'), ['--engine', 'f4', '--wall-s', '1740'])
        self.assertEqual(cm.flags(self.m, 'selected', 'sig')[4:8],
                         ['--live-budget-mb', '274878', '--matrix-side', '100000000'])
        term = lambda e, c: dict(exponents=e, coefficient=[str(c)])  # noqa: E731
        self.assertTrue(cm.field_equation([term([0, 3], 1), term([0, 1], 2)], 3))
        self.assertFalse(cm.field_equation([term([3, 0], 1), term([0, 1], 2)], 3))
        self.assertFalse(cm.field_equation([term([0, 3], 1), term([0, 1], 1)], 3))


if __name__ == '__main__':
    unittest.main()
