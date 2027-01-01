#!/usr/bin/env python3
"""tools/campaign_manifest.py: the frozen campaign manifest validates, and a changed one does not."""
import copy
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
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

    def test_planted_minrank_ladders(self):
        rows = {r['id']: r for r in self.m['rows'] if r['issue'] == 1789}
        for m, role in enumerate(('smoke', 'initial', 'next', 'stretch'), 4):
            k = 2 * (m - 2)
            for field in ('gf31', 'gf32003', 'm31'):
                pencil = f'm{m}-n4-k{k}-r2-s1@{field}'
                for model, extra in [('ks', 4), ('minors', 0), ('sm', 5)]:
                    row = rows[f'minrank-{model}-{pencil}']
                    self.assertEqual((row['role'], row['tier'], row['split'], row['task']),
                                     (role, 'discovery', 'development', 'T-GB'))
                    self.assertEqual(row['identity']['variables'], k + extra)
                    self.assertEqual(row['source']['kind'], 'minrank-pencil')

    def test_pencil_split_and_identity_are_checked(self):
        row = next(r for r in self.m['rows'] if r['issue'] == 1789)
        changed = dict(row, id=row['id'].replace('-s1@', '-s7@'))
        with self.assertRaisesRegex(ValueError, 'normalized_input_digest'):
            cm.check_identity(changed, cm.build(changed))
        for key, value, reason in [
                ('task', 'T-PT1', 'basis row'), ('source', dict(kind='m33_qualify'), 'planted MinRank'),
                ('split', 'confirmation', 'one split'), ('id', 'bad', 'not a row')]:
            previous = row[key]
            row[key] = value
            with self.assertRaisesRegex(ValueError, reason):
                cm.validate(self.m)
            row[key] = previous
        del row['split']
        with self.assertRaisesRegex(ValueError, 'missing pencil split'):
            cm.validate(self.m)

    # #1731, #2532: a permutation row is read from its frozen catalog record and matches its frozen
    # identity. A row with no record is refused (the frontier rule that admitted rows moved out
    # with the generator; the frozen catalog embodies it), and so is a split outside the two sides.
    def test_permutation_rows_read_the_frozen_catalog(self):
        row = next(r for r in self.m['rows']
                   if r['source']['kind'] == 'permutation' and r['role'] == 'smoke')
        cm.check_identity(row, cm.build(row))
        self.assertIn(row['split'], cm.SPLITS)
        for change, message in [
                (dict(id='side@goldilocks', split='holdout'), 'split')]:
            m = copy.deepcopy(self.m)
            m['rows'].append(dict(copy.deepcopy(row), **change))
            with self.assertRaisesRegex(ValueError, message):
                cm.validate(m)
        unfrozen = dict(copy.deepcopy(row), id='not-frozen@koalabear',
                        source=dict(kind='permutation', field='koalabear', name='poseidon2-rf2-rp2-s0'))
        with self.assertRaisesRegex(ValueError, 'no frozen catalog record'):
            cm.build(unfrozen)
        changed = dict(copy.deepcopy(row), identity=dict(row['identity'], equations=1))
        with self.assertRaisesRegex(ValueError, 'equations'):
            cm.check_identity(changed, cm.build(changed))

    # #2478, #2532: a permutation-slice row is read from its frozen catalog record, and a slice id
    # with no record is refused the same way.
    def test_slice_rows_read_the_frozen_catalog(self):
        row = next(r for r in self.m['rows'] if r['source']['kind'] == 'permutation-slice')
        cm.check_identity(row, cm.build(row))
        self.assertEqual(row['task'], 'T-GB')
        self.assertIn(row['split'], cm.SPLITS)
        unfrozen = dict(copy.deepcopy(row), id='not-frozen@koalabear',
                        source=dict(kind='permutation-slice', field='koalabear',
                                    name='poseidon2-slice-rf2-rp2-s0'))
        with self.assertRaisesRegex(ValueError, 'no frozen catalog record'):
            cm.build(unfrozen)

    # #1449: bilinear 9x9 at BabyBear is a frozen T-GB row of the family's shape, declared as its Goldilocks sibling is.
    def test_bilinear_9x9_at_babybear_has_the_family_shape(self):
        rows = {r['id']: r for r in self.m['rows']}
        bilinear = rows['bilinear-9x9-s1@babybear']
        sibling = rows['bilinear-9x9-s1@goldilocks']
        self.assertEqual([bilinear[k] for k in ('issue', 'role', 'task', 'tier', 'split')],
                         [sibling[k] for k in ('issue', 'role', 'task', 'tier', 'split')])
        self.assertEqual(dict(bilinear['identity'], normalized_input_digest=None),
                         dict(characteristic='2013265921', order='grevlex', variables=18, equations=18,
                              degrees={'2': 18}, field_equations=False, normalized_input_digest=None))

    # #1746: every AIR chain height from 1 to 4 is a frozen T-GB row of 16 + 298h variables, and no other height is a row.
    def test_air_chain_rows_have_the_family_shape_at_heights_one_to_four(self):
        rows = {r['id']: r for r in self.m['rows']}
        for height in (1, 2, 3, 4):
            chain = rows[f'poseidon2-air-chain-{height}@babybear']
            self.assertEqual((chain['task'], chain['source']), ('T-GB', dict(kind='air-chain', height=height)))
            self.assertEqual(dict(chain['identity'], normalized_input_digest=None),
                             dict(characteristic='2013265921', order='grevlex', variables=16 + 298 * height,
                                  equations=16 + 298 * height,
                                  degrees={'1': 16 * (height + 1), '3': 282 * height},
                                  field_equations=False, normalized_input_digest=None))
        m = copy.deepcopy(self.m)
        m['rows'].append(dict(copy.deepcopy(rows['poseidon2-air-chain-4@babybear']),
                              id='poseidon2-air-chain-5@babybear', source=dict(kind='air-chain', height=5)))
        with self.assertRaisesRegex(ValueError, 'AIR chain height'):
            cm.validate(m)

    # #1827: a T-PT1 seed with no base-field point stays and enters no P figure; its replacement
    # is a later seed of the same shape on the same split, never the confirmation seed s1.
    def test_an_empty_point_seed_is_replaced_by_a_later_seed(self):
        ids = {r['id'] for r in cm.point_rows(self.m)}
        self.assertNotIn('pt-poseidon2-rf2-rp2-s0@koalabear', ids)
        self.assertIn('pt-poseidon2-rf2-rp2-s6@koalabear', ids)
        self.assertIn('pt-poseidon2-rf2-rp2-s1@koalabear', ids)
        new = next(i for i, r in enumerate(self.m['rows']) if 'replaces' in r)
        old = next(i for i, r in enumerate(self.m['rows']) if r['id'] == self.m['rows'][new]['replaces'])

        def renamed(m, name):
            m['rows'][new]['source']['name'] = name
        for change, message in [
                (lambda m: m['rows'][old].pop('base_field_point'), 'not marked'),
                (lambda m: m['rows'][old].update(base_field_point=True), 'only as false'),
                (lambda m: m['rows'][0].update(base_field_point=False), 'only a T-PT1 row'),
                (lambda m: m['rows'][new].update(replaces='nowhere'), 'not marked'),
                (lambda m: m['rows'][new].update(split='confirmation'), 'same split'),
                (lambda m: m['rows'][new].update(base_field_point=False), 'only a T-PT1 row|with a point'),
                (lambda m: renamed(m, 'poseidon2-rf2-rp2-s1'), 'never s1'),
                (lambda m: renamed(m, 'poseidon2-rf2-rp1-s6'), 'same shape'),
                (lambda m: renamed(m, 'poseidon2-rf2-rp2-s0'), 'later seed')]:
            m = copy.deepcopy(self.m)
            change(m)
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


# #1803 (M42 package 0, items 3 and 4): every panel row is read on every route the dispatcher could
# have taken, at every team size up to 32, and no preset is whole-box unless the manifest says why.
class ForcedRouteArms(unittest.TestCase):
    ROWS = ('chandrasekhar-h-6@wide64', 'feistel-mimc-r4@w59', 'pt-feistel-mimc-r3@w59')

    def setUp(self):
        self.m = json.loads(cm.MANIFEST.read_text())
        self.tmp = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.tmp)
        self.matrix = self.tmp / 'm34_matrix'
        self.matrix.write_text('#!/bin/sh\n')

    def test_every_route_is_an_arm_and_the_dispatcher_comes_first(self):
        graded = [('dispatcher', ['--engine', 'adaptive']),
                  ('graded-signature', ['--engine', 'sig']),
                  ('graded-conventional', ['--engine', 'f4'])]
        self.assertEqual(cm.route_arms('T-GB'), graded)
        conversion = [('conversion-classical', ['--engine', 'adaptive', '--conversion', 'classical']),
                      ('conversion-wiedemann', ['--engine', 'adaptive', '--conversion', 'wiedemann'])]
        for task in ('T-GB-conv', 'T-PT1'):
            self.assertEqual(cm.route_arms(task), graded + conversion, task)
        # The graded routes are every one the dispatcher picks between, and nothing it does not.
        self.assertEqual(set(cm.GRADED_ROUTES.values()) - {'adaptive'}, {'sig', 'f4'})
        self.assertEqual(set(cm.CONVERSION_ROUTES), {'classical', 'wiedemann'})
        with self.assertRaisesRegex(ValueError, 'T-PTALL'):
            cm.route_arms('T-PTALL')

    def test_presets_are_capped_at_32_workers_unless_the_manifest_says_why(self):
        self.assertEqual(cm.TEAM_SIZES, (1, 8, 16, 32))
        self.assertEqual(cm.MAX_WORKERS, 32)
        for tier in cm.TIERS:
            self.assertEqual(cm.preset(self.m, tier), dict(workers=[1, 8, 16, 32], limits=cm.job_limits(self.m, tier)))
        self.assertEqual(cm.preset(self.m, 'discovery', [8, 1])['workers'], [1, 8])
        for workers, reason in (([1, 64], None), ([33], ''), ([64], '   ')):
            with self.assertRaisesRegex(ValueError, 'above 32 workers'):
                cm.preset(self.m, 'discovery', workers, reason)
        wide = cm.preset(self.m, 'discovery', [32, 56], '#1795: the 56-worker arm on seven CCDs')
        self.assertEqual((wide['workers'], wide['workers_reason']), ([32, 56], '#1795: the 56-worker arm on seven CCDs'))
        with self.assertRaisesRegex(ValueError, 'positive'):
            cm.preset(self.m, 'discovery', [0, 8])

    def job(self, **kw):
        args = dict(rows=self.ROWS, matrix=self.matrix, commit='abc1234', inputs=self.tmp / 'inputs',
                    agent='wt@branch', issue=1803, budget_s=3600, tier='discovery')
        args.update(kw)
        return cm.forced_job(self.m, **args)

    def test_minrank_job_keeps_one_pencil_across_modellings(self):
        pencil = 'm5-n4-k6-r2-s1@gf32003'
        ids = [f'minrank-{model}-{pencil}' for model in ('ks', 'minors', 'sm')]
        job = self.job(rows=ids, issue=1789)
        records = [json.loads(Path(i['inputs']['record']['path']).read_text())[0] for i in job['instances']]
        self.assertEqual([r['id'] for r in records], ids)
        self.assertEqual({r['lineage']['formulation_id'] for r in records}, {'zb/minrank-pencil/' + pencil})
        self.assertEqual(len({r['normalized_input_digest'] for r in records}), 3)
        self.assertEqual({r['task'] for r in records}, {'T-GB'})

    def test_a_job_holds_every_forced_arm_of_every_row(self):
        job = self.job()
        self.assertEqual((job['schema'], job['mode'], job['context']['issue']), ('bench-job-manifest-v1', 'dev', 1803))
        arms = {a['name']: a for a in job['arms']}
        self.assertEqual(sorted(arms), sorted(
            [f'zeebra-gb-{r}' for r in ('dispatcher', 'graded-signature', 'graded-conventional')]
            + [f'zeebra-{t}-{r}' for t in ('lex', 'point') for r in (
                'dispatcher', 'graded-signature', 'graded-conventional', 'conversion-classical',
                'conversion-wiedemann')]))
        names = {i['name']: i for i in job['instances']}
        self.assertEqual(sorted(names), ['w59/feistel-mimc-r4', 'w59/pt-feistel-mimc-r3', 'wide64/chandrasekhar-h-6'])
        self.assertEqual(arms['zeebra-gb-dispatcher']['instances'], ['wide64/chandrasekhar-h-6'])
        self.assertEqual(arms['zeebra-point-conversion-wiedemann']['instances'], ['w59/pt-feistel-mimc-r3'])
        for name, arm in arms.items():
            argv, task = arm['argv'], name.split('-')[1]
            self.assertEqual(arm['workers'], [1, 8, 16, 32], name)
            self.assertEqual(argv[:8], ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                                        '--task', task], name)
            self.assertEqual(argv.count('--engine'), 1, name)
            engine = argv[argv.index('--engine') + 1]
            self.assertEqual(engine, {'graded-signature': 'sig', 'graded-conventional': 'f4'}.get(
                name.split('-', 2)[2], 'adaptive'), name)
            conversion = argv[argv.index('--conversion') + 1] if '--conversion' in argv else None
            self.assertEqual(conversion, name.rsplit('-', 1)[1] if 'conversion-' in name else None, name)
            # The tier's limits are explicit on every arm (plan §5), and the attempt is a timing record.
            self.assertEqual(argv[argv.index('--wall-s') + 1], '1740', name)
            self.assertIn('--live-budget-mb', argv, name)
            self.assertNotIn('--stages', argv, name)
            self.assertIn('--features research-sigf4', arm['build']['recipe'])
            self.assertIn('git archive abc1234', arm['build']['recipe'])
        run = job['run']
        self.assertEqual((run['workers'], run['placement'], run['cpus']), ([1, 8, 16, 32], 'whole-ccd', '8-39'))
        self.assertNotIn('session', run)
        self.assertEqual(run['limits']['wall_seconds'], 1800)
        self.assertEqual(run['limits']['aggregate_wall_seconds'], 3600)
        for inst in job['instances']:
            record = Path(inst['inputs']['record']['path'])
            self.assertEqual(json.loads(record.read_text())[0]['id'], inst['params']['id'])

    def test_job_options_and_refusals(self):
        job = self.job(rows=('pt-feistel-mimc-r3@w59',), stages=True, conversion_team=True, workers=[8])
        for arm in job['arms']:
            self.assertIn('--stages', arm['argv'])
            self.assertEqual(arm['argv'][-2:], ['--wiedemann-workers', '{workers}'])
            self.assertEqual(arm['workers'], [8])
        gb = self.job(rows=('chandrasekhar-h-6@wide64',), conversion_team=True)
        self.assertTrue(all('--wiedemann-workers' not in a['argv'] for a in gb['arms']))
        with self.assertRaisesRegex(ValueError, 'above 32 workers'):
            self.job(workers=[64])
        self.assertEqual(self.job(workers=[64], workers_reason='a stated read', cpus='0-63')['run']['workers_reason'],
                         'a stated read')
        with self.assertRaisesRegex(ValueError, 'no row'):
            self.job(rows=('nope',))
        with self.assertRaisesRegex(ValueError, 'needs'):
            self.job(rows=('mq-full-14-s0@babybear',))
        beating = self.job(rows=('chandrasekhar-h-6@wide64',), heartbeat=True, stages=True)
        for arm in beating['arms']:
            at = arm['argv'].index('--heartbeat')
            self.assertEqual(arm['argv'][at + 1], '{heartbeat}')
        self.assertTrue(all('--heartbeat' not in a['argv'] for a in gb['arms']))

    def comparands(self, **kw):
        args = dict(rows=('chandrasekhar-h-6@wide64',), runner=self.matrix, commit='abc1234',
                    inputs=self.tmp / 'inputs', agent='wt@branch', issue=1907, budget_s=20000,
                    comparands=dict(grobx=8, msolve=32),
                    binaries=dict(grobx=str(self.matrix), msolve=str(self.matrix)))
        args.update(kw)
        return cm.comparand_job(self.m, **args)

    # #1907: each comparand runs the rung under the tier's wall and ceiling at its own worker count.
    def test_comparand_arms_run_under_the_tier_at_a_stated_count(self):
        job = self.comparands()
        self.assertEqual((job['schema'], job['context']['job']), ('bench-job-manifest-v1', 'comparand-arms-selected'))
        arms = {a['name']: a for a in job['arms']}
        self.assertEqual(sorted(arms), ['grobx-gb-selected', 'msolve-gb-selected'])
        tier = self.m['tiers']['selected']
        for comparand, count in (('grobx', 8), ('msolve', 32)):
            arm = arms[f'{comparand}-gb-selected']
            argv = arm['argv']
            self.assertEqual((arm['workers'], arm['library'], arm['contract']), ([count], comparand, 'T-GB'))
            self.assertEqual(argv[:6], ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}'])
            self.assertEqual(argv[argv.index('--arm') + 1], comparand)
            self.assertEqual(argv[argv.index('--wall-s') + 1], str(tier['solver_wall_seconds']))
            self.assertEqual(argv[argv.index('--rss-bytes') + 1], str(tier['rss_bytes']))
            # #2272: the comparand's own binary is a pinned file the job copies, not a path it only names.
            self.assertEqual(argv[argv.index('--binary') + 1], f'{{pinned[{comparand}]}}')
            self.assertEqual(arm['pinned'], {comparand: dict(path=str(self.matrix.resolve()),
                                                             sha256=cm._sha(self.matrix))})
            self.assertIn('git archive abc1234', arm['build']['recipe'])
            self.assertIn(f'{comparand} at ', arm['build']['comparand'])
        run = job['run']
        self.assertEqual(run['workers'], [8, 32])
        self.assertEqual(run['limits']['wall_seconds'], tier['wall_seconds'])
        self.assertEqual(run['limits']['rss_bytes'], tier['rss_bytes'])
        self.assertEqual(run['limits']['memory_max_bytes'], cm.job_limits(self.m, 'selected')['memory_max_bytes'])
        # #2256: msolve's F4-only arm is its own arm, run through the same binary.
        f4 = self.comparands(comparands={'msolve-f4': 8}, binaries={'msolve-f4': str(self.matrix)})['arms']
        self.assertEqual([(a['name'], a['library']) for a in f4], [('msolve-f4-gb-selected', 'msolve-f4')])
        self.assertEqual(f4[0]['argv'][f4[0]['argv'].index('--arm') + 1], 'msolve-f4')
        discovery = self.comparands(tier='discovery', comparands=dict(grobx=1))
        argv = discovery['arms'][0]['argv']
        self.assertEqual((argv[argv.index('--wall-s') + 1], argv[argv.index('--rss-bytes') + 1]),
                         ('1740', str(64 * 2**30)))

    # #2163: an arm declares its output grace, by default the job wall's slack past the solver wall
    # less the runner's reserve; a longer one raises the job wall, which bounds no score.
    def test_comparand_arms_declare_their_output_grace(self):
        tier = self.m['tiers']['selected']
        slack = tier['wall_seconds'] - tier['solver_wall_seconds'] - cm.RUNNER_RESERVE_SECONDS
        job = self.comparands()
        for arm in job['arms']:
            self.assertEqual(arm['argv'][arm['argv'].index('--output-grace-s') + 1], str(slack))
        self.assertEqual(job['run']['limits']['wall_seconds'], tier['wall_seconds'])
        long = self.comparands(output_grace_s=3600)
        argv = long['arms'][0]['argv']
        self.assertEqual((argv[argv.index('--output-grace-s') + 1], argv[argv.index('--wall-s') + 1]),
                         ('3600', str(tier['solver_wall_seconds'])))
        self.assertEqual(long['run']['limits']['wall_seconds'],
                         tier['solver_wall_seconds'] + 3600 + cm.RUNNER_RESERVE_SECONDS)
        self.assertEqual(self.comparands(output_grace_s=0)['run']['limits']['wall_seconds'], tier['wall_seconds'])
        with self.assertRaisesRegex(ValueError, 'output grace'):
            self.comparands(output_grace_s=-1)
        self.assertNotIn('--output-grace-s', cm.comparand_flags(self.m, 'selected', 'grobx'))

    # A comparand arm is refused for an unknown engine, a converting row, a missing binary or a wide team.
    def test_comparand_arm_refusals(self):
        with self.assertRaisesRegex(ValueError, 'comparands are'):
            self.comparands(comparands=dict(magma=1))
        with self.assertRaisesRegex(ValueError, 'comparands are'):
            self.comparands(comparands={})
        with self.assertRaisesRegex(ValueError, 'T-GB row'):
            self.comparands(rows=('pt-feistel-mimc-r3@w59',))
        with self.assertRaisesRegex(ValueError, 'no binary'):
            self.comparands(binaries=dict(grobx=str(self.tmp / 'absent'), msolve=str(self.matrix)))
        with self.assertRaisesRegex(ValueError, 'above 32 workers'):
            self.comparands(comparands=dict(grobx=64))
        with self.assertRaisesRegex(ValueError, 'no row'):
            self.comparands(rows=('nope',))

    # #1795: a park makes the job a whole-box session that leaves those CPUs to every other process.
    def test_rows_carry_their_own_repetitions(self):
        """`arms` and `comparand-arms` write `run.cell_repetitions` by row id, and refuse a bad one (#2728)."""
        jobs = (lambda **kw: self.job(**kw), lambda **kw: self.comparands(**kw))
        for job in jobs:
            plain = job()['run']
            self.assertEqual(plain['repetitions'], 1)
            self.assertNotIn('cell_repetitions', plain)
            rows = [i['params']['id'] for i in job()['instances']]
            names = [i['name'] for i in job()['instances']]
            count = plain['workers'][0]
            run = job(repetitions=3, cell_repetitions=[(rows[0], [count], 9)])['run']
            self.assertEqual(run['repetitions'], 3)
            self.assertEqual(run['cell_repetitions'],
                             [dict(instances=[names[0]], workers=[count], repetitions=9)])
            run = job(cell_repetitions=[(rows[0], None, 2)])['run']
            self.assertEqual(run['cell_repetitions'], [dict(instances=[names[0]], repetitions=2)])
            for bad in ([('no-such-row', None, 2)], [(rows[0], [31], 2)], [(rows[0], None, 0)],
                        [(rows[0], None, 2), (rows[0], [count], 3)]):
                with self.assertRaisesRegex(ValueError, 'cell_repetitions'):
                    job(cell_repetitions=bad)
            with self.assertRaisesRegex(ValueError, 'repetitions'):
                job(repetitions=0)

    def test_the_cell_repetitions_flag(self):
        self.assertEqual(cm._cell_repetitions('a@m31=3'), ('a@m31', None, 3))
        self.assertEqual(cm._cell_repetitions('a@m31:8,32=9'), ('a@m31', [8, 32], 9))
        for bad in ('a@m31', 'a=x', '=3', 'a:=3', 'a:x=3', 'a=0'):
            with self.assertRaises(cm.argparse.ArgumentTypeError, msg=bad):
                cm._cell_repetitions(bad)

    def test_a_park_makes_the_job_a_whole_box_session(self):
        run = self.job(workers=[32, 56], workers_reason='#1795: the seven-CCD arm', cpus='0-63,120-127',
                       park='56-63,120-127')['run']
        self.assertEqual((run['session'], run['park'], run['cpus']), ('whole-box', '56-63,120-127', '0-63,120-127'))
        self.assertNotIn('park', self.job()['run'])


if __name__ == '__main__':
    unittest.main()
