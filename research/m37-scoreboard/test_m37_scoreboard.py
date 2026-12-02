#!/usr/bin/env python3
"""#1424: the M37 reader on synthetic attempt records, and its manifests against `tools/bench-job`."""
import contextlib
import importlib.machinery
import importlib.util
import io
import json
import os
import stat
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import m37_scoreboard as m37  # noqa: E402
from m37_scoreboard import sb  # noqa: E402

DRAWS = 400
MIB = 2 ** 20
FIELDS = {'w59': (64, 'development'), 'wide64': (64, 'untouched'), 'm31': (31, 'development'),
          'babybear': (31, 'untouched'), 'koalabear': (31, 'development')}
FAMILIES = [('gen-chandrasekhar-h-12', 'R1', 'app/chandrasekhar-h'), ('katsura-12', 'R2', 'katsura'),
            ('eco-13', 'R2', 'eco'), ('mq-full-11-s0', 'R3', 'wide/dense-mq')]
PANEL = [dict(id=f'{row}@{field}', regime=regime, lineage=lineage, bits=bits, split=split,
              **({'scored': False} if field == 'koalabear' else {}))
         for row, regime, lineage in FAMILIES for field, (bits, split) in FIELDS.items()]
GROBX_S = {r['id']: 1.0 + i for i, r in enumerate(PANEL)}


def attempts(rid, arm, workers, seconds, reps=5, job='j', status='complete', **extra):
    """`reps` attempts with a small spread around `seconds`; the same rep numbers on every arm."""
    out = []
    for rep in range(reps):
        jitter = 1 + 0.004 * (rep - reps // 2)
        out.append(dict(id=rid, arm=arm, workers=workers, rep=rep, job=job, status=status,
                        call_ns=int(seconds * jitter * 1e9), contaminated=False,
                        basis_sha256='d-' + rid if status == 'complete' and not arm.startswith('grobx-cert')
                        else None, **extra))
    return out


def campaign(exact1=1.6, exact16=0.8, gated=2.0, overrides=None):
    """Every M37 arm on every row. Zeebra's times are multiples of grobx's default time, the gated
    arm is `gated` times it, and `overrides[(row, arm@workers)]` sets one cell's multiple."""
    overrides = overrides or {}
    records = []
    for rid, g in GROBX_S.items():
        mult = lambda arm, default: overrides.get((rid, arm), default)  # noqa: E731
        records += attempts(rid, 'grobx', 1, g, solver_peak_rss_bytes=100 * MIB, kernel_peak_rss_bytes=99 * MIB)
        records += attempts(rid, 'grobx-gated', 1, g * gated, modified=True)
        records += attempts(rid, 'grobx-certified', 1, g * 20, reps=1, job='c')
        records += attempts(rid, 'zeebra-exact', 1, g * mult('zeebra-exact@1', exact1),
                            call_peak_rss_bytes=140 * MIB, solver_peak_rss_bytes=180 * MIB)
        records += attempts(rid, 'zeebra-exact', 16, g * mult('zeebra-exact@16', exact16))
    return records


def score(records, panel=None):
    return m37.score_all(records, PANEL if panel is None else panel, draws=DRAWS)


class Arms(unittest.TestCase):
    # M37 has no probabilistic Zeebra arm: the timed jobs carry the exact arm and two grobx arms.
    def test_there_is_no_probabilistic_arm(self):
        self.assertEqual(m37.TIMED, ['zeebra-exact', 'grobx', 'grobx-gated'])
        self.assertNotIn('zeebra-prob', {arm for _, _, num, den, _, _ in m37.SCORES for arm, _ in (num, den)})

    # The scored pair is exact Zeebra at one worker against the gated grobx build, at each width.
    def test_the_scores_are_the_plans(self):
        by = {label: (num, den, bits, scored) for label, _, num, den, bits, scored in m37.SCORES}
        self.assertEqual(by['E31'], (('zeebra-exact', 1), ('grobx-gated', 1), 31, True))
        self.assertEqual(by['E64'], (('zeebra-exact', 1), ('grobx-gated', 1), 64, True))
        self.assertEqual(by['D31'], (('zeebra-exact', 1), ('grobx', 1), 31, False))
        self.assertEqual(by['D64'], (('zeebra-exact', 1), ('grobx', 1), 64, False))
        self.assertEqual(by['Q4b31'][:2], (('zeebra-exact', 16), ('grobx-gated', 1)))
        self.assertEqual(by['C64'][:2], (('zeebra-exact', 1), ('grobx-certified', 1)))
        self.assertEqual([label for label, *_, scored in m37.SCORES if scored], ['E31', 'E64'])


class Reader(unittest.TestCase):
    # Exact at 1.6x grobx default against the gated arm at 2x reads 0.8 and is met at both widths.
    def test_a_met_score(self):
        results = score(campaign())
        for label in ('E31', 'E64'):
            self.assertTrue(results[label]['met'], results[label]['reasons'])
            self.assertAlmostEqual(results[label]['per_regime']['R2'][0], 0.8, places=2)
        self.assertEqual(sb.verdict(results['E31']), 'met; strict dominance')

    # E31 reads the scored 31-bit rows only and E64 the 64-bit rows only.
    def test_each_score_reads_its_own_width(self):
        results = score(campaign())
        fields = lambda label: {rid.split('@')[1] for rid in results[label]['per_row']}  # noqa: E731
        self.assertEqual(fields('E31'), {'m31', 'babybear'})
        self.assertEqual(fields('E64'), {'w59', 'wide64'})
        self.assertEqual(fields('D31'), {'m31', 'babybear'})

    # A slow 31-bit row misses E31 and leaves E64 met.
    def test_a_31_bit_miss_does_not_touch_the_64_bit_score(self):
        results = score(campaign(overrides={('eco-13@m31', 'zeebra-exact@1'): 2.6}))
        self.assertFalse(results['E31']['met'])
        self.assertIn('row median above 1.1: eco-13@m31', results['E31']['reasons'])
        self.assertTrue(results['E64']['met'])

    # M36's rule is unchanged: one row above 1.10 misses although its regime's mean passes.
    def test_one_row_above_the_row_gate_misses_although_every_regime_mean_passes(self):
        results = score(campaign(exact1=1.2, overrides={('eco-13@w59', 'zeebra-exact@1'): 2.3}))
        e64 = results['E64']
        self.assertLessEqual(e64['per_regime']['R2'][0], sb.GEO_MAX)
        self.assertFalse(e64['met'])

    # A reported row never enters a score, however slow it is.
    def test_a_reported_row_is_outside_every_score(self):
        slow = {(r['id'], 'zeebra-exact@1'): 9.0 for r in PANEL if r.get('scored') is False}
        results = score(campaign(overrides=slow))
        for label, result in results.items():
            self.assertFalse([rid for rid in result['per_row'] if rid.endswith('@koalabear')], label)
        self.assertTrue(results['E31']['met'], results['E31']['reasons'])

    # The default-route score is the same Zeebra arm over grobx's default: 1.6, a miss.
    def test_the_default_route_score_is_read_against_grobx_default(self):
        d64 = score(campaign())['D64']
        self.assertAlmostEqual(d64['per_regime']['R1'][0], 1.6, places=2)
        self.assertFalse(d64['met'])

    # Q4b is sixteen workers against the gated arm at one: 0.8 / 2.0.
    def test_q4b_is_sixteen_workers_against_the_gated_arm(self):
        self.assertAlmostEqual(score(campaign())['Q4b31']['per_regime']['R3'][0], 0.4, places=2)

    # A certified arm stopped at its deadline reads R < 0.5, as M36 read it.
    def test_a_truncated_certified_arm_is_R_below_one_half(self):
        records = [r for r in campaign() if r['arm'] != 'grobx-certified']
        for rid, g in GROBX_S.items():
            deadline = 2 * g * 1.6
            records += attempts(rid, 'grobx-certified', 1, deadline, reps=1, job='c', status='stopped',
                                deadline_ns=int(deadline * 1e9))
        c31 = score(records)['C31']
        self.assertTrue(all(kind == 'truncated' for kind, _ in c31['per_row'].values()))
        self.assertAlmostEqual(c31['per_regime']['R2'][0], sb.TRUNCATED_R)

    # A split restricts every score to its rows: the untouched 31-bit rows are BabyBear's.
    def test_a_split_reads_only_its_rows(self):
        untouched = [r for r in PANEL if r['split'] == 'untouched']
        results = score(campaign(), untouched)
        self.assertEqual({rid.split('@')[1] for rid in results['E31']['per_row']}, {'babybear'})
        self.assertEqual({rid.split('@')[1] for rid in results['E64']['per_row']}, {'wide64'})

    # A score whose arms have no attempt on its rows is unread, not missed.
    def test_a_score_without_attempts_is_unread(self):
        records = [r for r in campaign() if r['arm'] != 'grobx-certified']
        self.assertEqual(sb.verdict(score(records)['C31']), 'not read (no attempts)')


class Reported(unittest.TestCase):
    # KoalaBear rows are read as ratios in their own table, against both grobx arms.
    def test_reported_rows_have_their_own_table(self):
        rows = m37.reported(sb.Rows(campaign()), PANEL, draws=DRAWS)
        self.assertEqual({rid.split('@')[1] for rid in rows}, {'koalabear'})
        kind, ci = rows['katsura-12@koalabear']['gated']
        self.assertEqual(kind, 'ratio')
        self.assertAlmostEqual(ci.median, 0.8, places=2)
        self.assertAlmostEqual(rows['katsura-12@koalabear']['default'][1].median, 1.6, places=2)

    # The rendered page names every score, says which are scored, and tables KoalaBear apart.
    def test_render_names_every_score_and_the_reported_field(self):
        text = m37.render(campaign(), PANEL, draws=DRAWS)
        for label, *_ in m37.SCORES:
            self.assertIn(f'| {label} |', text)
        self.assertIn('Scored: E31, E64.', text)
        head, tail = text.split('## Reported, not scored: KoalaBear')
        self.assertNotIn('@koalabear', head)
        self.assertIn('`eco-13@koalabear`', tail)


class Z0(unittest.TestCase):
    # The Zeebra time at a gated ratio of 1.00 is the gated arm's median, beside Zeebra's own median.
    def test_the_target_time_is_the_gated_arms_median(self):
        targets = m37.z0_targets(sb.Rows(campaign()), PANEL)
        rid = 'katsura-12@m31'
        self.assertAlmostEqual(targets[rid]['zeebra_s'], GROBX_S[rid] * 1.6, places=6)
        self.assertAlmostEqual(targets[rid]['target_s'], GROBX_S[rid] * 2.0, places=6)
        self.assertAlmostEqual(targets[rid]['factor'], 0.8, places=6)
        self.assertEqual(set(targets), set(GROBX_S), 'reported rows have a target too')

    # A row either side did not finish has no target; its Zeebra median is still shown.
    def test_an_incomplete_gated_arm_leaves_no_target(self):
        rid = 'eco-13@w59'
        records = [r for r in campaign() if not (r['id'] == rid and r['arm'] == 'grobx-gated')]
        target = m37.z0_targets(sb.Rows(records), PANEL)[rid]
        self.assertIsNone(target['target_s'])
        self.assertIsNone(target['factor'])
        self.assertIsNotNone(target['zeebra_s'])

    # A contaminated attempt is not a sample of either median.
    def test_contaminated_attempts_are_not_samples(self):
        rid = 'eco-13@w59'
        records = campaign() + [dict(r, call_ns=r['call_ns'] * 50, contaminated=True, rep=99)
                                for r in attempts(rid, 'zeebra-exact', 1, 1.0, reps=1)]
        self.assertAlmostEqual(m37.z0_targets(sb.Rows(records), PANEL)[rid]['zeebra_s'], GROBX_S[rid] * 1.6,
                               places=6)


class Memory(unittest.TestCase):
    # The memory rows are the plan's four systems at every scored field, and no KoalaBear row.
    def test_the_memory_rows_are_the_plans_at_scored_fields(self):
        table = m37.memory_table(campaign(), PANEL)
        self.assertEqual({rid.split('@')[0] for rid in table},
                         {'eco-13', 'gen-chandrasekhar-h-12', 'katsura-12'})
        self.assertEqual({rid.split('@')[1] for rid in table}, {'w59', 'wide64', 'm31', 'babybear'})

    # M is the library's call peak from Zeebra's reply over grobx's whole-process peak from the journal.
    def test_the_ratio_is_library_peak_over_grobx_process_peak(self):
        row = m37.memory_table(campaign(), PANEL)['eco-13@m31']
        self.assertEqual((row['zeebra_library'], row['zeebra_process'], row['grobx_process']),
                         (140 * MIB, 180 * MIB, 100 * MIB))
        self.assertAlmostEqual(row['ratio'], 1.4)
        self.assertEqual(row['grobx_basis'], ['solver_peak_rss_bytes'])
        self.assertEqual((row['n_zeebra'], row['n_grobx']), (5, 5))

    # The figures are medians over a row's complete attempts, at one worker only.
    def test_the_figures_are_medians_at_one_worker(self):
        rid = 'eco-13@m31'
        records = []
        for r in campaign():
            if r['id'] == rid and r['arm'] == 'zeebra-exact':
                r = dict(r, call_peak_rss_bytes=(900 if r['workers'] == 16 else 100 + 20 * r['rep']) * MIB)
            records.append(r)
        self.assertEqual(m37.memory_table(records, PANEL)[rid]['zeebra_library'], 140 * MIB)

    # Without GNU time's figure, grobx's own VmHWM stands in and the row says so; the tree bound never does.
    def test_grobx_falls_back_to_its_own_high_water_mark(self):
        rid = 'katsura-12@w59'
        records = [dict(r, solver_peak_rss_bytes=None, peak_rss_bytes=999 * MIB)
                   if r['id'] == rid and r['arm'] == 'grobx' else r for r in campaign()]
        row = m37.memory_table(records, PANEL)[rid]
        self.assertEqual((row['grobx_process'], row['grobx_basis']), (99 * MIB, ['kernel_peak_rss_bytes']))

    # #1476: a reply that reports grobx's peak at the call's return is read by it, not by the process.
    def test_grobx_is_read_at_the_calls_return_when_the_reply_has_it(self):
        rid = 'katsura-12@w59'
        records = [dict(r, call_peak_rss_bytes=70 * MIB) if r['id'] == rid and r['arm'] == 'grobx' else r
                   for r in campaign()]
        row = m37.memory_table(records, PANEL)[rid]
        self.assertEqual((row['grobx_process'], row['grobx_basis']), (70 * MIB, ['call_peak_rss_bytes']))
        self.assertAlmostEqual(row['ratio'], 2.0)
        self.assertIn('| 5/5 (call_peak_rss_bytes) |', m37.render_memory(m37.memory_table(records, PANEL)))

    # A row with no complete attempt on one side has no ratio, and a stopped attempt is not a sample.
    def test_an_incomplete_side_has_no_ratio(self):
        rid = 'eco-13@wide64'
        records = [dict(r, status='stopped') if r['id'] == rid and r['arm'] == 'grobx' else r
                   for r in campaign()]
        row = m37.memory_table(records, PANEL)[rid]
        self.assertIsNone(row['grobx_process'])
        self.assertIsNone(row['ratio'])
        self.assertEqual(row['zeebra_library'], 140 * MIB)

    # The rendered table names the reply key it read and flags a row above the provisional 1.5x.
    def test_render_names_the_key_and_the_provisional_gate(self):
        records = [dict(r, call_peak_rss_bytes=200 * MIB) if r['id'] == 'eco-13@m31' and 'call_peak_rss_bytes' in r
                   else r for r in campaign()]
        text = m37.render_memory(m37.memory_table(records, PANEL))
        self.assertIn('`call_peak_rss_bytes`', text)
        self.assertIn('| `eco-13@m31` | 200.0 | 180.0 | 100.0 | 2.00 | above 1.5 |', text)
        self.assertIn('| `katsura-12@w59` | 140.0 | 180.0 | 100.0 | 1.40 | within 1.5 |', text)


def bench_job():
    path = ROOT / 'tools' / 'bench-job'
    loader = importlib.machinery.SourceFileLoader('bench_job', str(path))
    spec = importlib.util.spec_from_loader('bench_job', loader)
    module = importlib.util.module_from_spec(spec)
    loader.exec_module(module)
    return module


class Manifests(unittest.TestCase):
    """The manifests pass `tools/bench-job`'s own validation and carry M37's arms."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        tmp = Path(cls.tmp.name)
        catalog = json.loads((ROOT / 'research/m34-public-corpus/catalog.json').read_text())
        chosen = [r for r in catalog if r['id'] in ('sd-geometry-heron-1@p31', 'sd-geometry-heron-1@p64')]
        assert len(chosen) == 2
        (tmp / 'catalog.json').write_text(json.dumps(chosen))
        cls.panel = dict(rows=[
            dict(id='sd-geometry-heron-1@p31', regime='R4', lineage='heron', split='development', bits=31,
                 scored=False),
            dict(id='sd-geometry-heron-1@p64', regime='R4', lineage='heron', split='untouched', bits=64)])
        (tmp / 'panel.json').write_text(json.dumps(cls.panel))
        for exe in ('m34_matrix', 'grobx-driver', 'grobx-driver-gated', 'msolve'):
            (tmp / exe).write_text('#!/bin/sh\n')
            (tmp / exe).chmod(stat.S_IRWXU)
        times = attempts('sd-geometry-heron-1@p31', 'zeebra-exact', 1, 5.0, reps=1) \
            + attempts('sd-geometry-heron-1@p64', 'zeebra-exact', 1, 90.0, reps=1)
        sb.write_jsonl(tmp / 'times.jsonl', times)
        cls.times = [str(tmp / 'times.jsonl')]
        sb.write_inputs(cls.panel, tmp / 'catalog.json', tmp / 'inputs', cls.times)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def manifest(self, job, **extra):
        tmp = Path(self.tmp.name)
        argv = ['manifest', '--panel', str(tmp / 'panel.json'), '--inputs', str(tmp / 'inputs'), '--job', job,
                '--zeebra', str(tmp / 'm34_matrix'), '--zeebra-commit', 'b05ff631',
                '--grobx', str(tmp / 'grobx-driver'), '--grobx-gated', str(tmp / 'grobx-driver-gated'),
                '--gated-patch', 'ab' * 32, '--msolve', str(tmp / 'msolve'), '--agent', 'test@test',
                '--mode', 'dev', '--cpus', '0-15', '--times', *self.times]
        a = m37.parser().parse_args(argv)
        vars(a).update(extra)
        m = m37.manifest(a)
        bench_job().validate(m)
        return m

    # The timed jobs carry the exact arm at 1 and 16 workers and the two grobx arms at 1, split at 60 s.
    def test_the_timed_jobs_carry_four_cells_and_no_probabilistic_arm(self):
        short, long_ = self.manifest('r-5'), self.manifest('r-3')
        self.assertEqual([i['params']['id'] for i in short['instances']], ['sd-geometry-heron-1@p31'])
        self.assertEqual([i['params']['id'] for i in long_['instances']], ['sd-geometry-heron-1@p64'])
        self.assertEqual((short['run']['repetitions'], long_['run']['repetitions']), (5, 3))
        cells = sorted((arm['name'], w) for arm in short['arms'] for w in arm['workers'])
        self.assertEqual(cells, [('grobx', 1), ('grobx-gated', 1), ('zeebra-exact', 1), ('zeebra-exact', 16)])
        exact = next(arm for arm in short['arms'] if arm['name'] == 'zeebra-exact')
        self.assertEqual(exact['argv'][-2:], ['--engine', 'adaptive'])
        gated = next(arm for arm in short['arms'] if arm['name'] == 'grobx-gated')
        self.assertEqual((gated['configuration'], gated['patch_sha256']), ('modified', 'ab' * 32))

    # The profile defaults to `release`, and every Rust arm of a job declares the one profile asked for.
    def test_every_rust_arm_declares_one_profile_defaulting_to_release(self):
        for profile, extra in (('release', {}), ('release-fat', dict(profile='release-fat'))):
            for job in ('probe', 'r-5', 'certified'):
                arms = self.manifest(job, **extra)['arms']
                self.assertEqual({arm['build']['profile'] for arm in arms}, {profile}, job)

    # The job belongs to #1424 and is a publication job unless told otherwise.
    def test_the_context_is_m37s(self):
        tmp = Path(self.tmp.name)
        a = m37.parser().parse_args(['manifest', '--panel', 'p', '--inputs', 'i', '--job', 'probe', '--zeebra', 'z',
                                     '--zeebra-commit', 'c', '--grobx', 'g', '--grobx-gated', 'gg',
                                     '--gated-patch', 'x', '--agent', 'a'])
        self.assertEqual((a.issue, a.mode, a.profile, a.exact), (1424, 'publication', 'release', '--engine adaptive'))
        self.assertEqual(self.manifest('probe')['context']['issue'], 1424)
        self.assertTrue((tmp / 'inputs').is_dir())

    # The probe is Zeebra exact at one worker, once, on reported rows as well as scored ones.
    def test_the_probe_is_zeebra_exact_at_one_worker_on_every_row(self):
        m = self.manifest('probe')
        self.assertEqual([(a['name'], a['workers']) for a in m['arms']], [('zeebra-exact', [1])])
        self.assertEqual(len(m['instances']), 2)
        self.assertEqual(m['run']['repetitions'], 1)

    # The certified arm runs alone, once.
    def test_the_certified_arm_runs_once(self):
        m = self.manifest('certified')
        self.assertEqual(([a['name'] for a in m['arms']], m['run']['repetitions']), (['grobx-certified'], 1))

    # `--split` restricts a job to one split of the panel.
    def test_a_split_restricts_a_job_to_its_rows(self):
        self.assertEqual([i['params']['id'] for i in self.manifest('probe', split='untouched')['instances']],
                         ['sd-geometry-heron-1@p64'])
        self.assertEqual([i['params']['id'] for i in self.manifest('probe', split='development')['instances']],
                         ['sd-geometry-heron-1@p31'])

    # The comparand job is M36's: three msolve arms on 31-bit rows, Groebner.jl on every row when asked.
    def test_the_comparand_job_is_m36s(self):
        m = self.manifest('comparands')
        self.assertEqual([(a['name'], a['workers'], a['argv'][-1]) for a in m['arms']],
                         [('msolve-exact', [1, 16], '2'), ('msolve-prob-42', [1, 16], '42'),
                          ('msolve-prob-44', [1, 16], '44')])
        self.assertEqual([i['params']['id'] for i in m['instances']], ['sd-geometry-heron-1@p31'])
        tmp = Path(self.tmp.name)
        launcher = sb.write_groebner_jl_launcher(tmp / 'groebner-jl.sh', '/opt/julia/bin/julia', '/opt/depot')
        by = {a['name']: a for a in self.manifest('comparands', groebner_jl=launcher)['arms']}
        self.assertEqual(len(by['groebner-jl-certified']['instances']), 2)

    # `extend` adds repetitions of the three timed arms to the rows named.
    def test_extend_adds_repetitions_to_the_named_rows(self):
        m = self.manifest('extend', rows='sd-geometry-heron-1@p64', reps=4)
        self.assertEqual([i['params']['id'] for i in m['instances']], ['sd-geometry-heron-1@p64'])
        self.assertEqual(m['run']['repetitions'], 4)
        self.assertEqual(sorted(a['name'] for a in m['arms']), ['grobx', 'grobx-gated', 'zeebra-exact'])

    # M36's plain-only job has no M37 arm to pair, so the M37 parser does not offer it.
    def test_the_plain_job_is_not_offered(self):
        with self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
            m37.parser().parse_args(['manifest', '--panel', 'p', '--inputs', 'i', '--job', 'plain', '--zeebra', 'z',
                                     '--zeebra-commit', 'c', '--grobx', 'g', '--grobx-gated', 'gg',
                                     '--gated-patch', 'x', '--agent', 'a'])


class Extract(unittest.TestCase):
    # M36's reply parser keeps the two memory figures the M37 table reads.
    def test_replies_keep_their_memory_figures(self):
        reply = json.dumps(dict(status='complete', call_ns=7, basis_sha256='ef' * 32, route='SigF4',
                                call_peak_rss_bytes=123, peak_rss_bytes=456)).encode()
        self.assertEqual(sb.parse_reply('zeebra-exact', reply, record=None)[3]['call_peak_rss_bytes'], 123)
        stopped = json.dumps(dict(stopped='wall', solve_ns=5, input=dict(wall_ns=9),
                                  kernel_peak_rss_bytes=789)).encode()
        self.assertEqual(sb.parse_reply('grobx', stopped, record=None)[3]['kernel_peak_rss_bytes'], 789)


if __name__ == '__main__':
    os.environ.setdefault('PYTHONHASHSEED', '0')
    unittest.main()
