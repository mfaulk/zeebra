#!/usr/bin/env python3
"""#1331: the M36 reader on synthetic attempt records, and the manifests against `tools/bench-job`."""
import argparse
import importlib.machinery
import importlib.util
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
import scoreboard as sb  # noqa: E402

DRAWS = 400
# Three regimes, four lineages: R2 holds two, as Katsura and Eco do.
PANEL = [
    dict(id='ch-11@p64', regime='R1', lineage='chandrasekhar-h', bits=64, split='development'),
    dict(id='ch-12@p64', regime='R1', lineage='chandrasekhar-h', bits=64, split='untouched'),
    dict(id='katsura-12@p64', regime='R2', lineage='katsura', bits=64, split='development'),
    dict(id='eco-12@p64', regime='R2', lineage='eco', bits=64, split='development'),
    dict(id='mq-11@p31', regime='R3', lineage='mq', bits=31, split='development'),
]
GROBX_S = {'ch-11@p64': 1.0, 'ch-12@p64': 5.0, 'katsura-12@p64': 3.6, 'eco-12@p64': 1.5, 'mq-11@p31': 2.0}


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


def campaign(prob1=0.9, exact1=1.2, prob16=0.5, exact16=0.6, gated=2.0, overrides=None, bound=2.0 ** -40):
    """Every arm on every row: each Zeebra arm a fixed multiple of grobx's default time, except where
    `overrides[(row, arm@workers)]` sets the multiple. The certified arm completes at 20x grobx."""
    overrides = overrides or {}
    records = []
    for rid, g in GROBX_S.items():
        mult = lambda arm, default: overrides.get((rid, arm), default)  # noqa: E731
        records += attempts(rid, 'grobx', 1, g)
        records += attempts(rid, 'grobx-gated', 1, g * gated, modified=True)
        records += attempts(rid, 'grobx-certified', 1, g * 20, reps=1, job='c')
        records += attempts(rid, 'zeebra-exact', 1, g * mult('zeebra-exact@1', exact1))
        records += attempts(rid, 'zeebra-exact', 16, g * mult('zeebra-exact@16', exact16))
        records += attempts(rid, 'zeebra-prob', 1, g * mult('zeebra-prob@1', prob1), failure_bound=bound)
        records += attempts(rid, 'zeebra-prob', 16, g * mult('zeebra-prob@16', prob16), failure_bound=bound)
    return records


def score(records, panel=PANEL):
    return sb.score_all(records, panel, draws=DRAWS)


class Reader(unittest.TestCase):
    def test_a_met_score(self):
        results = score(campaign())
        self.assertTrue(results['Q1']['met'], results['Q1']['reasons'])
        self.assertEqual(sb.verdict(results['Q1']), 'met; strict dominance')
        for regime, (est, lo, hi, complete) in results['Q1']['per_regime'].items():
            self.assertTrue(complete)
            self.assertAlmostEqual(est, 0.9, places=2)
        # Q2b: exact Zeebra at 1.2x grobx default against the gated arm at 2x is 0.6.
        self.assertTrue(results['Q2b']['met'])
        self.assertAlmostEqual(results['Q2b']['per_regime']['R1'][0], 0.6, places=2)

    def test_one_row_above_the_row_gate_misses_although_every_regime_mean_passes(self):
        records = campaign(prob1=0.8, overrides={('eco-12@p64', 'zeebra-prob@1'): 1.2})
        q1 = score(records)['Q1']
        self.assertLessEqual(q1['per_regime']['R2'][0], sb.GEO_MAX)
        self.assertFalse(q1['met'])
        self.assertIn('row median above 1.1: eco-12@p64', q1['reasons'])

    def test_a_regime_mean_above_one_misses(self):
        q1 = score(campaign(prob1=1.04))['Q1']
        self.assertFalse(q1['met'])
        self.assertTrue(any('geometric mean' in r for r in q1['reasons']))

    def test_an_incomplete_row_is_a_miss_and_its_regime_reads_completed_rows_only(self):
        records = [r for r in campaign() if not (r['id'] == 'ch-12@p64' and r['arm'] == 'grobx')]
        records += attempts('ch-12@p64', 'grobx', 1, 300, status='stopped')
        q1 = score(records)['Q1']
        self.assertFalse(q1['met'])
        self.assertEqual(q1['per_row']['ch-12@p64'][0], 'incomplete')
        self.assertFalse(q1['per_regime']['R1'][3], 'R1 is marked as read on a subset')
        self.assertIn('incomplete: ch-12@p64', q1['reasons'])
        # A contaminated completion is not a sample either.
        records = [dict(r, contaminated=True) if r['id'] == 'mq-11@p31' and r['arm'] == 'grobx' else r
                   for r in campaign()]
        self.assertEqual(score(records)['Q1']['per_row']['mq-11@p31'][0], 'incomplete')

    def test_a_truncated_certified_arm_is_R_below_one_half(self):
        records = [r for r in campaign() if r['arm'] != 'grobx-certified']
        for rid, g in GROBX_S.items():
            deadline = 2 * g * 1.2  # twice Zeebra exact's median
            records += attempts(rid, 'grobx-certified', 1, deadline, reps=1, job='c', status='stopped',
                                deadline_ns=int(deadline * 1e9))
        results = score(records)
        q2a = results['Q2a']
        self.assertTrue(all(kind == 'truncated' for kind, _ in q2a['per_row'].values()))
        self.assertTrue(q2a['met'], q2a['reasons'])
        self.assertAlmostEqual(q2a['per_regime']['R2'][0], sb.TRUNCATED_R)
        self.assertIn('< 0.5 (certified truncated)', sb.render(results, PANEL))
        # A certified attempt that stopped early, on memory say, is not a truncation: incomplete.
        early = [dict(r, call_ns=r['call_ns'] // 4) if r['arm'] == 'grobx-certified' else r for r in records]
        self.assertEqual(score(early)['Q2a']['per_row']['eco-12@p64'][0], 'incomplete')

    def test_a_completed_certified_arm_is_an_ordinary_ratio(self):
        q2a = score(campaign())['Q2a']
        kind, ci = q2a['per_row']['katsura-12@p64']
        self.assertEqual(kind, 'ratio')
        self.assertAlmostEqual(ci.median, 1.2 / 20, places=3)

    def test_q3_second_condition_passes_on_two_families(self):
        q3 = score(campaign(prob16=0.5, exact16=0.6))['Q3']
        passed, families = q3['condition']
        self.assertTrue(passed, '0.5 / 0.6 = 0.83 on every family')
        self.assertAlmostEqual(families['eco'][0], 0.5 / 0.6, places=2)
        self.assertEqual(sb.verdict(q3), 'met; strict dominance')

    def test_q3_second_condition_failing_reports_the_exact_engine(self):
        q3 = score(campaign(prob16=0.58, exact16=0.6))['Q3']
        passed, _ = q3['condition']
        self.assertFalse(passed)
        self.assertTrue(q3['met'], 'the probabilistic arm itself beats grobx')
        self.assertTrue(sb.verdict(q3).startswith('met by the exact engine'))
        # Two families at 0.80 and the rest at 0.97 pass.
        overrides = {(rid, 'zeebra-prob@16'): 0.48 for rid in ('katsura-12@p64', 'eco-12@p64')}
        q3 = score(campaign(prob16=0.58, exact16=0.6, overrides=overrides))['Q3']
        self.assertTrue(q3['condition'][0])
        self.assertEqual(sb.verdict(q3), 'met; strict dominance')

    def test_a_probabilistic_arm_must_state_a_bound_within_the_target(self):
        records = [dict(r, failure_bound=None) if r['arm'] == 'zeebra-prob' and r['id'] == 'mq-11@p31' else r
                   for r in campaign()]
        q1 = score(records)['Q1']
        self.assertFalse(q1['met'])
        self.assertIn('bound unstated: mq-11@p31', q1['reasons'])
        # 2^-31 meets the 31-bit target, 2^-30, and misses the 64-bit one, 2^-32.
        q1 = score(campaign(bound=2.0 ** -31))['Q1']
        self.assertFalse(q1['met'])
        self.assertTrue(any('above the target' in r for r in q1['reasons']))
        q1 = score(campaign(bound=2.0 ** -31), panel=[r for r in PANEL if r['bits'] == 31])['Q1']
        self.assertTrue(q1['met'], q1['reasons'])

    def test_disagreeing_bases_miss(self):
        records = [dict(r, basis_sha256='other') if r['arm'] == 'zeebra-prob' and r['id'] == 'eco-12@p64'
                   and r['rep'] == 0 else r for r in campaign()]
        q1 = score(records)['Q1']
        self.assertFalse(q1['met'])
        self.assertIn('eco-12@p64: bases disagree', q1['reasons'])

    def test_point_solving_is_unread_without_its_arms(self):
        results = score(campaign())
        self.assertEqual(sb.verdict(results['P']), 'not read (no attempts)')

    def test_pairing_is_by_job_and_repetition(self):
        # Two jobs of five repetitions each: ten pairs, not five.
        records = campaign() + [dict(r, job='k') for r in campaign() if r['arm'] in ('grobx', 'zeebra-prob')]
        kind, ci = score(records)['Q1']['per_row']['eco-12@p64']
        self.assertEqual((kind, ci.n, ci.n_ref), ('ratio', 10, 10))

    def test_straddling_rows_are_listed(self):
        records = campaign(overrides={('eco-12@p64', 'zeebra-prob@1'): 1.10})
        self.assertEqual(sb.straddling(score(records)['Q1']), ['eco-12@p64'])

    def test_render_names_every_score(self):
        text = sb.render(score(campaign()), PANEL)
        for label in ('Q1', 'Q2a', 'Q2b', 'Q3', 'Q4a', 'Q4b', 'P'):
            self.assertIn(f'| {label} |', text)


class GrobxReplies(unittest.TestCase):
    """#1332: a grobx arm counts only when its run reports what the arm claims."""
    RUN = ('0.1 call entry=groebner\n0.2 run number=1 role=call engine=signature engine-by=signatures '
           'field=gf64 reduce={} handover=on why=start\n')

    def reply(self, reduce='rows reduce-by=research-gate', draws=0, digest='ab' * 32, modified=True):
        out = dict(report=self.RUN.format(reduce), stopped=None, solve_ns=5, basis='', input=dict(wall_ns=9),
                   research_gates=dict(random_tests=False, draws=draws),
                   research_identity=json.dumps(dict(digest=digest)))
        if modified:
            out['configuration'] = 'modified'
        return json.dumps(out).encode()

    def parse(self, arm, stdout, patch='ab' * 32):
        return sb.parse_reply(arm, stdout, record=None, patch=patch)

    # #1476: a digest-only reply is read by the driver's digest, with no basis text to parse.
    def test_a_digest_only_reply_is_read_by_the_drivers_digest(self):
        reply = json.loads(self.reply())
        reply.update(basis=None, basis_reduced_v1='cd' * 32, call_peak_rss_bytes=456)
        status, call_ns, digest, extra = self.parse('grobx-gated', json.dumps(reply).encode())
        self.assertEqual((status, call_ns, digest), ('complete', 5, 'cd' * 32))
        self.assertEqual(extra['call_peak_rss_bytes'], 456)

    # #1476: a digest-only reply from a driver that predates the digest is not a result.
    def test_a_digest_only_reply_without_the_digest_is_unparsed(self):
        reply = dict(json.loads(self.reply()), basis=None)
        self.assertEqual(self.parse('grobx-gated', json.dumps(reply).encode())[:3], ('unparsed', 5, None))

    def test_a_gated_reply_that_drew_or_tested_is_unobserved(self):
        status, _, digest, extra = self.parse('grobx-gated', self.reply(draws=2))
        self.assertEqual((status, digest, extra['unobserved']), ('unobserved', None, '2 random draws'))
        status, _, _, extra = self.parse('grobx-gated', self.reply(reduce='tests'))
        self.assertEqual((status, extra['unobserved']), ('unobserved', 'run took tests'))

    def test_a_gated_reply_from_another_patch_is_unobserved(self):
        status, _, _, extra = self.parse('grobx-gated', self.reply(digest='cd' * 32))
        self.assertEqual(status, 'unobserved')
        self.assertIn('is not the manifest', extra['unobserved'])

    def test_a_stock_arm_refuses_the_modified_build(self):
        status, _, _, extra = self.parse('grobx', self.reply(reduce='tests'), patch=None)
        self.assertEqual((status, extra['unobserved']), ('unobserved', 'a modified build on a stock arm'))

    # #1334: m34_matrix's probabilistic arm states its bound as decimal text, which reads as a number.
    def test_a_probabilistic_bound_is_read_from_its_decimal_text(self):
        reply = json.dumps(dict(status='complete', call_ns=7, basis_sha256='ef' * 32, route='MonteCarlo',
                                failure_bound='2.3283064365386963e-10')).encode()
        _, _, digest, extra = sb.parse_reply('zeebra-prob', reply, record=None)
        self.assertEqual((digest, extra['failure_bound']), ('ef' * 32, 2 ** -32))
        absent = json.dumps(dict(status='complete', call_ns=7, basis_sha256='ef' * 32)).encode()
        self.assertIsNone(sb.parse_reply('zeebra-prob', absent, record=None)[3]['failure_bound'])

    def test_an_unobserved_attempt_is_not_a_sample(self):
        records = [dict(r, status='unobserved') if r['arm'] == 'grobx-gated' and r['id'] == 'eco-12@p64' else r
                   for r in campaign()]
        self.assertEqual(score(records)['Q2b']['per_row']['eco-12@p64'][0], 'incomplete')


def bench_job():
    path = ROOT / 'tools' / 'bench-job'
    loader = importlib.machinery.SourceFileLoader('bench_job', str(path))
    spec = importlib.util.spec_from_loader('bench_job', loader)
    module = importlib.util.module_from_spec(spec)
    loader.exec_module(module)
    return module


class Comparands(unittest.TestCase):
    """#1335: msolve's exact and probabilistic arms, and a guarantee class on every arm."""
    RECORD = dict(variables=['x', 'y'], field=dict(characteristic='101'), order='grevlex')

    def test_an_msolve_reply_is_digested_from_its_basis_text_and_has_no_library_clock(self):
        text = b'#Reduced Groebner basis data\n#---\n#field characteristic: 101\n[1*x^1+100*y^1,\n1*y^2+100]:\n'
        status, call_ns, digest, extra = sb.parse_reply('msolve-prob-44', text, self.RECORD)
        self.assertEqual((status, call_ns, extra['clock']), ('complete', None, 'process'))
        other = b'[1*y^2+100,\n1*x^1+100*y^1]:\n'
        self.assertEqual(digest, sb.parse_reply('msolve-exact', other, self.RECORD)[2])
        self.assertEqual(sb.parse_reply('msolve-exact', b'msolve: out of memory\n', self.RECORD)[0], 'unparsed')

    def test_every_arm_has_a_guarantee_class_and_no_class_mixes_exact_with_probabilistic(self):
        arms = {arm for arm, _ in sb.ARMS} | set(sb.MSOLVE) | set(sb.GROEBNER_JL) | {sb.GROBX_PLAIN}
        self.assertEqual(arms, set(sb.GUARANTEE))
        self.assertEqual(sb.GUARANTEE['zeebra-prob'], 'probabilistic, bound stated')
        for arm in ('grobx', 'msolve-prob-42', 'msolve-prob-44', 'groebner-jl'):
            self.assertEqual(sb.GUARANTEE[arm], 'probabilistic, no bound stated')
        for arm in ('zeebra-exact', 'grobx-gated', 'grobx-certified', 'msolve-exact',
                    'groebner-jl-certified'):
            self.assertEqual(sb.GUARANTEE[arm], 'exact')


class Manifests(unittest.TestCase):
    """The manifests pass `tools/bench-job`'s own validation, with the rule-4 arms and rule-5 counts."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        tmp = Path(cls.tmp.name)
        catalog = json.loads((ROOT / 'research/m34-public-corpus/catalog.json').read_text())
        chosen = [r for r in catalog if r['id'] in ('sd-geometry-heron-1@p31', 'sd-geometry-heron-1@p64')]
        assert len(chosen) == 2
        (tmp / 'catalog.json').write_text(json.dumps(chosen))
        cls.panel = dict(rows=[dict(id=r['id'], regime='R4', lineage='heron', split='development',
                                    bits=31 if r['id'].endswith('p31') else 64) for r in chosen])
        (tmp / 'panel.json').write_text(json.dumps(cls.panel))
        for exe in ('m34_matrix', 'grobx-driver', 'grobx-driver-gated', 'msolve'):
            (tmp / exe).write_text('#!/bin/sh\n')
            (tmp / exe).chmod(stat.S_IRWXU)
        # The p31 row is short and the p64 row long, by the probe's times.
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
        a = argparse.Namespace(panel=tmp / 'panel.json', inputs=tmp / 'inputs', job=job,
                               zeebra=tmp / 'm34_matrix', zeebra_commit='b05ff631',
                               exact='--engine adaptive', probabilistic='--engine adaptive --probabilistic',
                               grobx=tmp / 'grobx-driver', grobx_gated=tmp / 'grobx-driver-gated',
                               gated_patch='ab' * 32, times=self.times, rows=None, reps=None,
                               mode='dev', issue=1321, agent='test@test', cpus='0-15',
                               msolve=tmp / 'msolve', profile='release')
        vars(a).update(extra)
        m = sb.manifest(a)
        bench_job().validate(m)
        return m

    # Every Rust arm declares the cargo profile the manifest was asked for, in its profile and its recipe (#1459).
    def test_arms_declare_the_requested_profile(self):
        for profile in ('release', 'release-fat'):
            arms = self.manifest('r-5', profile=profile)['arms']
            rust = [arm for arm in arms if arm['name'].startswith(('zeebra', 'grobx'))]
            self.assertTrue(rust)
            self.assertEqual({arm['build']['profile'] for arm in rust}, {profile})
            self.assertTrue(all(f'--profile {profile} ' in arm['build']['recipe']
                                for arm in rust if arm['name'].startswith('zeebra')))

    def test_r5_and_r3_split_rows_at_60_seconds_and_carry_six_timed_arm_cells(self):
        short, long_ = self.manifest('r-5'), self.manifest('r-3')
        self.assertEqual([i['params']['id'] for i in short['instances']], ['sd-geometry-heron-1@p31'])
        self.assertEqual([i['params']['id'] for i in long_['instances']], ['sd-geometry-heron-1@p64'])
        self.assertEqual((short['run']['repetitions'], long_['run']['repetitions']), (5, 3))
        cells = sorted((arm['name'], w) for arm in short['arms'] for w in arm['workers'])
        self.assertEqual(cells, [('grobx', 1), ('grobx-gated', 1), ('zeebra-exact', 1), ('zeebra-exact', 16),
                                 ('zeebra-prob', 1), ('zeebra-prob', 16)])
        gated = next(arm for arm in short['arms'] if arm['name'] == 'grobx-gated')
        self.assertEqual(gated['configuration'], 'modified')
        self.assertIn('ab' * 32, gated['build']['comparand'])
        self.assertEqual(gated['patch_sha256'], 'ab' * 32)
        prob = next(arm for arm in short['arms'] if arm['name'] == 'zeebra-prob')
        self.assertIn('--probabilistic', prob['argv'])

    def test_the_certified_arm_runs_once_to_twice_zeebras_median(self):
        m = self.manifest('certified')
        self.assertEqual([a['name'] for a in m['arms']], ['grobx-certified'])
        self.assertEqual(m['run']['repetitions'], 1)
        tmp = Path(self.tmp.name)
        request = json.loads((tmp / 'inputs/p64/sd-geometry-heron-1/grobx-certified.json').read_text())
        self.assertEqual(request['wall_ns'], int(180 * 1e9))
        self.assertTrue(request['digest_only'])

    # #1476: the default, gated and plain arms ask for the digest too, so no journal keeps a basis.
    def test_every_grobx_request_is_digest_only(self):
        self.manifest('certified')
        row = Path(self.tmp.name) / 'inputs/p64/sd-geometry-heron-1'
        for name in ('grobx.json', 'grobx-plain.json', 'grobx-certified.json'):
            self.assertTrue(json.loads((row / name).read_text())['digest_only'], name)

    def test_a_row_zeebra_did_not_finish_gets_the_certified_arm_to_the_cap(self):
        with tempfile.TemporaryDirectory() as out:
            times = Path(out, 'times.jsonl')
            sb.write_jsonl(times, attempts('sd-geometry-heron-1@p31', 'zeebra-exact', 1, 5.0, reps=1))
            sb.write_inputs(self.panel, Path(self.tmp.name) / 'catalog.json', Path(out, 'inputs'), [str(times)])
            request = json.loads(Path(out, 'inputs/p64/sd-geometry-heron-1/grobx-certified.json').read_text())
            self.assertEqual(request['wall_ns'], sb.CAP_S * 10**9)
            sb.write_inputs(self.panel, Path(self.tmp.name) / 'catalog.json', Path(out, 'none'), None)
            self.assertFalse(Path(out, 'none/p64/sd-geometry-heron-1/grobx-certified.json').exists())

    def test_the_probe_is_zeebra_exact_at_one_worker(self):
        m = self.manifest('probe')
        self.assertEqual([(a['name'], a['workers']) for a in m['arms']], [('zeebra-exact', [1])])
        self.assertEqual(len(m['instances']), 2)

    # #1335: msolve reads primes below 2^31 only, so its arms run on the 31-bit rows.
    def test_the_comparand_job_runs_three_msolve_arms_on_31_bit_rows_at_1_and_16_threads(self):
        m = self.manifest('comparands')
        self.assertEqual([(a['name'], a['workers'], a['argv'][-1]) for a in m['arms']],
                         [('msolve-exact', [1, 16], '2'), ('msolve-prob-42', [1, 16], '42'),
                          ('msolve-prob-44', [1, 16], '44')])
        self.assertEqual([i['params']['id'] for i in m['instances']], ['sd-geometry-heron-1@p31'])
        ms = Path(m['instances'][0]['inputs']['ms']['path']).read_text().splitlines()
        self.assertEqual(ms[1], '2147483647')

    def test_groebner_jl_arms_run_on_every_row_through_a_copyable_launcher(self):
        tmp = Path(self.tmp.name)
        launcher = sb.write_groebner_jl_launcher(tmp / 'groebner-jl.sh', '/opt/julia/bin/julia', '/opt/depot')
        self.assertIn('exec "/opt/julia/bin/julia" --startup-file=no -t "$1"', launcher.read_text())
        m = self.manifest('comparands', groebner_jl=launcher)
        by = {a['name']: a for a in m['arms']}
        self.assertEqual(by['groebner-jl-certified']['argv'], ['{workers}', '{inputs[ms]}', 'certified'])
        self.assertEqual(len(by['groebner-jl']['instances']), 2)
        self.assertEqual(len(by['msolve-exact']['instances']), 1)

    def test_a_groebner_jl_reply_must_have_run_the_mode_its_arm_claims(self):
        record = dict(variables=['x', 'y'], field=dict(characteristic='101'), order='grevlex')
        reply = json.dumps(dict(status='complete', solve_ns=7, certify=False, basis='[x+100*y,y^2+100]')).encode()
        status, call_ns, digest, _ = sb.parse_reply('groebner-jl', reply, record)
        self.assertEqual((status, call_ns), ('complete', 7))
        self.assertEqual(digest, sb.parse_reply('msolve-exact', b'[1*y^2+100,\n1*x^1+100*y^1]:', record)[2])
        self.assertEqual(sb.parse_reply('groebner-jl-certified', reply, record)[0], 'unparsed')

    # #1321 item 5 and B's go rule: Monte Carlo F4 with stage clocks against grobx on its plain route.
    def test_the_plain_job_pairs_the_probabilistic_arm_with_grobx_plain_only(self):
        m = self.manifest('plain')
        by = {a['name']: a for a in m['arms']}
        self.assertEqual(sorted(by), ['grobx-plain', 'zeebra-prob'])
        self.assertEqual((by['zeebra-prob']['workers'], by['zeebra-prob']['argv'][-1]), ([1], '--stages'))
        request = json.loads(Path(m['instances'][0]['inputs']['grobx_plain']['path']).read_text())
        self.assertIs(request['signatures'], False)
        self.assertEqual(m['run']['repetitions'], 3)

    def test_a_split_restricts_a_job_to_its_rows(self):
        self.assertEqual(len(self.manifest('probe', split='development')['instances']), 2)
        with self.assertRaises(SystemExit):
            self.manifest('probe', split='untouched')

    def test_a_timed_job_refuses_rows_without_a_time(self):
        with self.assertRaises(SystemExit):
            self.manifest('r-5', times=[])

    def test_a_row_the_probe_did_not_finish_is_in_the_long_class(self):
        with tempfile.TemporaryDirectory() as out:
            times = Path(out, 'times.jsonl')
            sb.write_jsonl(times, attempts('sd-geometry-heron-1@p31', 'zeebra-exact', 1, 5.0, reps=1)
                           + attempts('sd-geometry-heron-1@p64', 'zeebra-exact', 1, 9.0, reps=1, status='stopped'))
            self.assertEqual([i['params']['id'] for i in self.manifest('r-5', times=[str(times)])['instances']],
                             ['sd-geometry-heron-1@p31'])
            self.assertEqual([i['params']['id'] for i in self.manifest('r-3', times=[str(times)])['instances']],
                             ['sd-geometry-heron-1@p64'])

    def test_extend_adds_repetitions_to_the_named_rows(self):
        m = self.manifest('extend', rows='sd-geometry-heron-1@p64', reps=4)
        self.assertEqual([i['params']['id'] for i in m['instances']], ['sd-geometry-heron-1@p64'])
        self.assertEqual(m['run']['repetitions'], 4)


if __name__ == '__main__':
    os.environ.setdefault('PYTHONHASHSEED', '0')
    unittest.main()
