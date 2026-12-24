import hashlib
import importlib.util
from pathlib import Path
import unittest
import tempfile
import gzip
import json
import os
import sys
from unittest import mock

spec = importlib.util.spec_from_file_location('wide', Path(__file__).parents[1] / 'external/wide-corpus.py')
wide = importlib.util.module_from_spec(spec)
spec.loader.exec_module(wide)

class WideCorpusTests(unittest.TestCase):
    # The Zeebra runner is told its worker cap; the serial comparand drivers are never asked for more.
    def test_worker_cohort_reaches_zeebra_and_refuses_serial_engines(self):
        command = wide.runner_command('/bin/wide', dict(field='wide64', name='katsura-4'), 'zeebra', 16)
        self.assertEqual(command[-2:], ['--workers', '16'])
        self.assertEqual(wide.cohort_engines('zeebra', 16), ('zeebra',))
        self.assertEqual(wide.cohort_engines(None, 1), wide.ENGINES)
        with self.assertRaises(ValueError):
            wide.cohort_engines('zeebra,grobx', 16)
        with self.assertRaises(ValueError):
            wide.cohort_engines('magma', 1)

    # groebner-rs is admitted at a worker count (#935) and asked for it; grobx and Julia stay serial.
    def test_groebner_rs_is_admitted_at_a_worker_count(self):
        self.assertEqual(wide.cohort_engines('groebner-rs', 8), ('groebner-rs',))
        self.assertEqual(wide.request_workers('groebner-rs', 8), 8)
        self.assertEqual(wide.request_workers('grobx', 8), 1)
        with self.assertRaises(ValueError):
            wide.cohort_engines('groebner-rs,groebner.jl', 8)

    # The observed thread count is the number of driver threads whose CPU ticks moved in the solve.
    def test_observed_threads_count_threads_that_ran(self):
        hot = dict(before={'1': 10, '2': 0, '3': 5}, after={'1': 90, '2': 0, '3': 7, '4': 3})
        self.assertEqual(wide.observed_threads(hot), 3)

    # Full basis equality rejects matching leading monomials with different tail coefficients.
    def test_changed_tail_is_rejected(self):
        with self.assertRaises(ValueError):
            wide.verify_bases([{'report': {'status': 'complete', 'basis': ['x1+1']}},
                               {'report': {'status': 'complete', 'basis': ['x1+2']}}])

    # A startup-dominated wall comparison never publishes a ratio.
    def test_floor_gate(self):
        self.assertIsNone(wide.wall_ratio(1.0, 1.5, 0.001, 1.0))
        self.assertEqual(wide.wall_ratio(2.0, 4.0, 0.001, 1.0), 0.5)

    # Julia wall comparisons use the supervised process stage rather than its warmed F4 call.
    def test_julia_uses_process_wall(self):
        a = {'process_wall_ns': 9_000_000_000, 'report': {'engine': 'groebner.jl',
             'engine_wall_ns': 100_000_000, 'solver_process_wall_ns': 5_000_000_000}}
        self.assertEqual(wide.seconds(a), 5)

    # Residue and scalar representations normalize to the same monic polynomial.
    def test_polynomial_normalization(self):
        self.assertEqual(wide.canonical_polynomial('2*x1+2*x2-2', 13, ['x1','x2']),
                         wide.canonical_polynomial('12+x2+x1', 13, ['x1','x2']))
        with self.assertRaises(ValueError):
            wide.canonical_polynomial('x3+1', 13, ['x1','x2'])

    # A native driver cannot substitute a different ring or generator list.
    def test_native_driver_identity_is_checked(self):
        request = {'variables': ['x1'], 'modulus': 13, 'order': 'grevlex',
                   'workers': 1, 'generators': ['x1+1']}
        raw = dict(request, contract=2, revision=wide.REVISIONS['groebner-rs'],
                   isa='x86-64-v3', build='abc', build_metadata='PROFILE=release;OPT_LEVEL=3;CARGO_PROFILE_RELEASE_LTO=fat;CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1;',
                   basis=['x1+1'])
        self.assertEqual(wide.validate_native(raw, request, 'groebner-rs'), ['x1+1'])
        with self.assertRaises(ValueError):
            wide.validate_native(dict(raw, modulus=17), request, 'groebner-rs')
        with self.assertRaises(ValueError):
            wide.validate_native(dict(raw, generators=['x1+2']), request, 'groebner-rs')

    # A retained record at a superseded grobx pin replays, but a live run and an unknown pin are refused.
    def test_superseded_grobx_pin_is_accepted_only_on_replay(self):
        request = {'variables': ['x1'], 'modulus': 13, 'order': 'grevlex', 'workers': 1,
                   'generators': ['x1+1'], 'mode': 'raw', 'wall_ns': 1, 'rss_bytes': 1}
        old = '8005a2a1670a7264617a6f49eeb2618d7fa21701'
        self.assertIn(old, wide.PUBLISHED_REVISIONS['grobx'])
        self.assertNotEqual(old, wide.REVISIONS['grobx'])
        raw = dict(contract=1, revision=old, isa='x86-64-v3', build='abc',
                   build_metadata='PROFILE=release;OPT_LEVEL=3;CARGO_PROFILE_RELEASE_LTO=fat;CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1;',
                   input=request, generator_echoes=[], checker_echoes=[], input_text='',
                   input_sha256=hashlib.sha256(b'').hexdigest(), stopped='wall')
        self.assertIsNone(wide.validate_native(raw, request, 'grobx', replay=True))
        with self.assertRaisesRegex(ValueError, 'identity'):
            wide.validate_native(raw, request, 'grobx')
        with self.assertRaisesRegex(ValueError, 'identity'):
            wide.validate_native(dict(raw, revision='0' * 40), request, 'grobx', replay=True)
        # 0.202.1 (#1549) is contract 2, as the current pin is: no checker echoes to compare.
        previous = dict(raw, contract=2, revision=wide.GROBX_0_202_1)
        del previous['checker_echoes']
        self.assertEqual(wide.grobx_contract(previous), 2)
        self.assertIsNone(wide.validate_native(previous, request, 'grobx', replay=True))
        with self.assertRaisesRegex(ValueError, 'identity'):
            wide.validate_native(previous, request, 'grobx')

    # A kernel peak above the ceiling remains a memory stop even if the polling loop missed it.
    def test_kernel_peak_cannot_escape_memory_limit(self):
        attempt = {'observed_tree_peak_bytes': 100, 'raw': {'kernel_peak_rss_bytes': 2**31+1},
                   'report': {'status': 'complete'}}
        wide.enforce_peak(attempt)
        self.assertEqual(attempt['report']['status'], 'stopped-by-limit')
        self.assertEqual(attempt['stop'], 'rss-2GiB-kernel')

    # Large retained responses round-trip through bounded, hash-checked repository payload files.
    def test_payload_storage_is_lossless_and_detects_corruption(self):
        cohort = {'commit': 'abc', 'attempts': [{'field': 'wide64', 'name': 'test',
                  'engine': 'zeebra', 'report': {'status': 'complete', 'basis': ['x1+1']}}]}
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'campaign.json.gz'
            wide.pack(cohort, path, chunk_size=32)
            self.assertEqual(wide.load(path), cohort)
            payload = next((path.parent / 'campaign-payloads').iterdir())
            payload.write_bytes(gzip.compress(b'corrupt', mtime=0))
            with self.assertRaises(ValueError):
                wide.load(path)

    # Native report copies share the retained raw basis without losing either restored response.
    def test_native_basis_copy_is_stored_once(self):
        basis = 'x1+' + '+'.join(str(i)+'*x2' for i in range(1,1000))
        for raw_basis in ([basis], '['+basis+']:\n'):
            with self.subTest(kind=type(raw_basis).__name__), tempfile.TemporaryDirectory() as directory:
                attempt = {'field':'wide64','name':'test','engine':'grobx',
                           'raw': {'basis':raw_basis}, 'report':{'basis':[basis]}}
                cohort = {'attempts':[attempt]}
                path = Path(directory) / 'campaign.json.gz'
                wide.pack(cohort, path)
                manifest = json.loads(gzip.decompress(path.read_bytes()))
                stored = sum(p['bytes'] for a in manifest['attempt_payloads'] for p in a['parts'])
                self.assertLess(stored, len(json.dumps(attempt)) - len(basis)//2)
                self.assertEqual(wide.load(path), cohort)

    # Scaling copies restore exactly while identical raw basis literals share one content-addressed payload.
    def test_flat_native_basis_and_raw_stdout_share_payload(self):
        basis=['x1+'+'+'.join(str(i)+'*x2' for i in range(1,1000))]
        raw=dict(basis=basis,solve_ns=123)
        attempt=dict(field='13',name='control',engine='groebner-rs',basis=basis,raw=raw,
                     stdout=json.dumps(raw,separators=(',',':'))+'\n')
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/'campaign.json.gz'
            cohort=dict(attempts=[attempt,dict(attempt,workers=2)])
            wide.pack(cohort,path,chunk_size=1024)
            self.assertEqual(wide.load(path),cohort)
            self.assertEqual(len(list((Path(directory)/'campaign-proofs').glob('*.gz'))),1)
            manifest=json.loads(gzip.decompress(path.read_bytes()))
            stored=sum(p['bytes'] for a in manifest['attempt_payloads'] for p in a['parts'])
            self.assertLess(stored,len(json.dumps(attempt)))
            payload=next((Path(directory)/'campaign-proofs').glob('*.gz'))
            payload.write_bytes(gzip.compress(b'changed'))
            with self.assertRaises(ValueError):wide.load(path)

    # Native refusals without a basis retain their raw output without proof-payload assumptions.
    def test_native_refusal_without_basis_roundtrips(self):
        raw=dict(basis=None,stopped='wall')
        attempt=dict(field='13',name='control',engine='grobx',raw=raw,stdout=json.dumps(raw))
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/'campaign.json.gz';cohort=dict(attempts=[attempt])
            wide.pack(cohort,path)
            self.assertEqual(wide.load(path),cohort)

    # Repeated textual native and Julia bases share payloads while exact original text is restored.
    def test_text_basis_payloads_share_without_losing_original_output(self):
        polynomial='x1+'+'+'.join(str(i)+'*x2' for i in range(1,1000))
        for engine,extra in [('msolve',dict(basis_output='#header\n['+polynomial+']:\n')),
                             ('groebner.jl',dict(stdout='@solve_ns 5\n@gb '+polynomial+'\n@done 1\n'))]:
            with self.subTest(engine=engine),tempfile.TemporaryDirectory() as directory:
                a=dict(field='13',name='control',engine=engine,basis=[polynomial],**extra)
                cohort=dict(attempts=[a,dict(a,workers=8)])
                path=Path(directory)/'campaign.json.gz';wide.pack(cohort,path,chunk_size=1024)
                self.assertEqual(wide.load(path),cohort)
                self.assertEqual(len(list((Path(directory)/'campaign-proofs').glob('*.gz'))),1)

    # Controller updates require explicit continuation and preserve the originating stamp of every attempt.
    def test_compatible_controller_continuation_preserves_provenance(self):
        previous = {'commit':'old', 'attempts':[{'name':'done'}], 'binaries':{'z':'hash'},
                    'affinity':'2','machine':'host','policy':'60s'}
        current = dict(previous, commit='new', attempts=[])
        with self.assertRaises(ValueError):
            wide.resume_cohort(previous, current, False)
        resumed = wide.resume_cohort(previous, current, True)
        self.assertEqual(resumed['attempts'][0]['controller_commit'], 'old')
        self.assertEqual([c['commit'] for c in resumed['controllers']], ['old','new'])

    # A controller continuation cannot change the native binaries, host, affinity or resource policy.
    def test_controller_continuation_rejects_changed_instrument(self):
        previous = {'commit':'old', 'attempts':[], 'binaries':{'z':'hash'},
                    'affinity':'2','machine':'host','policy':'60s'}
        for key, value in [('binaries',{'z':'other'}), ('affinity','3'), ('machine','other'), ('policy','120s')]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                wide.resume_cohort(previous, dict(previous, commit='new', **{key:value}), True)

    # Interrupting the controller reaps its isolated solver process instead of leaving it running.
    def test_interrupted_guard_reaps_solver(self):
        with tempfile.TemporaryDirectory() as directory:
            stem = Path(directory) / 'attempt'
            pidfile = Path(directory) / 'pid'
            # Write-then-rename: the interrupt fires on the file existing, so it must never exist empty.
            code = ("import os,time;from pathlib import Path;p=Path("+repr(str(pidfile))+");"
                    "t=p.with_suffix('.tmp');t.write_text(str(os.getpid()));t.rename(p);time.sleep(30)")
            probe = wide.guard.tree_hwm
            def interrupt(pid):
                if pidfile.exists():
                    raise KeyboardInterrupt()
                return probe(pid)
            with mock.patch.object(wide.guard, 'tree_hwm', side_effect=interrupt):
                with self.assertRaises(KeyboardInterrupt):
                    wide.guarded([sys.executable,'-c',code], stem, 5_000_000_000)
            pid = int(pidfile.read_text())
            try:
                os.kill(pid, 0)
            except ProcessLookupError:
                pass
            else:
                os.kill(pid, 9)
                self.fail('solver outlived interrupted controller')

    # Frozen catalogs remain ordinary JSON arrays when read by the campaign storage loader.
    def test_catalog_array_loads_without_campaign_metadata(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'cases.json'
            wide.write(path, [{'name':'katsura-9'}])
            self.assertEqual(wide.load(path), [{'name':'katsura-9'}])

    # A late successful response cannot turn a guardian wall stop into an oracle answer.
    def test_guard_stop_overrides_complete_response(self):
        attempts = [{'stop':'wall-60s-native', 'report':{'status':'complete','basis':['x1+2']}},
                    {'report':{'status':'complete','basis':['x1+1']}}]
        self.assertEqual(wide.verify_bases(attempts), 1)

    # A stopped attempt is retained without being treated as a completed oracle.
    def test_limit_is_not_an_oracle(self):
        self.assertEqual(wide.verify_bases([{'stop': 'wall'}]), 0)

    # Comparison cannot silently combine outputs from different frozen input identities.
    def test_different_identities_are_rejected(self):
        with self.assertRaises(ValueError):
            wide.verify_bases([{'digest': 'a'}, {'digest': 'b'}])

    # A changed canonical input cannot reuse its previous digest.
    def test_catalog_rejects_changed_bytes(self):
        c = {'field': 'bn254', 'name': 'katsura-4', 'canonical': 'prime 1', 'digest': '0'*64}
        with self.assertRaises(ValueError):
            wide.validate_catalog([c])

if __name__ == '__main__':
    unittest.main()
