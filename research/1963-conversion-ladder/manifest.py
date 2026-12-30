#!/usr/bin/env python3
"""The conversion ladder of #1963: its rungs, their frozen grevlex bases, and its bench-job manifests.

    manifest.py ladder [--json]
    manifest.py freeze --job NAME | --row ID ... --matrix BIN --out DIR --commit SHA [--bin DIR]
                       [--workers 8,8] [--grobx BIN] [--wall-s S] [--write-pins]
    manifest.py plan --job NAME --frozen DIR --matrix BIN --commit SHA --agent ID [--grobx BIN]
                     [--msolve BIN] [--workers 1,8] [--grobx-workers 8,16] [--msolve-workers 8]
                     [--comparand-from frozen|row] [--repetitions N]
                     [--mode dev|publication] [--cpus LIST] [--wall-s S] [--rss-gib G] [--budget-s S]
                     [--no-routes] [--members-56 REASON --park LIST] > manifest.json
    manifest.py check manifest.json
    manifest.py --self-test

`ladder` prints every rung the issue declares (`LADDER`): its quotient dimension, row, field,
which comparand accepts it and with which limit, the job that reads it and its tier.

`freeze` makes a rung's input and its frozen grevlex basis under `--out`. It builds the row's
`corpus-instance-v1` record, runs `m34_matrix --task gb --write-basis` once per count in
`--workers` (two generations), refuses unless both files are the same bytes, and wraps the basis
as a second record, `frozen-<row>`, whose generators are the reduced grevlex basis. `--grobx`
adds the second engine: grobx's exact grevlex basis of the input must have the same
`reduced-basis-v1` digest. Each report line also carries `frozen_read_peak_rss_bytes`, the peak RSS
of `m34_matrix` reading the frozen record and solving nothing. A rung with a pin in `bases.json` is held to it; `--write-pins` adds
the pins of rungs that have none. Bases are megabytes to gigabytes and are not committed: the
pins and this command are.

`plan` writes one `bench-job-manifest-v1` for a job of `JOBS`. The arms, each cell three times
(nine on a held-out row) with the arm order rotated:

| Arm | Binary | Input | What |
|---|---|---|---|
| `zeebra-lex` | `--matrix` | the frozen basis | `--task lex --frozen-basis --stages`: the default conversion alone, with its stage split |
| `zeebra-lex-wiedemann`, `-classical` | `--matrix` | the frozen basis | the same with `--conversion` forcing a route (left out by `--no-routes`) |
| `zeebra-point` | `--matrix` | the row | `--task point --stages`: the point task, basis in the clock |
| `grobx-lex-tN` | `--grobx` | the frozen basis | `order: lex`, `exact_reduction`, N threads, digest-only; its FGLM clock is its report's |
| `msolve-lex` | `--msolve` | the frozen basis | `-x 2 -l 2 -v 2`, where the prime is under 2^31 |

Every Zeebra arm states the tier's explicit limits (`tools/campaign_manifest.py flags`) and gives
the Wiedemann sequence the attempt's workers (`--wiedemann-workers {workers}`), so a 32-member
cell has 32 members. `--matrix` is `m34_matrix` built from a `git archive` of `--commit` with
`--release --features research-sigf4`. 56 members are a whole-box session and need
`--members-56 REASON` (#1795 has to qualify the count first) with `--cpus` and `--park` from
`tools/bench_placement.py plan --workers 1,8,16,32,56 --leave-ccds 1`.

`check` runs `tools/bench-job`'s own `validate` on a manifest: exit 0 valid, 1 refused, 2 when
the validator could not be loaded.
"""
import argparse
import importlib.machinery
import importlib.util
import json
import os
import pathlib
import re
import runpy
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
sys.path.insert(0, str(ROOT / 'tools' / 'external'))
import bench_placement  # noqa: E402
import campaign_manifest as campaign  # noqa: E402
import corpus_lineage  # noqa: E402
import m34_public_corpus as public  # noqa: E402
import point_pipeline  # noqa: E402
from research_records import sha256_file  # noqa: E402

ISSUE = 1963
PINS = HERE / 'bases.json'
REPOSITORY = 'https://github.com/mfaulk/zeebra'
PATH = 'research/1963-conversion-ladder/manifest.py'
GIB = 1 << 30
FIELDS = {'koalabear': 2130706433, 'm31': 2147483647, 'goldilocks': 18446744069414584321,
          'w59': 18446744073709551557, 'wide64': 18446744073709551263}
FIELD_LABEL = {'koalabear': 'KoalaBear', 'm31': '2³¹ − 1', 'goldilocks': 'Goldilocks',
               'w59': '2⁶⁴ − 59', 'wide64': '2⁶⁴ − 353'}
# `src/grobner/external/msolve.rs`, `MAX_CHARACTERISTIC_LEX`: msolve 0.12.0's `-x 2`.
MSOLVE_LEX_BELOW = 1 << 31
# grobx converts by FGLM up to this quotient dimension and runs F4 in lex above it.
GROBX_FGLM_STAIRCASE = point_pipeline.GROBX_FGLM_STAIRCASE
# Above this a rung's quotient dimension is read from the first conversion's reply, not counted here.
COUNT_LIMIT = 5000


def rung(d, row, source, job, note, held_out=False, tier='discovery'):
    return dict(d=d, row=row, field=row.partition('@')[2], source=source, job=job, note=note,
                held_out=held_out, tier=tier)


def permutation(name):
    return dict(kind='permutation', name=name)


# Every fixture of the issue's table, in its order. `job` is the bench-host job that reads the
# rung; the laptop jobs read the `short` and `short-held` rungs. `held_out` is the seed or rung no
# earlier read tuned on: nine pairs there, three repetitions elsewhere.
LADDER = (
    rung(2187, 'pt-poseidon2-rf2-rp3-s0@koalabear', permutation('poseidon2-rf2-rp3-s0'), 'short',
         'Poseidon2 R_F = 2, R_P = 3, 21 variables, degree 3'),
    rung(2187, 'pt-poseidon2-rf2-rp3-s2@koalabear', permutation('poseidon2-rf2-rp3-s2'), 'short',
         'second development seed'),
    rung(2187, 'pt-poseidon2-rf2-rp3-s3@koalabear', permutation('poseidon2-rf2-rp3-s3'), 'short-held',
         'held-out seed (M42 §13.3)', held_out=True),
    rung(2187, 'pt-feistel-mimc-r7@w59', permutation('feistel-mimc-r7'), 'short',
         'Feistel-MiMC, 7 rounds: sparse; no base-field point (m42-a-z0.md §1.7)'),
    rung(2401, 'pt-poseidon2-rf2-rp2-s0@goldilocks', permutation('poseidon2-rf2-rp2-s0'), 'short',
         'Poseidon2 R_F = 2, R_P = 2, 11 variables, degree 7'),
    rung(2401, 'pt-poseidon2-rf2-rp2-s1@goldilocks', permutation('poseidon2-rf2-rp2-s1'), 'short-held',
         'held-out seed (M42 §13.3)', held_out=True),
    rung(2401, 'pt-poseidon2-rf2-rp2-s2@goldilocks', permutation('poseidon2-rf2-rp2-s2'), 'short',
         'second development seed'),
    rung(4096, 'conv-katsura-13@wide64', dict(kind='campaign'), 'dense', 'Katsura-13: dense'),
    rung(8192, 'conv-katsura-14@wide64', dict(kind='campaign'), 'dense-14',
         'Katsura-14: dense; 122.9 s and 5.2 GiB at 8 workers, one attempt (m42-w-adoption.md §4)'),
    rung(16384, 'conv-katsura-15@wide64', dict(kind='campaign'), 'katsura-15',
         'Katsura-15: dense; never run'),
    rung(16807, 'pt-poseidon2-rf2-rp3-s0@goldilocks', permutation('poseidon2-rf2-rp3-s0'), 'top',
         'Poseidon2 R_P = 3, 12 variables: 210.7 s at 32 workers (M42 §13.3)'),
    rung(16807, 'pt-poseidon2-rf2-rp3-s1@goldilocks', permutation('poseidon2-rf2-rp3-s1'), 'top-held',
         'held-out seed; no base-field point, still a conversion row', held_out=True),
    rung(19683, 'feistel-mimc-r9@w59', permutation('feistel-mimc-r9'), 'sparse',
         'Feistel-MiMC, 9 rounds: sparse, under the team gate; the confirmation rung', held_out=True),
    rung(20000, 'wdns-4-10@m31', dict(kind='chain', name='wdns-4-10'), 'chain',
         'weighted chain, off shape position'),
    rung(20000, 'wdnr-4-10@m31', dict(kind='chain', name='wdnr-4-10'), 'chain',
         'weighted chain, nonradical and off shape position'),
    rung(46656, 'wd-6-6@m31', dict(kind='chain', name='wd-6-6'), 'chain',
         'weighted chain in shape position'),
    rung(59049, 'feistel-mimc-r10@w59', permutation('feistel-mimc-r10'), 'above',
         'Feistel-MiMC, 10 rounds: discovery tier first'),
    rung(117649, 'poseidon2-rf2-rp4-s0@goldilocks', permutation('poseidon2-rf2-rp4-s0'), 'above',
         'Poseidon2 R_P = 4: timed out at 4 hours before the routing rule, no stage split '
         '(M42 §13.7); forecast: basis 360 GiB, conversion 12.3 h (quotient-117649-forecast.md)'),
)

# job -> the run it declares. A job reads the rungs tagged with a name in `rungs`, or the rows it
# names. `grobx` and `msolve` are the thread counts each comparand is read at (grobx at 8 and the
# candidates for its fastest count), `grobx_rows` the rows grobx is kept to; `routes` adds the two
# forced conversion routes and `point` the point task. `budget_s` is the job's aggregate wall.
KATSURA_14, TOP = 'conv-katsura-14@wide64', 'pt-poseidon2-rf2-rp3-s0@goldilocks'
SPARSE = 'feistel-mimc-r9@w59'
CHAIN = ('wdns-4-10@m31', 'wdnr-4-10@m31', 'wd-6-6@m31')
JOBS = {
    # The laptop stage: 8 threads on 10 performance cores, unpinned.
    'laptop': dict(rungs=('short',), workers=(1, 8), grobx=(1, 8), msolve=(1, 8), repetitions=3,
                   mode='dev', wall_s=600, rss_gib=24, budget_s=6 * 3600),
    'laptop-held': dict(rungs=('short-held',), workers=(1, 8), grobx=(1, 8), msolve=(1, 8),
                        repetitions=9, mode='dev', wall_s=600, rss_gib=24, budget_s=6 * 3600),
    # The bench host, discovery tier, whole CCDs.
    'short': dict(rungs=('short',), workers=(1, 8, 16, 32), grobx=(1, 8, 16, 32), msolve=(1, 8, 16, 32),
                  repetitions=3, budget_s=4 * 3600),
    'short-held': dict(rungs=('short-held',), workers=(1, 8, 16, 32), grobx=(8, 16), msolve=(8,),
                       repetitions=9, budget_s=4 * 3600),
    # The forced classical walk does not finish on the sparse rung (m42-w-adoption.md §2).
    'sparse': dict(rungs=('sparse',), workers=(1, 8, 16, 32), repetitions=9, routes=False,
                   budget_s=3 * 3600),
    'dense': dict(rungs=('dense',), workers=(1, 8, 16, 32), grobx=(8, 16), repetitions=3,
                  budget_s=6 * 3600),
    # Katsura-14: about 123 s a conversion at 8 workers; the forced walk stops on memory and one
    # worker is a single attempt (`one-worker`). grobx's attempt is `comparand-long`'s.
    'dense-14': dict(rungs=('dense-14',), workers=(8, 16, 32), repetitions=3, routes=False,
                     budget_s=6 * 3600),
    # No forced routes at D >= 16,807: a forced classical walk there runs to the wall in every cell.
    'chain': dict(rungs=('chain',), workers=(1, 8, 16, 32), grobx=(8, 16), repetitions=3,
                  routes=False, budget_s=10 * 3600),
    # One worker does not fit the tier at D = 16,807 (sequence 1,545 s and certificate 542 s on one
    # thread, m42-s-adoption.md §1), so the rung starts at 8; grobx did not finish its conversion
    # inside the tier (m42-a-z0.md §3.2) and is `comparand-long`'s.
    'top': dict(rungs=('top',), workers=(8, 16, 32), repetitions=3, routes=False, budget_s=6 * 3600),
    'top-held': dict(rungs=('top-held',), workers=(8, 16, 32), repetitions=9, routes=False, point=False,
                     budget_s=8 * 3600),
    # Single attempts: a comparand that may run to the wall, and the cells that may not fit. grobx
    # has no read on the sparse rung (m42-a-z0.md §3.2); it is here until one says it fits nine pairs.
    'comparand-long': dict(rows=(KATSURA_14, TOP, SPARSE) + CHAIN, workers=(8,), grobx=(8, 16),
                           grobx_rows=(KATSURA_14, TOP, SPARSE), msolve=(8,), repetitions=1, routes=False,
                           point=False, budget_s=6 * 3600),
    'one-worker': dict(rows=(KATSURA_14, TOP), workers=(1,), repetitions=1, routes=False, point=False,
                       budget_s=2 * 3600),
    'katsura-15': dict(rungs=('katsura-15',), workers=(16, 32), grobx=(8,), repetitions=1, routes=False,
                       point=False, budget_s=3 * 3600),
    'above': dict(rungs=('above',), workers=(32,), grobx=(8,), repetitions=1, routes=False, point=False,
                  budget_s=3 * 3600),
}
BENCH_CPUS = campaign.FORCED_CPUS


def base(row):
    return row.partition('@')[0]


def name(row):
    """An instance's name: `field/base` of the row id."""
    return f"{row.partition('@')[2]}/{base(row)}"


def accepts(entry, comparand):
    """(True, how) where `comparand` converts the rung, or (False, the limit that refuses it)."""
    p, d = FIELDS[entry['field']], entry['d']
    if comparand == 'grobx':
        if p >= point_pipeline.GROBX_BELOW:
            return False, 'grobx: prime fields below 2^64'
        if d > GROBX_FGLM_STAIRCASE:
            return False, (f'grobx converts by FGLM up to D = {GROBX_FGLM_STAIRCASE:,}; at D = {d:,} it '
                           'runs F4 in lex, which is not a conversion')
        return True, 'order lex, exact reduction: grevlex F4 on the frozen basis, then FGLM'
    if comparand == 'msolve':
        if p >= MSOLVE_LEX_BELOW:
            return False, f'msolve: `-x 2` needs p < 2^31 (p = {p})'
        return True, 'msolve 0.12.0 `-x 2 -l 2`: F4 on the frozen basis, then FGLM'
    raise ValueError(f'no comparand {comparand}')


def chain_record(family, field, binaries, revision):
    """A chain row of `examples/lex_pipeline.rs` as a `corpus-instance-v1` record."""
    p = FIELDS[field]
    call = [str(pathlib.Path(binaries) / 'lex_pipeline'), '--family', family, '--modulus', str(p),
            '--input-only']
    out = subprocess.run(call, capture_output=True, text=True)
    if out.returncode:
        raise ValueError(f'{family}@{field}: {" ".join(call)}: {out.stderr.strip()[-300:]}')
    request = json.loads(out.stdout.splitlines()[-1])
    kind, n, degree = family.split('-')
    parameters = dict(kind=kind, n=int(n), d=int(degree))
    value = {
        'schema': 'corpus-instance-v1', 'id': f'{family}@{field}',
        'field': {'characteristic': str(p), 'extension_degree': 1, 'defining_polynomial': []},
        'variables': list(request['variables']), 'order': 'grevlex', 'task': 'T-GB-conv',
        'equations': [corpus_lineage.parse_prime(g, p, list(request['variables']))
                      for g in request['generators']],
        'generator': {'repository': REPOSITORY, 'revision': revision, 'path': 'examples/lex_pipeline.rs',
                      'call': ['cargo', 'run', '--release', '--example', 'lex_pipeline', '--', '--family',
                               family, '--modulus', str(p), '--input-only'],
                      'seed': None, 'parameters': parameters},
        'source': {'url': f'{REPOSITORY}/blob/{revision}/examples/lex_pipeline.rs', 'revision': revision,
                   'license': 'MIT (Zeebra repository; generated data)'},
        'transformations': [],
        'lineage': {'support_id': None, 'formulation_id': f'zb/weighted-chain/{family}',
                    'family_id': 'zb/weighted-chain', 'source_id': 'zeebra/lex_pipeline/zb/weighted-chain',
                    'presentation_parent': None, 'family_parameters': parameters},
    }
    value['lineage']['support_id'] = corpus_lineage.support_digest(value)
    value['normalized_input_digest'] = corpus_lineage.input_digest(value)
    corpus_lineage.validate_record(value)
    return value


def build(entry, binaries, revision):
    """The rung's input as a `corpus-instance-v1` record under the rung's id."""
    kind, row = entry['source']['kind'], entry['row']
    if kind == 'permutation':
        # The generator left the repository with #2533 (2c8467f2 is the last commit that carried
        # it): a rung is read from the frozen catalog of #2532, and one it does not hold under the
        # rung's id and task cannot be rebuilt here.
        task = 'T-PT1' if row.startswith('pt-') else 'T-GB-conv'
        record = campaign.frozen_record(row)
        if record['task'] != task:
            raise ValueError(f"{row}: the frozen catalog holds it under {record['task']}, not {task}")
        return record
    if binaries is None:
        raise ValueError(f'{row} needs --bin (sig_f4_study, lex_pipeline)')
    if kind == 'chain':
        return chain_record(entry['source']['name'], entry['field'], binaries, revision)
    frozen = next(r for r in json.loads(campaign.MANIFEST.read_text())['rows'] if r['id'] == row)
    record = campaign.build(frozen, binaries)
    campaign.check_identity(frozen, record)
    return record


def frozen_record(record, equations, basis_sha256, revision):
    """The record whose generators are `record`'s reduced grevlex basis."""
    row = record['id']
    lineage = dict(record['lineage'], presentation_parent=record['lineage']['formulation_id'],
                   formulation_id=record['lineage']['formulation_id'] + '/grevlex-basis')
    value = dict(
        record, id=f'frozen-{row}', task='T-GB-conv', equations=equations,
        generator={'repository': REPOSITORY, 'revision': revision, 'path': PATH,
                   'call': ['python3', PATH, 'freeze', '--row', row], 'seed': None,
                   'parameters': dict(source_id=row,
                                      source_normalized_input_digest=record['normalized_input_digest'],
                                      basis_sha256=basis_sha256)},
        transformations=record['transformations'] + [dict(kind='groebner-basis', description=(
            'the generators are the reduced grevlex Gröbner basis of the source row, monic, as '
            '`m34_matrix --task gb --write-basis` wrote them'))],
        lineage=lineage)
    value['lineage']['support_id'] = corpus_lineage.support_digest(value)
    value['normalized_input_digest'] = corpus_lineage.input_digest(value)
    corpus_lineage.validate_record(value)
    return value


def basis_of(record):
    """A record's equations as `m34_public_corpus`'s basis: `{exponents: coefficient}` each."""
    return [{tuple(t['exponents']): int(t['coefficient'][0]) for t in e} for e in record['equations']]


def last_line(text):
    try:
        return json.loads(text.strip().splitlines()[-1])
    except (ValueError, IndexError):
        return {}


def zeebra_flags(tier, wall_s=None):
    """The tier's explicit limits, as the campaign's forced arms state them (#1759)."""
    m = json.loads(campaign.MANIFEST.read_text())
    out = campaign.flags(m, tier, 'adaptive')
    if wall_s:
        out[out.index('--wall-s') + 1] = str(wall_s)
    return out


def grobx_request(record, order, threads, wall_s, rss_bytes):
    """grobx's exact arm on `record`: no row is ruled zero by a random draw, digest-only reply."""
    return dict(variables=record['variables'], generators=public.generator_texts(record),
                modulus=int(record['field']['characteristic']), order=order, workers=threads,
                mode='raw', exact_reduction=True, digest_only=True, wall_ns=wall_s * 10**9,
                rss_bytes=rss_bytes)


def generate(matrix, catalog, row, workers, out, flags):
    """One generation of a row's grevlex basis: (`m34_matrix`'s reply, the written file)."""
    call = [str(matrix), '--catalog', str(catalog), '--id', row, '--workers', str(workers), '--task', 'gb',
            '--write-basis', str(out), *flags]
    done = subprocess.run(call, capture_output=True, text=True)
    reply = last_line(done.stdout)
    if done.returncode or reply.get('status') != 'complete' or not pathlib.Path(out).is_file():
        raise ValueError(f'{row}: {" ".join(call)}: {reply.get("error") or done.stderr.strip()[-300:]}')
    return reply


def read_peak(matrix, catalog, record_id):
    """Peak RSS in bytes of `m34_matrix` reading a record and solving nothing (`--route-only`): what
    an attempt from a frozen basis holds before its clock starts. None when the read failed."""
    child = subprocess.Popen([str(matrix), '--catalog', str(catalog), '--id', record_id, '--workers', '1',
                              '--route-only'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    _, status, usage = os.wait4(child.pid, 0)
    child.returncode = os.waitstatus_to_exitcode(status)
    return usage.ru_maxrss * (1 if sys.platform == 'darwin' else 1024) if child.returncode == 0 else None


def freeze_row(entry, a, pins):
    """Freeze one rung under `a.out`; its pin, checked against `pins` when the rung has one."""
    row, out = entry['row'], pathlib.Path(a.out) / name(entry['row'])
    out.mkdir(parents=True, exist_ok=True)
    record = build(entry, a.bin, a.commit)
    (out / 'record.json').write_text(json.dumps([record]) + '\n')
    flags = zeebra_flags(entry['tier'], a.wall_s)
    replies, files = [], []
    for index, workers in enumerate(a.workers):
        files.append(out / f'basis-{index}.json')
        replies.append(generate(a.matrix, out / 'record.json', row, workers, files[-1], flags))
    hashes = {sha256_file(f) for f in files}
    digests = {r['basis_sha256'] for r in replies}
    if len(hashes) != 1 or len(digests) != 1:
        raise ValueError(f'{row}: two generations of the grevlex basis differ: files {sorted(hashes)}, '
                         f'digests {sorted(digests)}')
    written = json.loads(files[0].read_text())
    if written['basis_sha256'] != replies[0]['basis_sha256']:
        raise ValueError(f'{row}: the written basis names another digest than the reply')
    frozen = frozen_record(record, written['equations'], written['basis_sha256'], a.commit)
    # The frozen record is read back under the source's field and variables: its digest is the reply's.
    basis = basis_of(frozen)
    if public.basis_digest(record, basis) != written['basis_sha256']:
        raise ValueError(f'{row}: the frozen record does not hold the basis `m34_matrix` digested')
    (out / 'frozen.json').write_text(json.dumps([frozen]) + '\n')
    for f in files:
        f.unlink()
    d = entry['d']
    counted = public.staircase_size(public.leading_exponents(basis)) if d <= COUNT_LIMIT else None
    if counted is not None and counted != d:
        raise ValueError(f'{row}: the staircase holds {counted} monomials, not the declared {d}')
    pin = dict(row=row, d=d, normalized_input_digest=record['normalized_input_digest'],
               basis_sha256=written['basis_sha256'], basis_elements=len(basis),
               basis_terms=sum(len(e) for e in basis),
               frozen_normalized_input_digest=frozen['normalized_input_digest'])
    report = dict(pin, staircase_counted=counted, generations=[
        dict(workers=w, route=r.get('route'), call_ns=r.get('call_ns')) for w, r in zip(a.workers, replies)],
        frozen_bytes=(out / 'frozen.json').stat().st_size, frozen_sha256=sha256_file(out / 'frozen.json'),
        frozen_read_peak_rss_bytes=read_peak(a.matrix, out / 'frozen.json', frozen['id']))
    if a.grobx:
        request = out / 'grobx-grevlex.json'
        request.write_text(json.dumps(grobx_request(record, 'grevlex', a.workers[0], a.wall_s or 1740,
                                                    24 * GIB)) + '\n')
        done = subprocess.run([str(a.grobx), str(request)], capture_output=True, text=True)
        reply = last_line(done.stdout)
        report['grobx'] = dict(version=reply.get('version'), revision=reply.get('revision'),
                               basis_reduced_v1=reply.get('basis_reduced_v1'), solve_ns=reply.get('solve_ns'),
                               agrees=reply.get('basis_reduced_v1') == written['basis_sha256'])
        if not report['grobx']['agrees']:
            raise ValueError(f"{row}: grobx's grevlex basis is {reply.get('basis_reduced_v1')}, Zeebra's "
                             f"{written['basis_sha256']}: {done.stderr.strip()[-200:]}")
    held = pins.get(row)
    if held is not None and held != pin:
        changed = sorted(k for k in pin if pin[k] != held.get(k))
        raise ValueError(f'{row}: the frozen basis differs from its pin in {", ".join(changed)}')
    report['pinned'] = held is not None
    return pin, report


def load_pins():
    return {p['row']: p for p in json.loads(PINS.read_text())['bases']} if PINS.exists() else {}


def freeze(a):
    pins = load_pins()
    rows = selected(a)
    new = []
    for entry in rows:
        try:
            pin, report = freeze_row(entry, a, pins)
        except ValueError as e:
            print(f'manifest.py freeze: {e}', file=sys.stderr)
            return 1
        print(json.dumps(report, sort_keys=True), flush=True)
        if entry['row'] not in pins:
            new.append(pin)
    if new and a.write_pins:
        order = [e['row'] for e in LADDER]
        bases = sorted(list(pins.values()) + new, key=lambda p: order.index(p['row']))
        PINS.write_text(json.dumps(dict(schema='frozen-grevlex-bases-v1', issue=ISSUE, bases=bases),
                                   indent=1) + '\n')
    return 0


def selected(a):
    """The rungs a `--job` or `--row` names, in ladder order."""
    if a.row:
        unknown = [r for r in a.row if r not in {e['row'] for e in LADDER}]
        if unknown:
            raise SystemExit(f'manifest.py: no rung {", ".join(unknown)}; see `manifest.py ladder`')
        return [e for e in LADDER if e['row'] in a.row]
    spec = JOBS[a.job]
    return [e for e in LADDER if e['job'] in spec.get('rungs', ()) or e['row'] in spec.get('rows', ())]


def instance(entry, frozen_dir, inputs, grobx_counts, msolve, wall_s, rss_bytes, pins, grobx_rows=None,
             comparand_from='frozen'):
    """A `bench-job` instance of one rung: its record, its frozen basis and each comparand's input."""
    row = entry['row']
    source = pathlib.Path(frozen_dir) / name(row)
    for file in ('record.json', 'frozen.json'):
        if not (source / file).is_file():
            raise ValueError(f'{row}: no {source / file}; run `manifest.py freeze --row {row}` first')
    record = json.loads((source / 'record.json').read_text())[0]
    frozen = json.loads((source / 'frozen.json').read_text())[0]
    pin = pins.get(row)
    basis_sha256 = frozen['generator']['parameters']['basis_sha256']
    if pin is not None and (pin['frozen_normalized_input_digest'] != frozen['normalized_input_digest']
                            or pin['normalized_input_digest'] != record['normalized_input_digest']
                            or pin['basis_sha256'] != basis_sha256):
        raise ValueError(f'{row}: the files under {source} are not the pinned input and basis')
    out = pathlib.Path(inputs) / name(row)
    out.mkdir(parents=True, exist_ok=True)
    files = {}
    # A comparand takes generators only. `frozen`: the frozen basis as its generators; `row`: the
    # row's own, so its grevlex phase is its own basis computation and not a second pass over one.
    given = record if comparand_from == 'row' else frozen
    if accepts(entry, 'grobx')[0] and (grobx_rows is None or row in grobx_rows):
        for t in grobx_counts:
            files[f'grobx_lex_t{t}'] = json.dumps(grobx_request(given, 'lex', t, wall_s, rss_bytes))
    if msolve and accepts(entry, 'msolve')[0]:
        files['msolve'] = point_pipeline.public_ms_text(given).rstrip('\n')
    paths = dict(record=source / 'record.json', frozen=source / 'frozen.json')
    for key, text in files.items():
        paths[key] = out / (f'{key}.ms' if key == 'msolve' else f'{key}.json')
        paths[key].write_text(text + '\n')
    return dict(name=name(row), params=dict(id=row, frozen_id=frozen['id']),
                lineage=dict(quotient_dimension=str(entry['d']), basis_sha256=basis_sha256,
                             normalized_input_digest=record['normalized_input_digest'],
                             pinned='yes' if pin is not None else 'no', comparand_input=comparand_from),
                inputs={k: dict(path=str(p.resolve()), sha256=sha256_file(p)) for k, p in paths.items()})


def zeebra_arm(label, binary, commit, contract, workers, names, argv):
    return dict(name=label, commit=commit, binary=str(binary), sha256=sha256_file(binary),
                contract=contract, workers=list(workers), instances=names, library='zeebra',
                build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                           recipe=f'git archive {commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 '
                                  'cargo build --release --locked --features research-sigf4 '
                                  '--example m34_matrix'),
                argv=argv)


def grobx_pin():
    """The grobx revision `tools/external/grobx-driver/Cargo.toml` links."""
    text = (ROOT / 'tools/external/grobx-driver/Cargo.toml').read_text()
    return re.search(r'grobx = \{[^}]*rev = "([0-9a-f]{40})"', text)[1]


def grobx_arm(binary, commit, threads, names):
    pin = grobx_pin()
    recipe = (f'grobx {pin}: git archive {commit} tools/external/grobx-driver | tar -x; '
              'cargo build --release --locked')
    return dict(name=f'grobx-lex-t{threads}', commit=pin, binary=str(binary), sha256=sha256_file(binary),
                contract='T-GB-conv', workers=[threads], instances=names, library='grobx-exact',
                build=dict(profile='release', flags="thin LTO, codegen-units 16 (the driver's Cargo.toml)",
                           recipe=recipe, comparand=recipe),
                argv=['{inputs[grobx_lex_t' + str(threads) + ']}'])


def msolve_arm(binary, commit, workers, names):
    version = subprocess.run([str(binary), '-V'], capture_output=True, text=True).stdout.strip()
    return dict(name='msolve-lex', commit=commit, binary=str(binary), sha256=sha256_file(binary),
                contract='T-GB-conv', workers=list(workers), instances=names, library='msolve',
                build=dict(profile='release', flags='as provisioned',
                           recipe=f'msolve {version} (tools/external/provision.sh)',
                           comparand=f'msolve {version} at {binary}, sha256 {sha256_file(binary)}'),
                argv=['-f', '{inputs[msolve]}', '-x', '2', '-l', '2', '-v', '2', '-t', '{workers}'])


def job(a, pins=None):
    spec = JOBS[a.job]
    rows = selected(a)
    tier = rows[0]['tier']
    m = json.loads(campaign.MANIFEST.read_text())
    t = m['tiers'][tier]
    wall_s = a.wall_s or spec.get('wall_s') or t['solver_wall_seconds']
    limits = dict(campaign.job_limits(m, tier), kill_after_seconds=60, live_bytes=None,
                  output_bytes=GIB, aggregate_wall_seconds=a.budget_s or spec['budget_s'])
    limits['wall_seconds'] = wall_s + (t['wall_seconds'] - t['solver_wall_seconds'])
    rss_gib = a.rss_gib or spec.get('rss_gib')
    if rss_gib:
        limits.update(rss_bytes=rss_gib * GIB, memory_max_bytes=rss_gib * GIB + rss_gib * GIB // 16)
    workers = list(a.workers or spec['workers'])
    grobx_counts = list(a.grobx_workers or spec.get('grobx', ())) if a.grobx else []
    msolve_counts = list(a.msolve_workers or spec.get('msolve', ())) if a.msolve else []
    grobx_rows = spec.get('grobx_rows')
    run = dict(workers=sorted(set(workers) | set(grobx_counts) | set(msolve_counts)),
               cpus=a.cpus or BENCH_CPUS, repetitions=a.repetitions or spec['repetitions'],
               interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=14400, limits=limits)
    laptop = a.job.startswith('laptop')
    if not laptop:
        run['placement'] = 'whole-ccd'
    if a.members_56:
        if not (a.park and a.cpus):
            raise ValueError('--members-56 needs --cpus and --park from `tools/bench_placement.py plan '
                             '--workers 1,8,16,32,56 --leave-ccds 1`')
        workers.append(56)
        run.update(workers=sorted(set(run['workers']) | {56}), workers_reason=a.members_56,
                   session='whole-box', park=a.park)
    pins = load_pins() if pins is None else pins
    instances = [instance(e, a.frozen, a.inputs, grobx_counts, bool(msolve_counts),
                          wall_s, limits['rss_bytes'], pins, grobx_rows,
                          getattr(a, 'comparand_from', None) or 'frozen') for e in rows]
    names = [i['name'] for i in instances]
    flags = zeebra_flags(tier, wall_s) + ['--wiedemann-workers', '{workers}']
    lex = ['--catalog', '{inputs[frozen]}', '--id', '{frozen_id}', '--workers', '{workers}', '--task', 'lex',
           '--frozen-basis', '--stages']
    arms = [zeebra_arm('zeebra-lex', a.matrix, a.commit, 'T-GB-conv', workers, names, lex + flags)]
    if spec.get('routes', True) and not a.no_routes:
        arms += [zeebra_arm(f'zeebra-lex-{route}', a.matrix, a.commit, 'T-GB-conv', workers, names,
                            lex + flags + ['--conversion', route]) for route in campaign.CONVERSION_ROUTES]
    if spec.get('point', True):
        arms.append(zeebra_arm('zeebra-point', a.matrix, a.commit, 'T-PT1', workers, names,
                               ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                                '--task', 'point', '--stages'] + flags))
    refused = []
    for comparand, counts in (('grobx', grobx_counts), ('msolve', msolve_counts)):
        taken = [name(e['row']) for e in rows if accepts(e, comparand)[0]
                 and (comparand != 'grobx' or grobx_rows is None or e['row'] in grobx_rows)]
        refused += [dict(instance=name(e['row']), comparand=comparand, limit=accepts(e, comparand)[1])
                    for e in rows if not accepts(e, comparand)[0]]
        if counts and taken and comparand == 'grobx':
            arms += [grobx_arm(a.grobx, a.commit, t, taken) for t in counts]
        elif counts and taken:
            arms.append(msolve_arm(a.msolve, a.commit, counts, taken))
    return dict(schema='bench-job-manifest-v1', mode=a.mode or spec.get('mode', 'dev'),
                context=dict(issue=ISSUE, agent=a.agent, job=f'conversion-ladder-{a.job}', tier=tier,
                             refused=refused,
                             comparands_not_given=[c for c, b in (('grobx', a.grobx), ('msolve', a.msolve))
                                                   if not b]),
                arms=arms, instances=instances, run=run)


def bench_job():
    """`tools/bench-job` as a module: its `validate`, `expand` and `argv` are the job's own."""
    loader = importlib.machinery.SourceFileLoader('bench_job', str(ROOT / 'tools' / 'bench-job'))
    module = importlib.util.module_from_spec(importlib.util.spec_from_loader('bench_job', loader))
    loader.exec_module(module)
    return module


def check(path):
    try:
        bj = bench_job()
    except Exception as e:  # the validator itself did not load: not a verdict on the manifest
        print(f'manifest.py: could not load tools/bench-job: {e}', file=sys.stderr)
        return 2
    m = json.loads(pathlib.Path(path).read_text())
    try:
        bj.validate(m)
    except bj.JobError as e:
        print(f'refused: {e}', file=sys.stderr)
        return 1
    cells = bj.expand(m)
    print(f"valid: {m['mode']} job {m['context']['job']}, {len(m['instances'])} instances, "
          f"{len(m['arms'])} arms, {len(cells)} attempts")
    return 0


def ladder_rows():
    """The ladder as declared: one dict a rung, with each comparand's answer."""
    pins = load_pins()
    out = []
    for e in LADDER:
        grobx, msolve = accepts(e, 'grobx'), accepts(e, 'msolve')
        out.append(dict(d=e['d'], row=e['row'], field=FIELD_LABEL[e['field']], note=e['note'],
                        job=e['job'], tier=e['tier'], held_out=e['held_out'],
                        grobx='yes' if grobx[0] else grobx[1], msolve='yes' if msolve[0] else msolve[1],
                        workers=list(JOBS[e['job']]['workers']), repetitions=JOBS[e['job']]['repetitions'],
                        also=[j for j, spec in JOBS.items() if e['row'] in spec.get('rows', ())],
                        pinned=e['row'] in pins))
    return out


def ladder_table():
    lines = ['| D | Row | Field | Job | Members | Repetitions | grobx FGLM | msolve `-x 2` | Frozen basis | Note |',
             '|--:|---|---|---|---|--:|---|---|---|---|']
    for r in ladder_rows():
        short = {True: 'yes'}
        grobx = 'yes' if r['grobx'] == 'yes' else 'refused: ' + r['grobx']
        msolve = 'yes' if r['msolve'] == 'yes' else 'refused: p ≥ 2³¹'
        jobs = ', '.join(f'`{j}`' for j in [r['job']] + r['also'])
        lines.append(f"| {r['d']:,} | `{r['row']}` | {r['field']} | {jobs} | "
                     f"{', '.join(map(str, r['workers']))} | {r['repetitions']}"
                     f"{' (held out)' if r['held_out'] else ''} | {grobx} | {msolve} | "
                     f"{short.get(r['pinned'], 'not frozen')} | {r['note']} |")
    return '\n'.join(lines)


def stand_in(entry):
    """The self-test's record for a `pt-` rung: the catalog's row of the same model, under the rung's id."""
    return dict(campaign.frozen_record(entry['row'].removeprefix('pt-')), id=entry['row'])


def self_test():
    assert [e['d'] for e in LADDER] == sorted(e['d'] for e in LADDER)
    assert len({e['row'] for e in LADDER}) == len(LADDER) == 18
    assert all(e['job'] in JOBS and e['field'] in FIELDS for e in LADDER)
    assert {r for spec in JOBS.values() for r in spec.get('rungs', ())} == {e['job'] for e in LADDER}
    assert all(r in {e['row'] for e in LADDER} for spec in JOBS.values() for r in spec.get('rows', ()))
    by_row = {e['row']: e for e in LADDER}
    # Feistel-MiMC has D = 3^rounds and Poseidon2 at Goldilocks D = 7^(R_P + 2).
    assert by_row['pt-feistel-mimc-r7@w59']['d'] == 3 ** 7 and by_row['feistel-mimc-r10@w59']['d'] == 3 ** 10
    assert by_row['pt-poseidon2-rf2-rp2-s1@goldilocks']['d'] == 7 ** 4
    assert by_row['poseidon2-rf2-rp4-s0@goldilocks']['d'] == 7 ** 6
    assert accepts(by_row['pt-poseidon2-rf2-rp3-s0@koalabear'], 'msolve')[0]
    assert not accepts(by_row['pt-poseidon2-rf2-rp2-s0@goldilocks'], 'msolve')[0]
    assert not accepts(by_row['pt-feistel-mimc-r7@w59'], 'msolve')[0]
    assert accepts(by_row['wd-6-6@m31'], 'msolve')[0] and accepts(by_row['feistel-mimc-r10@w59'], 'grobx')[0]
    refused = accepts(by_row['poseidon2-rf2-rp4-s0@goldilocks'], 'grobx')
    assert not refused[0] and '65,535' in refused[1]
    rust = (ROOT / 'src/grobner/external/msolve.rs').read_text()
    assert 'pub const MAX_CHARACTERISTIC_LEX: u64 = 1 << 31;' in rust
    assert name('pt-feistel-mimc-r7@w59') == 'w59/pt-feistel-mimc-r7'
    held = [e['row'] for e in LADDER if e['held_out']]
    assert len(held) == 4 and all(JOBS[by_row[r]['job']]['repetitions'] == 9 for r in held)
    # A rung's record, its frozen record and the digests that tie them.
    # A permutation rung comes from the frozen catalog; one the catalog lacks is refused, and the
    # self-test stands such a rung on the catalog's record of the same system under another task.
    assert build(by_row['feistel-mimc-r9@w59'], None, '0' * 40)['id'] == 'feistel-mimc-r9@w59'
    entry = by_row['pt-feistel-mimc-r7@w59']
    try:
        build(entry, None, '0' * 40)
    except ValueError as e:
        assert 'no frozen catalog record' in str(e)
    else:
        raise AssertionError('a rung outside the frozen catalog was built')
    record = stand_in(entry)
    assert record['id'] == entry['row'] and len(record['variables']) == 7
    frozen = frozen_record(record, record['equations'], 'a' * 64, '0' * 40)
    assert frozen['id'] == 'frozen-pt-feistel-mimc-r7@w59'
    assert frozen['normalized_input_digest'] == record['normalized_input_digest']
    assert frozen['lineage']['presentation_parent'] == record['lineage']['formulation_id']
    assert public.basis_digest(record, basis_of(frozen)) == public.basis_digest(record, basis_of(record))
    request = grobx_request(frozen, 'lex', 8, 60, GIB)
    assert request['order'] == 'lex' and request['exact_reduction'] and request['workers'] == 8
    assert len(request['generators']) == 7 and request['modulus'] == FIELDS['w59']
    arm = grobx_arm(__file__, 'a' * 40, 8, ['w59/pt-feistel-mimc-r7'])
    assert arm['argv'] == ['{inputs[grobx_lex_t8]}'] and arm['workers'] == [8]
    # `plan` and `check`, over a rung frozen here by hand: the generators stand in for the basis.
    with tempfile.TemporaryDirectory() as scratch:
        scratch = pathlib.Path(scratch)
        out = scratch / 'frozen' / name(entry['row'])
        out.mkdir(parents=True)
        (out / 'record.json').write_text(json.dumps([record]))
        (out / 'frozen.json').write_text(json.dumps([frozen]))
        binary = scratch / 'tool'
        binary.write_text('#!/bin/sh\n')
        binary.chmod(0o755)
        a = argparse.Namespace(job='laptop', row=[entry['row']], frozen=scratch / 'frozen',
                               inputs=scratch / 'inputs', matrix=binary, grobx=binary, msolve=None,
                               commit='a' * 40, agent='self-test', workers=None, grobx_workers=None,
                               msolve_workers=None,
                               repetitions=None, mode=None, cpus=None, wall_s=None, rss_gib=None,
                               budget_s=None, no_routes=False, members_56=None, park=None)
        # The self-test's stand-ins are not the committed pins: a pinned rung refuses them.
        m = job(a, pins={})
        wrong = dict(frozen_normalized_input_digest='0' * 64, normalized_input_digest='0' * 64,
                     basis_sha256='0' * 64)
        try:
            job(a, pins={entry['row']: wrong})
        except ValueError as e:
            assert 'not the pinned input and basis' in str(e)
        else:
            raise AssertionError('a frozen record that is not its pin was planned')
        rows = [e['row'] for e in LADDER]
        assert all(row in rows and len(pin['basis_sha256']) == 64 for row, pin in load_pins().items())
        assert [x['name'] for x in m['arms']] == ['zeebra-lex', 'zeebra-lex-classical',
                                                  'zeebra-lex-wiedemann', 'zeebra-point',
                                                  'grobx-lex-t1', 'grobx-lex-t8']
        assert m['context']['refused'] == [dict(instance='w59/pt-feistel-mimc-r7', comparand='msolve',
                                                limit=accepts(entry, 'msolve')[1])]
        assert '--frozen-basis' in m['arms'][0]['argv'] and '--frozen-basis' not in m['arms'][3]['argv']
        assert m['run']['limits']['rss_bytes'] == 24 * GIB and m['run']['repetitions'] == 3
        bj = bench_job()
        bj.validate(m)
        assert len(bj.expand(m)) == 3 * (2 * 4 + 2)
        try:
            job(argparse.Namespace(**dict(vars(a), members_56='qualified by #1795')), pins={})
        except ValueError as e:
            assert '--park' in str(e)
        else:
            raise AssertionError('56 members without a park was accepted')
        # The bench host's forms, validated against a topology of its shape: 8 CCDs of 8 cores.
        synthetic = runpy.run_path(str(ROOT / 'tools/test/bench-placement-test.py'))['synthetic']
        synthetic(scratch / 'sys')
        os.environ['ZEEBRA_BENCH_RESERVE_SYS'] = str(scratch / 'sys')
        entry = by_row['pt-poseidon2-rf2-rp3-s0@koalabear']
        record = stand_in(entry)
        out = scratch / 'frozen' / name(entry['row'])
        out.mkdir(parents=True)
        (out / 'record.json').write_text(json.dumps([record]))
        (out / 'frozen.json').write_text(json.dumps(
            [frozen_record(record, record['equations'], 'a' * 64, '0' * 40)]))
        bench = dict(vars(a), job='short', row=[entry['row']], msolve=binary)
        m = job(argparse.Namespace(**bench), pins={})
        own = job(argparse.Namespace(**dict(bench, comparand_from='row', inputs=scratch / 'own')), pins={})
        assert own['instances'][0]['lineage']['comparand_input'] == 'row'
        assert m['instances'][0]['lineage']['comparand_input'] == 'frozen'
        bj.validate(m)
        assert m['run']['placement'] == 'whole-ccd' and m['run']['workers'] == [1, 8, 16, 32]
        assert m['arms'][-1]['name'] == 'msolve-lex' and '-x' in m['arms'][-1]['argv']
        assert m['context']['refused'] == [] and m['run']['limits']['rss_bytes'] == 64 * GIB
        assert len(bj.expand(m)) == 3 * (4 * 5 + 4)
        spec = bench_placement.plan([1, 8, 16, 32, 56], [], bench_placement.topology(scratch / 'sys'),
                                    leave_ccds=1)
        whole = job(argparse.Namespace(**dict(bench, members_56='self-test', cpus=spec['cpus'],
                                              park=spec['park'])), pins={})
        bj.validate(whole)
        assert whole['run']['session'] == 'whole-box' and whole['run']['workers'][-1] == 56
        assert 56 in whole['arms'][0]['workers'] and 56 not in whole['arms'][-1]['workers']
    print('manifest.py: self-test passed')


def main():
    if sys.argv[1:] == ['--self-test']:
        return self_test()
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    show = sub.add_parser('ladder')
    show.add_argument('--json', action='store_true')
    counts = lambda s: [int(w) for w in s.split(',')]  # noqa: E731
    for command in ('freeze', 'plan'):
        c = sub.add_parser(command)
        c.add_argument('--job', choices=sorted(JOBS))
        c.add_argument('--row', action='append')
        c.add_argument('--matrix', required=True)
        c.add_argument('--commit', required=True)
        c.add_argument('--grobx')
        c.add_argument('--wall-s', type=int, help="the solver's wall; default the job's or the tier's")
        c.add_argument('--workers', type=counts)
        if command == 'freeze':
            c.add_argument('--out', required=True)
            c.add_argument('--bin', help='the generator examples (sig_f4_study, lex_pipeline)')
            c.add_argument('--write-pins', action='store_true')
            c.set_defaults(workers=[8, 8])
        else:
            c.add_argument('--frozen', required=True, help="`freeze`'s --out")
            c.add_argument('--inputs', help="the comparands' request files; default under --frozen")
            c.add_argument('--agent', required=True)
            c.add_argument('--msolve')
            c.add_argument('--grobx-workers', type=counts)
            c.add_argument('--msolve-workers', type=counts)
            c.add_argument('--comparand-from', choices=('frozen', 'row'), default='frozen',
                           help="the generators a comparand is given: the frozen basis, or the row's own")
            c.add_argument('--repetitions', type=int)
            c.add_argument('--mode', choices=('publication', 'dev'))
            c.add_argument('--cpus')
            c.add_argument('--rss-gib', type=int)
            c.add_argument('--budget-s', type=int)
            c.add_argument('--no-routes', action='store_true')
            c.add_argument('--members-56', metavar='REASON')
            c.add_argument('--park')
    chk = sub.add_parser('check')
    chk.add_argument('manifest')
    a = p.parse_args()
    if a.command == 'ladder':
        print(json.dumps(ladder_rows(), indent=1) if a.json else ladder_table())
        return 0
    if a.command == 'check':
        return check(a.manifest)
    if not re.fullmatch('[0-9a-f]{40}', a.commit):
        p.error('--commit takes the full 40-hex commit the binaries were built from')
    if a.command == 'freeze':
        if not (a.job or a.row):
            p.error('freeze takes --job or --row')
        return freeze(a)
    if not a.job:
        p.error('plan takes --job')
    a.inputs = a.inputs or str(pathlib.Path(a.frozen) / 'comparand-inputs')
    try:
        print(json.dumps(job(a), indent=1))
    except ValueError as e:
        print(f'manifest.py plan: {e}', file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
