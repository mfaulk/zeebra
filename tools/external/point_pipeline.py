#!/usr/bin/env python3
"""#1799: msolve's, grobx's and Zeebra's whole route to one verified base-field point (`T-PT1`).

    point_pipeline.py capabilities [--json]          # what each comparand returns, per T-PT1 row
    point_pipeline.py run --arm msolve|grobx|zeebra --row ID [--catalog FILE] [--workers N] \
        [--wall-s S] [--rss-mib M] [--msolve BIN] [--grobx BIN] [--zeebra BIN] [--roots BIN] \
        [--bin DIR] [--tier TIER] >> records.jsonl
    point_pipeline.py table records.jsonl ...        # one stage table for every arm

The clock is M41 §1's: it starts at the frozen problem description (the campaign row) and stops
on the first point an independent implementation of the original statement accepts. Stages:

- `construction`: the row's `corpus-instance-v1` record from its generator, and the arm's input file.
- `solve`: the arm's process. Its own log splits it into `basis` (the grevlex Gröbner basis) and
  `conversion` (grobx's FGLM to lex, msolve's parametrization; Zeebra's FGLM, with its operators,
  sequence and dependence where the reply carries them).
- `extraction`: the roots of the univariate polynomial the arm returned, by FLINT's `*_roots`
  (`flint-primitives-driver`, #1206). Zeebra extracts inside its own call (`search_ns`).
- `reconstruction`: the other coordinates, from msolve's parametrization or by back-substitution
  in grobx's lex basis, and the model's point mapped to the statement's.
- `check`: the row's verifier (`tools/permutation_models.py` for a permutation row, evaluation of
  the original equations otherwise).

Neither comparand returns a point over GF(p): msolve returns a rational parametrization (below
2^15, from 0.12.0 on, the reduced lex basis), and only
below 1,515,531,528; grobx returns a lex basis below 2^64. The driver does the rest, timed as
stages, so every arm's figure is the same whole route. An arm that cannot run a row is recorded
`unsupported-field`, never skipped. Outcome classes: `verified-point`, `no-base-field-point`,
`unsupported-field`, `timeout`, `memory-stop`, and apart from them `positive-dimensional`,
`rejected-point` (a wrong answer) and `failure`.
"""
import argparse
import ast
import gzip
import json
import math
import os
import platform
import random
import re
import signal
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_manifest  # noqa: E402
import m34_public_corpus as public  # noqa: E402
import permutation_corpus  # noqa: E402
import permutation_models  # noqa: E402

SCHEMA = 'point-pipeline-v1'
ARMS = ('zeebra', 'msolve', 'grobx')
OUTCOMES = ('verified-point', 'no-base-field-point', 'unsupported-field', 'timeout', 'memory-stop')
APART = ('positive-dimensional', 'rejected-point', 'failure')
STAGES = ('construction', 'basis', 'conversion', 'solve_other', 'extraction', 'reconstruction', 'check')

# Capability bounds, read from each tool's source and the adapters that state them, never
# discovered by a timed read. msolve 0.12.0: `src/grobner/external/msolve.rs` (`MAX_CHARACTERISTIC`,
# `MAX_CHARACTERISTIC_ELIMINANT`), and below 2^15 its default output is the reduced lex basis in
# the parametrization's envelope. grobx: `src/grobner/external/grobx.rs` and grobx 0.202.1's
# `fglm::MAX_STAIRCASE` (FGLM to lex up to that quotient dimension, F4 in lex above it).
MSOLVE_BASIS_BELOW = 1 << 62
MSOLVE_PARAMETRIZATION_BELOW = 1_515_531_528
MSOLVE_LEX_OUTPUT_BELOW = 1 << 15
GROBX_BELOW = 1 << 64
GROBX_FGLM_STAIRCASE = 65535

FIELDS = {'gf31': 31, 'babybear': 2013265921, 'koalabear': permutation_models.KOALABEAR,
          'm31': permutation_models.MERSENNE31, 'w59': permutation_models.W59,
          'goldilocks': permutation_models.GOLDILOCKS}

# The M42 `T-PT1` families (plan §5), the fields each is read at, and an example rung.
FAMILIES = (
    ('Poseidon2 R_F = 2', 'goldilocks', 'pt-poseidon2-rf2-rp2-s0@goldilocks'),
    ('Poseidon2 R_F = 2', 'koalabear', 'pt-poseidon2-rf2-rp2-s0@koalabear'),
    ('Feistel-MiMC', 'w59', 'pt-feistel-mimc-r3@w59'),
    ('Coupled AIR chain (R8)', 'babybear', 'poseidon2-air-chain-1@babybear'),
    ('Planted dense MQ (control)', 'gf31', 'mq-dense-20-s20@gf31'),
    ('Planted dense MQ (control)', 'm31', 'mq-dense-20-s20@m31'),
    ('Planted dense MQ (control)', 'babybear', 'mq-dense-16-s16@babybear'),
    ('Planted dense MQ (control)', 'w59', 'mq-dense-18-s18@w59'),
    ('Planted dense MQ (control)', 'goldilocks', 'mq-dense-18-s18@goldilocks'),
)


# --- What each arm returns, and where it runs at all ------------------------------------------

def support(arm, p):
    """(answer, mode) where `arm` runs a `T-PT1` row over GF(p), or (None, why) where it does not."""
    if arm == 'zeebra':
        return 'one point', 'm34_matrix --task point: grevlex basis, FGLM to lex, the library\'s point search'
    if arm == 'msolve':
        if p >= MSOLVE_BASIS_BELOW:
            return None, f'msolve: prime fields need p < 2^62 (`-g 2` refuses p = {p})'
        if p >= MSOLVE_PARAMETRIZATION_BELOW:
            return None, ('msolve: the basis runs, but its parametrization (sparse FGLM) refuses '
                          f'p >= {MSOLVE_PARAMETRIZATION_BELOW}, so its default output has no route to a point')
        if p < MSOLVE_LEX_OUTPUT_BELOW:
            return 'a reduced lex basis', 'msolve -l 2 -t W (default output over GF(p), p < 2^15)'
        return 'a rational parametrization', 'msolve -l 2 -t W (default output over GF(p))'
    if arm == 'grobx':
        if p >= GROBX_BELOW:
            return None, 'grobx: prime fields below 2^64'
        return 'a reduced lex basis', (f'grobx-driver order lex, exact_reduction: grevlex F4 then FGLM up to '
                                       f'D = {GROBX_FGLM_STAIRCASE}, F4 in lex above')
    raise ValueError(arm)


def capabilities():
    rows = []
    for family, field, example in FAMILIES:
        p = FIELDS[field]
        for arm in ('msolve', 'grobx'):
            answer, mode = support(arm, p)
            rows.append(dict(family=family, field=field, characteristic=str(p), example=example, arm=arm,
                             answer=answer, mode=mode if answer else None,
                             outcome=None if answer else 'unsupported-field', reason=None if answer else mode))
    return rows


# --- Polynomials over GF(p): univariate as coefficient lists, low to high ---------------------

def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_mod(a, f, p):
    a = list(a)
    inverse = pow(f[-1], -1, p)
    for i in range(len(a) - len(f), -1, -1):
        c = a[i + len(f) - 1] * inverse % p
        if c:
            for j, fj in enumerate(f):
                a[i + j] = (a[i + j] - c * fj) % p
    return trim(a[:len(f) - 1])


def poly_mul_mod(a, b, f, p):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] = (out[i + j] + ai * bj) % p
    return poly_mod(out, f, p)


def poly_pow_mod(base, e, f, p):
    result, base = [1], poly_mod(base, f, p)
    while e:
        if e & 1:
            result = poly_mul_mod(result, base, f, p)
        base = poly_mul_mod(base, base, f, p)
        e >>= 1
    return result


def poly_gcd(a, b, p):
    a, b = trim([x % p for x in a]), trim([x % p for x in b])
    while b:
        a, b = b, poly_mod(a, b, p)
    if not a:
        return []
    inverse = pow(a[-1], -1, p)
    return [x * inverse % p for x in a]


def python_roots(f, p, rng=None):
    """The distinct roots of f in GF(p), by gcd with x^p - x and equal-degree splitting. For small
    degree only: the measured route is FLINT's (`flint_roots`)."""
    f = trim([c % p for c in f])
    if len(f) <= 1:
        return []
    rng = rng or random.Random(1799)
    frobenius = poly_pow_mod([0, 1], p, f, p) + [0, 0]
    frobenius[1] = (frobenius[1] - 1) % p
    found, stack = [], [poly_gcd(f, trim(frobenius), p)]
    while stack:
        g = stack.pop()
        if len(g) <= 1:
            continue
        if len(g) == 2:
            found.append(-g[0] * pow(g[1], -1, p) % p)
            continue
        if p == 2:
            found += [x for x in (0, 1) if sum(c * x ** i for i, c in enumerate(g)) % 2 == 0]
            continue
        while True:
            h = poly_pow_mod([rng.randrange(p), 1], (p - 1) // 2, g, p) or [0]
            h[0] = (h[0] - 1) % p
            d = poly_gcd(g, trim(h), p)
            if 1 < len(d) < len(g):
                q = poly_divide(g, d, p)
                stack += [d, q]
                break
    return sorted(set(found))


def poly_divide(a, b, p):
    a, out = list(a), [0] * (len(a) - len(b) + 1)
    inverse = pow(b[-1], -1, p)
    for i in range(len(out) - 1, -1, -1):
        c = a[i + len(b) - 1] * inverse % p
        out[i] = c
        for j, bj in enumerate(b):
            a[i + j] = (a[i + j] - c * bj) % p
    return trim(out)


def flint_roots(f, p, driver, scratch):
    """The distinct roots of f in GF(p) from `flint-primitives-driver`'s `roots` primitive."""
    f = trim([c % p for c in f])
    if len(f) <= 1:
        return []
    inverse = pow(f[-1], -1, p)
    monic = [c * inverse % p for c in f]
    job, out = Path(scratch) / 'roots.job', Path(scratch) / 'roots.out'
    job.write_text(f'modulus {p}\nprimitive roots\nvec {len(monic)}\n' + ''.join(f'{c}\n' for c in monic))
    run = subprocess.run([driver, str(job), '1', str(out)], capture_output=True, text=True)
    if run.returncode:
        raise RuntimeError(f'flint-primitives-driver: {run.stderr.strip()[-200:]}')
    return sorted(int(line) for line in out.read_text().split() if line.strip())


def evaluate(coefficients, x, p):
    value = 0
    for c in reversed(coefficients):
        value = (value * x + c) % p
    return value


# --- Multivariate: {exponent tuple: coefficient} ----------------------------------------------

def equations_of(record):
    p = int(record['field']['characteristic'])
    return [{tuple(t['exponents']): int(t['coefficient'][0]) % p for t in equation}
            for equation in record['equations']]


def evaluate_multivariate(poly, point, p):
    total = 0
    for exponents, c in poly.items():
        term = c
        for x, e in zip(point, exponents):
            if e:
                term = term * pow(x, e, p) % p
        total = (total + term) % p
    return total


def lex_points(basis, n, p, roots):
    """Every base-field point of the zero-dimensional ideal a reduced lex basis generates, lazily,
    from the last variable up: at each level the gcd of the elements whose largest variable is
    that one, specialized at the partial point, and its roots (Gianni-Kalkbrener). `roots(f)`
    returns the distinct roots of a univariate f; a linear f is solved in place."""
    levels = [[] for _ in range(n)]
    for poly in basis:
        if not poly:
            continue
        if all(not any(e) for e in poly):
            return  # the unit ideal: no point at all
        top = min(i for e in poly for i in range(n) if e[i])
        levels[top].append(poly)

    def specialize(poly, k, partial):
        out = {}
        for e, c in poly.items():
            term = c
            for i in range(k + 1, n):
                if e[i]:
                    term = term * pow(partial[i], e[i], p) % p
            out[e[k]] = (out.get(e[k], 0) + term) % p
        return trim([out.get(d, 0) for d in range(max(out) + 1)]) if out else []

    def extend(k, partial):
        if k < 0:
            yield list(partial)
            return
        if not levels[k]:
            raise ValueError(f'no basis element has variable {k} as its largest: not zero-dimensional')
        g = []
        for poly in levels[k]:
            g = poly_gcd(g, specialize(poly, k, partial), p)
            if len(g) == 1:
                return
        if not g:
            raise ValueError('a level vanishes identically: not zero-dimensional')
        values = [(-g[0]) * pow(g[1], -1, p) % p] if len(g) == 2 else roots(g)
        for value in values:
            partial[k] = value
            yield from extend(k - 1, partial)
        partial[k] = None

    yield from extend(n - 1, [None] * n)


def parse_lex_basis(text, variables, p):
    return [{e: c % p for e, c in poly.items() if c % p}
            for poly in public.parse_grobx_basis(text, variables)]


LEX_ENVELOPE = re.compile(r"^\[0,\s*\[\s*\d+\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*\[([^\]]*)\]\s*,\s*\[([-\d,\s]*)\]\s*,"
                          r"\s*\[([^\[\]]*)\]\s*\]\s*\]$")


def parse_parametrization(text):
    """msolve's default output over GF(p) (`msolve.rs`, `parse_parametrization`) as
    ('none',) | ('positive-dimensional',)
    | ('zero', variables, form, eliminant, denominator, coordinates, quotient dimension)
    | ('lex', variables, form, basis text, quotient dimension), which 0.12.0 writes below 2^15."""
    body = text.strip()
    if not body.endswith(']:'):
        raise ValueError('truncated msolve output: no closing ]:')
    lex = LEX_ENVELOPE.match(body[:-1].strip())
    if lex:
        variables = [v.strip().strip("'") for v in lex[3].split(',')]
        if len(variables) != int(lex[1]):
            raise ValueError('the variable count differs from the variable list')
        return ('lex', variables, [int(c) for c in lex[4].split(',')], '[' + lex[5] + ']:', int(lex[2]))
    value = ast.literal_eval(body[:-1].strip())
    if value[0] == -1:
        return ('none',)
    if value[0] == 1:
        return ('positive-dimensional',)
    _, n, dimension, variables, form, (_, (eliminant, denominator, coordinates)) = value[1]
    if len(variables) != n:
        raise ValueError('the variable count differs from the variable list')
    coordinates = [c[0] if c and isinstance(c[0], list) else c for c in coordinates]
    return ('zero', variables, form, eliminant[1], denominator[1], [c[1] for c in coordinates], dimension)


def parametrization_points(parsed, input_variables, p, roots):
    """Points from a parametrization x_i = -v_i(t) / d(t) over the eliminant's roots."""
    _, variables, form, eliminant, denominator, coordinates, _ = parsed
    n = len(input_variables)
    if list(variables) == list(input_variables):
        if any(form[:-1]) or form[-1] != 1 or len(coordinates) != n - 1:
            raise ValueError('a parametrization in the last variable with an unexpected linear form')
    elif list(variables[:n]) != list(input_variables) or len(variables) != n + 1 or len(coordinates) != n:
        raise ValueError('a parametrization whose variables are not the input\'s')
    for t in roots(eliminant):
        d = evaluate(denominator, t, p)
        if d == 0:
            continue
        inverse = pow(d, -1, p)
        point = [(-evaluate(v, t, p)) * inverse % p for v in coordinates]
        yield point + [t] if len(point) == n - 1 else point


# --- Verifiers -------------------------------------------------------------------------------

def verifier(record):
    """(name, accepts(point), statement point(point)) for the row: the permutation's reference
    implementation for a permutation row, evaluation of the original equations otherwise."""
    p = int(record['field']['characteristic'])
    generator = record.get('generator', {})
    if generator.get('path') == permutation_corpus.PATH:
        name, field = record['lineage']['formulation_id'].rsplit('/', 1)[1].split('@')
        statement = permutation_corpus.statement(name, field)
        return (f'permutation_models {statement}',
                lambda point: permutation_models.accepts(statement, point),
                lambda point: permutation_corpus.point(name, field, point))
    equations = equations_of(record)
    return ('original equations', lambda point: all(evaluate_multivariate(e, point, p) == 0 for e in equations),
            lambda point: list(point))


def mutations_rejected(accepts, point, p):
    return not any(accepts(point[:i] + [(point[i] + 1) % p] + point[i + 1:]) for i in range(len(point)))


# --- Supervising one process -----------------------------------------------------------------

def rss_of(pid):
    out = subprocess.run(['ps', '-o', 'rss=', '-p', str(pid)], capture_output=True, text=True).stdout.strip()
    return int(out) * 1024 if out.isdigit() else 0


def supervise(argv, wall_s, rss_bytes, stdout, stderr, poll_s=0.25):
    """Run argv to completion, a wall or an RSS stop. Returns (stop, returncode, wall_ns, peak_rss)."""
    start = time.monotonic_ns()
    with open(stdout, 'wb') as out, open(stderr, 'wb') as err:
        child = subprocess.Popen(argv, stdout=out, stderr=err, start_new_session=True)
    state = dict(peak=0, stop=None)
    done = threading.Event()

    def watch():
        # The watcher samples and stops; the caller blocks in wait4, so the wall is not rounded
        # to the sampling period.
        while not done.wait(poll_s):
            state['peak'] = max(state['peak'], rss_of(child.pid))
            if rss_bytes and state['peak'] > rss_bytes:
                state['stop'] = 'memory-stop'
            elif (time.monotonic_ns() - start) / 1e9 > wall_s:
                state['stop'] = 'timeout'
            if state['stop']:
                try:
                    os.killpg(child.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                return

    watcher = threading.Thread(target=watch, daemon=True)
    watcher.start()
    _, status, usage = os.wait4(child.pid, 0)
    wall = time.monotonic_ns() - start
    done.set()
    watcher.join()
    child.returncode = os.waitstatus_to_exitcode(status)
    scale = 1 if platform.system() == 'Darwin' else 1024
    return state['stop'], child.returncode, wall, max(state['peak'], usage.ru_maxrss * scale)


# --- Arms -----------------------------------------------------------------------------------

def msolve_stages(log):
    """msolve -v 2's timings in ns: the Gröbner basis's `overall(elapsed)`, then FGLM's steps."""
    overall = [float(x) for x in re.findall(r'^overall\(elapsed\)\s+([0-9.]+) sec', log, re.M)]
    steps = {name: float(v) for name, v in re.findall(
        r'^(normal forms|multiplication matrix|scalar sequence|elimination polynomial|parametrizations)'
        r'[^\n]*?([0-9.]+)\s*\|\s*[0-9.]+\s*$', log, re.M)}
    out = {}
    if overall:
        out['basis'] = int(overall[0] * 1e9)
    if len(overall) > 1:
        out['conversion'] = int(overall[1] * 1e9)
    for key, name in (('operators', 'multiplication matrix'), ('sequence', 'scalar sequence'),
                      ('dependence', 'elimination polynomial'), ('parametrization', 'parametrizations')):
        if name in steps:
            out[key] = int(steps[name] * 1e9)
    return out


def grobx_stages(report):
    """grobx's report in ns: its grevlex runs (`ran ... time=`) and the FGLM change (`fglm`)."""
    basis = sum(float(t) for t in re.findall(r' ran number=\d+ .*?\btime=([0-9.]+)', report))
    fglm = re.search(r' fglm verdict=\S+ staircase=(\d+) find=([0-9.]+) change=([0-9.]+)', report)
    out = dict(basis=int(basis * 1e9))
    if fglm:
        out['conversion'] = int((float(fglm[2]) + float(fglm[3])) * 1e9)
        out['quotient_dimension'] = int(fglm[1])
    return out


def run_msolve(record, a, scratch):
    p, variables = int(record['field']['characteristic']), record['variables']
    clock = time.monotonic_ns()
    source = Path(scratch) / 'in.ms'
    source.write_text(public_ms_text(record))
    construction = time.monotonic_ns() - clock
    argv = [a.msolve, '-f', str(source), '-o', str(Path(scratch) / 'out.ms'), '-v', '2', '-l', '2',
            '-t', str(a.workers)]
    stop, rc, wall, peak = supervise(argv, a.remaining(), a.rss, Path(scratch) / 'stdout', Path(scratch) / 'stderr')
    # msolve writes its `-v` log to stderr.
    log = (Path(scratch) / 'stderr').read_text(errors='replace')
    result = dict(construction=construction, solve=wall, peak_rss_bytes=peak, argv=argv[:1] + argv[5:],
                  stages=msolve_stages(log))
    if stop or rc:
        return dict(result, stop=stop, failure=None if stop else f'msolve exited {rc}: '
                    + (Path(scratch) / 'stderr').read_text(errors='replace').strip()[-200:])
    parsed = parse_parametrization((Path(scratch) / 'out.ms').read_text())
    if parsed[0] == 'lex':
        _, used, form, text, dimension = parsed
        if list(used) != list(variables) or any(form[:-1]) or form[-1] != 1:
            raise ValueError('a lex basis whose variables or linear form are not the input\'s')
        result['quotient_dimension'] = dimension
        basis = parse_lex_basis(text, variables, p)
        return dict(result, points=lambda roots: lex_points(basis, len(variables), p, roots))
    if parsed[0] != 'zero':
        return dict(result, answer=parsed[0])
    result['quotient_dimension'] = parsed[6]
    return dict(result, points=lambda roots: parametrization_points(parsed, variables, p, roots))


def public_ms_text(record):
    return (','.join(record['variables']) + '\n' + record['field']['characteristic'] + '\n'
            + ',\n'.join(public.generator_texts(record)) + '\n')


def run_grobx(record, a, scratch):
    p, variables = int(record['field']['characteristic']), record['variables']
    clock = time.monotonic_ns()
    request = dict(variables=variables, modulus=p, order='lex', workers=a.workers,
                   generators=public.generator_texts(record), mode='raw', exact_reduction=True,
                   wall_ns=int(a.remaining() * 1e9))
    if a.rss:
        request['rss_bytes'] = a.rss
    source = Path(scratch) / 'request.json'
    source.write_text(json.dumps(request))
    construction = time.monotonic_ns() - clock
    argv = [a.grobx, str(source)]
    stop, rc, wall, peak = supervise(argv, a.remaining() + 30, a.rss and a.rss + a.rss // 16,
                                     Path(scratch) / 'stdout', Path(scratch) / 'stderr')
    result = dict(construction=construction, solve=wall, peak_rss_bytes=peak,
                  argv=[a.grobx, 'order=lex', 'mode=raw', 'exact_reduction=true', f'workers={a.workers}'])
    text = (Path(scratch) / 'stdout').read_text(errors='replace')
    reply = json.loads(text) if not stop and rc == 0 and text.strip() else {}
    if reply:
        result['stages'] = grobx_stages(reply.get('report') or '')
        result['version'] = reply.get('version')
    if stop:
        return dict(result, stop=stop)
    if reply.get('stopped'):
        kind = 'memory-stop' if re.search(r'memory|bytes|alloc', str(reply['stopped']), re.I) else 'timeout'
        return dict(result, stop=kind, detail=str(reply['stopped']))
    if rc or not reply:
        return dict(result, failure=f'grobx-driver exited {rc}: '
                    + (Path(scratch) / 'stderr').read_text(errors='replace').strip()[-200:])
    basis = parse_lex_basis(reply['basis'], variables, p)
    return dict(result, points=lambda roots: lex_points(basis, len(variables), p, roots))


def run_zeebra(record, a, scratch):
    clock = time.monotonic_ns()
    catalog = Path(scratch) / 'catalog.json'
    catalog.write_text(json.dumps([record]))
    construction = time.monotonic_ns() - clock
    m = json.loads(campaign_manifest.MANIFEST.read_text())
    flags = campaign_manifest.flags(m, a.tier, a.engine)
    wall_index = flags.index('--wall-s') + 1
    flags[wall_index] = str(max(1, math.floor(a.remaining())))
    argv = [a.zeebra, '--catalog', str(catalog), '--id', record['id'], '--task', 'point', '--stages',
            '--workers', str(a.workers), *flags]
    stop, rc, wall, peak = supervise(argv, a.remaining() + 30, a.rss, Path(scratch) / 'stdout', Path(scratch) / 'stderr')
    result = dict(construction=construction, solve=wall, peak_rss_bytes=peak, argv=[a.zeebra] + argv[5:])
    if stop:
        return dict(result, stop=stop)
    text = (Path(scratch) / 'stdout').read_text(errors='replace')
    try:
        reply = json.loads(text)
    except json.JSONDecodeError:
        return dict(result, failure=f'm34_matrix exited {rc}: '
                    + (Path(scratch) / 'stderr').read_text(errors='replace').strip()[-200:])
    result['stages'] = zeebra_stages(reply)
    result['reply'] = {k: reply.get(k) for k in ('status', 'error', 'engine', 'workers', 'point')}
    if reply.get('status') != 'complete' and reply.get('point') is None:
        error = str(reply.get('error') or reply.get('status'))
        kind = ('memory-stop' if re.search(r'Memory|Bytes|Budget|Storage', error) else
                'timeout' if re.search(r'Deadline|Time', error) else None)
        return dict(result, stop=kind, failure=None if kind else error, detail=error)
    if reply.get('point') == 'found':
        coordinates = [int(c) for c in reply['coordinates']]
        return dict(result, points=lambda roots: iter([coordinates]), extracted_inside=True)
    return dict(result, answer='none' if reply.get('point') == 'none' else 'inconsistent')


def zeebra_stages(reply):
    """The point task's clocks: `grevlex_ns`, `fglm_ns`, `search_ns`, and with `--stages` the FGLM
    object's. #1680 and #1803 item 2 add the signature route's; any `point_stages` object a later
    reply carries is copied as it is."""
    out = {}
    if reply.get('grevlex_ns') is not None:
        out['basis'] = reply['grevlex_ns']
    if reply.get('fglm_ns') is not None:
        out['conversion'] = reply['fglm_ns']
    if reply.get('search_ns') is not None:
        out['extraction'] = reply['search_ns']
    fglm = reply.get('fglm') or {}
    for key, name in (('operators', 'operator_construction_ns'), ('sequence', 'scalar_sequence_ns'),
                      ('dependence', 'dependence_ns')):
        if fglm.get(name) is not None:
            out[key] = fglm[name]
    if fglm.get('quotient_dimension') is not None:
        out['quotient_dimension'] = fglm['quotient_dimension']
    if isinstance(reply.get('point_stages'), dict):
        out.update(reply['point_stages'])
    return out


RUNNERS = dict(msolve=run_msolve, grobx=run_grobx, zeebra=run_zeebra)


# --- One attempt ----------------------------------------------------------------------------

def load_row(a):
    """The row's metadata and record, built from its generator (the construction stage's first part).
    The record names the commit it was built at; that `git` call is the harness's, not the row's,
    so it is made before the clock starts."""
    revision = commit()
    campaign_manifest.campaign_record.head = permutation_corpus.head = lambda: revision
    clock = time.monotonic_ns()
    if a.catalog:
        records = json.loads(Path(a.catalog).read_text())
        record = next(r for r in records if r['id'] == a.row)
        row = dict(id=a.row, task='T-PT1')
    else:
        rows = {r['id']: r for r in json.loads(campaign_manifest.MANIFEST.read_text())['rows']}
        if a.row in rows:
            row = rows[a.row]
            record = campaign_manifest.build(row, a.bin, a.gamba, a.air)
            if record is None:
                raise ValueError(f'{a.row}: its generator needs --bin, --gamba or --air')
        else:
            name, field = a.row.removeprefix('pt-').split('@')
            record = permutation_corpus.record(name, field, permutation_corpus.head(), task='T-PT1')
            row = dict(id=a.row, task='T-PT1')
    return row, record, time.monotonic_ns() - clock


def attempt(a):
    """One arm's whole route on one row, as a `point-pipeline-v1` record."""
    started = time.monotonic()
    a.remaining = lambda: max(0.0, a.wall_s - (time.monotonic() - started))
    row, record, built = load_row(a)
    p = int(record['field']['characteristic'])
    out = dict(schema=SCHEMA, row=a.row, task='T-PT1', characteristic=str(p), arm=a.arm, workers=a.workers,
               limits=dict(wall_seconds=a.wall_s, rss_bytes=a.rss), host=platform.node(),
               machine=f'{platform.system()} {platform.machine()}', commit=commit(),
               variables=len(record['variables']), equations=len(record['equations']))
    answer, mode = support(a.arm, p)
    if answer is None:
        return dict(out, outcome='unsupported-field', reason=mode, stages=dict(construction=built), total_ns=built)
    out.update(answer=answer, mode=mode)
    name, accepts, statement_point = verifier(record)
    out['verifier'] = name
    with tempfile.TemporaryDirectory(dir=a.scratch) as scratch:
        try:
            ran = RUNNERS[a.arm](record, a, scratch)
        except FileNotFoundError as error:
            return dict(out, outcome='failure', reason=f'absent: {error.filename}', stages=dict(construction=built))
        stages = dict(construction=built + ran['construction'])
        stages.update(ran.get('stages') or {})
        stages['solve'] = ran['solve']
        dimension = stages.pop('quotient_dimension', ran.get('quotient_dimension'))
        if dimension is not None:
            out['quotient_dimension'] = dimension
        out.update(argv=ran.get('argv'), peak_rss_bytes=ran.get('peak_rss_bytes'), stages=stages)
        if ran.get('version'):
            out['version'] = ran['version']
        if ran.get('stop'):
            return finish(out, ran['stop'], ran.get('detail') or f'stopped by the driver at {ran["stop"]}')
        if ran.get('failure'):
            return finish(out, 'failure', ran['failure'])
        if ran.get('answer'):
            kind = {'none': 'no-base-field-point', 'inconsistent': 'no-base-field-point',
                    'positive-dimensional': 'positive-dimensional'}[ran['answer']]
            return finish(out, kind, f'the arm\'s answer: {ran["answer"]}')
        extraction = [0]

        def roots(f):
            clock = time.monotonic_ns()
            try:
                return flint_roots(f, p, a.roots, scratch) if a.roots else python_roots(f, p)
            finally:
                extraction[0] += time.monotonic_ns() - clock

        clock = time.monotonic_ns()
        candidates, check = 0, 0
        try:
            for point in ran['points'](roots):
                if time.monotonic() - started > a.wall_s:
                    return finish(out, 'timeout', 'the wall passed during extraction')
                candidates += 1
                mapped = statement_point(point)
                tick = time.monotonic_ns()
                ok = accepts(mapped)
                check += time.monotonic_ns() - tick
                if ok:
                    whole = time.monotonic_ns() - clock
                    stages['check'] = check
                    if not ran.get('extracted_inside'):
                        stages['extraction'] = extraction[0]
                    stages['reconstruction'] = whole - extraction[0] - check
                    out.update(point=[str(x) for x in point], statement_point=[str(x) for x in mapped],
                               accepted=True, candidates=candidates,
                               mutations_rejected=mutations_rejected(accepts, mapped, p))
                    return finish(out, 'verified-point', None)
        except ValueError as error:
            return finish(out, 'positive-dimensional' if 'zero-dimensional' in str(error) else 'failure', str(error))
        stages['extraction'] = extraction[0]
        stages['reconstruction'] = time.monotonic_ns() - clock - extraction[0] - check
        stages['check'] = check
        if candidates:
            return finish(out, 'rejected-point', f'{candidates} candidate points, none accepted')
        return finish(out, 'no-base-field-point', 'no root of the univariate polynomial lies in GF(p)')


def finish(out, outcome, reason):
    stages = out.get('stages', {})
    total = stages.get('construction', 0) + stages.get('solve', 0) + sum(
        stages.get(k, 0) for k in ('reconstruction', 'check'))
    if not out.get('arm') == 'zeebra':
        total += stages.get('extraction', 0)
    return dict(out, outcome=outcome, reason=reason, total_ns=total)


def commit():
    try:
        return subprocess.run(['git', '-C', str(ROOT), 'rev-parse', 'HEAD'], capture_output=True,
                              text=True).stdout.strip() or None
    except OSError:
        return None


# --- The stage table -------------------------------------------------------------------------

COLUMNS = (('construction', 'construction'), ('basis', 'basis'), ('conversion', 'conversion'),
           ('operators', 'operators'), ('sequence', 'sequence'), ('dependence', 'dependence'),
           ('extraction', 'extraction'), ('reconstruction', 'reconstruction'), ('check', 'check'))


def seconds(ns):
    return '–' if ns is None else f'{ns / 1e9:.3f}'


def table(records):
    head = ('| Row | Arm | Workers | Outcome | ' + ' | '.join(t for _, t in COLUMNS)
            + ' | solve (process) | total s | peak MiB |')
    lines = [head, '|' + '---|' * (head.count('|') - 1)]
    for r in sorted(records, key=lambda r: (r['row'], ARMS.index(r['arm']), r['workers'])):
        s = r.get('stages') or {}
        peak = r.get('peak_rss_bytes')
        lines.append(f'| `{r["row"]}` | {r["arm"]} | {r["workers"]} | {r["outcome"]} | '
                     + ' | '.join(seconds(s.get(k)) for k, _ in COLUMNS)
                     + f' | {seconds(s.get("solve"))} | {seconds(r.get("total_ns"))} | '
                     + ('–' if not peak else f'{peak / 2**20:.0f}') + ' |')
    return '\n'.join(lines)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    sub = parser.add_subparsers(dest='command', required=True)
    c = sub.add_parser('capabilities')
    c.add_argument('--json', action='store_true')
    r = sub.add_parser('run')
    r.add_argument('--arm', choices=ARMS, required=True)
    r.add_argument('--row', required=True)
    r.add_argument('--catalog')
    r.add_argument('--bin', help='the examples directory, for rows a Zeebra example generates')
    r.add_argument('--gamba')
    r.add_argument('--air')
    r.add_argument('--workers', type=int, default=1)
    r.add_argument('--wall-s', type=float, default=1800)
    r.add_argument('--rss-mib', type=int, default=64 * 1024)
    r.add_argument('--tier', default='discovery', help='the campaign tier whose admission flags Zeebra gets')
    r.add_argument('--engine', default='adaptive', help='the m34_matrix engine of the zeebra arm')
    r.add_argument('--msolve', default='msolve')
    r.add_argument('--grobx', default='grobx-driver')
    r.add_argument('--zeebra', help='m34_matrix (default: --bin/m34_matrix)')
    r.add_argument('--roots', help='flint-primitives-driver; without it a Python root finder, for tests only')
    r.add_argument('--scratch')
    t = sub.add_parser('table')
    t.add_argument('records', nargs='+')
    a = parser.parse_args(argv)
    if a.command == 'capabilities':
        rows = capabilities()
        if a.json:
            print(json.dumps(rows, indent=1))
            return 0
        print('| Family | Field | Arm | Returns | Mode or reason |\n|---|---|---|---|---|')
        for row in rows:
            print(f'| {row["family"]} | {row["field"]} | {row["arm"]} | {row["answer"] or "unsupported-field"} '
                  f'| {row["mode"] or row["reason"]} |')
        return 0
    if a.command == 'table':
        records = [json.loads(line) for path in a.records
                   for line in (gzip.open(path, 'rt') if path.endswith('.gz') else open(path)).read().splitlines()
                   if line.strip()]
        print(table(records))
        return 0
    a.rss = a.rss_mib * 2**20
    if a.arm == 'zeebra' and not a.zeebra:
        if not a.bin:
            parser.error('the zeebra arm needs --zeebra or --bin')
        a.zeebra = str(Path(a.bin) / 'm34_matrix')
    record = attempt(a)
    print(json.dumps(record), flush=True)
    # 0: a record with an outcome; 1: a wrong answer (a point the verifier rejects); 2: no run.
    return {'rejected-point': 1, 'failure': 2}.get(record['outcome'], 0)


if __name__ == '__main__':
    sys.exit(main())
