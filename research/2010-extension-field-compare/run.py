#!/usr/bin/env python3
"""#2010: Zeebra, OpenF4 and Singular up the frozen ladders, one process an attempt, every basis
checked in the field's own arithmetic outside the attempt.

    run.py run --plan laptop|bench --arm BIN --fixtures DIR --out DIR [--resume]
               [--families mq,bilinear] [--fields gf16,...] [--engines zeebra,openf4,singular]
               [--workers 1,8] [--wall-s S] [--rss-bytes B] [--repetitions R] [--max-size K]
    run.py summarize DIR > DIR/summary.md

`--fixtures` must hold what `fixtures.py write` produced; `run` regenerates every cell and refuses
(exit 2) unless each file matches the manifest's frozen digest. Each attempt is
`BIN <cell.sys> --engine E --workers W --wall-s S --rss-bytes B` (extfield_arm.rs). The parent
adds what only it sees: process wall, the attempt's peak RSS and CPU from wait4 (the arm and the
engine it started), effective parallelism (CPU / wall), and the checks.

The ladder rule: per (family, field, engine, workers) the rungs run smallest first, and the first
rung that does not complete stops the climb. Every larger rung is recorded `not-attempted`, so the
largest completed rung is the engine's frontier under the plan's limits. A refusal (Singular has no
0x11B field, and one worker only) is recorded on every rung and costs nothing.

Checks on every completed attempt, by this script's own arithmetic over the manifest's field (no
engine is consulted): the basis is monic and reduced under grevlex; every generator of the fixture
reduces to zero modulo it (the input ideal is inside the basis's ideal); every S-pair not skipped
by Buchberger's coprime criterion reduces to zero (it is a Groebner basis); and the planted point
is a zero of every element. The reverse inclusion is what the engines' agreement supplies:
`summarize` compares the canonical digests of every engine's basis on each cell, Singular's
included where it serves the field.

Limits: the plan's wall is each engine's own (Zeebra's F4 deadline, the supervisor's kill for
OpenF4 and Singular). The parent kills an attempt at wall + grace and records it `unattributed`
(rerun it; it is not a time stop). On Linux, when `tools/attempt_cgroup.py probe` passes, each
attempt runs in a cgroup capped at the plan's RSS bytes, and a cap kill is recorded `memory`.
On macOS nothing caps memory: the figure is recorded, not enforced.
"""
import argparse
import gzip
import hashlib
import json
import os
import platform
import re
import shlex
import signal
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import fixtures  # noqa: E402

ENGINES = ('zeebra', 'openf4', 'singular')
GIB = 1 << 30

# The bench plan is #2000's P620 budget at the `discovery` tier (docs/guide/benchmarking.md): a
# 1,740 s solver wall inside a 30 min job, a 64 GiB ceiling. The laptop plan is a development read.
PLANS = {
    'laptop': {'workers': [1], 'wall_s': 120.0, 'rss_bytes': 16 * GIB, 'repetitions': 3,
               'repeat_below_s': 10.0, 'max_size': {'mq': 20, 'bilinear': 9}},
    'bench': {'workers': [1, 8], 'wall_s': 1740.0, 'rss_bytes': 64 * GIB, 'repetitions': 3,
              'repeat_below_s': 60.0, 'max_size': {}},
}
STOPS = ('timeout', 'memory', 'tool-cap', 'error', 'unattributed', 'output-unfinished')


# --- polynomials over the manifest's fields -------------------------------------------------------

TERM = re.compile(r'[+-]?[^+-]+')


def parse_polynomial(text, field, variables):
    """{exponent tuple: coefficient} from the instance text: `c*x1^2*x3`, signs allowed."""
    index = {name: i for i, name in enumerate(variables)}
    terms = {}
    for raw in TERM.findall(text.replace(' ', '')):
        sign = -1 if raw.startswith('-') else 1
        body = raw.lstrip('+-')
        coefficient, exponents = 1, [0] * len(variables)
        for factor in body.split('*'):
            if not factor:
                raise ValueError(f'empty factor in {text!r}')
            if factor[0].isdigit():
                value = int(factor)
                if field.modulus and value >= field.order:
                    raise ValueError(f'{value} is not a reduced element of {field.label}')
                coefficient = field.mul(coefficient, value % field.order if not field.modulus else value)
            else:
                name, _, power = factor.partition('^')
                if name not in index:
                    raise ValueError(f'unknown variable {name!r}')
                exponents[index[name]] += int(power or 1)
        if sign < 0:
            coefficient = field.neg(coefficient)
        key = tuple(exponents)
        terms[key] = field.add(terms.get(key, 0), coefficient)
        if terms[key] == 0:
            del terms[key]
    return terms


def grevlex_key(exponents):
    """Larger key, larger monomial: total degree, then the smaller exponent at the last place
    where two monomials differ (x1 > x2 > ... > xn)."""
    return (sum(exponents), tuple(-e for e in reversed(exponents)))


def leading(terms):
    return max(terms, key=grevlex_key)


def divides(a, b):
    return all(x <= y for x, y in zip(a, b))


def normal_form(field, terms, basis):
    """The full remainder of `terms` modulo `basis` (each element monic), by repeated division."""
    remainder = dict(terms)
    leads = [(leading(g), g) for g in basis]
    result = {}
    while remainder:
        top = leading(remainder)
        c = remainder.pop(top)
        for lm, g in leads:
            if divides(lm, top):
                shift = tuple(x - y for x, y in zip(top, lm))
                for mono, gc in g.items():
                    if mono == lm:
                        continue
                    key = tuple(x + y for x, y in zip(mono, shift))
                    value = field.add(remainder.get(key, 0), field.neg(field.mul(c, gc)))
                    if value:
                        remainder[key] = value
                    else:
                        remainder.pop(key, None)
                break
        else:
            result[top] = c
    return result


def s_polynomial(field, f, g):
    lf, lg = leading(f), leading(g)
    lcm = tuple(max(x, y) for x, y in zip(lf, lg))
    out = {}
    for poly, lead, sign in ((f, lf, 1), (g, lg, -1)):
        shift = tuple(x - y for x, y in zip(lcm, lead))
        for mono, c in poly.items():
            key = tuple(x + y for x, y in zip(mono, shift))
            value = field.add(out.get(key, 0), c if sign > 0 else field.neg(c))
            if value:
                out[key] = value
            else:
                out.pop(key, None)
    return out


def canonical(field, basis, variables):
    """One line a polynomial, terms by descending grevlex, lines sorted: equal text, equal basis."""
    lines = []
    for g in basis:
        parts = []
        for mono in sorted(g, key=grevlex_key, reverse=True):
            name = fixtures.monomial_text(mono)
            parts.append(f'{g[mono]}*{name}' if name else str(g[mono]))
        lines.append(' + '.join(parts) if parts else '0')
    return '\n'.join(sorted(lines)) + '\n'


def check_basis(field, variables, point, generators, basis_text):
    """The checks on one completed basis: a dict of named booleans, a digest, and any problem."""
    out = {'monic': False, 'reduced': False, 'generators_reduce_to_zero': False,
           'spairs_reduce_to_zero': False, 'point_is_a_zero': False, 'checked': False,
           'basis_sha256': None, 'problem': None}
    try:
        basis = [parse_polynomial(line, field, variables)
                 for line in basis_text.splitlines() if line.strip()]
    except ValueError as error:
        out['problem'] = f'unreadable basis: {error}'
        return out
    if not basis or any(not g for g in basis):
        out['problem'] = 'empty basis or a zero element'
        return out
    out['basis_sha256'] = hashlib.sha256(canonical(field, basis, variables).encode()).hexdigest()
    leads = [leading(g) for g in basis]
    out['monic'] = all(g[lm] == 1 for g, lm in zip(basis, leads))
    # No term of an element, its leading term included, is divisible by another's leading term.
    out['reduced'] = not any(divides(leads[j], mono)
                             for i, g in enumerate(basis) for mono in g
                             for j in range(len(basis)) if j != i)
    unit = len(basis) == 1 and leads[0] == tuple([0] * len(variables))
    out['generators_reduce_to_zero'] = all(not normal_form(field, g, basis) for g in generators)
    spairs = True
    for i in range(len(basis)):
        for j in range(i + 1, len(basis)):
            if all(min(x, y) == 0 for x, y in zip(leads[i], leads[j])):
                continue
            if normal_form(field, s_polynomial(field, basis[i], basis[j]), basis):
                spairs = False
    out['spairs_reduce_to_zero'] = spairs
    out['point_is_a_zero'] = not unit and all(fixtures.evaluate(field, g, point) == 0 for g in basis)
    out['checked'] = all(out[k] for k in ('monic', 'reduced', 'generators_reduce_to_zero',
                                          'spairs_reduce_to_zero', 'point_is_a_zero'))
    if not out['checked']:
        out['problem'] = 'failed: ' + ', '.join(
            k for k in ('monic', 'reduced', 'generators_reduce_to_zero', 'spairs_reduce_to_zero',
                        'point_is_a_zero') if not out[k])
    return out


def read_fixture(path, field):
    variables, point, generators = [], [], []
    for line in Path(path).read_text().splitlines():
        key, _, rest = line.partition(' ')
        if key == 'variables':
            variables = rest.split()
        elif key == 'point':
            point = [int(a) for a in rest.split()]
        elif key == 'g':
            generators.append(rest)
    return variables, point, [parse_polynomial(g, field, variables) for g in generators]


# --- the ladder -----------------------------------------------------------------------------------

def ladder(manifest, plan, families, fields, engines, workers, max_size):
    """The (family, field, engine, workers) climbs, each a list of cells smallest first."""
    climbs = []
    for family in manifest['families']:
        if family['name'] not in families:
            continue
        ceiling = max_size if max_size is not None else plan['max_size'].get(family['name'])
        sizes = [s for s in family['sizes'] if ceiling is None or s <= ceiling]
        for label in manifest['field_order']:
            if label not in fields:
                continue
            for engine in engines:
                for w in workers:
                    cells = [{'family': family['name'], 'size': s, 'field': label,
                              'row': fixtures.row_name(family['name'], s),
                              'cell': f'{fixtures.row_name(family["name"], s)}@{label}'} for s in sizes]
                    climbs.append({'family': family['name'], 'field': label, 'engine': engine,
                                   'workers': w, 'cells': cells})
    return climbs


def climb_outcomes(outcomes):
    """Given the outcome of each rung attempted so far (smallest first), whether to go on."""
    return not any(o in STOPS for o in outcomes)


def largest_completed(records):
    """The largest size whose attempts all completed and checked, per (family, field, engine,
    workers); a rung with any unchecked completion does not count."""
    best = {}
    by_rung = {}
    for r in records:
        if r.get('record') != 'attempt':
            continue
        key = (r['family'], r['field'], r['engine'], r['workers'])
        by_rung.setdefault((key, r['size']), []).append(r)
    for (key, size), rs in by_rung.items():
        if all(r['outcome'] == 'completed' and r.get('check', {}).get('checked') for r in rs):
            best[key] = max(best.get(key, 0), size)
    return best


# --- running --------------------------------------------------------------------------------------

def git_state():
    def git(*args):
        return subprocess.run(['git', '-C', str(ROOT), *args], capture_output=True, text=True).stdout.strip()
    return {'commit': git('rev-parse', 'HEAD'),
            'dirty': bool(git('status', '--porcelain', '--untracked-files=no'))}


def sha256_file(path):
    digest = hashlib.sha256()
    with open(path, 'rb') as stream:
        for block in iter(lambda: stream.read(1 << 17), b''):
            digest.update(block)
    return digest.hexdigest()


def tool_identity():
    prefix = os.environ.get('ZEEBRA_EXT_PREFIX', str(Path.home() / '.local/opt/zeebra-ext'))
    driver = Path(os.environ.get('ZEEBRA_OPENF4_DRIVER', f'{prefix}/bin/openf4-driver'))
    singular = os.environ.get('ZEEBRA_SINGULAR', 'Singular')
    out = {'openf4_driver': str(driver), 'openf4_driver_sha256': None, 'openf4_sidecar': None,
           'singular': singular, 'singular_version': None}
    if driver.is_file():
        out['openf4_driver_sha256'] = sha256_file(driver)
        sidecar = Path(str(driver) + '.build')
        if sidecar.is_file():
            out['openf4_sidecar'] = sidecar.read_text().strip().splitlines()
    try:
        out['singular_version'] = subprocess.run(
            [singular, '-q'], input='system("version");quit;', capture_output=True, text=True,
            timeout=60).stdout.strip()
    except (OSError, subprocess.TimeoutExpired):
        pass
    return out


def maxrss_bytes(raw):
    """wait4's ru_maxrss: KiB on Linux, bytes on macOS."""
    return raw if sys.platform == 'darwin' else raw * 1024


def cgroup_usable(rss_bytes):
    if not rss_bytes or not sys.platform.startswith('linux'):
        return False
    probe = subprocess.run([sys.executable, str(ROOT / 'tools/attempt_cgroup.py'), 'probe'],
                           capture_output=True)
    return probe.returncode == 0


def killed_outcome(engine):
    """An attempt the parent killed at wall + grace. Zeebra's wall is its own deadline inside the
    process, so a Zeebra attempt still running then is a time stop, as bench-job types a Zeebra arm
    killed at its job wall (a batch in progress overran the deadline). A comparand's is
    `unattributed`: with no reply the solve and the output cannot be told apart, so it is rerun
    and is not a time stop (external-comparison-protocol.md section 3, rule 5)."""
    return 'timeout' if engine == 'zeebra' else 'unattributed'


def attempt(args, plan, cell, engine, workers, work):
    """One attempt in its own process; the arm's JSON plus the parent's measurements."""
    fixture = Path(args.fixtures) / f'{cell["cell"]}.sys'
    basis_path = work / f'{cell["cell"]}.{engine}.w{workers}.basis'
    if basis_path.exists():
        basis_path.unlink()
    command = [args.arm, str(fixture), '--engine', engine, '--workers', str(workers),
               '--wall-s', str(plan['wall_s']), '--work', str(work / 'scratch'),
               '--basis-out', str(basis_path)]
    if plan['rss_bytes']:
        command += ['--rss-bytes', str(plan['rss_bytes'])]
    if plan['cgroup']:
        command = [sys.executable, str(ROOT / 'tools/attempt_cgroup.py'), 'run', '--memory-max',
                   str(plan['rss_bytes']), '--', *command]
    grace = 60.0 + plan['wall_s'] / 30
    start = time.monotonic()
    process = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                               start_new_session=True)
    killed = False
    deadline = start + plan['wall_s'] + grace
    while True:
        pid, status, usage = os.wait4(process.pid, os.WNOHANG)
        if pid:
            break
        if time.monotonic() > deadline and not killed:
            os.killpg(process.pid, signal.SIGKILL)
            killed = True
        time.sleep(0.02)
    wall = time.monotonic() - start
    stdout = process.stdout.read().decode(errors='replace')
    stderr = process.stderr.read().decode(errors='replace')
    record = None
    for line in stdout.splitlines():
        if line.startswith('{') and '"extfield-arm-v1"' in line:
            record = json.loads(line)
    cgroup = None
    for line in stderr.splitlines():
        if line.startswith('{') and '"outcome"' in line:
            try:
                cgroup = json.loads(line)
            except ValueError:
                pass
    if record is None:
        record = {'cell': cell['cell'], 'engine': engine, 'workers': workers,
                  'outcome': killed_outcome(engine) if killed else 'error',
                  'detail': ('killed by the parent at wall + grace' if killed
                             else f'no arm record; exit {status}; stderr tail: {stderr[-800:]}')}
    if cgroup and cgroup.get('outcome') == 'memory-cap':
        record['outcome'], record['limit'] = 'memory', f'rss_bytes={plan["rss_bytes"]}'
    cpu = usage.ru_utime + usage.ru_stime
    record.update({
        'record': 'attempt', 'family': cell['family'], 'size': cell['size'],
        'process_wall_s': round(wall, 6), 'process_cpu_s': round(cpu, 6),
        'effective_parallelism': round(cpu / wall, 3) if wall > 0 else None,
        'process_maxrss_bytes': maxrss_bytes(usage.ru_maxrss),
        'memory_cap': 'cgroup' if plan['cgroup'] else 'not enforced',
        'cgroup': cgroup, 'argv': shlex.join(command),
    })
    if record['outcome'] == 'completed':
        field = fixtures.fields_of(args.manifest)[cell['field']]
        variables, point, generators = read_fixture(fixture, field)
        text = basis_path.read_text() if basis_path.exists() else ''
        record['check'] = check_basis(field, variables, point, generators, text)
        if len(text) <= 64 * 1024:
            record['basis'] = text
    return record


def resumed(path):
    """(cell, engine, workers) -> the outcome a stream already holds for it: a stop wins over a
    completion, so a resumed climb stops where the interrupted one did."""
    done = {}
    for r in fixtures_records(path):
        if r.get('record') == 'attempt':
            key = (r['cell'], r['engine'], r['workers'])
            if done.get(key) not in STOPS:
                done[key] = r['outcome']
    return done


def run(args):
    manifest = fixtures.load_manifest()
    args.manifest = manifest
    problems = fixtures.check(manifest, args.fixtures)
    if problems:
        for p in problems[:20]:
            print(p, file=sys.stderr)
        print('run: the fixtures are not the frozen ones; run fixtures.py write first', file=sys.stderr)
        return 2
    plan = dict(PLANS[args.plan])
    for key in ('wall_s', 'rss_bytes', 'repetitions'):
        if getattr(args, key) is not None:
            plan[key] = getattr(args, key)
    workers = [int(w) for w in args.workers.split(',')] if args.workers else plan['workers']
    plan['cgroup'] = cgroup_usable(plan['rss_bytes'])
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    work = out / 'work'
    work.mkdir(exist_ok=True)
    stream_path = out / 'attempts.jsonl'
    done = resumed(stream_path) if args.resume and stream_path.exists() else {}
    header = {'record': 'header', 'schema': 'extfield-run-v1', 'issue': 2010, 'plan': args.plan,
              'limits': {k: plan[k] for k in ('wall_s', 'rss_bytes', 'repetitions', 'repeat_below_s')},
              'memory_cap': 'cgroup' if plan['cgroup'] else 'not enforced',
              'workers': workers, 'started': time.strftime('%Y-%m-%dT%H:%M:%S%z'),
              'machine': os.environ.get('ZEEBRA_MACHINE', platform.node()),
              'platform': platform.platform(), 'processor': platform.processor() or platform.machine(),
              'cpus': os.cpu_count(), 'affinity': sorted(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else None,
              'arm': args.arm, 'arm_sha256': sha256_file(args.arm), 'manifest_sha256': sha256_file(fixtures.MANIFEST),
              **git_state(), **tool_identity(),
              'argv': shlex.join(sys.argv)}
    families = args.families.split(',') if args.families else [f['name'] for f in manifest['families']]
    fields = args.fields.split(',') if args.fields else manifest['field_order']
    engines = args.engines.split(',') if args.engines else list(ENGINES)
    with open(stream_path, 'a') as stream:
        stream.write(json.dumps(header) + '\n')
        stream.flush()
        for climb in ladder(manifest, plan, families, fields, engines, workers, args.max_size):
            outcomes = []
            for cell in climb['cells']:
                key = (cell['cell'], climb['engine'], climb['workers'])
                if key in done:
                    outcomes.append(done[key])
                    continue
                if not climb_outcomes(outcomes):
                    stream.write(json.dumps({
                        'record': 'attempt', 'cell': cell['cell'], 'family': cell['family'],
                        'size': cell['size'], 'field': cell['field'], 'engine': climb['engine'],
                        'workers': climb['workers'], 'outcome': 'not-attempted',
                        'detail': f'a smaller rung stopped: {outcomes[-1]}'}) + '\n')
                    continue
                for repetition in range(plan['repetitions']):
                    record = attempt(args, plan, cell, climb['engine'], climb['workers'], work)
                    record['repetition'] = repetition
                    record.setdefault('field', cell['field'])
                    stream.write(json.dumps(record) + '\n')
                    stream.flush()
                    print(f'{cell["cell"]} {climb["engine"]} w{climb["workers"]} #{repetition}: '
                          f'{record["outcome"]} {record.get("engine_wall_s")} s'
                          f'{"" if record.get("check", {}).get("checked", True) else " CHECK FAILED"}',
                          file=sys.stderr)
                    if record['outcome'] != 'completed' or record['process_wall_s'] > plan['repeat_below_s']:
                        break
                outcomes.append(record['outcome'])
    return 0


# --- summarizing ----------------------------------------------------------------------------------

def fixtures_records(path):
    opener = gzip.open if str(path).endswith('.gz') else open
    with opener(path, 'rt') as stream:
        for line in stream:
            if line.strip():
                yield json.loads(line)


def agreement(records):
    """Per cell: the canonical digest each engine's basis had, and whether they are all equal."""
    digests = {}
    for r in records:
        if r.get('record') == 'attempt' and r.get('check', {}).get('basis_sha256'):
            digests.setdefault(r['cell'], {}).setdefault(r['engine'], set()).add(r['check']['basis_sha256'])
    return {cell: {'engines': sorted(d), 'agree': len(set().union(*d.values())) == 1}
            for cell, d in digests.items()}


def summarize(paths):
    records = [r for p in paths for r in fixtures_records(p)]
    headers = [r for r in records if r.get('record') == 'header']
    attempts = [r for r in records if r.get('record') == 'attempt']
    lines = ['# #2010 summary', '']
    for h in headers:
        lines.append(f'- plan `{h["plan"]}` at `{h["commit"][:12]}`{" (dirty)" if h["dirty"] else ""}, '
                     f'{h["machine"]}, wall {h["limits"]["wall_s"]} s, RSS {h["limits"]["rss_bytes"]} B '
                     f'({h["memory_cap"]}), started {h["started"]}')
    lines += ['', '## Largest completed and checked rung', '',
              '| Family | Field | Engine | Workers | Largest | Stopped at |', '|---|---|---|--:|--:|---|']
    best = largest_completed(attempts)
    climbs = {}
    for r in attempts:
        climbs.setdefault((r['family'], r['field'], r['engine'], r['workers']), []).append(r)
    for key in sorted(climbs, key=lambda k: (k[0], k[1], ENGINES.index(k[2]), k[3])):
        stop = next((f'{r["cell"].split("@")[0]}: {r["outcome"]}' for r in sorted(climbs[key], key=lambda r: r['size'])
                     if r['outcome'] not in ('completed', 'not-attempted')), '')
        size = best.get(key)
        label = fixtures.row_name(key[0], size) if size else 'none'
        lines.append(f'| {key[0]} | {key[1]} | {key[2]} | {key[3]} | {label} | {stop} |')
    lines += ['', '## Times', '',
              'Engine wall, least of the attempts, seconds; process wall and peak RSS of the same attempt. '
              '`refused` and stops carry no time.', '',
              '| Cell | Engine | Workers | Outcome | Engine s | Process s | Peak RSS MiB | CPU/wall | Checked |',
              '|---|---|--:|---|--:|--:|--:|--:|---|']
    groups = {}
    for r in attempts:
        groups.setdefault((r['cell'], r['engine'], r['workers']), []).append(r)
    order = {c['cell']: i for i, c in enumerate(fixtures.cells(fixtures.load_manifest()))}
    for key in sorted(groups, key=lambda k: (order.get(k[0], 0), ENGINES.index(k[1]), k[2])):
        rs = groups[key]
        if rs[0]['outcome'] == 'not-attempted':
            continue
        done = [r for r in rs if r['outcome'] == 'completed' and r.get('engine_wall_s') is not None]
        best_r = min(done, key=lambda r: r['engine_wall_s']) if done else rs[0]
        checked = 'yes' if done and all(r.get('check', {}).get('checked') for r in done) else ('' if not done else 'NO')
        es = f'{best_r["engine_wall_s"]:.3f}' if done else ''
        ps = f'{best_r["process_wall_s"]:.3f}' if done and best_r.get('process_wall_s') is not None else ''
        rss = f'{best_r["process_maxrss_bytes"] / (1 << 20):.0f}' if done and best_r.get('process_maxrss_bytes') else ''
        par = f'{best_r["effective_parallelism"]:.2f}' if done and best_r.get('effective_parallelism') is not None else ''
        outcome = rs[0]['outcome'] if not done else f'completed x{len(done)}'
        lines.append(f'| {key[0]} | {key[1]} | {key[2]} | {outcome} | {es} | {ps} | {rss} | {par} | {checked} |')
    agree = agreement(attempts)
    lines += ['', '## Agreement', '']
    disagreeing = [c for c, a in agree.items() if not a['agree']]
    with_singular = [c for c, a in agree.items() if 'singular' in a['engines'] and len(a['engines']) > 1]
    lines.append(f'- {len(agree)} cells with at least one checked basis; {len(agree) - len(disagreeing)} '
                 f'with every engine\'s basis equal, {len(disagreeing)} disagreeing'
                 + (f' ({", ".join(sorted(disagreeing))})' if disagreeing else '') + '.')
    lines.append(f'- Singular\'s basis is among them on {len(with_singular)} cells.')
    failed = [r for r in attempts if r['outcome'] == 'completed' and not r.get('check', {}).get('checked')]
    lines.append(f'- {len(failed)} completed attempts failed a check'
                 + (': ' + ', '.join(f'{r["cell"]} {r["engine"]} ({r["check"].get("problem")})' for r in failed) if failed else '.'))
    single = [c for c, a in agree.items() if len(a['engines']) == 1]
    if single:
        lines.append(f'- One engine only (no cross-check): {", ".join(sorted(single))}.')
    return '\n'.join(lines) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest='command', required=True)
    r = sub.add_parser('run')
    r.add_argument('--plan', choices=sorted(PLANS), required=True)
    r.add_argument('--arm', required=True)
    r.add_argument('--fixtures', required=True)
    r.add_argument('--out', required=True)
    r.add_argument('--resume', action='store_true')
    r.add_argument('--families')
    r.add_argument('--fields')
    r.add_argument('--engines')
    r.add_argument('--workers')
    r.add_argument('--wall-s', dest='wall_s', type=float)
    r.add_argument('--rss-bytes', dest='rss_bytes', type=int)
    r.add_argument('--repetitions', type=int)
    r.add_argument('--max-size', dest='max_size', type=int)
    s = sub.add_parser('summarize')
    s.add_argument('paths', nargs='+')
    args = parser.parse_args()
    if args.command == 'run':
        return run(args)
    paths = []
    for p in args.paths:
        p = Path(p)
        paths += sorted(p.glob('attempts.jsonl*')) if p.is_dir() else [p]
    sys.stdout.write(summarize(paths))
    return 0


if __name__ == '__main__':
    sys.exit(main())
