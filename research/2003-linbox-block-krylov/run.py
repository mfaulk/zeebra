#!/usr/bin/env python3
"""#2003, laptop stage: LinBox's block Krylov pieces on Zeebra's FGLM operators.

    run.py --bin EXAMPLES --driver LINBOX_DRIVER --frozen FROZEN --out OUT --commit SHA
    run.py --self-test

EXAMPLES holds `fglm_operator_export`, `m34_matrix` and `matrix_generator` built `--release`;
LINBOX_DRIVER is `tools/external/linbox-driver` built by its Makefile; FROZEN is the `--out` of
`research/1963-conversion-ladder/manifest.py freeze` for the rows below. OUT (outside the
checkout) gets `records.jsonl`, one line a step, appended as each finishes, and the exported
operators under `export/`. A step already in `records.jsonl` is skipped, so a stopped run resumes.

The steps, in order:

  export   each row's operator and reference, written at one and at eight workers; the two must be
           the same bytes, and the frozen record's digest must be #1963's pin (`bases.json`)
  smoke    the driver's own `smoke.py`: every Givaro field against Python's integers
  apply    each row's products in every Givaro field the driver offers, with no sequence
  lengths  on the two D = 2,187 rows, the generator from 2 ceil(D/w) - 1, 2 ceil(D/w) and
           2 ceil(D/w) + 1 terms: which lengths determine it
  planted  `matrix_generator --dump` against `linbox-driver planted`
  scaling  the same on larger planted sequences, REPETITIONS times: the generators' own cost
  attempt  the timed cells: Zeebra's scalar conversion at 1 and at 8 workers, LinBox's scalar
           sequence with its independent projections, and LinBox's block sequence and generators
           at each width, each in its own process; REPETITIONS of each, the order rotated

`--bench` is the bench host's read (the note's "What remains"): it adds the D = 16,807 row, with
one repetition of its scalar and width-8 cells (`--top-repetitions`; a LinBox sequence there is
hours), and the generators at D = 4,802 and 16,807. The laptop records were written without it.

Every child is started here, followed by its pid alone, and killed past its wall or its resident
bound. Peak RSS is the child's own `ru_maxrss` from `wait4`.

Exit 0: every step ran and every check in it held. 1: a check failed (the record says which).
2: a step could not be run.
"""
import argparse
import hashlib
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
PINS = ROOT / 'research' / '1963-conversion-ladder' / 'bases.json'
SMOKE = ROOT / 'tools' / 'external' / 'linbox-driver' / 'smoke.py'

# `ru_maxrss` is bytes on macOS and kilobytes on Linux.
MAXRSS_UNIT = 1 if sys.platform == 'darwin' else 1024

# `field` is the Givaro field the timed cells run in: the fastest of those LinBox computes exactly
# in at the row's modulus (the driver's README, "Fields"; the `apply` step times the others).
# `independent` is how many independent scalar projections the scalar arm clocks: each costs one
# more scalar sequence, so the slow field gets two.
ROWS = (
    dict(row='pt-poseidon2-rf2-rp3-s0@koalabear', d=2187, field='int64', independent=8,
         fields=('int64', 'uint64', 'recint', 'integer')),
    dict(row='pt-feistel-mimc-r7@w59', d=2187, field='integer', independent=8,
         fields=('uint128', 'recint', 'integer')),
    dict(row='pt-poseidon2-rf2-rp2-s0@goldilocks', d=2401, field='integer', independent=2,
         fields=('uint128', 'recint', 'integer')),
)
# The bench host's row (the note's "What remains"): `--bench` adds it to the three above. One
# LinBox sequence there is hours, so it gets one repetition, one width and no second projection.
BENCH_ROWS = (
    dict(row='pt-poseidon2-rf2-rp3-s0@goldilocks', d=16807, field='integer', independent=0,
         fields=('integer',), repetitions=1, widths=(8,)),
)
# The one arm known to be inexact: LinBox's accumulator for `Givaro::Modular<uint64_t, Compute_t>`
# above 2^32. Its products are required to be wrong, so that a fixed LinBox is noticed.
INEXACT = ('uint128',)
WIDTHS = (1, 2, 4, 8)
WORKERS = (1, 8)
REPETITIONS = 3

# #1963's forced arms: `manifest.zeebra_flags('discovery', 600)`. The self-test holds them equal.
ZEEBRA_FLAGS = ('--engine', 'adaptive', '--wall-s', '600', '--live-budget-mb', '68720',
                '--matrix-side', '100000000', '--conversion-mb', '68720',
                '--conversion-dimension', '40000')

# (field, width, dimension, the driver's field): planted sequences with 16 held-out terms, enough
# for Coppersmith's own stopping rule.
PLANTED = (('m31', 1, 40, 'int64'), ('m31', 4, 67, 'int64'), ('m31', 8, 200, 'int64'),
           ('goldilocks', 4, 67, 'integer'), ('goldilocks', 8, 200, 'recint'),
           ('wide353', 2, 51, 'recint'))
# The generator alone, on planted sequences at growing dimension: (field, the driver's field,
# dimensions). The slow field stops at the laptop rows' dimension.
SCALING = (('m31', 'int64', (1200, 2401, 4802, 9604)),
           ('goldilocks', 'integer', (600, 1200, 2401)))
# What `--bench` adds: the generator at the top rung's own dimension.
SCALING_BENCH = (('m31', 'int64', (16807,)), ('goldilocks', 'integer', (4802, 16807)))


def name(row):
    """`field/base`, as #1963 names a rung's directory."""
    base, _, field = row.partition('@')
    return f'{field}/{base}'


def sha256_file(path):
    digest = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            digest.update(chunk)
    return digest.hexdigest()


def cells(rows=ROWS, widths=WIDTHS, workers=WORKERS):
    """One row's arms, in the order repetition 0 runs them."""
    out = []
    for entry in rows:
        arms = [dict(arm=f'zeebra-{w}', engine='zeebra', workers=w) for w in workers]
        arms.append(dict(arm='linbox-scalar', engine='linbox', workers=1))
        arms += [dict(arm=f'linbox-w{w}', engine='linbox', workers=1, width=w)
                 for w in entry.get('widths', widths)]
        out.append((entry, arms))
    return out


def schedule(rows=ROWS, repetitions=REPETITIONS, widths=WIDTHS, workers=WORKERS):
    """Every attempt in run order: repetition `r` starts a row's arms `r` places on."""
    out = []
    for rep in range(repetitions):
        for entry, arms in cells(rows, widths, workers):
            if rep >= entry.get('repetitions', repetitions):
                continue
            turn = rep % len(arms)
            for arm in arms[turn:] + arms[:turn]:
                out.append(dict(arm, row=entry['row'], rep=rep))
    return out


def argv_of(attempt, entry, a):
    """The command of one attempt."""
    export = pathlib.Path(a.out) / 'export' / name(entry['row']) / 'w1'
    if attempt['engine'] == 'zeebra':
        w = str(attempt['workers'])
        return [str(pathlib.Path(a.bin) / 'm34_matrix'),
                '--catalog', str(pathlib.Path(a.frozen) / name(entry['row']) / 'frozen.json'),
                '--id', f"frozen-{entry['row']}", '--workers', w, '--task', 'lex', '--frozen-basis',
                '--stages', *ZEEBRA_FLAGS, '--wiedemann-workers', w, '--conversion', 'wiedemann']
    common = [str(a.driver), 'run', '--operator', str(export / 'operator.zfo'),
              '--reference', str(export / 'reference.zfr'), '--field', entry['field']]
    if 'width' in attempt:
        return common + ['--no-scalar', '--independent', '0', '--widths', str(attempt['width'])]
    return common + ['--independent', str(entry['independent']), '--widths', '']


def resident_bytes(pid):
    out = subprocess.run(['ps', '-o', 'rss=', '-p', str(pid)], capture_output=True, text=True).stdout
    return int(out) * 1024 if out.strip().isdigit() else 0


def bounded(argv, wall_s, rss_bytes):
    """(exit code, stop reason or None, wall ns, peak RSS in bytes, stdout, stderr)."""
    stop = None
    with tempfile.TemporaryFile('w+') as out, tempfile.TemporaryFile('w+') as err:
        start = time.monotonic_ns()
        child = subprocess.Popen(argv, stdout=out, stderr=err)
        while True:
            pid, status, usage = os.wait4(child.pid, os.WNOHANG)
            if pid:
                break
            time.sleep(0.05)
            if stop is None:
                if rss_bytes and resident_bytes(child.pid) > rss_bytes:
                    stop = 'rss-limit'
                elif time.monotonic_ns() - start > wall_s * 10**9:
                    stop = 'timeout'
                if stop:
                    child.kill()
        wall = time.monotonic_ns() - start
        child.returncode = os.waitstatus_to_exitcode(status)
        out.seek(0)
        err.seek(0)
        return (child.returncode, stop, wall, usage.ru_maxrss * MAXRSS_UNIT, out.read(),
                err.read()[-2000:])


def parsed(text):
    """The reply: the whole of stdout if it is one JSON value, else its last line that is."""
    try:
        return json.loads(text)
    except ValueError:
        pass
    for line in reversed(text.splitlines()):
        try:
            return json.loads(line)
        except ValueError:
            continue
    return None


def key(record):
    return json.dumps([record.get(k) for k in ('kind', 'row', 'arm', 'rep', 'case')])


def portable(argv, a):
    """An argv with this run's directories replaced by their flags' names."""
    places = sorted(((str(pathlib.Path(p).resolve()), label) for p, label in (
        (a.out, '$OUT'), (a.frozen, '$FROZEN'), (a.bin, '$BIN'),
        (pathlib.Path(a.driver).parent, '$DRIVER'))), key=lambda item: -len(item[0]))
    out = []
    for word in argv:
        resolved = str(pathlib.Path(word).resolve()) if '/' in word else word
        for place, label in places:
            if resolved.startswith(place):
                resolved = label + resolved[len(place):]
                break
        out.append(resolved if '/' in word else word)
    return out


def step_export(entry, a):
    """Export one row at each worker count; (record, ok)."""
    row = entry['row']
    frozen = pathlib.Path(a.frozen) / name(row) / 'frozen.json'
    pin = next((p for p in json.loads(PINS.read_text())['bases'] if p['row'] == row), None)
    record = dict(kind='export', row=row, d=entry['d'], pinned=pin is not None, runs=[])
    for workers in WORKERS:
        out = pathlib.Path(a.out) / 'export' / name(row) / f'w{workers}'
        out.mkdir(parents=True, exist_ok=True)
        argv = [str(pathlib.Path(a.bin) / 'fglm_operator_export'), '--catalog', str(frozen),
                '--id', f'frozen-{row}', '--out', str(out), '--workers', str(workers)]
        code, stop, wall, peak, stdout, stderr = bounded(argv, a.wall_s, a.rss_gib << 30)
        reply = parsed(stdout)
        if code != 0 or reply is None:
            record.update(error=f'exit {code}, stop {stop}: {stderr[-300:]}')
            return record, None
        record['runs'].append(dict(
            workers=workers, wall_ns=wall, peak_rss_bytes=peak, reply=reply,
            operator_sha256=sha256_file(out / 'operator.zfo'),
            reference_sha256=sha256_file(out / 'reference.zfr'),
            reference_bytes=(out / 'reference.zfr').stat().st_size))
    runs = record['runs']
    record['checks'] = dict(
        same_operator_bytes=len({r['operator_sha256'] for r in runs}) == 1,
        same_reference_bytes=len({r['reference_sha256'] for r in runs}) == 1,
        digest_is_the_files=all(r['reply']['operator_sha256'] == r['operator_sha256'] for r in runs),
        dimension=all(r['reply']['dimension'] == entry['d'] for r in runs),
        minpoly_degree_is_d=all(r['reply']['minpoly_degree'] == entry['d'] for r in runs),
        conversion_agrees=all(r['reply']['conversion'] == 'agrees' for r in runs))
    if pin is not None:     # the bench host's top rung is frozen there and has no laptop pin
        record['checks']['frozen_digest_is_the_pin'] = all(
            r['reply']['input_digest'] == pin['frozen_normalized_input_digest'] for r in runs)
    return record, all(record['checks'].values())


def step_smoke(a):
    done = subprocess.run([sys.executable, str(SMOKE), '--driver', str(a.driver)],
                          capture_output=True, text=True, timeout=a.wall_s)
    record = dict(kind='smoke', exit=done.returncode, lines=done.stdout.splitlines())
    if done.returncode == 2:
        record['error'] = done.stderr[-300:]
        return record, None
    return record, done.returncode == 0


def step_apply(entry, field, a):
    """One operator's products in one Givaro field, with no sequence: (record, ok)."""
    export = pathlib.Path(a.out) / 'export' / name(entry['row']) / 'w1'
    argv = [str(a.driver), 'run', '--operator', str(export / 'operator.zfo'),
            '--reference', str(export / 'reference.zfr'), '--field', field, '--no-scalar',
            '--independent', '0', '--widths', '', '--apply-repeats', '50']
    load = os.getloadavg()[0]
    code, stop, wall, peak, stdout, stderr = bounded(argv, a.wall_s, a.rss_gib << 30)
    reply = parsed(stdout)
    record = dict(kind='apply', row=entry['row'], case=field, d=entry['d'], load1=round(load, 2),
                  exit=code, stop=stop, wall_ns=wall, peak_rss_bytes=peak, reply=reply)
    if reply is None or stop:
        record['error'] = stderr[-300:]
        return record, None
    exact = bool(reply['forward_product_matches'] and reply['transpose_product_matches'])
    record.update(exact=exact, expected_exact=field not in INEXACT)
    return record, exact == record['expected_exact']


def step_lengths(entry, a):
    """Which sequence lengths determine the generator on one row: (record, ok)."""
    export = pathlib.Path(a.out) / 'export' / name(entry['row']) / 'w1'
    argv = [str(a.driver), 'run', '--operator', str(export / 'operator.zfo'),
            '--reference', str(export / 'reference.zfr'), '--field', entry['field'], '--no-scalar',
            '--independent', '0', '--methods', 'massey-rec', '--lengths', 'short,even,hnrs']
    code, stop, wall, _, stdout, stderr = bounded(argv, a.wall_s, a.rss_gib << 30)
    reply = parsed(stdout)
    record = dict(kind='lengths', row=entry['row'], d=entry['d'], exit=code, stop=stop,
                  wall_ns=wall, cells=[])
    if reply is None or stop:
        record['error'] = stderr[-300:]
        return record, None
    for block in reply['blocks']:
        for r in block['results']:
            if 'method' in r:
                record['cells'].append(dict(
                    width=block['width'], rule=r['length_rule'], length=r['length'],
                    determinant_degree=r.get('determinant_degree'),
                    determined=bool(r['ran'] and r.get('determinant_degree') == entry['d']
                                    and r.get('determinant_is_zeebra_minpoly')
                                    and r.get('annihilates_recorded'))))
    return record, all(c['determined'] for c in record['cells'] if c['rule'] == 'hnrs')


def step_planted(case, a, kind='planted', rep=None):
    field, width, dimension, linbox_field = case
    label = f'{field}-w{width}-d{dimension}'
    out = pathlib.Path(a.out) / 'planted'
    out.mkdir(parents=True, exist_ok=True)
    dump = out / f'{label}.zms'
    record = dict(kind=kind, case=label, field=field, width=width, dimension=dimension,
                  linbox_field=linbox_field, load1=round(os.getloadavg()[0], 2))
    if rep is not None:
        record['rep'] = rep
    generator = [str(pathlib.Path(a.bin) / 'matrix_generator'), '--field', field, '--width',
                 str(width), '--dimension', str(dimension), '--slack', '16']
    if kind == 'scaling':
        # Zeebra's other arm on the same sequence (the seed is the instrument's default).
        code, stop, _, _, stdout, stderr = bounded(generator + ['--arm', 'divided'], a.wall_s,
                                                   a.rss_gib << 30)
        record['zeebra_divided'] = parsed(stdout)
        if code != 0 or record['zeebra_divided'] is None:
            record.update(error=f'matrix_generator divided: exit {code}, stop {stop}: {stderr[-300:]}')
            return record, None
    code, stop, _, _, stdout, stderr = bounded(
        generator + ['--arm', 'quadratic', '--dump', str(dump)], a.wall_s, a.rss_gib << 30)
    zeebra = parsed(stdout)
    if code != 0 or zeebra is None:
        record.update(error=f'matrix_generator: exit {code}, stop {stop}: {stderr[-300:]}')
        return record, None
    code, stop, _, _, stdout, stderr = bounded(
        [str(a.driver), 'planted', '--sequence', str(dump), '--field', linbox_field],
        a.wall_s, a.rss_gib << 30)
    linbox = parsed(stdout)
    if linbox is None or code not in (0, 1):
        record.update(error=f'linbox-driver: exit {code}, stop {stop}: {stderr[-300:]}')
        return record, None
    record.update(sequence_sha256=sha256_file(dump), zeebra=zeebra, linbox=linbox)
    ok = len(linbox['results']) == 2 and all(
        r['ran'] and r['degree_sum'] == dimension and r['annihilates_recorded']
        and r['determinant_proportional_to_zeebra'] and r['determinant_proportional_to_planted']
        and r['degrees_are_zeebra_degrees'] for r in linbox['results'])
    return record, ok and zeebra['determinant_degree'] == dimension


def attempt_ok(attempt, entry, reply):
    """Whether a timed attempt's own checks held."""
    d = entry['d']
    if attempt['engine'] == 'zeebra':
        fglm = reply.get('fglm') or {}
        return (reply.get('status') == 'complete' and fglm.get('route') == 'Wiedemann'
                and fglm.get('quotient_dimension') == d and fglm.get('wiedemann_attempts') == 1)
    if reply.get('all_direct_evaluations_match') is not True:
        return False
    if 'width' not in attempt:
        return (reply['scalar_minpoly_degree'] == d and reply['scalar_minpoly_is_zeebra_minpoly']
                and all(x == d for x in reply['independent_minpoly_degree']))
    return all(r['ran'] and r['determinant_degree'] == d and r['determinant_is_zeebra_minpoly']
               and r['annihilates_recorded']
               for block in reply['blocks'] for r in block['results'] if 'method' in r)


def step_attempt(attempt, entry, order, a):
    argv = argv_of(attempt, entry, a)
    load = os.getloadavg()
    code, stop, wall, peak, stdout, stderr = bounded(argv, a.wall_s, a.rss_gib << 30)
    reply = parsed(stdout)
    record = dict(attempt, kind='attempt', d=entry['d'], order=order, argv=portable(argv, a),
                  load1=round(load[0], 2), load5=round(load[1], 2), exit=code, stop=stop,
                  wall_ns=wall, peak_rss_bytes=peak, wall_limit_s=a.wall_s,
                  rss_limit_bytes=a.rss_gib << 30, reply=reply)
    if reply is None or stop:
        record['error'] = stderr[-300:]
        return record, False if stop else None
    return record, code == 0 and attempt_ok(attempt, entry, reply)


def versions(a):
    out = dict(commit=a.commit, platform=sys.platform)
    done = subprocess.run([str(a.driver), '--version'], capture_output=True, text=True)
    out['driver'] = parsed(done.stdout)
    for tool, command in (('rustc', ['rustc', '--version']), ('uname', ['uname', '-srm'])):
        try:
            out[tool] = subprocess.run(command, capture_output=True, text=True).stdout.strip()
        except OSError:
            out[tool] = None
    return out


def run(a):
    out = pathlib.Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    journal = out / 'records.jsonl'
    done = set()
    if journal.exists():
        done = {key(json.loads(line)) for line in journal.read_text().splitlines() if line}
    rows = ROWS + tuple(dict(e, repetitions=a.top_repetitions) for e in BENCH_ROWS if a.bench)
    rows = tuple(e for e in rows if not a.row or e['row'] in a.row)
    widths = tuple(a.widths) if a.widths else WIDTHS
    workers = tuple(a.workers) if a.workers else WORKERS
    steps = [(dict(kind='header'), lambda: (dict(kind='header', **versions(a), rows=list(rows),
                                                 repetitions=a.repetitions), True))]
    steps += [(dict(kind='export', row=e['row']), lambda e=e: step_export(e, a)) for e in rows]
    steps += [(dict(kind='apply', row=e['row'], case=f), lambda e=e, f=f: step_apply(e, f, a))
              for e in rows for f in e['fields']]
    steps += [(dict(kind='lengths', row=e['row']), lambda e=e: step_lengths(e, a))
              for e in rows if e['d'] < 2400]
    if not a.row:
        steps.append((dict(kind='smoke'), lambda: step_smoke(a)))
        steps += [(dict(kind='planted', case=f'{c[0]}-w{c[1]}-d{c[2]}'),
                   lambda c=c: step_planted(c, a)) for c in PLANTED]
        for rep in range(a.repetitions):
            for field, linbox_field, dimensions in SCALING + (SCALING_BENCH if a.bench else ()):
                for d in dimensions:
                    for w in widths:
                        case = (field, w, d, linbox_field)
                        steps.append((dict(kind='scaling', case=f'{field}-w{w}-d{d}', rep=rep),
                                      lambda c=case, r=rep: step_planted(c, a, 'scaling', r)))
    by_row = {e['row']: e for e in rows}
    for order, attempt in enumerate(schedule(rows, a.repetitions, widths, workers)):
        steps.append((dict(attempt, kind='attempt'),
                      lambda t=attempt, o=order: step_attempt(t, by_row[t['row']], o, a)))
    worst = 0
    for index, (identity, step) in enumerate(steps, 1):
        if key(identity) in done:
            continue
        record, ok = step()
        record['ok'] = ok
        with open(journal, 'a') as f:
            f.write(json.dumps(record, sort_keys=True) + '\n')
        label = ' '.join(str(identity[k]) for k in ('kind', 'row', 'arm', 'rep', 'case')
                         if k in identity)
        verdict = {True: 'ok', False: 'CHECK FAILED', None: 'COULD NOT RUN'}[ok]
        print(f'[{index}/{len(steps)}] {label}: {verdict}', flush=True)
        worst = max(worst, {True: 0, False: 1, None: 2}[ok])
    return worst


def self_test():
    plan = schedule()
    arms = [c['arm'] for c in plan if c['row'] == ROWS[0]['row'] and c['rep'] == 0]
    assert arms == ['zeebra-1', 'zeebra-8', 'linbox-scalar', 'linbox-w1', 'linbox-w2',
                    'linbox-w4', 'linbox-w8'], arms
    assert len(plan) == len(ROWS) * len(arms) * REPETITIONS
    # Rotation: every repetition starts a row on another arm, and runs every arm once.
    firsts = [next(c['arm'] for c in plan if c['row'] == ROWS[0]['row'] and c['rep'] == r)
              for r in range(REPETITIONS)]
    assert firsts == arms[:REPETITIONS], firsts
    for rep in range(REPETITIONS):
        assert sorted(c['arm'] for c in plan
                      if c['row'] == ROWS[1]['row'] and c['rep'] == rep) == sorted(arms)
    assert len({key(dict(c, kind='attempt')) for c in plan}) == len(plan)
    # The bench host's row: one repetition, width 8 only.
    top = [c['arm'] for c in schedule(ROWS + BENCH_ROWS) if c['row'] == BENCH_ROWS[0]['row']]
    assert top == ['zeebra-1', 'zeebra-8', 'linbox-scalar', 'linbox-w8'], top

    a = argparse.Namespace(bin='/b', driver='/d/linbox-driver', frozen='/f', out='/o')
    zeebra = argv_of(plan[0], ROWS[0], a)
    assert zeebra[:5] == ['/b/m34_matrix', '--catalog',
                          '/f/koalabear/pt-poseidon2-rf2-rp3-s0/frozen.json', '--id',
                          'frozen-pt-poseidon2-rf2-rp3-s0@koalabear'], zeebra
    assert zeebra[-4:] == ['--wiedemann-workers', '1', '--conversion', 'wiedemann']
    scalar = argv_of(dict(arm='linbox-scalar', engine='linbox', workers=1), ROWS[2], a)
    assert scalar[-6:] == ['--field', 'integer', '--independent', '2', '--widths', ''], scalar
    block = argv_of(dict(arm='linbox-w4', engine='linbox', workers=1, width=4), ROWS[0], a)
    assert block[-7:] == ['--field', 'int64', '--no-scalar', '--independent', '0', '--widths', '4']
    assert '/o/export/koalabear/pt-poseidon2-rf2-rp3-s0/w1/operator.zfo' in block
    assert portable(block, a)[:4] == ['$DRIVER/linbox-driver', 'run', '--operator',
                                      '$OUT/export/koalabear/pt-poseidon2-rf2-rp3-s0/w1/operator.zfo']

    # The forced flags are #1963's.
    sys.path.insert(0, str(PINS.parent))
    import manifest  # noqa: E402
    assert tuple(manifest.zeebra_flags('discovery', 600)) == ZEEBRA_FLAGS
    assert manifest.name(ROWS[1]['row']) == name(ROWS[1]['row']) == 'w59/pt-feistel-mimc-r7'
    pinned = {p['row'] for p in json.loads(PINS.read_text())['bases']}
    assert all(e['row'] in pinned for e in ROWS)

    assert parsed('noise\n{"a": 1}\n') == {'a': 1} and parsed('{\n"a": 2\n}') == {'a': 2}
    assert parsed('nothing') is None
    good = dict(status='complete', fglm=dict(route='Wiedemann', quotient_dimension=2187,
                                             wiedemann_attempts=1))
    assert attempt_ok(plan[0], ROWS[0], good)
    assert not attempt_ok(plan[0], ROWS[0], dict(good, status='stopped'))
    result = dict(method='coppersmith', ran=True, determinant_degree=2187,
                  determinant_is_zeebra_minpoly=True, annihilates_recorded=True)
    reply = dict(all_direct_evaluations_match=True,
                 blocks=[dict(width=4, results=[dict(length_rule='hnrs'), result])])
    wide = dict(arm='linbox-w4', engine='linbox', workers=1, width=4)
    assert attempt_ok(wide, ROWS[0], reply)
    reply['blocks'][0]['results'].append(dict(result, determinant_degree=2186))
    assert not attempt_ok(wide, ROWS[0], reply)
    assert not attempt_ok(wide, ROWS[0], dict(reply, all_direct_evaluations_match=False))

    # The bounds stop a child, and the stop is named.
    code, stop, wall, peak, stdout, _ = bounded([sys.executable, '-c', 'print(7)'], 30, 1 << 34)
    assert (code, stop, stdout.strip()) == (0, None, '7') and peak > 0 and wall > 0
    code, stop, _, _, _, _ = bounded([sys.executable, '-c', 'import time; time.sleep(30)'], 0.3, 0)
    assert stop == 'timeout' and code != 0
    print('run.py: self-test passed')
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    parser.add_argument('--self-test', action='store_true')
    parser.add_argument('--bin')
    parser.add_argument('--driver')
    parser.add_argument('--frozen')
    parser.add_argument('--out')
    parser.add_argument('--commit')
    parser.add_argument('--row', action='append', help='only these rows, and no smoke or planted step')
    parser.add_argument('--bench', action='store_true', help="add the bench host's D = 16,807 row")
    parser.add_argument('--top-repetitions', type=int, default=1,
                        help='timed repetitions of the D = 16,807 row; 0 leaves its export and products')
    parser.add_argument('--widths', type=lambda s: [int(w) for w in s.split(',')])
    parser.add_argument('--workers', type=lambda s: [int(w) for w in s.split(',')])
    parser.add_argument('--repetitions', type=int, default=REPETITIONS)
    parser.add_argument('--wall-s', type=int, default=3600)
    parser.add_argument('--rss-gib', type=int, default=16)
    a = parser.parse_args()
    if a.self_test:
        return self_test()
    if not all((a.bin, a.driver, a.frozen, a.out, a.commit)):
        parser.print_usage(sys.stderr)
        return 2
    return run(a)


if __name__ == '__main__':
    sys.exit(main())
