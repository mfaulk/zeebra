#!/usr/bin/env python3
"""Groebner.jl learn/apply against N cold solves, on #1990's rows and two controls (#2002).

    harness.py run [--plan laptop|bench] [--fixtures A,B] [--out DIR]   # JSONL per fixture
    harness.py summarize DIR [DIR...]                                   # markdown tables by N

`run` writes one stream per fixture (driver.jl's input), runs one persistent Julia process on it,
and records the driver's JSON lines plus what only the parent can see: process wall, time to the
driver's first statement, the child's peak RSS from wait4, the exact command and environment. Where
the prime is below 2^31 it also solves the source and the first destinations with msolve and
compares `m33-basis-v1` digests (tools/external/basis_digest.py) with the driver's.

Fixtures, all grevlex at the catalog's variable order:
  <row>/target    research/1442-campaign/catalog/<row>.json, the last equation's constant moved by
                  the seed: #1990's `target` variant, written without its generators (#2533)
  <row>/generic   the row's support with every coefficient drawn uniformly from 1..p-1 per seed
  cancel          four variables where every tenth destination sets b = a in x1^2 + a x1 x2 and
                  x1^2 + b x1 x2: same support, and the x1 x2 pivot of the first matrix cancels
"""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import random
import shlex
import shutil
import statistics
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CATALOG = ROOT / 'research/1442-campaign/catalog'
sys.path.insert(0, str(ROOT / 'tools/external'))
import basis_digest  # noqa: E402

KOALABEAR = 2130706433
CANCEL_EVERY = 10
NS = (1, 10, 100, 1000)

# name: (fixture, largest N, batch sizes). The bench plan reruns this as is on the P620; the laptop
# plan stops where a development read has shown the shape.
PLANS = {
    'laptop': [
        ('cancel', 1000, (8, 32)),
        ('feistel-mimc-r7@w59/target', 1000, (8, 32)),
        ('feistel-mimc-r8@w59/target', 1000, (8, 32)),
        ('feistel-mimc-r9@w59/target', 1000, (8, 32)),
        ('poseidon2-rf2-rp2-s0@koalabear/target', 1000, (8, 32)),
        ('poseidon2-rf2-rp2-s0@koalabear/generic', 100, (8, 32)),
        ('poseidon2-rf2-rp2-s0@goldilocks/target', 10, (8,)),
        ('poseidon2-rf2-rp2-s0@goldilocks/generic', 10, (8,)),
        ('poseidon2-rf2-rp3-s0@koalabear/target', 10, (8,)),
    ],
    'bench': [
        ('cancel', 1000, (8, 32)),
        ('feistel-mimc-r7@w59/target', 1000, (8, 32)),
        ('feistel-mimc-r8@w59/target', 1000, (8, 32)),
        ('feistel-mimc-r9@w59/target', 1000, (8, 32)),
        ('poseidon2-rf2-rp2-s0@koalabear/target', 1000, (8, 32)),
        ('poseidon2-rf2-rp2-s0@koalabear/generic', 1000, (8, 32)),
        ('poseidon2-rf2-rp2-s0@goldilocks/target', 100, (8, 32)),
        ('poseidon2-rf2-rp2-s0@goldilocks/generic', 100, (8, 32)),
        ('poseidon2-rf2-rp3-s0@koalabear/target', 100, (8, 32)),
    ],
}


def git_head():
    def git(*args):
        return subprocess.run(['git', '-C', str(ROOT), *args], capture_output=True, text=True).stdout.strip()
    # Tracked files only: the run's own outputs are untracked files in this directory.
    return {'commit': git('rev-parse', 'HEAD'),
            'dirty': bool(git('status', '--porcelain', '--untracked-files=no', '--', str(HERE)))}


def catalog_row(name):
    row = json.loads((CATALOG / f'{name}.json').read_text())
    if row['order'] != 'grevlex' or row['field']['extension_degree'] != 1:
        raise ValueError(f'{name}: not a prime-field grevlex row')
    p = int(row['field']['characteristic'])
    equations = [{tuple(t['exponents']): int(t['coefficient'][0]) % p for t in eq} for eq in row['equations']]
    return p, row['variables'], equations, row['normalized_input_digest']


def target(p, equations, seed):
    """#1990's `target` variant: the last equation's constant minus `seed`; None if it vanishes,
    since a vanished constant changes the support and is a different shape, not a destination."""
    if seed == 0:
        return equations
    last = dict(equations[-1])
    zero = tuple([0] * len(next(iter(last))))
    value = (last.get(zero, 0) - seed) % p
    if not value:
        return None
    last[zero] = value
    return [*equations[:-1], last]


def generic(p, equations, label, seed):
    rng = random.Random(f'2002/{label}/{seed}')
    return [{m: rng.randrange(1, p) for m in eq} for eq in equations]


def cancel(seed, p=KOALABEAR):
    """Four generators; at a seed divisible by CANCEL_EVERY (and never at 0) b = a."""
    rng = random.Random(f'2002/cancel/{seed}')
    a, b, c, d, e = (rng.randrange(1, p) for _ in range(5))
    if seed and seed % CANCEL_EVERY == 0:
        b = a
    elif a == b:
        b = a % (p - 1) + 1
    x = lambda *e: tuple(e)  # noqa: E731
    return [
        {x(2, 0, 0, 0): 1, x(1, 1, 0, 0): a, x(0, 1, 0, 0): 1, x(0, 0, 0, 0): 1},
        {x(2, 0, 0, 0): 1, x(1, 1, 0, 0): b, x(0, 0, 1, 0): 1, x(0, 0, 0, 0): c},
        {x(0, 2, 0, 0): 1, x(1, 0, 1, 0): 1, x(0, 0, 0, 1): d},
        {x(0, 0, 2, 0): 1, x(0, 0, 0, 2): 1, x(1, 0, 0, 0): e},
    ]


def encode(equations):
    """#1990's integer layout, terms in descending exponent order so every system of one support
    lists its monomials identically (the batched apply asserts it)."""
    out = [len(equations)]
    for eq in equations:
        out.append(len(eq))
        for m in sorted(eq, reverse=True):
            out.extend([eq[m], *m])
    return ' '.join(map(str, out))


def support(equations):
    return [sorted(eq) for eq in equations]


def fixture(name, n):
    """(p, variables, [(label, equations)], source digest, skipped seeds): the source and n - 1
    destinations, every one with the source's support."""
    if name == 'cancel':
        p, variables = KOALABEAR, ['x1', 'x2', 'x3', 'x4']
        systems = [(f's{s}', cancel(s)) for s in range(n)]
        return p, variables, systems, None, []
    row, variant = name.rsplit('/', 1)
    p, variables, base, digest = catalog_row(row)
    # A row whose last equation has no constant gains one at every nonzero seed, so its own seed 0
    # has a smaller support than its destinations and Groebner.jl's input check refuses the apply.
    # The learning source is then seed 1, and seed 0 is reported as skipped.
    first = 1 if variant == 'target' and support(target(p, base, 1)) != support(base) else 0
    systems, skipped, seed = [], list(range(first)), first
    while len(systems) < n:
        eqs = target(p, base, seed) if variant == 'target' else generic(p, base, row, seed)
        if eqs is None:
            skipped.append(seed)
        else:
            systems.append((f's{seed}', eqs))
        seed += 1
    shape = support(systems[0][1])
    if any(support(eqs) != shape for _, eqs in systems):
        raise ValueError(f'{name}: a destination left the support')
    return p, variables, systems, digest, skipped


def poly_text(eq, variables):
    terms = []
    for m, c in sorted(eq.items(), reverse=True):
        factors = [str(c)] + [v if e == 1 else f'{v}^{e}' for v, e in zip(variables, m) if e]
        terms.append('*'.join(factors))
    return '+'.join(terms) or '0'


def msolve_digest(msolve, p, variables, eqs, work):
    """msolve 0.12.0's reduced grevlex basis (`-g 2`), as an m33-basis-v1 digest, and its seconds."""
    src, out = work / 'in.ms', work / 'out.ms'
    src.write_text(','.join(variables) + '\n' + str(p) + '\n' +
                   ',\n'.join(poly_text(eq, variables) for eq in eqs) + '\n')
    t = time.perf_counter()
    subprocess.run([msolve, '-g', '2', '-t', '1', '-f', str(src), '-o', str(out)], check=True,
                   capture_output=True)
    seconds = time.perf_counter() - t
    return parse_msolve_digest(out.read_text(), p, variables), seconds


def parse_msolve_digest(text, p, variables):
    body = '\n'.join(line for line in text.splitlines() if not line.startswith('#'))
    body = body[body.index('[') + 1:body.rindex(']')]
    return basis_digest.basis_digest([t.strip() for t in body.split(',') if t.strip()], p, variables)


def run_fixture(name, n, batches, out, julia, msolve, msolve_checks, repeats, certificates=10):
    p, variables, systems, digest, skipped = fixture(name, n)
    slug = name.replace('/', '--').replace('@', '-')
    work = out / slug
    work.mkdir(parents=True, exist_ok=True)
    stream = work / 'stream.txt'
    with stream.open('w') as f:
        f.write(f'{p} {len(variables)}\n')
        for label, eqs in systems:
            f.write(f'{label} {encode(eqs)}\n')
    stream_sha = hashlib.sha256(stream.read_bytes()).hexdigest()
    env = dict(os.environ, OPENBLAS_NUM_THREADS='1', JULIA_NUM_THREADS='1')
    spawn_ns = time.time_ns()
    command = [julia, '--startup-file=no', '-t1', str(HERE / 'driver.jl'), str(stream),
               f'--batches={",".join(map(str, batches))}', f'--repeats={repeats}',
               f'--certificates={certificates}', f'--spawn-ns={spawn_ns}']
    t0 = time.perf_counter()
    with (work / 'stdout').open('w') as so, (work / 'stderr').open('w') as se:
        proc = subprocess.Popen(command, stdout=so, stderr=se, env=env)
        _, status, rusage = os.wait4(proc.pid, 0)
    wall = time.perf_counter() - t0
    proc.returncode = os.waitstatus_to_exitcode(status)
    stdout, stderr = (work / 'stdout').read_text(), (work / 'stderr').read_text()
    (work / 'stdout').unlink()
    (work / 'stderr').unlink()
    events = [json.loads(line) for line in stdout.splitlines() if line.startswith('{')]
    header = {
        'event': 'harness', 'fixture': name, 'n': n, 'batches': list(batches), 'p': p,
        'variables': variables, 'source_digest': digest, 'stream_sha256': stream_sha,
        'skipped_seeds': skipped, 'command': shlex.join(command),
        'env': {k: env[k] for k in ('OPENBLAS_NUM_THREADS', 'JULIA_NUM_THREADS', 'JULIA_DEPOT_PATH') if k in env},
        'returncode': proc.returncode, 'process_wall_s': wall,
        'child_maxrss_raw': rusage.ru_maxrss, 'child_maxrss_unit': 'bytes' if sys.platform == 'darwin' else 'KiB',
        'machine': os.environ.get('ZEEBRA_MACHINE', ''), 'platform': sys.platform, **git_head(),
    }
    process = next((e for e in events if e['event'] == 'process'), None)
    if process:
        header['startup_s'] = process['entry_epoch'] - spawn_ns / 1e9
    checks = []
    if msolve and p < 2**31 and proc.returncode == 0:
        by_label = {e['label']: e for e in events if e['event'] in ('apply',)}
        source = next(e for e in events if e['event'] == 'cold' and e['route'] == 'deterministic')
        for label, eqs in systems[:msolve_checks + 1]:
            theirs, seconds = msolve_digest(msolve, p, variables, eqs, work)
            ours = source['m33'] if label == systems[0][0] else by_label[label]['m33']
            checks.append({'label': label, 'msolve_m33': theirs, 'match': theirs == ours, 'msolve_s': seconds})
    header['msolve_checks'] = checks
    records = [header, *events]
    with gzip.open(out / f'{slug}.jsonl.gz', 'wt') as f:
        for r in records:
            f.write(json.dumps(r, sort_keys=True) + '\n')
    if proc.returncode:
        (out / f'{slug}.stderr.txt').write_text(stderr)
    (work / 'stream.txt').unlink()
    (work / 'in.ms').unlink(missing_ok=True)
    (work / 'out.ms').unlink(missing_ok=True)
    work.rmdir()
    return records


def load(path):
    with gzip.open(path, 'rt') as f:
        return [json.loads(line) for line in f]


def totals(records, ns=NS):
    """Cumulative cost for the first N instances by route; instance 1 is the learning source.

    cold-<route>: N cold solves. apply: learn, then N - 1 single applies, each failure paying its
    cold deterministic solve as the fallback. checked: apply plus every validation by a cold solve.
    certified: apply plus its certificate (isgroebner and the inputs' normal forms), a failed apply or
    certificate paying the cold deterministic solve; the guaranteed reuse route. batch-<b>: learn,
    then the batches that cover N - 1 destinations, charged per lane; a failed batch pays every
    lane's fallback, and destinations left over from the last full batch take single apply. A batch
    size Groebner.jl refused has no column. Process startup and JIT are a separate one-off row, the same for every route."""
    cold = {r['route']: [] for r in records if r['event'] == 'cold'}
    for r in records:
        if r['event'] == 'cold':
            cold[r['route']].append(r['ns'])
    learn = next(r for r in records if r['event'] == 'learn')
    applies = [r for r in records if r['event'] == 'apply']
    source_det = statistics.median(cold['deterministic'])
    source_rand = statistics.median(cold['randomized'])
    rows = {}
    for n in ns:
        if n - 1 > len(applies):
            continue
        dest = applies[:n - 1]
        fallback = sum(r['cold_deterministic_ns'] for r in dest if not r['success'])
        rows[n] = {
            'cold-deterministic': source_det + sum(r['cold_deterministic_ns'] for r in dest),
            'cold-randomized': source_rand + sum(r['cold_randomized_ns'] for r in dest),
            'apply': learn['ns'] + sum(r['ns'] for r in dest) + fallback,
            'checked': learn['ns'] + sum(r['ns'] + r['validation_ns'] for r in dest) + fallback,
            'certified': None if any(r['success'] and r['certificate'] is None for r in dest) else
            learn['ns'] + sum(r['ns'] + (r['certificate_ns'] or 0) for r in dest)
            + sum(r['cold_deterministic_ns'] for r in dest if not r['certificate']),
            'failures': sum(not r['success'] for r in dest),
            'wrong': sum(r['wrong'] for r in dest),
        }
        for b in sorted({r['size'] for r in records if r['event'] == 'batch' and 'error' not in r}):
            groups = [r for r in records if r['event'] == 'batch' and r['size'] == b]
            need = n - 1
            cost, covered = learn['ns'], 0
            for g in groups:
                if covered + b > need:
                    break
                cost += g['ns']
                if not g['success']:
                    cost += sum(r['cold_deterministic_ns'] for r in applies[covered:covered + b])
                covered += b
            # Destinations that do not fill a batch go through single apply, as a caller would.
            rest = applies[covered:need]
            cost += sum(r['ns'] + (0 if r['success'] else r['cold_deterministic_ns']) for r in rest)
            rows[n][f'batch-{b}'] = cost
    return rows


def crossover(records, against='cold-deterministic', route='apply'):
    """The smallest N at which `route`'s cumulative cost is at most `against`'s, or None."""
    rows = totals(records, ns=range(1, 1 + 1 + sum(r['event'] == 'apply' for r in records)))
    for n in sorted(rows):
        if rows[n].get(route) is not None and rows[n][route] <= rows[n][against]:
            return n
    return None


def ms(ns):
    return f'{ns / 1e6:.3f}'


def summarize(paths):
    out = []
    for path in paths:
        records = load(path)
        h = records[0]
        get = lambda kind: [r for r in records if r['event'] == kind]  # noqa: E731
        process, learn, done = get('process')[0], get('learn')[0], get('done')[0]
        jit = sum(r['ns'] for r in get('jit') if r['phase'].startswith('proxy'))
        warm = sum(r['ns'] for r in get('jit') if r['phase'].startswith('source'))
        applies = get('apply')
        ok = [r for r in applies if r['success']]
        cold_routes = {}
        for r in get('cold'):
            cold_routes.setdefault(r['route'], []).append(r['ns'])
        batches = get('batch')
        out.append(f"### {h['fixture']}\n")
        out.append(f"p = {h['p']}, {len(h['variables'])} variables, {learn['elements']} basis elements; "
                   f"N up to {h['n']}; skipped seeds {h['skipped_seeds'] or 'none'}; "
                   f"workers {process['threads']} Julia + {process['blas_threads']} BLAS = "
                   f"{process['workers_total']}.\n")
        out.append(f"Process: startup {h.get('startup_s', 0):.2f} s, package load {process['load_ns'] / 1e9:.2f} s, "
                   f"JIT on the proxy {jit / 1e9:.2f} s, first calls on the source {warm / 1e9:.2f} s, process wall {h['process_wall_s']:.1f} s, "
                   f"peak RSS {done['maxrss'] / 2**20:.0f} MiB.\n")
        cold_text = ', '.join(f"{k} {ms(statistics.median(v))}" for k, v in cold_routes.items())
        out.append(f"Source, warm median ms: {cold_text}; learn {ms(learn['ns'])}; "
                   f"trace {learn['trace_bytes'] / 2**10:.0f} KiB after learn, "
                   f"{done['trace_bytes'] / 2**10:.0f} KiB at the end.\n")
        if applies:
            med = lambda k, rs: ms(statistics.median(r[k] for r in rs)) if rs else '—'  # noqa: E731
            out.append(f"Destinations {len(applies)}: apply succeeded {len(ok)}, failed {len(applies) - len(ok)}, "
                       f"wrong {sum(r['wrong'] for r in applies)}; randomized cold disagreed "
                       f"{sum(not r['randomized_match'] for r in applies)}. Median ms: apply {med('ns', ok)}, "
                       f"failed apply {med('ns', [r for r in applies if not r['success']])}, "
                       f"cold deterministic {med('cold_deterministic_ns', applies)}, "
                       f"cold randomized {med('cold_randomized_ns', applies)}, "
                       f"validation {med('validation_ns', applies)}, certificate "
                       f"{med('certificate_ns', [r for r in ok if r['certificate'] is not None])}; certificates held "
                       f"{sum(bool(r['certificate']) for r in ok)}/{sum(r['certificate'] is not None for r in ok)}.\n")
        for b in sorted({r['size'] for r in batches}):
            g = [r for r in batches if r['size'] == b]
            err = [r for r in g if 'error' in r]
            if err:
                out.append(f"Batch {b}: refused ({err[0]['error'][:120]}).\n")
                continue
            per = statistics.median(r['ns'] for r in g) / b
            out.append(f"Batch {b}: {len(g)} batches, {sum(not r['success'] for r in g)} failed, "
                       f"{sum(r['wrong'] for r in g)} wrong lanes; median per lane {ms(per)} ms.\n")
        if h['msolve_checks']:
            out.append(f"msolve agreed on {sum(c['match'] for c in h['msolve_checks'])}/{len(h['msolve_checks'])} bases.\n")
        rows = totals(records)
        if rows:
            cols = [c for c in next(iter(rows.values())) if c not in ('failures', 'wrong')]
            out.append('| N | ' + ' | '.join(f'{c} ms' for c in cols) + ' | apply / cold-det | failures |')
            out.append('|---:|' + '---:|' * (len(cols) + 2))
            for n, row in rows.items():
                ratio = row['apply'] / row['cold-deterministic']
                out.append(f"| {n} | " + ' | '.join(ms(row[c]) if row.get(c) is not None else '—' for c in cols) +
                           f" | {ratio:.3f} | {row['failures']} |")
            out.append('')
        routes = ['apply'] + [c for c in (next(iter(rows.values())) if rows else {}) if c.startswith('batch-')]
        out.append('Crossover N, ' + '; '.join(
            f"{route}: {crossover(records, 'cold-deterministic', route)} against cold deterministic, "
            f"{crossover(records, 'cold-randomized', route)} against cold randomized" for route in routes) + '.\n')
    return '\n'.join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest='command', required=True)
    r = sub.add_parser('run')
    r.add_argument('--plan', choices=sorted(PLANS), default='laptop')
    r.add_argument('--fixtures', help='comma-separated subset of the plan')
    r.add_argument('--out', type=Path, default=HERE / 'runs')
    r.add_argument('--repeats', type=int, default=3)
    r.add_argument('--msolve-checks', type=int, default=3, help='destinations msolve also solves')
    r.add_argument('--certificates', type=int, default=10,
                   help='successful applies whose certificate is also timed; each costs about a cold solve')
    s = sub.add_parser('summarize')
    s.add_argument('paths', nargs='+', type=Path)
    args = parser.parse_args()
    if args.command == 'summarize':
        print(summarize(args.paths))
        return
    julia = shutil.which('julia')
    if not julia:
        sys.exit('julia is not on PATH: source tools/external/env.sh')
    msolve = shutil.which('msolve')
    plan = PLANS[args.plan]
    if args.fixtures:
        wanted = args.fixtures.split(',')
        plan = [entry for entry in plan if entry[0] in wanted]
    args.out.mkdir(parents=True, exist_ok=True)
    for name, n, batches in plan:
        t = time.perf_counter()
        records = run_fixture(name, n, batches, args.out, julia, msolve, args.msolve_checks, args.repeats,
                              args.certificates)
        status = records[0]['returncode']
        print(f'{name}: N={n} rc={status} {time.perf_counter() - t:.1f} s', file=sys.stderr, flush=True)
        if status:
            sys.exit(2)


if __name__ == '__main__':
    main()
