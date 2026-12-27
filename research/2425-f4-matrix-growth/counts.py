#!/usr/bin/env python3
"""#2425: per-degree matrix counts of both exact engines and of msolve on #2479's corpus.

    counts.py run --counts BIN [--msolve BIN] --output counts.jsonl [--n 6-12] [--seeds 20] [--jobs 3]
    counts.py pack counts.jsonl          # sort, then write counts.jsonl.gz

A record is one cell (field, n, seed) of `research/2479-homogeneous-mq/cells.jsonl`, whose digest
it must reproduce. It holds four arms, each one process under `--wall-s` (600) and `--rss-gib`
(16), killed by polling `ps`:

- `f4`: `homogeneous_mq_counts --engine f4`, conventional F4's batches and degree profile;
- `sigf4`: `--engine sigf4`, the signature engine's rounds;
- `msolve`: `msolve -g 2 -v 2 -t 1` as shipped, its round log parsed (`deg sel pairs mat density
  new zero`), for characteristics below 2^31. msolve 0.12.0 runs a signature-based F4 by default
  over prime fields (`--signature-f4 -1`), so this arm's rounds are signature rounds;
- `msolve_f4`: the same with `--signature-f4 0`, msolve's conventional F4, the engine the paper's
  Tables 17, 18 and 24 logged (msolve 0.9.5 and 0.11.0, before the default changed).

and the analysis side for the cell's own initial ideal (`bounds.measured`): per degree the
Hilbert function, the minimal generators, `seed_bound` V_d, `region` |A_d| and `pair_bound`, and
whether the initial ideal is strongly stable and whether it is the almost-revlex staircase the a
priori bounds assume. The leading
monomials themselves are not kept: `leads_sha256` identifies them, and the two engines' lists are
required to be equal. `run` appends and skips a cell already in the output.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile
import threading
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / 'tools' / 'external'))
import basis_digest  # noqa: E402
import bounds  # noqa: E402

FIELDS = ('gf31', 'm31', 'goldilocks')
MODULI = dict(gf31=31, m31=2**31 - 1, goldilocks=2**64 - 2**32 + 1)
CELLS = ROOT / 'research' / '2479-homogeneous-mq' / 'cells.jsonl'
ROUND = re.compile(r'^\s*(\d+)\s+(\d+)\s+(\d+)\s+(\d+) x (\d+)\s+([\d.]+)%\s+(\d+) new\s+(\d+) zero')
INPUT = re.compile(r'^input in echelon form\s+(\d+) x (\d+)\s+([\d.]+)%\s+(\d+) new\s+(\d+) zero')
FINAL = re.compile(r'^reduce final basis\s+(\d+) x (\d+)')


def guarded(argv, wall_s, rss_bytes):
    """Run `argv`; kill its process group past either cap."""
    with tempfile.TemporaryFile('w+') as out, tempfile.TemporaryFile('w+') as err:
        started = time.monotonic_ns()
        child = subprocess.Popen(argv, stdout=out, stderr=err, text=True, start_new_session=True)
        peak, stop = 0, None
        while child.poll() is None:
            ps = subprocess.run(['ps', '-o', 'rss=', '-p', str(child.pid)], capture_output=True, text=True)
            if ps.returncode == 0 and ps.stdout.strip():
                peak = max(peak, int(ps.stdout.split()[0]) * 1024)
            if peak > rss_bytes or time.monotonic_ns() - started > wall_s * 10**9:
                stop = 'rss' if peak > rss_bytes else 'wall'
                os.killpg(child.pid, signal.SIGKILL)
                break
            time.sleep(0.05)
        child.wait()
        wall = time.monotonic_ns() - started
        out.seek(0)
        err.seek(0)
        return dict(rc=child.returncode, stop=stop, wall_ns=wall, peak_rss_bytes=peak,
                    stdout=out.read(), stderr=err.read())


def engine(args, field, n, seed, name):
    run = guarded([args.counts, '--field', field, '--n', str(n), '--seed', str(seed), '--engine', name,
                   '--workers', str(args.workers), '--wall-s', str(args.wall_s)],
                  args.wall_s + 5, args.rss_gib << 30)
    if run['rc'] != 0 or not run['stdout'].strip():
        last = run['stderr'].strip().splitlines()[-1:] or ['']
        return dict(status=run['stop'] or f"exit {run['rc']}: {last[0]}", wall_ns=run['wall_ns'],
                    peak_rss_bytes=run['peak_rss_bytes'])
    report = json.loads(run['stdout'])
    report['wall_ns'], report['peak_rss_bytes'] = run['wall_ns'], run['peak_rss_bytes']
    return report


def msolve_rounds(log):
    """msolve's `-v 2` round table: the input row, one row a round, and the final reduction."""
    rounds, first, final = [], None, None
    for line in log.splitlines():
        if (m := INPUT.match(line)):
            first = dict(rows=int(m[1]), columns=int(m[2]), new=int(m[4]), zero=int(m[5]))
        elif (m := ROUND.match(line)):
            rounds.append(dict(degree=int(m[1]), selected=int(m[2]), pairs=int(m[3]), rows=int(m[4]),
                               columns=int(m[5]), density_percent=float(m[6]), new=int(m[7]), zero=int(m[8])))
        elif (m := FINAL.match(line)):
            final = dict(rows=int(m[1]), columns=int(m[2]))
    return dict(input=first, rounds=rounds, final=final)


def msolve(args, field, n, seed, generators, signature_f4=None):
    """One msolve run; `signature_f4` is passed as `--signature-f4` when given."""
    modulus = MODULI[field]
    tool = 'msolve' if signature_f4 is None else f'msolve --signature-f4 {signature_f4}'
    if modulus >= 2**31:
        return dict(tool=tool, status='characteristic not supported (2^31 and above)')
    if not args.msolve:
        return dict(tool=tool, status='not run')
    variables = [f'x{i}' for i in range(1, n + 1)]
    with tempfile.TemporaryDirectory() as d:
        src, out = Path(d, 'in.ms'), Path(d, 'out.ms')
        src.write_text(','.join(variables) + f'\n{modulus}\n' + ',\n'.join(generators) + '\n')
        argv = [args.msolve, '-f', str(src), '-o', str(out), '-t', '1', '-g', '2', '-v', '2']
        if signature_f4 is not None:
            argv += ['--signature-f4', str(signature_f4)]
        run = guarded(argv, args.wall_s, args.rss_gib << 30)
        text = out.read_text() if run['rc'] == 0 and out.exists() else ''
    body = text[text.find('[') + 1:text.rfind(']')] if '[' in text else ''
    texts = [t for t in body.replace('\n', '').split(',') if t.strip()]
    record = dict(tool=tool, wall_ns=run['wall_ns'], peak_rss_bytes=run['peak_rss_bytes'])
    if not texts:
        return dict(record, status=run['stop'] or f"exit {run['rc']}")
    # msolve logs to stdout or stderr depending on the build; the table is in one of them.
    return dict(record, status='complete', basis_elements=len(texts),
                basis_m33=basis_digest.basis_digest(texts, modulus, variables),
                **msolve_rounds(run['stdout'] + '\n' + run['stderr']))


def cell(args, corpus, field, n, seed):
    row = corpus[(field, n, seed)]
    arms = {name: engine(args, field, n, seed, name) for name in ('f4', 'sigf4')}
    leads = {}
    for name, report in arms.items():
        if report.get('digest') not in (None, row['digest']):
            raise SystemExit(f"{field} {row['name']}: {name} built digest {report['digest']}, the corpus has {row['digest']}")
        if 'leads' in report:
            leads[name] = sorted(tuple(e) for e in report.pop('leads'))
            report['leads_sha256'] = hashlib.sha256(json.dumps(leads[name]).encode()).hexdigest()
    record = dict(schema='homogeneous-mq-counts-cell-v1', field=field, modulus=str(MODULI[field]), n=n,
                  seed=seed, name=row['name'], digest=row['digest'], f4=arms['f4'], sigf4=arms['sigf4'])
    one = next(iter(leads.values()), None)
    if one is not None:
        record['initial_ideal'] = dict(
            generators=len(one), almost_revlex=bounds.is_almost_revlex(n, one),
            strongly_stable=bounds.is_strongly_stable(n, one),
            degrees=bounds.measured(n, one, top=max(n + 2, max(sum(g) for g in one) + 1)))
    case = json.loads(subprocess.check_output(
        [args.counts, '--field', field, '--n', str(n), '--seed', str(seed), '--engine', 'input'], text=True))
    assert case['digest'] == row['digest'], (field, row['name'])
    record['msolve'] = msolve(args, field, n, seed, case['generators'])
    record['msolve_f4'] = msolve(args, field, n, seed, case['generators'], signature_f4=0)
    digests = {name: arm.get('basis_m33') for name, arm in (('f4', arms['f4']), ('sigf4', arms['sigf4']),
                                                           ('msolve', record['msolve']), ('msolve_f4', record['msolve_f4']))
               if arm.get('basis_m33')}
    record['bases_agree'] = len(set(digests.values())) == 1 if len(digests) > 1 else None
    record['bases_compared'] = sorted(digests)
    record['leads_agree'] = leads['f4'] == leads['sigf4'] if len(leads) == 2 else None
    return record


def run(args):
    low, _, high = args.n.partition('-')
    sizes = range(int(low), int(high or low) + 1)
    corpus = {(r['field'], r['n'], r['seed']): r for r in map(json.loads, CELLS.read_text().splitlines())}
    output = Path(args.output)
    done = set()
    if output.exists():
        done = {(r['field'], r['n'], r['seed']) for r in map(json.loads, output.read_text().splitlines())}
    todo = [(f, n, s) for n in sizes for f in FIELDS for s in range(args.seeds) if (f, n, s) not in done]
    lock = threading.Lock()

    def one(key):
        record = cell(args, corpus, *key)
        with lock, output.open('a') as f:
            f.write(json.dumps(record, sort_keys=True) + '\n')
        print(record['field'], record['name'], record['f4'].get('status'), record['sigf4'].get('status'),
              record['msolve']['status'], record['msolve_f4']['status'], record['bases_agree'], file=sys.stderr, flush=True)

    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(one, todo))


def pack(args):
    path = Path(args.records)
    records = sorted(map(json.loads, path.read_text().splitlines()),
                     key=lambda r: (r['n'], FIELDS.index(r['field']), r['seed']))
    data = ''.join(json.dumps(r, sort_keys=True) + '\n' for r in records).encode()
    with open(str(path) + '.gz', 'wb') as raw, gzip.GzipFile(fileobj=raw, mode='wb', mtime=0) as f:
        f.write(data)
    print(len(records), 'records', hashlib.sha256(Path(str(path) + '.gz').read_bytes()).hexdigest())


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest='command', required=True)
    r = sub.add_parser('run')
    r.add_argument('--counts', required=True, help='a release build of examples/homogeneous_mq_counts')
    r.add_argument('--msolve')
    r.add_argument('--output', required=True)
    r.add_argument('--n', default='6-12')
    r.add_argument('--seeds', type=int, default=20)
    r.add_argument('--workers', type=int, default=1)
    r.add_argument('--jobs', type=int, default=3)
    r.add_argument('--wall-s', type=int, default=600)
    r.add_argument('--rss-gib', type=int, default=16)
    r.set_defaults(call=run)
    k = sub.add_parser('pack')
    k.add_argument('records')
    k.set_defaults(call=pack)
    args = p.parse_args()
    args.call(args)


if __name__ == '__main__':
    main()
