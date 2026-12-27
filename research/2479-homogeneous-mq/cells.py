#!/usr/bin/env python3
"""#2479: the first corpus of homogeneous m = n quadratic systems, cell by cell.

    cells.py run --study BIN [--msolve BIN] --output cells.jsonl [--n 6-12] [--seeds 20] [--jobs 3]
    cells.py summarize cells.jsonl

A cell is `mq-homogeneous-<n>-s<seed>` at one field (`sig_f4_study --generate`). For each cell:

1. the input's digest and text (`--input-only`);
2. Zeebra's reduced grevlex basis through the dispatching entry point: its `m33-basis-v1` digest,
   whether its Hilbert series is the generic `(1 + z)^n`, and the quotient dimension;
3. msolve's reduced grevlex basis (`-g 2`) where msolve takes the characteristic (below 2^31),
   digested by `tools/external/basis_digest.py` and compared.

Every seed is recorded, generic or not, complete or not: a stop is a record with its reason. `run`
appends, and skips a cell already in the output, so an interrupted campaign resumes. Each process
is held to `--wall-s` (600) and `--rss-gib` (16) by polling `ps`, which is what a macOS laptop has.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import threading
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools' / 'external'))
import basis_digest  # noqa: E402

FIELDS = (('gf31', 31), ('m31', 2**31 - 1), ('goldilocks', 2**64 - 2**32 + 1))
MSOLVE_LIMIT = 2**31  # msolve and Singular take word-sized characteristics below this


def guarded(argv, wall_s, rss_bytes):
    """Run `argv`; kill its process group past either cap. Returns rc, stop, wall, peak RSS, stdout."""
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
                    stdout=out.read(), stderr=err.read()[-2000:])


def stopped(run):
    return run['stop'] or f"exit {run['rc']}: {run['stderr'].strip().splitlines()[-1:] or ''}"


def zeebra(args, field, name):
    run = guarded([args.study, '--field', field, '--name', name, '--generate', '--engine', 'entry',
                   '--workers', str(args.workers), '--digest-only', '--wall-s', str(args.wall_s)],
                  args.wall_s + 5, args.rss_gib << 30)
    report = json.loads(run['stdout']) if run['rc'] == 0 and run['stdout'].strip() else {}
    record = dict(status=report.get('status') or stopped(run), wall_ns=run['wall_ns'],
                  peak_rss_bytes=run['peak_rss_bytes'])
    for key in ('basis_m33', 'basis_elements', 'regular_sequence', 'quotient_dimension'):
        record[key] = report.get(key)
    return record


def msolve(args, case):
    """msolve's reduced grevlex basis of `case`, digested; one record whatever happens."""
    modulus = int(case['modulus'])
    if modulus >= MSOLVE_LIMIT:
        return dict(tool='msolve', status='characteristic not supported (2^31 and above)')
    if not args.msolve:
        return dict(tool='msolve', status='not run')
    with tempfile.TemporaryDirectory() as d:
        src, out = Path(d, 'in.ms'), Path(d, 'out.ms')
        src.write_text(','.join(case['variables']) + '\n' + case['modulus'] + '\n'
                       + ',\n'.join(case['generators']) + '\n')
        run = guarded([args.msolve, '-f', str(src), '-o', str(out), '-t', str(args.workers), '-g', '2'],
                      args.wall_s, args.rss_gib << 30)
        text = out.read_text() if run['rc'] == 0 and out.exists() else ''
    body = text[text.find('[') + 1:text.rfind(']')] if '[' in text else ''
    texts = [t for t in body.replace('\n', '').split(',') if t.strip()]
    record = dict(tool='msolve', wall_ns=run['wall_ns'], peak_rss_bytes=run['peak_rss_bytes'])
    if not texts:
        return dict(record, status=stopped(run))
    return dict(record, status='complete', basis_elements=len(texts),
                basis_m33=basis_digest.basis_digest(texts, modulus, case['variables']))


def cell(args, field, n, seed):
    name = f'mq-homogeneous-{n}-s{seed}'
    case = json.loads(subprocess.check_output(
        [args.study, '--field', field, '--name', name, '--generate', '--engine', 'f4', '--input-only'], text=True))
    ours = zeebra(args, field, name)
    theirs = msolve(args, case)
    agrees = None
    if ours.get('basis_m33') and theirs.get('basis_m33'):
        agrees = ours['basis_m33'] == theirs['basis_m33']
    return dict(schema='homogeneous-mq-cell-v1', field=field, modulus=case['modulus'], n=n, seed=seed,
                name=name, digest=case['digest'], transformation=case['transformation'],
                zeebra=ours, comparand=theirs, bases_agree=agrees)


def run(args):
    low, _, high = args.n.partition('-')
    sizes = range(int(low), int(high or low) + 1)
    output = Path(args.output)
    done = set()
    if output.exists():
        done = {(r['field'], r['n'], r['seed']) for r in map(json.loads, output.read_text().splitlines())}
    todo = [(f, n, s) for n in sizes for f, _ in FIELDS for s in range(args.seeds) if (f, n, s) not in done]
    lock = threading.Lock()

    def one(key):
        record = cell(args, *key)
        with lock, output.open('a') as f:
            f.write(json.dumps(record, sort_keys=True) + '\n')
        print(record['field'], record['name'], record['zeebra']['status'], record['comparand']['status'],
              record['bases_agree'], file=sys.stderr, flush=True)

    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(one, todo))


def summarize(args):
    records = [json.loads(line) for line in Path(args.records).read_text().splitlines()]
    cells = {}
    for r in records:
        cells.setdefault((r['n'], r['field']), []).append(r)
    print('| n | field | seeds | Zeebra complete | quotient 2^n | not generic (seeds) | msolve complete | bases agree | disagree |')
    print('|---|---|---|---|---|---|---|---|---|')
    for (n, field), rows in sorted(cells.items(), key=lambda kv: (kv[0][0], [f for f, _ in FIELDS].index(kv[0][1]))):
        complete = [r for r in rows if r['zeebra']['status'] == 'complete']
        generic = [r for r in complete if r['zeebra']['regular_sequence'] and r['zeebra']['quotient_dimension'] == 2**n]
        failing = sorted(r['seed'] for r in complete if r not in generic)
        theirs = [r for r in rows if r['comparand']['status'] == 'complete']
        agree = sum(r['bases_agree'] is True for r in rows)
        disagree = sum(r['bases_agree'] is False for r in rows)
        compared = f'{len(theirs)}' if int(rows[0]['modulus']) < MSOLVE_LIMIT else 'no comparand'
        print(f"| {n} | {field} | {len(rows)} | {len(complete)} | {len(generic)} | "
              f"{len(failing)} ({', '.join(map(str, failing)) or 'none'}) | {compared} | {agree} | {disagree} |")


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest='command', required=True)
    r = sub.add_parser('run')
    r.add_argument('--study', required=True, help='a release build of examples/sig_f4_study')
    r.add_argument('--msolve')
    r.add_argument('--output', required=True)
    r.add_argument('--n', default='6-12')
    r.add_argument('--seeds', type=int, default=20)
    r.add_argument('--workers', type=int, default=4)
    r.add_argument('--jobs', type=int, default=3)
    r.add_argument('--wall-s', type=int, default=600)
    r.add_argument('--rss-gib', type=int, default=16)
    r.set_defaults(call=run)
    s = sub.add_parser('summarize')
    s.add_argument('records')
    s.set_defaults(call=summarize)
    args = p.parse_args()
    args.call(args)


if __name__ == '__main__':
    main()
