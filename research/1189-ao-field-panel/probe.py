#!/usr/bin/env python3
"""#1189 development-mode probe of the AO-field panel: one attempt per arm per record.

    probe.py --matrix BIN --grobx BIN --catalog catalog.json [--ids a,b] [--wall-s 120]
             [--workers 1,14] [--arms ...] [--out probe.jsonl]

Arms, each in a fresh process, one after another (no CPU pinning: the development host is macOS,
which has no `taskset`):
  * `f4/gb/W`, `adaptive/gb/W`: Zeebra's shipping default and `GradedEngine::Adaptive`, reduced
    grevlex basis, at every worker count W in `--workers`;
  * `adaptive/point/W`: grevlex, FGLM to lex and one point (`m34_matrix --task point`). Its
    `grevlex_ns`, `fglm_ns` and `search_ns` split the call, so it is also the lex-basis attempt:
    the lex time is grevlex + FGLM and its digest is the lex basis';
  * `grobx/gb`, `grobx-certified/gb`, `grobx/lex`: grobx 0.155.1 through the pinned driver, raw
    (its randomized default) and certified (its exact mode), at one worker, the only count the
    pinned driver runs. At a prime of 2^64 or more only `grobx/gb` is attempted, to observe the
    driver's refusal: those are capability rows.
Development mode (`docs/guide/benchmarking.md`): no reservation, no load gate, one attempt. It
places rows in bands; it decides nothing.
"""
import argparse
import json
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import m34_public_corpus as public  # noqa: E402


def guarded(argv, timeout):
    started = time.monotonic_ns()
    try:
        run = subprocess.run(argv, capture_output=True, text=True, timeout=timeout)
        rc, out, err = run.returncode, run.stdout, run.stderr
    except subprocess.TimeoutExpired:
        rc, out, err = 'timeout', '', ''
    return {'rc': rc, 'stdout': out, 'stderr': err[-400:], 'wall_ns': time.monotonic_ns() - started}


def zeebra(args, record, engine, task, workers):
    argv = [args.matrix, '--catalog', args.catalog, '--id', record['id'], '--engine', engine,
            '--task', task, '--workers', str(workers), '--wall-s', str(args.wall_s)]
    r = guarded(argv, args.wall_s + 30)
    out = json.loads(r['stdout']) if r['rc'] == 0 and r['stdout'].strip() else {}
    keep = ('route', 'team', 'call_ns', 'grevlex_ns', 'fglm_ns', 'search_ns', 'point',
            'basis_sha256', 'basis_elements', 'peak_rss_bytes')
    return dict({k: out.get(k) for k in keep}, arm=f'{engine}/{task}/{workers}', system='zeebra',
                engine=engine, task=task, workers=workers, process_wall_ns=r['wall_ns'], rc=r['rc'],
                status=out.get('status', 'timeout' if r['rc'] == 'timeout' else 'crashed'),
                error=out.get('error') or (r['stderr'] or None))


def grobx(args, record, mode, order):
    p = int(record['field']['characteristic'])
    request = dict(variables=record['variables'], modulus=p, order=order, workers=1,
                   generators=public.generator_texts(record), mode=mode,
                   wall_ns=args.wall_s * 10**9, rss_bytes=16 * 2**30)
    with tempfile.NamedTemporaryFile('w', suffix='.json', delete=False) as handle:
        json.dump(request, handle)
    try:
        r = guarded([args.grobx, handle.name], args.wall_s + 30)
    finally:
        Path(handle.name).unlink()
    reply = json.loads(r['stdout']) if r['rc'] == 0 and r['stdout'].strip() else {}
    if reply.get('stopped'):
        status = 'stopped'
    elif reply.get('basis'):
        status = 'complete'
    elif r['rc'] == 'timeout':
        status = 'timeout'
    elif r['rc'] != 0 and p >= 2**64:
        status = 'cannot run'
    else:
        status = 'crashed'
    digest = None
    if status == 'complete':
        basis = public.parse_grobx_basis(reply['basis'], record['variables'])
        digest = public.basis_digest(dict(record, order=order), basis)
    task = 'gb' if order == 'grevlex' else 'lex'
    name = 'grobx' if mode == 'raw' else f'grobx-{mode}'
    runs = [line for line in (reply.get('report') or '').splitlines() if ' run ' in line]
    return {'arm': f'{name}/{task}', 'system': name, 'task': task, 'workers': 1,
            'process_wall_ns': r['wall_ns'], 'rc': r['rc'], 'status': status,
            'error': reply.get('stopped') or (r['stderr'].strip() or None),
            'call_ns': reply.get('solve_ns'), 'peak_rss_bytes': reply.get('kernel_peak_rss_bytes'),
            'basis_sha256': digest, 'certified': reply.get('certified'), 'grobx_runs': runs}


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--matrix', required=True)
    p.add_argument('--grobx', required=True)
    p.add_argument('--catalog', required=True)
    p.add_argument('--ids')
    p.add_argument('--wall-s', type=int, default=120)
    p.add_argument('--workers', default='1,14')
    p.add_argument('--arms', default='zeebra,grobx,grobx-certified,grobx-lex')
    p.add_argument('--out', default=str(HERE / 'probe-dev.jsonl'))
    args = p.parse_args()
    arms = set(args.arms.split(','))
    workers = [int(w) for w in args.workers.split(',')]
    records = json.loads(Path(args.catalog).read_text())
    wanted = set(args.ids.split(',')) if args.ids else None
    with open(args.out, 'a') as out:
        for record in records:
            if wanted and record['id'] not in wanted:
                continue
            wide = int(record['field']['characteristic']) >= 2**64
            attempts = []
            if 'zeebra' in arms:
                for w in workers:
                    attempts += [lambda w=w: zeebra(args, record, 'f4', 'gb', w),
                                 lambda w=w: zeebra(args, record, 'adaptive', 'gb', w),
                                 lambda w=w: zeebra(args, record, 'adaptive', 'point', w)]
            if 'grobx' in arms:
                attempts.append(lambda: grobx(args, record, 'raw', 'grevlex'))
            if 'grobx-certified' in arms and not wide:
                attempts.append(lambda: grobx(args, record, 'certified', 'grevlex'))
            if 'grobx-lex' in arms and not wide:
                attempts.append(lambda: grobx(args, record, 'raw', 'lex'))
            for attempt in attempts:
                row = dict(attempt(), id=record['id'], family=record['lineage']['family_id'],
                           digest=record['normalized_input_digest'], mode='development')
                out.write(json.dumps(row, sort_keys=True) + '\n')
                out.flush()
                print(row['id'], row['arm'], row['status'],
                      f"{(row['call_ns'] or 0) / 1e9:.2f}s", flush=True)


if __name__ == '__main__':
    main()
