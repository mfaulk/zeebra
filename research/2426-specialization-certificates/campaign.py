#!/usr/bin/env python3
"""#2426: produce and check specialization certificates, cell by cell.

    campaign.py paper --example BIN [--msolve BIN]
    campaign.py new --example BIN [--msolve BIN] --cells CELL[,CELL...]
    campaign.py summarize | coverage

A cell names one system: `paper:m08` … `paper:m16` are the systems of Proposition 3.9 under
`paper/`; `mq:FIELD:N:SEED` is `benchmark_systems::homogeneous_mq` (the #2479 corpus row
`mq-homogeneous-N-sSEED`, m = n quadrics); `forms:FIELD:N:d1-d2-...:SEED` is
`specialization_certificate::random_forms` with those degrees. For each cell, in this directory:

1. `produce` writes `certificates/<cell>.json` (gzipped afterwards, so `check` needs `gunzip -k`);
2. `check --route both --f4 [--msolve BIN]` writes `reports/<cell>.json` and its verdict;
3. one `specialization-certificate-run-v1` line is appended to `runs.jsonl`: the cell, the
   commands, the exit statuses, the wall times (development figures), the peak RSS, and the
   certificate's size and SHA-256. A gzipped certificate over `--keep-mib` (1) is not kept: the
   cell name reproduces it, and the hash says whether it did.

Each process is held to `--wall-s` (3600) and `--rss-gib` (16) by polling `ps`, which is what a
macOS laptop has; a stop is a record with its reason, not a missing row. `new` skips a cell that
already has a run record, so an interrupted campaign resumes.
"""
import argparse
import gzip
import hashlib
import json
import os
import shutil
import signal
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
FIELDS = {'gf31': 31, 'gf32003': 32003, 'gf65537': 65537, 'm31': 2147483647}


def guarded(argv, wall_s, rss_bytes, log):
    """Run `argv`, stopping it past `wall_s` seconds or `rss_bytes` resident; one record."""
    started = time.monotonic()
    peak = 0
    stop = None
    with open(log, 'w') as out:
        child = subprocess.Popen(argv, stdout=out, stderr=subprocess.STDOUT, text=True,
                                 start_new_session=True)
        while child.poll() is None:
            ps = subprocess.run(['ps', '-o', 'rss=', '-p', str(child.pid)], capture_output=True, text=True)
            rss = int(ps.stdout.strip() or 0) * 1024
            peak = max(peak, rss)
            elapsed = time.monotonic() - started
            if rss > rss_bytes:
                stop = f'stopped: resident set {rss >> 20} MiB over {rss_bytes >> 30} GiB'
            elif elapsed > wall_s:
                stop = f'stopped: wall {elapsed:.0f} s over {wall_s} s'
            if stop:
                os.killpg(child.pid, signal.SIGKILL)
                child.wait()
                break
            time.sleep(0.2)
    return dict(argv=argv, rc=child.returncode, wall_ns=int((time.monotonic() - started) * 1e9),
                peak_rss_bytes=peak, stop=stop)


def cell_spec(cell):
    """The `produce` arguments for a cell name, and the name of its files."""
    parts = cell.split(':')
    if parts[0] == 'paper':
        m = int(parts[1].lstrip('m'))
        name = f'kudo-yokoyama-m{m:02d}'
        return name, ['--field', 'gf31', '--system', str(HERE / 'paper' / f'{name}.json')]
    if parts[0] == 'mq':
        field, n, seed = parts[1], int(parts[2]), int(parts[3])
        name = f'mq-homogeneous-{n}-s{seed}-{field}'
        return name, ['--field', field, '--n', str(n), '--mq-seed', str(seed)]
    if parts[0] == 'forms':
        field, n, degrees, seed = parts[1], int(parts[2]), parts[3].replace('-', ','), int(parts[4])
        name = f'forms-{n}-d{parts[3]}-s{seed}-{field}'
        return name, ['--field', field, '--n', str(n), '--degrees', degrees, '--seed', str(seed)]
    raise SystemExit(f'unknown cell {cell}')


def run_cell(args, cell):
    name, produce_args = cell_spec(cell)
    (HERE / 'certificates').mkdir(exist_ok=True)
    (HERE / 'reports').mkdir(exist_ok=True)
    (HERE / 'logs').mkdir(exist_ok=True)
    certificate = HERE / 'certificates' / f'{name}.json'
    report = HERE / 'reports' / f'{name}.json'
    record = dict(schema='specialization-certificate-run-v1', cell=cell, name=name)

    produce = guarded([args.example, 'produce', *produce_args, '--name', name, '--out', str(certificate)],
                      args.wall_s, args.rss_gib << 30, HERE / 'logs' / f'{name}.produce.log')
    record['produce'] = produce
    if produce['rc'] != 0 or not certificate.exists():
        record['status'] = produce['stop'] or f'produce exited {produce["rc"]}'
        return record

    check_argv = [args.example, 'check', str(certificate), '--route', 'both', '--f4', '--report', str(report)]
    if args.msolve:
        check_argv += ['--msolve', args.msolve]
    check = guarded(check_argv, args.wall_s, args.rss_gib << 30, HERE / 'logs' / f'{name}.check.log')
    record['check'] = check
    if check['stop']:
        record['status'] = check['stop']
    elif check['rc'] == 0:
        record['status'] = 'certifies'
    elif check['rc'] == 1:
        record['status'] = 'does not certify'
    else:
        record['status'] = f'check exited {check["rc"]}'
    if report.exists():
        summary = json.loads(report.read_text())
        record['report'] = {k: summary.get(k) for k in (
            'certifies', 'failures', 'basis_elements', 'basis_max_degree', 'quotient_dimension',
            'hilbert_matches_froberg', 'weakly_reverse_lexicographic', 'froberg_inequality_applies',
            'f4_agrees', 'msolve_agrees')}
        record['report']['s_polynomials'] = summary.get('s_polynomials')
    record['certificate_bytes'] = certificate.stat().st_size
    record['certificate_sha256'] = hashlib.sha256(certificate.read_bytes()).hexdigest()
    gz = Path(str(certificate) + '.gz')
    with open(certificate, 'rb') as src, gzip.open(gz, 'wb', compresslevel=9) as dst:
        shutil.copyfileobj(src, dst)
    certificate.unlink()
    record['certificate_gz_bytes'] = gz.stat().st_size
    if gz.stat().st_size > args.keep_mib << 20:
        gz.unlink()
        record['certificate_committed'] = False
    else:
        record['certificate_committed'] = True
    return record


def done_cells():
    runs = HERE / 'runs.jsonl'
    if not runs.exists():
        return set()
    return {json.loads(line)['cell'] for line in runs.read_text().splitlines() if line.strip()}


def campaign(args, cells):
    done = done_cells()
    for cell in cells:
        if cell in done:
            print(cell, 'already run', file=sys.stderr)
            continue
        record = run_cell(args, cell)
        with open(HERE / 'runs.jsonl', 'a') as out:
            out.write(json.dumps(record, sort_keys=True) + '\n')
        print(cell, record['status'], file=sys.stderr, flush=True)


def summarize():
    rows = [json.loads(l) for l in (HERE / 'runs.jsonl').read_text().splitlines() if l.strip()]
    print('| cell | status | basis | max deg | dim R/I | Fröberg series | WRL | S-polys to 0 | F4 agrees | msolve agrees | produce s | check s |')
    print('|---|---|---:|---:|---:|---|---|---|---|---|---:|---:|')
    for r in rows:
        rep = r.get('report') or {}
        sp = rep.get('s_polynomials') or {}
        f4 = rep.get('f4_agrees') or {}
        ms = rep.get('msolve_agrees') or {}
        print('| %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %.1f | %.1f |' % (
            r['cell'], r['status'], rep.get('basis_elements', ''), rep.get('basis_max_degree', ''),
            rep.get('quotient_dimension', ''), rep.get('hilbert_matches_froberg', ''),
            rep.get('weakly_reverse_lexicographic', ''),
            '%s (%s pairs, D0=%s)' % (sp.get('all_reduce_to_zero'), sp.get('pairs_reduced'), sp.get('truncated_at')) if sp else '',
            f4.get('agrees', ''), ms.get('agrees', ms.get('status', '')),
            r.get('produce', {}).get('wall_ns', 0) / 1e9, r.get('check', {}).get('wall_ns', 0) / 1e9))


def cell_type(cell):
    """(n, degrees, field) of a cell."""
    parts = cell.split(':')
    if parts[0] == 'paper':
        return 8, [2] * int(parts[1].lstrip('m')), 'gf31'
    if parts[0] == 'mq':
        return int(parts[2]), [2] * int(parts[2]), parts[1]
    return int(parts[2]), [int(d) for d in parts[3].split('-')], parts[1]


def covered_by(n, degrees):
    """Which of the results the paper cites settles Moreno-Socias for this type, if any.

    Cho-Park (3.6): d_i > sum_{j<i} d_j - i + 1 for 4 <= i <= n, complete intersections only.
    Capaverde-Gao: d_i >= sum_{j<i} d_j - i - 1 for 2 <= i <= n, complete intersections only,
    "subject to the ordering assumptions in their theorem". Harima-Sakaki-Wachi: n = 4 complete
    intersections with a degree 2. Proposition 3.9: (8; 2^m), 8 <= m <= 16; with Corollary 3.10,
    (n; 2^8) for every n. A complete intersection certified here settles (n; degrees) for every n
    by Corollary 3.10, so the rules are applied to the degree sequence with n = m where m <= n.
    """
    m = len(degrees)
    d = sorted(degrees)
    found = []
    if m <= n:
        if all(d[i] > sum(d[:i]) - (i + 1) + 1 for i in range(3, m)):
            found.append('Cho-Park (3.6)')
        if all(d[i] >= sum(d[:i]) - (i + 1) - 1 for i in range(1, m)):
            found.append('Capaverde-Gao')
        if m == 4 and 2 in d:
            found.append('Harima-Sakaki-Wachi')
        if d == [2] * 8:
            found.append('Prop. 3.9 m = 8 with Cor. 3.10')
    elif n == 8 and d == [2] * m and 8 <= m <= 16:
        found.append(f'Prop. 3.9 m = {m}')
    return found


def coverage():
    rows = [json.loads(l) for l in (HERE / 'runs.jsonl').read_text().splitlines() if l.strip()]
    by_type = {}
    for r in rows:
        n, degrees, field = cell_type(r['cell'])
        key = (n, tuple(degrees))
        by_type.setdefault(key, []).append((field, r))
    print('| type (n; degrees) | m vs n | certified over | not certified | covered by (paper\'s citations) | status |')
    print('|---|---|---|---|---|---|')
    for (n, degrees), runs in sorted(by_type.items(), key=lambda kv: (len(kv[0][1]), kv[0][0], kv[0][1])):
        ok = sorted({f for f, r in runs if r['status'] == 'certifies'})
        bad = sorted(f'{f} seed {r["cell"].split(":")[-1]}: {r["status"]}' for f, r in runs if r['status'] != 'certifies')
        cov = covered_by(n, degrees)
        m = len(degrees)
        rel = 'complete intersection' if m == n else ('m = n + 1' if m == n + 1 else f'm = n + {m - n}' if m > n else f'm < n')
        if not ok:
            status = 'no certificate'
        elif cov:
            status = 'reproduced'
        else:
            status = 'new relative to the paper and its citations'
        degs = ', '.join(map(str, degrees)) if len(set(degrees)) > 1 else f'{degrees[0]}^{m}'
        print(f'| ({n}; {degs}) | {rel} | {", ".join(ok) or "-"} | {", ".join(bad) or "-"} | {", ".join(cov) or "-"} | {status} |')


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest='command', required=True)
    for name in ('paper', 'new'):
        p = sub.add_parser(name)
        p.add_argument('--example', required=True)
        p.add_argument('--msolve')
        p.add_argument('--wall-s', type=int, default=3600)
        p.add_argument('--rss-gib', type=int, default=16)
        p.add_argument('--keep-mib', type=int, default=1,
                       help='commit a gzipped certificate only up to this size; larger ones are recorded by hash')
        if name == 'new':
            p.add_argument('--cells', required=True)
    sub.add_parser('summarize')
    sub.add_parser('coverage')
    args = parser.parse_args()
    if args.command == 'paper':
        campaign(args, [f'paper:m{m:02d}' for m in range(8, 17)])
    elif args.command == 'new':
        campaign(args, [c for c in args.cells.split(',') if c])
    elif args.command == 'coverage':
        coverage()
    else:
        summarize()


if __name__ == '__main__':
    main()
