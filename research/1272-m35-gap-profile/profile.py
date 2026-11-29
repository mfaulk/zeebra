#!/usr/bin/env python3
"""#1272: counts behind M35's remaining gap to grobx. Development mode; no figure here is a timing.

    profile.py zeebra --bin SIG_F4_STUDY --catalog CATALOG --cpu N --out FILE ROW...
    profile.py grobx  --driver GROBX_DRIVER --inputs DIR --cpu N --out FILE ROW...
    profile.py tables zeebra.jsonl[.gz] grobx.jsonl[.gz]

A zeebra ROW is `label|id|field|extra flags`; a grobx ROW is `label|inputs-subdir` (the directory
under --inputs holding `grobx.json`, as `research/1163-m35-confirmation/confirm.py inputs` writes).
Each run is one fresh process pinned to one CPU. `zeebra` keeps `sig_f4_study`'s row whole; `grobx`
keeps the driver's per-round report parsed and drops the printed basis.
"""
import argparse
import gzip
import json
import os
import re
import resource
import signal
import subprocess
import sys
import time

ROUND = re.compile(r'^(\d+\.\d+) (\w+) (.*)$')


def solver_pid(wrapper):
    """The solver under `taskset … timeout …`: taskset execs timeout, which forks the solver."""
    try:
        with open(f'/proc/{wrapper}/task/{wrapper}/children') as f:
            kids = f.read().split()
        return int(kids[0]) if kids else None
    except OSError:
        return None


def resident_kb(pid):
    try:
        with open(f'/proc/{pid}/status') as f:
            for line in f:
                if line.startswith('VmRSS:'):
                    return int(line.split()[1])
    except OSError:
        pass
    return None


def run(argv, cpu, wall, sample=None, cap_mib=None):
    """One pinned child: (stdout, wall seconds, peak RSS bytes of the child, rc, RSS series).

    With `sample` seconds set, the series is `[seconds since launch, resident MiB]` read from the
    solver's `/proc/<pid>/status` at that interval, the pid taken from the wrapper's child list
    and never matched by name. With `cap_mib` as well, a reading above it ends the solver by that
    pid (SIGINT): the memory ceiling `docs/guide/benchmarking.md` asks of a large run.
    """
    before = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    clock = time.monotonic()
    child = subprocess.Popen(['taskset', '-c', str(cpu), 'timeout', '--signal=INT', str(wall)] + argv,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    series = []
    if sample:
        pid = None
        while child.poll() is None:
            pid = pid or solver_pid(child.pid)
            kb = resident_kb(pid) if pid else None
            if kb is not None:
                series.append([round(time.monotonic() - clock, 3), round(kb / 1024, 1)])
                if cap_mib and kb / 1024 > cap_mib:
                    os.kill(pid, signal.SIGINT)
                    cap_mib = None
            time.sleep(sample)
    stdout, _ = child.communicate()
    after = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    # A running maximum over all children, and a forked child starts at this process's own mark:
    # an upper bound only, which is why the tables use the solver's own reading.
    rss = after * 1024 if after > before else None
    return stdout, time.monotonic() - clock, rss, child.returncode, series


def zeebra(a):
    with open(a.out, 'a') as out:
        for row in a.rows:
            label, rid, field, extra = (row.split('|') + [''])[:4]
            argv = [a.bin, '--field', field, '--catalog', a.catalog, '--name', rid, '--engine', 'sigf4',
                    '--workers', '1', '--wall-s', str(a.wall), '--digest-only'] + extra.split()
            stdout, wall, _, rc, series = run(argv, a.cpu, a.wall + 60, a.sample, a.rss_cap_mib)
            line = stdout.strip().splitlines()[-1] if stdout.strip() else 'null'
            out.write(json.dumps(dict(label=label, id=rid, field=field, flags=extra, rc=rc,
                                      process_wall_s=round(wall, 3), rss_series=series,
                                      run=json.loads(line))) + '\n')
            out.flush()
            print(label, rc, round(wall, 1), file=sys.stderr)


def parse_report(report):
    """grobx's stock report as (kind, {key: value}) per line; numbers parsed, the rest kept."""
    lines = []
    for raw in report.splitlines():
        m = ROUND.match(raw)
        if not m:
            continue
        fields = {'at': float(m.group(1))}
        for token in m.group(3).split():
            key, _, value = token.partition('=')
            try:
                fields[key] = float(value) if '.' in value else int(value)
            except ValueError:
                fields[key] = value
        lines.append((m.group(2), fields))
    return lines


def grobx(a):
    with open(a.out, 'a') as out:
        for row in a.rows:
            label, sub = row.split('|')
            stdout, wall, rss, rc, _ = run([a.driver, os.path.join(a.inputs, sub, 'grobx.json')], a.cpu, a.wall)
            doc = json.loads(stdout) if rc == 0 else {}
            report = parse_report(doc.get('report', ''))
            out.write(json.dumps(dict(
                label=label, inputs=sub, rc=rc, process_wall_s=round(wall, 3), child_peak_rss_bytes=rss,
                solve_ns=doc.get('solve_ns'), kernel_peak_rss_bytes=doc.get('kernel_peak_rss_bytes'),
                version=doc.get('version'), revision=doc.get('revision'), stopped=doc.get('stopped'),
                report=[dict(f, line=k) for k, f in report if k != 'call'])) + '\n')
            out.flush()
            print(label, rc, round(wall, 1), file=sys.stderr)


def load(path):
    opener = gzip.open if path.endswith('.gz') else open
    with opener(path, 'rt') as f:
        return [json.loads(line) for line in f if line.strip()]


def pct(a, b):
    return f'{100 * a / b:.1f}%' if b else '—'


def tables(a):
    z = {r['label']: r for r in load(a.zeebra)}
    g = {r['label']: r for r in load(a.grobx)}

    print('## Zeebra signature engine: work and where it lands (counts)\n')
    print('| Row | status | batches | targets | zero rows | reducer rows | products | on zero rows | share '
          '| elements | reduced |')
    print('|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
    for label, r in z.items():
        s = r['run']['statistics']
        print(f"| {label} | {r['run']['status'].split(':')[0]} | {s['batches']} | {s['targets']} | {s['zero_rows']} | "
              f"{s['reducer_rows']} | {s['coefficient_products']:.4g} | {s['products_on_zero_rows']:.4g} | "
              f"{pct(s['products_on_zero_rows'], s['coefficient_products'])} | {s['signature_basis_elements']} | "
              f"{s['reduced_basis_elements']} |")

    print('\n## Zeebra stage clocks (development mode, one CPU: read the shares, not the seconds)\n')
    print('| Row | call s | bookkeeping | symbolic | elimination | interreduction | other | ns per product |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|')
    for label, r in z.items():
        s = r['run']['statistics']
        call = r['run']['call_ns']
        parts = [s[k] for k in ('bookkeeping_ns', 'symbolic_ns', 'elimination_ns', 'interreduction_ns')]
        per = s['elimination_ns'] / s['coefficient_products'] if s['coefficient_products'] else 0
        print(f'| {label} | {call / 1e9:.2f} | ' + ' | '.join(pct(p, call) for p in parts) +
              f' | {pct(call - sum(parts), call)} | {per:.3f} |')

    print('\n## Zeebra memory accounting (counts; RSS is the process peak)\n')
    print('| Row | peak RSS MiB | basis terms | term bytes MiB | bytes/term | metadata MiB | peak batch live MiB '
          '| interreduction entries | × 16 B MiB | in columns |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|---|')
    mib = 2 ** 20
    for label, r in z.items():
        s = r['run']['statistics']
        terms = s['signature_basis_terms']
        print(f"| {label} | {(r['run']['peak_rss_bytes'] or 0) / mib:.0f} | {terms} | "
              f"{s['signature_basis_term_bytes'] / mib:.0f} | "
              f"{s['signature_basis_term_bytes'] / terms if terms else 0:.1f} | "
              f"{s['signature_metadata_bytes'] / mib:.0f} | {s['claim_peak_live_bytes'] / mib:.0f} | "
              f"{s['interreduction_peak_nonzeros']} | {s['interreduction_peak_nonzeros'] * 16 / mib:.0f} | "
              f"{s.get('interreduction_in_columns')} |")

    print('\n## Zeebra final interreduction (counts; the stage clock is development mode)\n')
    print('| Row | in columns | elements | rows | columns | entries | products | products per element '
          '| stage s | share of call | µs per element |')
    print('|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
    for label, r in z.items():
        s = r['run']['statistics']
        n = s['reduced_basis_elements'] or 1
        print(f"| {label} | {s.get('interreduction_in_columns')} | {s['reduced_basis_elements']} | "
              f"{s.get('interreduction_rows', 0)} | {s['interreduction_columns']} | {s['interreduction_nonzeros']} | "
              f"{s.get('interreduction_products', 0):.4g} | {s.get('interreduction_products', 0) / n:.0f} | "
              f"{s['interreduction_ns'] / 1e9:.2f} | {pct(s['interreduction_ns'], r['run']['call_ns'])} | "
              f"{s['interreduction_ns'] / 1e3 / n:.0f} |")

    print('\n## Zeebra products by what the row became (instrumented build only; counts)\n')
    print('| Row | products | zero rows | singular rows | elements the reduced basis drops | elements it keeps |')
    print('|---|---:|---:|---:|---:|---:|')
    for label, r in z.items():
        s = r['run']['statistics']
        split = s.get('split')
        if not split:
            continue
        total = s['coefficient_products']
        print(f"| {label} | {total:.4g} | {pct(s['products_on_zero_rows'], total)} | "
              f"{pct(s['products_on_singular_rows'], total)} | "
              f"{pct(split['products_on_redundant_elements'], total)} ({split['redundant_elements']} elements) | "
              f"{pct(split['products_on_kept_elements'], total)} |")

    print('\n## Zeebra resident memory by phase (sampled series; development mode)\n')
    print('| Row | peak before interreduction MiB | at its start | peak during it | peak after | process peak |')
    print('|---|---:|---:|---:|---:|---:|')
    for label, r in z.items():
        series, run = r.get('rss_series') or [], r['run']
        if not series or run['status'] != 'complete':
            continue
        s = run['statistics']
        # The call ends where the digest starts, and final interreduction is its last stage.
        end = r['process_wall_s'] - (run['basis_m33_ns'] + run['render_ns']) / 1e9
        start = end - s['interreduction_ns'] / 1e9
        before = [m for t, m in series if t < start]
        during = [m for t, m in series if start <= t <= end]
        after = [m for t, m in series if t > end]
        peak = lambda xs: f'{max(xs):.0f}' if xs else '—'  # noqa: E731
        print(f"| {label} | {peak(before)} | {before[-1] if before else 0:.0f} | {peak(during)} | {peak(after)} | "
              f"{(run['peak_rss_bytes'] or 0) / mib:.0f} |")

    print('\n## grobx 0.155.1 default route: its own report, summed over the call (counts)\n')
    print('| Row | engine of the last run | rounds | rows given | reductions | pivots | zero | subtracted '
          '| interreduction subtracted | reduce s | symbolic s | inter s | solve s | peak RSS MiB |')
    print('|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
    for label, r in g.items():
        rounds = [x for x in r['report'] if x['line'] == 'round']
        runs = [x for x in r['report'] if x['line'] == 'run']
        inter = [x for x in r['report'] if x['line'] == 'inter']
        total = lambda k, rows=rounds: sum(x.get(k, 0) for x in rows)  # noqa: E731
        inter_s = sum(x.get('symbolic', 0) + x.get('encode', 0) + x.get('reduce', 0) + x.get('decode', 0)
                      for x in inter)
        # The driver's own reading at the end of the solve; a child's ru_maxrss starts at this runner's.
        rss = r['kernel_peak_rss_bytes'] or 0
        print(f"| {label} | {runs[-1].get('engine')} ({runs[-1].get('reduce')}) | {len(rounds)} | "
              f"{total('given')} | {total('reductions')} | {total('pivots')} | {total('zero')} | "
              f"{total('subtracted'):.4g} | {total('subtracted', inter):.4g} | {total('reduce'):.2f} | "
              f"{total('symbolic'):.2f} | {inter_s:.2f} | {(r['solve_ns'] or 0) / 1e9:.2f} | {rss / mib:.0f} |")

    print('\n## Work ratio: Zeebra products ÷ grobx subtracted (both whole-call, counts)\n')
    print('| Row | Zeebra products | Zeebra less zero rows | grobx subtracted (rounds + inter) | ratio '
          '| ratio less zero rows |')
    print('|---|---:|---:|---:|---:|---:|')
    for label, r in z.items():
        if label not in g or r['run']['status'] != 'complete':
            continue
        s = r['run']['statistics']
        gx = sum(x.get('subtracted', 0) for x in g[label]['report'] if x['line'] in ('round', 'inter'))
        nz = s['coefficient_products'] - s['products_on_zero_rows']
        print(f"| {label} | {s['coefficient_products']:.4g} | {nz:.4g} | {gx:.4g} | "
              f"{s['coefficient_products'] / gx:.2f} | {nz / gx:.2f} |")


def main():
    p = argparse.ArgumentParser()
    sub = p.add_subparsers(dest='cmd', required=True)
    z = sub.add_parser('zeebra')
    z.add_argument('--bin', required=True)
    z.add_argument('--catalog', required=True)
    z.add_argument('--sample', type=float, default=None, help='RSS sampling interval, seconds')
    z.add_argument('--rss-cap-mib', type=float, default=None, help='with --sample: stop the solver above this')
    g = sub.add_parser('grobx')
    g.add_argument('--driver', required=True)
    g.add_argument('--inputs', required=True)
    for s in (z, g):
        s.add_argument('--cpu', type=int, required=True)
        s.add_argument('--wall', type=int, default=900)
        s.add_argument('--out', required=True)
        s.add_argument('rows', nargs='+')
    t = sub.add_parser('tables')
    t.add_argument('zeebra')
    t.add_argument('grobx')
    a = p.parse_args()
    {'zeebra': zeebra, 'grobx': grobx, 'tables': tables}[a.cmd](a)


if __name__ == '__main__':
    main()
