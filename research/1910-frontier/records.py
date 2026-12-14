#!/usr/bin/env python3
"""Records, ledger and frontier table of M43's frontier campaign (#1910).

    records.py extract JOB_DIR [JOB_DIR ...] --out records.jsonl.gz   one line per attempt
    records.py ledger records.jsonl.gz                                child wall per job and side
    records.py table records.jsonl.gz                                 the frontier table

An attempt's line is `../1908-z0/tables.py`'s (Zeebra's `call_ns`; a comparand's own clock from the
log its attempt kept, the arm's process wall beside it as `process_call_ns`), with the last stage
heartbeat, the wait for the job's mode and the job's mode added. The ledger charges every attempt's
process wall to its side, complete or not.
"""
import argparse
import gzip
import importlib.util
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('z0_tables', HERE.parent / '1908-z0' / 'tables.py')
z0 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(z0)
sys.path.insert(0, str(HERE))
import plan  # noqa: E402

GIB = 2 ** 30


def extract(a):
    records = []
    for job_dir in map(pathlib.Path, a.job_dirs):
        manifest = json.loads((job_dir / 'manifest.json').read_text())
        logs = {arm['name']: arm['argv'][arm['argv'].index('--work-dir') + 1]
                for arm in manifest['arms'] if '--work-dir' in arm['argv']}
        limits = manifest['run']['limits']
        for text in (job_dir / 'journal' / 'journal.jsonl').read_text().splitlines():
            line = json.loads(text)
            if line.get('kind') != 'exit':
                continue
            r = z0.attempt(job_dir, manifest['context'].get('job'), line, logs)
            meta = line['metadata']
            r.update(job_mode=manifest['mode'], wall_seconds=limits['wall_seconds'],
                     budget_stop=bool(manifest['context'].get('budget_stop')),
                     heartbeat=meta.get('heartbeat'), mode_wait=meta.get('mode_wait'),
                     verdict=line.get('verdict') or meta.get('verdict'), time=line.get('time'))
            if r['library'] != 'zeebra' and r.get('clock_ns') is None:
                # The driver's lex route replies on stdout: its own clock is in the reply.
                reply = z0.blob(job_dir / 'journal', line['stdout']).strip().splitlines()
                try:
                    body = json.loads(reply[-1]) if reply else {}
                except ValueError:
                    body = {}
                if 'solve_ns' in body:
                    r.update(clock_ns=body['solve_ns'], status=body.get('status') or r['status'],
                             digest=body.get('lex_sha256') or body.get('basis_sha256'),
                             engine_peak_rss_bytes=body.get('call_peak_rss_bytes'))
            records.append(r)
    with gzip.open(a.out, 'wt') as f:
        for r in records:
            f.write(json.dumps(r, sort_keys=True) + '\n')
    print(f'{len(records)} attempts', file=sys.stderr)


def load(path):
    return [json.loads(line) for line in gzip.open(path, 'rt')]


def hours(r):
    return (r['process_wall_ns'] or 0) / 3.6e12


def ledger(a):
    records = load(a.records)
    jobs, totals = {}, dict(zeebra=0.0, comparands=0.0)
    for r in records:
        side = 'zeebra' if r['library'] == 'zeebra' else 'comparands'
        j = jobs.setdefault(r['job'], dict(label=r['label'], side=side, mode=r['job_mode'], rows=[], n=0,
                                           h=0.0, flagged=0))
        j['rows'].append(r['instance'].split('/')[1])
        j['n'] += 1
        j['h'] += hours(r)
        j['flagged'] += bool(r['flagged'])
    print('| Job | Id | Side | Rows | Mode | Attempts (flagged) | Child wall (h) | Zeebra total | Comparands total |')
    print('|---|---|---|---|---|--:|--:|--:|--:|')
    for job, j in jobs.items():
        totals[j['side']] += j['h']
        rows = ', '.join(dict.fromkeys(j['rows']))
        print(f"| {j['label'].removeprefix('m43-f-')} | `{job}` | {j['side']} | {rows} | {j['mode']} | "
              f"{j['n']} ({j['flagged']}) | {j['h']:.2f} | {totals['zeebra']:.2f} | {totals['comparands']:.2f} |")
    print(f"\nLeft: Zeebra {plan.ZEEBRA_BUDGET_S / 3600 - totals['zeebra']:.2f} h "
          f"({round(plan.ZEEBRA_BUDGET_S - totals['zeebra'] * 3600)} s), comparands "
          f"{plan.COMPARAND_BUDGET_S / 3600 - totals['comparands']:.2f} h "
          f"({round(plan.COMPARAND_BUDGET_S - totals['comparands'] * 3600)} s).")


def seconds(ns):
    return '–' if ns is None else f'{ns / 1e9:,.1f} s'


def peak(r):
    """Zeebra's peak is the attempt cgroup's, which the tier's ceiling is on. A comparand's is its own
    process's: its cgroup also holds `comparand_arm`, which reads the row's record (a gigabyte on
    the AIR chain)."""
    if r['library'] == 'zeebra':
        best = r.get('peak_bytes') or r.get('solver_peak_rss_bytes') or 0
    else:
        best = max((r.get(k) or 0) for k in ('engine_peak_rss_bytes', 'peak_rss_bytes'))
    return f'{best / GIB:.1f} GiB' if best else '–'


def stage_text(beat):
    if not beat:
        return 'no heartbeat'
    stages = {k[:-3]: v / 1e9 for k, v in (beat.get('stages') or {}).items() if v}
    named = ', '.join(f'{k} {v:,.0f} s' for k, v in sorted(stages.items(), key=lambda kv: -kv[1]))
    return (f"{beat.get('engine')}, in `{beat.get('open_stage')}` for {beat.get('open_stage_ns', 0) / 1e9:,.0f} s "
            f"at {beat['elapsed_ns'] / 1e9:,.0f} s; {named}; {beat.get('counts')}")


def describe(r):
    """One cell of the frontier table: the outcome, its time and peak, and why it stopped."""
    wall = f"{(r['process_wall_ns'] or 0) / 1e9:,.0f} s"
    if r['complete']:
        text = f"**completed**, {seconds(r['clock_ns'])}, {peak(r)}"
        if r.get('basis_elements'):
            text += f", {r['basis_elements']:,} elements"
        return text
    status = r['status']
    if r['library'] == 'zeebra':
        kind = 'budget stop (not a tier outcome)' if r['budget_stop'] else (
            'memory' if r['exit'] == 'rss-limit' or 'Memory' in str(r.get('error')) else 'timeout')
        if status not in ('stopped', 'no-reply'):
            kind = status
        return f"**{kind}** at {wall}, {peak(r)}; {stage_text(r.get('heartbeat'))}"
    limit = f" (`{r['limit']}`)" if r.get('limit') else ''
    if status == 'refused':
        return f'refused{limit}'
    if r['budget_stop'] and status == 'timeout':
        return f"**budget stop (not a tier outcome)** at {wall}, {peak(r)}"
    detail = f"; {str(r.get('detail'))[:120]}" if r.get('detail') else ''
    return f"**{status}**{limit} at {wall}, {peak(r)}{detail}"


def direct_refusals():
    """Amendment A3's replies: an arm run once outside `bench-job` because it refuses before it spawns."""
    path, out = HERE / 'refusals.jsonl', {}
    if path.exists():
        for line in path.read_text().splitlines():
            r = json.loads(line)
            reply = r.get('reply') or {}
            if reply.get('outcome') == 'refused':
                out[(r['instance'], r['library'])] = f"refused (`{reply['limit']}`; run outside `bench-job`, A3)"
    return out


def table(a):
    records = load(a.records)
    refusals = direct_refusals()
    by = {}
    for r in records:
        by.setdefault((r['instance'], r['library']), []).append(r)
    print('| # | Rung | Zeebra, 32 workers | grobx | msolve |')
    print('|--:|---|---|---|---|')
    rows = {row['id']: row for row in json.loads(plan.campaign.MANIFEST.read_text())['rows']}
    for n, (rid, family, grobx, msolve, _, _) in enumerate(plan.RUNGS, 1):
        name = plan.campaign.name(rows[rid])
        cells = []
        for library, count in (('zeebra', 32), ('grobx', grobx), ('msolve', msolve)):
            got = by.get((name, library))
            if got:
                cells.append('<br>'.join((f"at {r['workers']}: " if library != 'zeebra' and r['status'] != 'refused'
                                          else '') + describe(r) + (' (flagged)' if r['flagged'] else '')
                                         for r in got))
            elif (name, library) in refusals:
                cells.append(refusals[(name, library)])
            else:
                cells.append(plan.NOT_ENTERED.get((rid, library), 'not attempted'))
        print(f'| {n} | `{rid}` ({family}) | ' + ' | '.join(cells) + ' |')


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    e = sub.add_parser('extract')
    e.add_argument('job_dirs', nargs='+')
    e.add_argument('--out', required=True)
    for name in ('ledger', 'table'):
        sub.add_parser(name).add_argument('records')
    a = p.parse_args()
    dict(extract=extract, ledger=ledger, table=table)[a.command](a)


if __name__ == '__main__':
    main()
