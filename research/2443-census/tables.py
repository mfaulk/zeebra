#!/usr/bin/env python3
"""#2443 and #2444: records, ledger and tables of the cascade census.

    tables.py extract JOB_DIR... --out records.jsonl.gz
    tables.py ledger JOB_DIR...                 # child wall spent, in seconds
    tables.py tables records.jsonl.gz > tables.md
    tables.py reply LABEL=REPLY.json...         # the same tables for replies of runs made by hand

A record is one attempt: its cell, the harness's clocks and flags, and the child's whole reply,
which carries `cascade_census` (#2443) and `team_idle` (#2444) when the arm asked for them.

Thread-seconds of a batch are its workers' `ns` by state, summed. `computing` is the mean number
of workers inside a claim and not waiting; the bound is the cascade's wall if its compute
thread-seconds had run on every worker with no wait, which no schedule can beat without doing
less work.
"""
import argparse
import collections
import gzip
import json
import pathlib
import statistics
import sys

KEEP = ('id', 'status', 'route', 'basis_sha256', 'call_ns', 'call_cpu_ns', 'call_peak_rss_bytes', 'workers',
        'team', 'band_rows', 'stages', 'counters', 'team_idle', 'cascade_census', 'affinity')
COMPUTE = 4
SPIN, YIELD = (2, 5, 7), (3, 6, 8)


def attempts(job_dir):
    """Every exit of a job's journal as a record."""
    job_dir = pathlib.Path(job_dir)
    lines = [json.loads(t) for t in (job_dir / 'journal' / 'journal.jsonl').read_text().splitlines()]
    session = {}
    for line in lines:
        if line.get('kind') == 'stop':
            session = ((line.get('values') or {}).get('contamination') or {}).get('flagged') or session
    tries = collections.Counter()
    for line in lines:
        if line.get('kind') != 'exit':
            continue
        attempt = f"{job_dir.name}:{line['index']}:{tries[line['index']]}"
        tries[line['index']] += 1
        meta = line['metadata']
        verdict = (meta.get('contamination') or {}).get('verdict') or {}
        reasons = list(verdict.get('reasons') or []) + list(session.get(attempt) or [])
        out = gzip.open(job_dir / 'journal' / 'blobs' / f"{line['stdout']}.gz").read().decode().strip()
        try:
            reply = json.loads(out.splitlines()[-1]) if out else {}
        except ValueError:
            reply = {}
        yield dict(line['cell'], attempt=attempt, job=job_dir.name, exit=meta.get('exit'),
                   started=(meta.get('before') or {}).get('at'), ended=(meta.get('after') or {}).get('at'),
                   process_wall_ns=meta.get('process_wall_ns'), cpu_seconds=meta.get('cpu_seconds'),
                   rusage=meta.get('rusage'), median_khz=((meta.get('contamination') or {}).get('metrics')
                                                          or {}).get('median_khz'),
                   flagged=bool(verdict.get('contaminated')) or attempt in session, reasons=reasons,
                   reply={k: reply.get(k) for k in KEEP if k in reply})


def extract(a):
    records = [r for d in a.job_dirs for r in attempts(d)]
    for r in records:
        # An attempt another session ran beside is excluded whatever the harness saw of it.
        for window in a.exclude or []:
            start, end = window.split(',')
            if (r['started'] or '') <= end and (r['ended'] or '') >= start:
                r['flagged'] = True
                r['reasons'].append(f'{a.exclude_reason} ({start} to {end})')
    with gzip.open(a.out, 'wt') as f:
        for r in records:
            f.write(json.dumps(r, sort_keys=True) + '\n')
    wall = sum(r['process_wall_ns'] or 0 for r in records) / 3.6e12
    print(f'{len(records)} attempts, {sum(r["flagged"] for r in records)} flagged, {wall:.2f} h of child wall',
          file=sys.stderr)


def ledger(a):
    spent = 0
    for d in a.job_dirs:
        for text in (pathlib.Path(d) / 'journal' / 'journal.jsonl').read_text().splitlines():
            line = json.loads(text)
            if line.get('kind') == 'exit':
                spent += line['metadata'].get('process_wall_ns') or 0
    print(round(spent / 1e9))


def batch_row(b):
    """One batch's totals: wall, thread-seconds by state and the two splits."""
    team = b['workers']
    by_state = [sum(w['ns'][s] for w in b['per_worker']) for s in range(9)]
    computing = [d + u for d, u in zip(b['computing_ns_drained'], b['computing_ns_unclaimed'])]
    return dict(targets=b['targets'], columns=b['columns'], team=team, promoted=b['promoted'], wall=b['wall_ns'],
                cascade=b['cascade_ns'], phase_a=b['phase_a_ns'], by_state=by_state, computing=computing,
                holders=b['holders_ns'], open_wall=sum(b['computing_ns_unclaimed']),
                held_wait=(b['held_wait_ns_drained'], b['held_wait_ns_unclaimed']),
                idle_wait=(b['idle_wait_ns_drained'], b['idle_wait_ns_unclaimed']),
                waits=[sum(w['waits'][k] for w in b['per_worker']) for k in range(3)],
                rounds=[sum(w['rounds'][k] for w in b['per_worker']) for k in range(3)],
                claims=sum(w['claims'] for w in b['per_worker']), events=b['events'], tally=b['tally_ns'],
                prompt=sum(w.get('prompt_ns', 0) for w in b['per_worker']),
                unwaited=sum(w.get('unwaited_claims', 0) for w in b['per_worker']),
                first=[sum(w.get('first_waits', [0, 0])[k] for w in b['per_worker']) for k in range(2)],
                post=[sum(w.get('post_wait_ns', [0, 0])[k] for w in b['per_worker']) for k in range(2)],
                after_wall=b.get('after_wait_wall_ns', [0, 0, 0, 0]),
                tail=sum(w.get('tail_ns', 0) for w in b['per_worker']), tail_wall=b.get('tail_only_wall_ns', 0),
                per_worker_compute=[w['ns'][COMPUTE] for w in b['per_worker']])


def quantile(hist, q):
    """The least n with at least `q` of the histogram's time at or below it."""
    total, run = sum(hist), 0
    for n, ns in enumerate(hist):
        run += ns
        if total and run >= q * total:
            return n
    return 0


def s(ns):
    return f'{ns / 1e9:,.2f}'


def pct(part, whole):
    return f'{100 * part / whole:.1f}%' if whole else '–'


def census_tables(label, reply, out):
    census = reply.get('cascade_census')
    if not census:
        return
    rows = [batch_row(b) for b in census['batches']]
    if not rows:
        out.append(f'### {label}\n\nNo ranked batch.\n')
        return
    workers = max(r['team'] for r in rows)
    wall = sum(r['wall'] for r in rows)
    state = [sum(r['by_state'][k] for r in rows) for k in range(9)]
    seat = sum(state)
    hist = [sum(r['computing'][n] for r in rows if n < len(r['computing'])) for n in range(workers + 1)]
    holders = [sum(r['holders'][n] for r in rows if n < len(r['holders'])) for n in range(workers + 1)]
    spin, yields = sum(state[k] for k in SPIN), sum(state[k] for k in YIELD)
    held = [sum(r['held_wait'][u] for r in rows) for u in (0, 1)]
    idle = [sum(r['idle_wait'][u] for r in rows) for u in (0, 1)]
    open_wall = sum(r['open_wall'] for r in rows)
    call = reply.get('call_ns') or 0
    out.append(f'### {label}\n')
    out.append(f"- Call {s(call)} s, CPU {s(reply.get('call_cpu_ns') or 0)} s, digest "
               f"`{(reply.get('basis_sha256') or '')[:12]}`; {len(rows)} ranked batches, cascade wall "
               f'{s(wall)} s ({pct(wall, call)} of the call), {sum(r["events"] for r in rows):,} events, '
               f'tally {s(sum(r["tally"] for r in rows))} s.')
    out.append(f'- **Computing: {state[COMPUTE] / wall:.2f} of {workers} workers on average** '
               f'(median {quantile(hist, 0.5)}, 90% of the wall at or under {quantile(hist, 0.9)}); '
               f'inside a claim {sum(n * ns for n, ns in enumerate(holders)) / wall:.2f}.')
    out.append(f'- Bound: {s(state[COMPUTE] / workers)} s of cascade wall if the same compute seconds ran on '
               f'every worker, **{wall / (state[COMPUTE] / workers):.2f}×** on the cascade and '
               f'{call / (call - wall + state[COMPUTE] / workers):.2f}× on the call.' if state[COMPUTE] and call
               else '- Bound: not computed.')
    claims, prompt = sum(r['claims'] for r in rows), sum(r['prompt'] for r in rows)
    first = [sum(r['first'][k] for r in rows) for k in range(2)]
    out.append(f'- Before a claim\'s first wait: {s(prompt)} thread-s of compute, **{pct(prompt, state[COMPUTE])} '
               f'of all compute**; {claims:,} claims, {pct(sum(r["unwaited"] for r in rows), claims)} never '
               f'waited, and the first wait was for the frontier in {first[0]:,} and for an earlier row in '
               f'{first[1]:,}.')
    post = [sum(r['post'][k] for r in rows) for k in range(2)]
    after = [sum(r['after_wall'][k] for r in rows) for k in range(4)]
    if sum(post):
        out.append(f'- After a wait: {s(post[0])} thread-s of compute followed a frontier wait and '
                   f'**{s(post[1])} thread-s a finished-row wait** ({pct(post[1], state[COMPUTE])} of all '
                   f'compute). Wall by what the computing workers had waited for: nothing {s(after[0])} s, '
                   f'the frontier only {s(after[1])} s, a finished row only **{s(after[2])} s**, both '
                   f'{s(after[3])} s.')
    tail, tail_wall = sum(r['tail'] for r in rows), sum(r['tail_wall'] for r in rows)
    if tail:
        out.append(f'- Tails: {s(tail)} thread-s of compute came after every row of its claim had announced '
                   f'({pct(tail, state[COMPUTE])} of all compute), and for **{s(tail_wall)} s of wall** '
                   f'({pct(tail_wall, wall)}) every computing worker was in such a tail.')
    out.append(f'- Waits: spinning {s(spin)} thread-s, yielding {s(yields)} thread-s '
               f'({pct(spin + yields, seat)} of the pass); {pct(open_wall, wall)} of the wall had a row no '
               f'worker held, and {pct(held[1], sum(held))} of the waits inside a claim and '
               f'{pct(idle[1], sum(idle))} of the idle time fell in it.\n')
    names = census['states']
    out.append('| State | Thread-s | Share of the pass |\n|---|--:|--:|')
    for k, name in enumerate(names):
        out.append(f'| {name} | {s(state[k])} | {pct(state[k], seat)} |')
    out.append('')
    out.append('| Workers computing | Wall (s) | Share | Of it, with a row unheld |\n|--:|--:|--:|--:|')
    unheld = [sum(r_['computing_ns_unclaimed'][n] for r_ in census['batches'] if n < len(r_['computing_ns_unclaimed']))
              for n in range(workers + 1)]
    for n, ns in enumerate(hist):
        if ns:
            out.append(f'| {n} | {s(ns)} | {pct(ns, wall)} | {pct(unheld[n], ns)} |')
    out.append('')
    out.append('| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | '
               'Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | '
               'Prompt compute |\n|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|')
    for k, r in enumerate(rows):
        if r['wall'] < 0.01 * wall:
            continue
        st = r['by_state']
        bound = r['wall'] / (st[COMPUTE] / r['team']) if st[COMPUTE] else 0
        out.append(f"| {k} | {r['targets']:,} | {r['columns']:,} | {r['promoted']:,} | {s(r['phase_a'])} | "
                   f"{s(r['wall'])} | {st[COMPUTE] / r['wall']:.2f} | {bound:.2f}× | {s(st[5] + st[6])} | "
                   f"{s(st[7] + st[8])} | {s(st[2] + st[3])} | {r['waits'][1]:,}, {r['waits'][2]:,} | "
                   f"{pct(r['open_wall'], r['wall'])} | {pct(r['prompt'], st[COMPUTE])} |")
    out.append('\nBatches under 1% of the cascade wall are left out.\n')
    spread = sorted(sum(r['per_worker_compute'][w] for r in rows if w < len(r['per_worker_compute']))
                    for w in range(workers))
    out.append(f'Compute seconds a seat, over the batches: least {s(spread[0])}, median '
               f'{s(statistics.median(spread))}, most {s(spread[-1])}.\n')


def stage_table(label, reply, out):
    idle = reply.get('team_idle')
    if not idle:
        return
    workers, wall = idle['workers'], idle['wall_ns']
    out.append(f'### {label}: stages\n')
    out.append('| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | '
               'One thread (s) |\n|---|--:|--:|--:|--:|--:|--:|')
    for st in sorted(idle['stages'], key=lambda x: -x['wall_ns']):
        if st['wall_ns'] < 0.002 * wall:
            continue
        spin = sum(st.get(f'{w}_wait_ns', 0) for w in ('announcement', 'final', 'helpers'))
        out.append(f"| {st['stage']} | {s(st['wall_ns'])} | {pct(st['wall_ns'], wall)} | {s(st['busy_ns'])} | "
                   f"{st['busy_ns'] / st['wall_ns']:.2f} | {s(spin)} | {s(st['one_thread_ns'])} |")
    out.append(f"\n{workers} workers; wall {s(wall)} s, busy {s(idle['busy_ns'])} thread-s, spinning "
               f"{s(idle['spinning_ns'])} thread-s. Stages under 0.2% of the wall are left out.\n")


def render(labelled):
    out = []
    for label, reply in labelled:
        census_tables(label, reply, out)
        stage_table(label, reply, out)
    print('\n'.join(out))


def census_totals(reply):
    """(cascade wall, compute thread-s, mean computing) of a reply's census, in ns, or None."""
    census = reply.get('cascade_census')
    if not census or not census['batches']:
        return None
    rows = [batch_row(b) for b in census['batches']]
    wall, compute = sum(r['wall'] for r in rows), sum(r['by_state'][COMPUTE] for r in rows)
    return wall, compute, compute / wall


def summary(records, out):
    """One row a cell and arm: the median call over clean attempts, the digests, and the census's totals."""
    cells = collections.defaultdict(list)
    for r in records:
        cells[(r['instance'], r['workers'], r['arm'])].append(r)
    out.append('## Calls\n')
    out.append('| Row | Workers | Arm | Attempts (clean) | Call (s), median | CPU (s) | Peak RSS (GiB) | Digests | '
               'Cascade wall (s) | Computing |\n|---|--:|---|--:|--:|--:|--:|--:|--:|--:|')
    for (instance, workers, arm), rs in sorted(cells.items()):
        clean = [r for r in rs if not r['flagged'] and (r['reply'].get('status') == 'complete')]
        use = clean or rs
        med = lambda k: statistics.median((r['reply'].get(k) or 0) for r in use)  # noqa: E731
        digests = {(r['reply'].get('basis_sha256') or '')[:12] for r in rs}
        totals = [t for t in (census_totals(r['reply']) for r in use) if t]
        wall = f"{statistics.median(t[0] for t in totals) / 1e9:,.2f}" if totals else '–'
        mean = f"{statistics.median(t[2] for t in totals):.2f}" if totals else '–'
        out.append(f"| {instance} | {workers} | `{arm}` | {len(rs)} ({len(clean)}) | {s(med('call_ns'))} | "
                   f"{s(med('call_cpu_ns'))} | {med('call_peak_rss_bytes') / 2**30:.2f} | "
                   f"{', '.join(f'`{d}`' for d in sorted(digests))} | {wall} | {mean} |")
    out.append('\n## Paired call ratios\n')
    out.append('| Row | Workers | Ratio | Pairs | Median | Range |\n|---|--:|---|--:|--:|---|')
    for (instance, workers, arm), rs in sorted(cells.items()):
        prefix, _, name = arm.rpartition('-')
        for top, bottom in (('plain', 'base'), ('idle', 'plain'), ('census', 'plain'), ('sleep', 'census'),
                            ('sleep', 'plain')):
            if name != top:
                continue
            other = cells.get((instance, workers, f'{prefix}-{bottom}' if prefix else bottom), [])
            call = lambda group: {r['rep']: r['reply'].get('call_ns') for r in group  # noqa: E731
                                  if not r['flagged'] and r['reply'].get('status') == 'complete'}
            a, b = call(rs), call(other)
            ratios = sorted(a[k] / b[k] for k in a if k in b and a[k] and b[k])
            if ratios:
                out.append(f'| {instance} | {workers} | `{top}` ÷ `{bottom}` | {len(ratios)} | '
                           f'{statistics.median(ratios):.3f} | [{ratios[0]:.3f}, {ratios[-1]:.3f}] |')
    out.append('')


def tables(a):
    records = [json.loads(line) for line in gzip.open(a.records, 'rt')]
    head = []
    summary(records, head)
    print('\n'.join(head))
    labelled = []
    for r in records:
        flag = ' (flagged: ' + '; '.join(r['reasons']) + ')' if r['flagged'] else ''
        labelled.append((f"{r['instance']}, {r['workers']} workers, `{r['arm']}`, repetition {r['rep']}{flag}",
                         r['reply']))
    render(labelled)


def reply(a):
    labelled = []
    for spec in a.replies:
        label, _, path = spec.partition('=')
        text = pathlib.Path(path).read_text().strip()
        labelled.append((label, json.loads(text.splitlines()[-1])))
    render(labelled)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    e = sub.add_parser('extract')
    e.add_argument('job_dirs', nargs='+', type=pathlib.Path)
    e.add_argument('--out', required=True)
    e.add_argument('--exclude', action='append', metavar='FROM,TO',
                   help='flag every attempt that ran inside this UTC window; repeatable')
    e.add_argument('--exclude-reason', default='excluded: another session ran on the bench CPUs')
    e.set_defaults(run=extract)
    g = sub.add_parser('ledger')
    g.add_argument('job_dirs', nargs='*', type=pathlib.Path)
    g.set_defaults(run=ledger)
    t = sub.add_parser('tables')
    t.add_argument('records')
    t.set_defaults(run=tables)
    r = sub.add_parser('reply')
    r.add_argument('replies', nargs='+')
    r.set_defaults(run=reply)
    a = p.parse_args()
    a.run(a)


if __name__ == '__main__':
    main()
