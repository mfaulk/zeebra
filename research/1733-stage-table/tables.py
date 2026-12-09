#!/usr/bin/env python3
"""Read M41's stage-table jobs (#1733) into records, and the records into tables.

    tables.py extract JOB_DIR... --out records.jsonl.gz
    tables.py tables records.jsonl.gz

`extract` reads bench-job journals: one record per attempt, holding the runner's verdict, the
whole `m34_matrix --stages` reply and the `perf stat` counters `perfstat.sh` printed. `tables`
prints Markdown. A cell is the median over its clean attempts; a cell with none is the median
over its flagged ones and is marked ¹.
"""
import argparse
import collections
import gzip
import json
import pathlib
import statistics
import sys

# M39 T's parts of the signature route's call (research/1609-m39-t/table.py). The three team
# parts are the claim elimination's; the others ran on the calling thread at M39. Since M40 the
# symbolic stage and interreduction hand part of their work to the team, so their column of
# table 2 says how far each still falls with the count.
ONE_THREAD = ('bookkeeping', 'symbolic', 'setup', 'serial pass', 'settle', 'interreduction',
              'other')
TEAM = ('phase A', 'cascade', 'redo pass')
PARTS = ('bookkeeping', 'symbolic', 'setup', 'phase A', 'cascade', 'redo pass', 'serial pass',
         'settle', 'interreduction', 'other')
# (session, arm kind, threads) in the order the tables print them.
COLUMNS = (('lane', 'sig', 1), ('lane', 'sig', 8), ('whole-box', 'sig', 8),
           ('whole-box', 'sig', 32), ('whole-box', 'sig', 64), ('whole-box', 'sig', 128))
HEAD = {('lane', 'sig', 1): '1', ('lane', 'sig', 8): '8', ('whole-box', 'sig', 8): '8 (wb)',
        ('whole-box', 'sig', 32): '32', ('whole-box', 'sig', 64): '64',
        ('whole-box', 'sig', 128): '128 threads'}
GIB = 2 ** 30


def blob(journal, digest):
    path = journal / 'blobs' / f'{digest}.gz'
    return gzip.open(path, 'rt', errors='replace').read() if path.exists() else ''


def perf(stderr):
    """The counters after the `ZB-PERF` line: {event: count scaled by perf to the whole run}."""
    out = {}
    for line in stderr.partition('ZB-PERF')[2].splitlines():
        f = line.split(',')
        if len(f) >= 5 and f[0].isdigit():
            out[f[2].split(':')[0]] = int(f[0])
            out.setdefault('counted_percent', float(f[4]))
    return out


def extract(a):
    records = []
    for job_dir in map(pathlib.Path, a.job_dirs):
        journal = job_dir / 'journal'
        session = json.loads((job_dir / 'manifest.json').read_text())['run'].get('session', 'lane')
        for text in (journal / 'journal.jsonl').read_text().splitlines():
            line = json.loads(text)
            if line.get('kind') != 'exit':
                continue
            cell, meta = line['cell'], line['metadata']
            try:
                reply = json.loads(blob(journal, line['stdout']))
            except ValueError:
                reply = {}
            kind = {'zeebra-sig': 'sig', 'zeebra-sig-from8': 'sig',
                    'zeebra-sig-spread': 'spread', 'zeebra-point': 'point',
                    'zeebra-adaptive': 'adaptive'}[cell['arm']]
            records.append(dict(
                job=job_dir.name, session=session, instance=cell['instance'], arm=cell['arm'],
                kind=kind, workers=cell['workers'], rep=cell['rep'], exit=meta['exit'],
                stop=meta.get('stop'), process_wall_ns=meta.get('process_wall_ns'),
                cgroup_peak_bytes=(meta.get('cgroup') or {}).get('memory_peak_bytes'),
                mode=meta['contamination']['mode'],
                flagged=meta['contamination']['verdict']['contaminated'],
                reasons=meta['contamination']['verdict']['reasons'],
                median_khz=(meta.get('freq') or {}).get('median_khz'),
                max_khz=(meta.get('freq') or {}).get('max_khz'),
                perf=perf(blob(journal, line['stderr'])), reply=reply,
                complete=reply.get('status') == 'complete' and reply.get('call_ns') is not None))
    with gzip.open(a.out, 'wt') as f:
        for r in records:
            f.write(json.dumps(r, sort_keys=True) + '\n')
    print(f'{len(records)} attempts, {sum(r["complete"] for r in records)} complete, '
          f'{sum(r["flagged"] for r in records)} flagged', file=sys.stderr)


def parts_of(reply):
    """One call as M39 T's ten parts, in seconds."""
    c = reply['counters']
    out = {'bookkeeping': c['bookkeeping_ns'], 'symbolic': c['symbolic_ns'],
           'interreduction': c['interreduction_ns'], 'setup': c['elimination_setup_ns'],
           'settle': c['elimination_settle_ns'], 'phase A': c['claim_phase_a_ns'],
           'cascade': c['claim_cascade_ns'], 'redo pass': c['elimination_prereduce_ns']}
    out['serial pass'] = c['elimination_ns'] - sum(
        out[k] for k in ('setup', 'settle') + TEAM)
    out['other'] = reply['call_ns'] - sum(
        c[f'{k}_ns'] for k in ('bookkeeping', 'symbolic', 'elimination', 'interreduction'))
    return {k: v / 1e9 for k, v in out.items()}


def med(values):
    values = [v for v in values if v is not None]
    return statistics.median(values) if values else None


class Cell:
    def __init__(self, attempts):
        clean = [r for r in attempts if not r['flagged']]
        self.mark = '' if clean else '¹'
        self.n = len(clean or attempts)
        use = clean or attempts
        replies = [r['reply'] for r in use]
        self.call = med(r['call_ns'] / 1e9 for r in replies)
        self.cpu = med(r['call_cpu_ns'] / 1e9 for r in replies if r.get('call_cpu_ns'))
        self.rss = med(r.get('call_peak_rss_bytes') for r in replies)
        self.live = med(r.get('peak_live_bytes') for r in replies)
        self.khz = med(r['median_khz'] for r in use)
        self.khz_max = med(r['max_khz'] for r in use)
        self.team = med(r.get('team') for r in replies)
        self.replies = replies
        if all('claim_phase_a_ns' in (r.get('counters') or {}) for r in replies):
            each = [parts_of(r) for r in replies]
            self.parts = {k: med(p[k] for p in each) for k in PARTS}
        else:
            self.parts = None
        self.perf = {k: med(r['perf'].get(k) for r in use)
                     for k in ('cycles', 'instructions', 'cache-references', 'cache-misses',
                               'L1-dcache-load-misses', 'dTLB-loads', 'dTLB-load-misses')}


def load(path):
    groups = collections.defaultdict(list)
    for text in gzip.open(path, 'rt'):
        r = json.loads(text)
        if r['complete']:
            groups[(r['instance'], r['session'], r['kind'], r['workers'])].append(r)
    return {k: Cell(v) for k, v in groups.items()}


def fmt(x, digits=1):
    return '–' if x is None else f'{x:,.{digits}f}'


def table(head, rows):
    print('| ' + ' | '.join(head) + ' |')
    print('|' + '|'.join(['---'] + ['---:'] * (len(head) - 1)) + '|')
    for row in rows:
        print('| ' + ' | '.join(row) + ' |')
    print()


def tables(path):
    T = load(path)
    rows = sorted({k[0] for k, c in T.items() if c.parts and k[2] in ('sig', 'spread')})
    cols = [c for c in COLUMNS if any((r,) + c in T for r in rows)]
    head = [HEAD[c] for c in cols]

    print('## 1. The call\n')
    print('Seconds of the library call. ¹ marks a cell whose attempts were all flagged.\n')
    table(['Row'] + head, [[r] + [
        (fmt(T[(r,) + c].call) + T[(r,) + c].mark) if (r,) + c in T else '–' for c in cols]
        for r in rows])

    print('## 2. Occupancy\n')
    print('CPU seconds of the call over (call seconds × threads): the share of the threads '
          'the call kept busy.\n')
    table(['Row'] + head, [[r] + [
        fmt(T[(r,) + c].cpu / (T[(r,) + c].call * c[2]), 2)
        if (r,) + c in T and T[(r,) + c].cpu else '–' for c in cols] for r in rows])

    print('## 3. Stages\n')
    print('Seconds of each part of the call (M39 T\'s ten parts). The three team parts are '
          'marked; the others ran on the calling thread at M39.\n')
    for r in rows:
        print(f'**{r}**\n')
        body = []
        for part in PARTS:
            label = part + (' (team)' if part in TEAM else '')
            body.append([label] + [fmt(T[(r,) + c].parts[part], 2) if (r,) + c in T else '–'
                                   for c in cols])
        body.append(['call'] + [fmt(T[(r,) + c].call, 2) if (r,) + c in T else '–'
                                for c in cols])
        table(['Part'] + head, body)

    print('## 4. The one-thread parts, ranked\n')
    print('Each part outside the claim elimination\'s team, largest first, as seconds and as '
          'a share of the call.\n')
    for c in (('whole-box', 'sig', 32), ('whole-box', 'sig', 64)):
        print(f'**{c[2]} workers**\n')
        body = []
        for r in rows:
            cell = T.get((r,) + c)
            if not cell:
                continue
            ranked = sorted(ONE_THREAD, key=lambda k: -cell.parts[k])
            share = sum(cell.parts[k] for k in ONE_THREAD) / cell.call
            body.append([r + cell.mark, f'{share:.0%}'] + [
                f'{k} {cell.parts[k]:.2f} s ({cell.parts[k] / cell.call:.0%})'
                for k in ranked[:4]])
        table(['Row', 'All one-thread parts', 'First', 'Second', 'Third', 'Fourth'], body)

    print('**The team parts against the count**\n')
    print('Seconds of the three team parts together, and how far they fall per doubling '
          'of the count twice over (8 to 32) and once (32 to 64).\n')
    body = []
    for r in rows:
        t = {w: sum(T[(r, 'whole-box', 'sig', w)].parts[k] for k in TEAM)
             for w in (8, 32, 64, 128) if (r, 'whole-box', 'sig', w) in T}
        if len(t) == 4:
            body.append([r] + [fmt(t[w], 2) for w in (8, 32, 64, 128)]
                        + [fmt(t[8] / t[32], 2), fmt(t[32] / t[64], 2)])
    table(['Row', '8', '32', '64', '128 threads', '8 ÷ 32', '32 ÷ 64'], body)

    print('## 5. Hardware counters\n')
    print('User-mode counts over the whole process, per thousand instructions (PKI) where '
          'stated. The GHz columns are the runner\'s samples of the attempt\'s cores: the '
          'median counts a core while its worker is parked, the highest is a busy core.\n')
    body = []
    for r in rows:
        for c in cols:
            cell = T.get((r,) + c)
            if not cell or not cell.perf['instructions']:
                continue
            p, ki = cell.perf, cell.perf['instructions'] / 1e3
            body.append([f'{r}, {HEAD[c]}', fmt(p['instructions'] / p['cycles'], 2),
                         fmt(p['L1-dcache-load-misses'] / ki, 1),
                         fmt(p['cache-misses'] / ki, 2), fmt(p['dTLB-load-misses'] / ki, 2),
                         fmt(p['cycles'] / 1e12, 1), fmt(p['instructions'] / 1e12, 1),
                         fmt(cell.khz / 1e6 if cell.khz else None, 2),
                         fmt(cell.khz_max / 1e6 if cell.khz_max else None, 2)])
    table(['Cell', 'Instructions per cycle', 'L1d misses PKI', 'Cache misses PKI',
           'dTLB load misses PKI', 'Cycles (10¹²)', 'Instructions (10¹²)', 'GHz, median',
           'GHz, highest'], body)

    print('## 6. Packed against spread\n')
    print('The same count on whole CCDs (packed) and on an equal share of every CCD (spread), '
          'both in the whole-box session.\n')
    body = []
    for r in rows:
        for w in (8, 32):
            a, b = T.get((r, 'whole-box', 'sig', w)), T.get((r, 'whole-box', 'spread', w))
            if not (a and b):
                continue
            ki_a, ki_b = a.perf['instructions'] / 1e3, b.perf['instructions'] / 1e3
            body.append([f'{r}, {w}', fmt(a.call) + a.mark, fmt(b.call) + b.mark,
                         fmt(b.call / a.call, 2), fmt(a.parts['phase A']),
                         fmt(b.parts['phase A']), fmt(a.perf['cache-misses'] / ki_a, 2),
                         fmt(b.perf['cache-misses'] / ki_b, 2)])
    table(['Cell', 'Packed (s)', 'Spread (s)', 'Spread ÷ packed', 'Phase A packed (s)',
           'Phase A spread (s)', 'Cache misses PKI packed', 'spread'], body)

    print('## 7. Memory against the count\n')
    print('Peak resident size of the call in GiB, and the growth from the lowest count read '
          'as a share of the peak at 64 workers.\n')
    body = []
    for r in rows:
        have = [c for c in cols if (r,) + c in T and T[(r,) + c].rss]
        if not have:
            continue
        base = T[(r,) + have[0]].rss
        top = T.get((r, 'whole-box', 'sig', 64))
        body.append([r] + [fmt(T[(r,) + c].rss / GIB, 2) if c in have else '–' for c in cols]
                    + [f'{(top.rss - base) / top.rss:.0%}' if top and top.rss else '–'])
    table(['Row'] + head + ['Growth ÷ peak at 64'], body)

    print('## 8. The dispatcher\'s route\n')
    print('Seconds, under the dispatcher (`--engine adaptive`).\n')

    def clock(cell, name, source=None):
        m = med((r if source is None else r.get(source) or {}).get(name)
                for r in cell.replies)
        return m / 1e9 if m is not None else None

    def lead(k):
        cell = T[k]
        return [f'{k[0]}, {k[3]}' + (' (wb)' if k[1] == 'whole-box' else ''),
                str(cell.replies[0].get('route')).split('(')[0], fmt(cell.call, 2) + cell.mark,
                fmt(cell.cpu / (cell.call * k[3]), 2) if cell.cpu else '–']

    print('**The point task (`T-PT1`).** The sequence and certificate columns are parts of '
          'conversion.\n')
    table(['Cell', 'Route', 'Call', 'Occupancy', 'Basis', 'Conversion', 'FGLM: sequence',
           'FGLM: certificate', 'Search', 'Peak RSS (GiB)'],
          [lead(k) + [fmt(clock(T[k], 'grevlex_ns'), 2), fmt(clock(T[k], 'fglm_ns'), 2),
                      fmt(clock(T[k], 'scalar_sequence_ns', 'fglm'), 2),
                      fmt(clock(T[k], 'scalar_certificate_ns', 'fglm'), 2),
                      fmt(clock(T[k], 'search_ns'), 2),
                      fmt(T[k].rss / GIB if T[k].rss else None, 2)]
           for k in sorted(k for k in T if k[2] == 'point')])
    print('**The Gröbner-basis row the signature route does not finish.** The dispatcher '
          'starts on the signature route, which stops on the live-byte limit, and finishes '
          'on F4. The abandoned attempt is the call less F4\'s own total.\n')
    table(['Cell', 'Route', 'Call', 'Occupancy', 'Abandoned attempt', 'F4', 'F4: symbolic',
           'F4: construction', 'F4: forward', 'F4: backward', 'F4: interreduction',
           'Peak RSS (GiB)'],
          [lead(k) + [fmt(T[k].call - clock(T[k], 'total_ns', 'stages'), 2)]
           + [fmt(clock(T[k], f'{name}_ns', 'stages'), 2)
              for name in ('total', 'symbolic', 'construction', 'forward', 'backward',
                           'interreduction')]
           + [fmt(T[k].rss / GIB if T[k].rss else None, 2)]
           for k in sorted(k for k in T if k[2] == 'adaptive')])


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    e = sub.add_parser('extract')
    e.add_argument('job_dirs', nargs='+')
    e.add_argument('--out', required=True)
    t = sub.add_parser('tables')
    t.add_argument('records')
    a = p.parse_args()
    if a.command == 'extract':
        extract(a)
    else:
        tables(a.records)


if __name__ == '__main__':
    main()
