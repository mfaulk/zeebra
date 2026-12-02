#!/usr/bin/env python3
"""The two Z0 tables `m37_scoreboard.py` does not render (#1424): memory against grobx's peak at the
call's return, and the partial msolve read. Usage: python3 research/1424-m37-z0/tables.py"""
import collections
import gzip
import json
import statistics
from pathlib import Path

HERE = Path(__file__).parent
MIB = 2 ** 20
GATE = 1.5


def records(*names):
    for name in names:
        with gzip.open(HERE / f'{name}.jsonl.gz', 'rt') as handle:
            yield from map(json.loads, handle)


def memory():
    """Zeebra's library peak and grobx's two peaks per memory row, medians in bytes."""
    library, process = collections.defaultdict(list), collections.defaultdict(list)
    for r in records('r-5', 'r-3'):
        if r['status'] != 'complete' or r['workers'] != 1:
            continue
        if r['arm'] == 'zeebra-exact':
            library[r['id']].append(r['call_peak_rss_bytes'])
        elif r['arm'] == 'grobx':
            process[r['id']].append(r['solver_peak_rss_bytes'])
    call = collections.defaultdict(list)
    for line in (HERE / 'grobx-call-peak.jsonl').read_text().splitlines():
        r = json.loads(line)
        call[r['id']].append(r['call_peak_rss_bytes'])
    med = statistics.median
    return {rid: dict(library=med(library[rid]), process=med(process[rid]), call=med(values))
            for rid, values in call.items()}


def render_memory():
    lines = ['| Row | Zeebra library | grobx at return | M | grobx process (journal) | library ÷ process | '
             f'Library peak at M = {GATE} |', '|---|--:|--:|--:|--:|--:|--:|']
    for rid, m in sorted(memory().items()):
        lines.append(f'| `{rid}` | {m["library"] / MIB:.0f} | {m["call"] / MIB:.0f} | {m["library"] / m["call"]:.2f} '
                     f'| {m["process"] / MIB:.0f} | {m["library"] / m["process"]:.2f} | {GATE * m["call"] / MIB:.0f} |')
    return '\n'.join(lines)


def render_msolve():
    zeebra = collections.defaultdict(list)
    for r in records('r-5', 'r-3'):
        if r['arm'] == 'zeebra-exact' and r['status'] == 'complete' and not r['contaminated']:
            zeebra[(r['id'], r['workers'])].append(r['call_ns'])
    cells = {}
    for r in records('comparands'):
        if r['status'] == 'complete' and not r['contaminated']:
            cells[(r['id'], r['arm'], r['workers'])] = r['call_ns']
    arms = ('msolve-exact', 'msolve-prob-42', 'msolve-prob-44')
    lines = ['| Row | Workers | Zeebra exact (s) | ' + ' | '.join(f'`{a}` (s)' for a in arms) + ' | '
             + ' | '.join(f'R, {a.removeprefix("msolve-")}' for a in arms) + ' |', '|---|--:|--:|' + '--:|' * 6]
    for rid, workers in sorted({(k[0], k[2]) for k in cells}):
        z = statistics.median(zeebra[(rid, workers)]) / 1e9
        times = [cells.get((rid, arm, workers)) for arm in arms]
        lines.append(f'| `{rid}` | {workers} | {z:.2f} | '
                     + ' | '.join('—' if t is None else f'{t / 1e9:.2f}' for t in times) + ' | '
                     + ' | '.join('—' if t is None else f'{z / (t / 1e9):.2f}' for t in times) + ' |')
    return '\n'.join(lines)


if __name__ == '__main__':
    print('## Memory\n\nMedians, MiB.\n\n' + render_memory() + '\n\n## msolve (one attempt per cell)\n\n'
          + render_msolve())
