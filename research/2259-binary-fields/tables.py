#!/usr/bin/env python3
"""The tables of #2259's laptop read: Gröbner bases over GF(2) and GF(256) against msolve 0.12.0.

    tables.py tables records.jsonl.gz          the tables in tables.md
    tables.py pack RAW.jsonl ROUTES.jsonl --out records.jsonl.gz
    tables.py --self-test

Exit 0: tables printed. Exit 1: two completed attempts on one row returned different bases. Exit
2: the records could not be read.

A cell is (field, row, arm, workers). Its time is the median over its completed attempts that
were not read with `--stages`. Zeebra's clock is `call_ns`, the engine call inside the process.
msolve has two: its F4's `overall(elapsed)`, which has a resolution of 10 ms and leaves out
reading the input and writing the basis, and the wall of its process. A ratio is Zeebra's best
arm over msolve's best arm at the same worker count, on each msolve clock.

The issue's rule is read at one worker: a row counts when Zeebra's best arm is more than 3 times
msolve's best arm and elimination is over half of that Zeebra arm's call in its `--stages` read.
It needs two rows. The process-wall ratio decides; the engine-clock ratio is shown beside it.
"""
import argparse
import collections
import gzip
import json
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
ZEEBRA = ('adaptive', 'f4', 'sig')
MSOLVE = ('msolve', 'msolve-f4', 'msolve-boolean')
FIELDS = {'gf2': 'GF(2)', 'gf256': 'GF(256)', 'gf16': 'GF(16)',
          'gf2in256': 'GF(256), coefficients in GF(2)'}
RULE_RATIO = 3.0
RULE_SHARE = 0.5


def load(path):
    path = pathlib.Path(path)
    opener = gzip.open if path.suffix == '.gz' else open
    with opener(path, 'rt', encoding='utf-8') as stream:
        return [json.loads(line) for line in stream if line.strip()]


def timed(records):
    """Completed attempts that are timings, by cell."""
    cells = collections.defaultdict(list)
    for r in records:
        if r.get('kind') == 'attempt' and r['outcome'] == 'completed' and not r['stages']:
            cells[(r['field'], r['row'], r['arm'], r['workers'])].append(r)
    return cells


def seconds(record, clock):
    """One attempt's time on `clock`: `call`, `engine` or `wall`."""
    line = record['line']
    if record['arm'] in ZEEBRA:
        return line['call_ns'] / 1e9
    return line['f4_overall_ns' if clock == 'engine' else 'process_wall_ns'] / 1e9


def median(cells, key, clock):
    attempts = cells.get(key, [])
    if not attempts:
        return None
    return statistics.median(seconds(r, clock) for r in attempts)


def best(cells, field, row, workers, arms, clock):
    """(seconds, arm) of the fastest of `arms` in a cell, or None."""
    found = [(median(cells, (field, row, arm, workers), clock), arm) for arm in arms]
    found = [(value, arm) for value, arm in found if value is not None]
    return min(found) if found else None


def outcome(records, key):
    """How a cell with no timing ended: the outcomes of its first-repetition attempts."""
    ends = [r for r in records
            if r.get('kind') == 'attempt' and not r['stages']
            and (r['field'], r['row'], r['arm'], r['workers']) == key]
    if not ends:
        return ''
    words = sorted({r['outcome'] for r in ends})
    return 'not finished: ' + ', '.join(words)


def disagreements(records):
    """Rows on which completed attempts returned more than one basis digest."""
    digests = collections.defaultdict(set)
    for r in records:
        if r.get('kind') == 'attempt' and r['outcome'] == 'completed':
            digests[(r['field'], r['row'])].add(r['line']['basis_sha256'])
    return {key: found for key, found in digests.items() if len(found) > 1}


def share(records, field, row, arm, workers):
    """Elimination's share of a Zeebra arm's call in its `--stages` read, or None."""
    for r in records:
        if (r.get('kind') == 'attempt' and r['stages'] and r['outcome'] == 'completed'
                and (r['field'], r['row'], r['arm'], r['workers']) == (field, row, arm, workers)):
            line = r['line']
            if line.get('engine_total_ns') and line.get('elimination_ns'):
                return line['elimination_ns'] / line['engine_total_ns']
    return None


def rule(records):
    """The rows that count toward the build rule at one worker, and every row's reading."""
    cells = timed(records)
    rows = sorted({(f, row) for f, row, _, w in cells if w == 1})
    readings = []
    for field, row in rows:
        ours = best(cells, field, row, 1, ZEEBRA, 'call')
        wall = best(cells, field, row, 1, MSOLVE, 'wall')
        engine = best(cells, field, row, 1, MSOLVE, 'engine')
        if not ours or not wall:
            continue
        eliminated = share(records, field, row, ours[1], 1)
        readings.append({
            'field': field, 'row': row, 'arm': ours[1], 'msolve_arm': wall[1],
            'wall_ratio': ours[0] / wall[0],
            'engine_ratio': ours[0] / engine[0] if engine and engine[0] else None,
            'share': eliminated,
            'counts': ours[0] / wall[0] > RULE_RATIO
            and eliminated is not None and eliminated > RULE_SHARE,
        })
    return readings


def fmt(value):
    if value is None:
        return ''
    if value >= 100:
        return f'{value:.0f}'
    if value >= 10:
        return f'{value:.1f}'
    return f'{value:.2f}' if value >= 0.1 else f'{value:.3f}'


def gib(value):
    return '' if not value else f'{value / (1 << 30):.2f}'


def order(records):
    """(field, row) in the order the cells were run."""
    seen = []
    for r in records:
        if r.get('kind') == 'attempt' and (r['field'], r['row']) not in seen:
            seen.append((r['field'], r['row']))
    return seen


def first(records, field, row, arm, workers, stages=False):
    for r in records:
        if (r.get('kind') == 'attempt' and r['outcome'] == 'completed' and r['stages'] == stages
                and (r['field'], r['row'], r['arm'], r['workers']) == (field, row, arm, workers)):
            return r
    return None


def tables(records):
    out = []
    cells = timed(records)
    rows = order(records)
    sessions = [r for r in records if r.get('kind') == 'session']
    attempts = [r for r in records if r.get('kind') == 'attempt' and 'load1_start' in r]
    out.append('# #2259 tables')
    out.append('')
    out.append('Generated by `tables.py tables records.jsonl.gz`. Every time is a **development '
               'figure**: an unpinned laptop that other sessions were using.')
    out.append('')
    for s in sessions:
        out.append(f"- Session at `{s['commit'][:12]}`{' (dirty tree)' if s['dirty'] else ''}: "
                   f"{s['cpu']}, {s['logical_cpus']} logical CPUs, {s['memory_bytes'] >> 30} GiB, "
                   f"{s['system']} {s['machine']}, {s['rustc']}, msolve {s['msolve_version']} at "
                   f"`{s['msolve']}`. Wall {s['wall_s']} s, memory {s['rss_gib']} GiB.")
    if attempts:
        loads = sorted(r['load1_start'] for r in attempts)
        out.append(f'- {len(attempts)} attempts. One-minute load at an attempt\'s start: '
                   f'{loads[0]:.1f} to {loads[-1]:.1f}, median {statistics.median(loads):.1f}.')
    out.append('')

    out.append('## 1. Agreement')
    out.append('')
    out.append('The digest is SHA-256 over the reduced basis as a sorted set of polynomials, each '
               'a sorted list of (exponents, coefficient). It is computed the same way from '
               'Zeebra\'s polynomials and from the basis text the msolve adapter returns.')
    out.append('')
    out.append('| Field | Row | Basis | Completed attempts | Zeebra arms | msolve arms | Digests |')
    out.append('|---|---|--:|--:|---|---|---|')
    wrong = disagreements(records)
    for field, row in rows:
        done = [r for r in records if r.get('kind') == 'attempt' and r['outcome'] == 'completed'
                and (r['field'], r['row']) == (field, row)]
        if not done:
            continue
        arms = sorted({r['arm'] for r in done})
        digests = sorted({r['line']['basis_sha256'][:12] for r in done})
        verdict = 'DISAGREE ' + ', '.join(digests) if (field, row) in wrong else f'one, `{digests[0]}`'
        out.append(f"| {FIELDS[field]} | `{row}` | {done[0]['line']['basis']} | {len(done)} | "
                   f"{', '.join(a for a in arms if a in ZEEBRA)} | "
                   f"{', '.join(a for a in arms if a in MSOLVE)} | {verdict} |")
    out.append('')

    out.append('## 2. Times')
    out.append('')
    out.append('Seconds, the median over a cell\'s timed attempts, with the number of attempts in '
               'parentheses. Zeebra: the engine call. msolve: its F4\'s `overall(elapsed)` / the '
               'wall of its process.')
    out.append('')
    arms_seen = [a for a in ZEEBRA + MSOLVE
                 if any(key[2] == a for key in cells) or
                 any(r.get('arm') == a for r in records)]
    out.append('| Field | Row | Workers | ' + ' | '.join(arms_seen) + ' |')
    out.append('|---|---|--:|' + '--:|' * len(arms_seen))
    for field, row in rows:
        for workers in sorted({r['workers'] for r in records if r.get('kind') == 'attempt'}):
            texts = []
            for arm in arms_seen:
                key = (field, row, arm, workers)
                if key in cells:
                    n = len(cells[key])
                    if arm in ZEEBRA:
                        texts.append(f"{fmt(median(cells, key, 'call'))} ({n})")
                    else:
                        texts.append(f"{fmt(median(cells, key, 'engine'))} / "
                                     f"{fmt(median(cells, key, 'wall'))} ({n})")
                else:
                    texts.append(outcome(records, key))
            if any(texts):
                out.append(f'| {FIELDS[field]} | `{row}` | {workers} | ' + ' | '.join(texts) + ' |')
    out.append('')

    out.append('## 3. Ratios')
    out.append('')
    out.append('Zeebra\'s fastest arm over msolve\'s fastest arm. Above 1, Zeebra is slower.')
    out.append('')
    out.append('| Field | Row | Workers | Zeebra arm | s | msolve arm | wall s | Ratio, msolve wall | '
               'Ratio, msolve F4 clock |')
    out.append('|---|---|--:|---|--:|---|--:|--:|--:|')
    for field, row in rows:
        for workers in sorted({key[3] for key in cells}):
            ours = best(cells, field, row, workers, ZEEBRA, 'call')
            wall = best(cells, field, row, workers, MSOLVE, 'wall')
            engine = best(cells, field, row, workers, MSOLVE, 'engine')
            if not ours or not wall:
                continue
            engine_ratio = fmt(ours[0] / engine[0]) if engine and engine[0] else ''
            out.append(f'| {FIELDS[field]} | `{row}` | {workers} | {ours[1]} | {fmt(ours[0])} | '
                       f'{wall[1]} | {fmt(wall[0])} | {fmt(ours[0] / wall[0])} | {engine_ratio} |')
    out.append('')

    out.append('## 4. Counts')
    out.append('')
    out.append('One worker, from each arm\'s first completed attempt. Zeebra\'s conventional F4 '
               'counts row operations, which over GF(2) are the packed kernel\'s row XORs; its '
               'signature engine counts coefficient products. msolve reports the rows it reduced '
               'and each round\'s matrix.')
    out.append('')
    out.append('| Field | Row | Arm | Batches or rounds | Largest matrix | Rows reduced | '
               'Zero rows | Row operations | Products | Packed batches | Packed XOR words |')
    out.append('|---|---|---|--:|--:|--:|--:|--:|--:|--:|--:|')
    for field, row in rows:
        for arm in ZEEBRA + MSOLVE:
            r = first(records, field, row, arm, 1)
            if not r:
                continue
            line = r['line']
            matrix = f"{line['max_matrix_rows']} x {line['max_matrix_columns']}"
            if arm in MSOLVE:
                cols = [len(line['rounds']), matrix, line['rows_reduced'],
                        line['zero_reductions'], '', '', '', '']
            elif arm == 'sig' or line.get('route') == 'Signature':
                cols = [line['batches'], matrix, line.get('targets', ''), line['zero_rows'], '',
                        line.get('products', ''), '', '']
            else:
                cols = [line['batches'], matrix, line['pairs_reduced'], line['zero_rows'],
                        line['row_operations'], line['backward_products'],
                        line['packed_batches'], line['packed_xor_words']]
            out.append(f'| {FIELDS[field]} | `{row}` | {arm} | ' + ' | '.join(map(str, cols)) + ' |')
    out.append('')

    out.append('## 5. Where the call goes')
    out.append('')
    out.append('Zeebra: one `--stages` read per arm, shares of the engine\'s total. msolve: its '
               'own `TIMINGS` lines over its F4\'s `overall(elapsed)`, from the first timed '
               'attempt; below a few tenths of a second the 10 ms resolution decides them. '
               '"Of other: pairs" is conventional F4\'s clock for setup, selection, criteria, '
               'pair update and basis insert.')
    out.append('')
    out.append('| Field | Row | Workers | Arm | Total s | Symbolic | Elimination | Other | Of other: pairs |')
    out.append('|---|---|--:|---|--:|--:|--:|--:|--:|')
    for field, row in rows:
        for workers in sorted({key[3] for key in cells}):
            for arm in ZEEBRA + MSOLVE:
                pairs = None
                if arm in ZEEBRA:
                    r = first(records, field, row, arm, workers, stages=True)
                    if not r or not r['line'].get('engine_total_ns'):
                        continue
                    line = r['line']
                    total = line['engine_total_ns']
                    symbolic, eliminated = line['symbolic_ns'], line['elimination_ns']
                    if not eliminated:
                        continue
                    # Conventional F4's clock outside its stages (#1935). On the signature
                    # route the same field is the signature engine's own split, already counted.
                    if arm != 'sig' and line.get('route') != 'Signature':
                        pairs = line.get('signature_remainder_ns')
                else:
                    r = first(records, field, row, arm, workers)
                    if not r or not r['line'].get('f4_overall_ns'):
                        continue
                    line = r['line']
                    total = line['f4_overall_ns']
                    symbolic, eliminated = line['f4_symbolic_ns'], line['f4_linear_algebra_ns']
                pct = lambda part: f'{100 * part / total:.0f}%'
                out.append(f'| {FIELDS[field]} | `{row}` | {workers} | {arm} | {fmt(total / 1e9)} | '
                           f'{pct(symbolic)} | {pct(eliminated)} | '
                           f'{pct(max(total - symbolic - eliminated, 0))} | '
                           f'{pct(pairs) if pairs else ""} |')
    out.append('')

    out.append('## 6. Peak resident memory')
    out.append('')
    out.append('GiB, the largest over a cell\'s completed attempts. Zeebra: the driver process, '
               'which also holds the generated system and the digest. msolve: the msolve process, '
               'from `getrusage` on the driver\'s children.')
    out.append('')
    out.append('| Field | Row | Workers | ' + ' | '.join(arms_seen) + ' |')
    out.append('|---|---|--:|' + '--:|' * len(arms_seen))
    for field, row in rows:
        for workers in sorted({key[3] for key in cells}):
            texts = []
            for arm in arms_seen:
                attempts = cells.get((field, row, arm, workers), [])
                texts.append(gib(max((r['line']['peak_rss_bytes'] for r in attempts), default=0)))
            if any(texts):
                out.append(f'| {FIELDS[field]} | `{row}` | {workers} | ' + ' | '.join(texts) + ' |')
    out.append('')

    out.append('## 7. The rule')
    out.append('')
    out.append(f'At one worker: Zeebra\'s best arm more than {RULE_RATIO:.0f} times msolve\'s best '
               f'arm, and elimination over {100 * RULE_SHARE:.0f}% of that arm\'s call, on two rows.')
    out.append('')
    out.append('| Field | Row | Zeebra arm | msolve arm | Ratio, msolve wall | Ratio, msolve F4 clock '
               '| Elimination share | Counts |')
    out.append('|---|---|---|---|--:|--:|--:|---|')
    readings = rule(records)
    for x in readings:
        eliminated = '' if x['share'] is None else f"{100 * x['share']:.0f}%"
        out.append(f"| {FIELDS[x['field']]} | `{x['row']}` | {x['arm']} | {x['msolve_arm']} | "
                   f"{fmt(x['wall_ratio'])} | {fmt(x['engine_ratio'])} | {eliminated} | "
                   f"{'yes' if x['counts'] else 'no'} |")
    counted = sum(x['counts'] for x in readings)
    out.append('')
    out.append(f'Rows that count: {counted}. The rule {"fires" if counted >= 2 else "does not fire"}.')
    out.append('')

    routes = [r for r in records if r.get('kind') == 'route']
    if routes:
        out.append('## 8. Which route reaches which kernel')
        out.append('')
        out.append('`rows.rs --routes`: eight dense quadratics in eight variables (fourteen with '
                   'field equations in the last line), through each route. Within a line\'s '
                   'element type every run returned one basis. Packed: batches the bit-packed '
                   'GF(2) kernel eliminated / batches it declined. Lane: signature batches on the '
                   'small-prime word lane. Team: batches conventional F4 gave to the worker '
                   'kernel.')
        out.append('')
        out.append('| Element | Engine | Workers | Route taken | Batches | Packed | Lane | Team | ms |')
        out.append('|---|---|--:|---|--:|--:|--:|--:|--:|')
        for r in routes:
            packed = ('' if 'packed_batches' not in r
                      else f"{r['packed_batches']} / {r['packed_declined']}")
            route = r.get('route') or 'conventional F4'
            out.append(f"| {r['element']} | {r['engine']} | {r['workers']} | {route} | "
                       f"{r['batches']} | {packed} | {r.get('lane_batches', '')} | "
                       f"{r.get('parallel_batches', '')} | {r['call_ns'] / 1e6:.0f} |")
        out.append('')
    return '\n'.join(out), bool(wrong)


def pack(raw, routes, out):
    records = load(raw)
    for line in load(routes) if routes else []:
        records.append({'kind': 'route', **line})
    for r in records:
        r.pop('stderr_tail', None)
    home = str(pathlib.Path.home())
    if home in json.dumps(records):
        raise ValueError('a record names the home directory; write $HOME in its place')
    with gzip.GzipFile(out, 'wb', mtime=0) as stream:
        for r in records:
            stream.write((json.dumps(r, sort_keys=True) + '\n').encode())


def self_test():
    def attempt(field, row, arm, workers, value, digest='d' * 64, stages=False, **line):
        base = {'basis': 3, 'basis_sha256': digest, 'peak_rss_bytes': 1 << 30,
                'max_matrix_rows': 2, 'max_matrix_columns': 3}
        if arm in ZEEBRA:
            base.update(call_ns=int(value * 1e9), batches=1, zero_rows=0, pairs_reduced=1,
                        row_operations=1, backward_products=1, packed_batches=1,
                        packed_xor_words=1, route='')
        else:
            base.update(f4_overall_ns=int(value * 0.5e9), process_wall_ns=int(value * 1e9),
                        f4_symbolic_ns=1, f4_linear_algebra_ns=1, rounds=[[1] * 7],
                        rows_reduced=1, zero_reductions=0)
        base.update(line)
        return {'kind': 'attempt', 'field': field, 'row': row, 'arm': arm, 'workers': workers,
                'repetition': 0, 'stages': stages, 'outcome': 'completed', 'load1_start': 2.0,
                'line': base}

    staged = dict(engine_total_ns=100, elimination_ns=60, symbolic_ns=30)
    records = [
        # Row a: 8x behind on the wall, 60% elimination: counts.
        attempt('gf2', 'a', 'f4', 1, 8.0), attempt('gf2', 'a', 'f4', 1, 9.0),
        attempt('gf2', 'a', 'f4', 1, 7.0), attempt('gf2', 'a', 'sig', 1, 20.0),
        attempt('gf2', 'a', 'msolve', 1, 1.0), attempt('gf2', 'a', 'msolve-f4', 1, 2.0),
        attempt('gf2', 'a', 'f4', 1, 99.0, stages=True, **staged),
        # Row b: 8x behind, elimination 40%: does not count.
        attempt('gf2', 'b', 'sig', 1, 8.0), attempt('gf2', 'b', 'msolve', 1, 1.0),
        attempt('gf2', 'b', 'sig', 1, 8.0, stages=True,
                engine_total_ns=100, elimination_ns=40, symbolic_ns=30),
        # Row c: 2x behind: does not count.
        attempt('gf256', 'c', 'sig', 1, 2.0), attempt('gf256', 'c', 'msolve', 1, 1.0),
        attempt('gf256', 'c', 'sig', 1, 2.0, stages=True, **staged),
        # Eight workers never count.
        attempt('gf256', 'c', 'sig', 8, 9.0), attempt('gf256', 'c', 'msolve', 8, 1.0),
        {'kind': 'attempt', 'field': 'gf256', 'row': 'c', 'arm': 'f4', 'workers': 1,
         'repetition': 0, 'stages': False, 'outcome': 'wall', 'load1_start': 3.0, 'line': None},
    ]
    cells = timed(records)
    assert median(cells, ('gf2', 'a', 'f4', 1), 'call') == 8.0, 'the staged read is not a timing'
    assert best(cells, 'gf2', 'a', 1, ZEEBRA, 'call') == (8.0, 'f4')
    assert best(cells, 'gf2', 'a', 1, MSOLVE, 'wall') == (1.0, 'msolve')
    assert best(cells, 'gf2', 'a', 1, MSOLVE, 'engine') == (0.5, 'msolve')
    assert outcome(records, ('gf256', 'c', 'f4', 1)) == 'not finished: wall'
    readings = {x['row']: x for x in rule(records)}
    assert readings['a']['counts'] and readings['a']['wall_ratio'] == 8.0
    assert readings['a']['engine_ratio'] == 16.0 and readings['a']['share'] == 0.6
    assert not readings['b']['counts'] and not readings['c']['counts']
    text, wrong = tables(records)
    assert not wrong and 'Rows that count: 1. The rule does not fire.' in text
    assert 'not finished: wall' in text
    second = attempt('gf2', 'b', 'f4', 1, 8.0, **staged)
    second['stages'] = True
    extra = records + [attempt('gf2', 'b', 'f4', 1, 7.0), second]
    assert sum(x['counts'] for x in rule(extra)) == 2
    assert 'The rule fires.' in tables(extra)[0]
    assert not disagreements(records)
    clash = records + [attempt('gf2', 'a', 'msolve', 8, 1.0, digest='e' * 64)]
    assert list(disagreements(clash)) == [('gf2', 'a')]
    assert tables(clash)[1] and 'DISAGREE' in tables(clash)[0]
    assert fmt(123.4) == '123' and fmt(12.34) == '12.3' and fmt(1.234) == '1.23'
    assert fmt(0.0123) == '0.012' and fmt(None) == ''
    print('tables.py: self-test passed')


def main():
    if sys.argv[1:] == ['--self-test']:
        self_test()
        return 0
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    commands = parser.add_subparsers(dest='command', required=True)
    table = commands.add_parser('tables')
    table.add_argument('records')
    packer = commands.add_parser('pack')
    packer.add_argument('raw')
    packer.add_argument('routes', nargs='?')
    packer.add_argument('--out', required=True)
    args = parser.parse_args()
    try:
        if args.command == 'pack':
            pack(args.raw, args.routes, args.out)
            return 0
        records = load(args.records)
    except (OSError, ValueError) as error:
        print(f'tables.py: {error}', file=sys.stderr)
        return 2
    text, wrong = tables(records)
    print(text)
    return 1 if wrong else 0


if __name__ == '__main__':
    sys.exit(main())
