#!/usr/bin/env python3
"""#1654: the band census of the parallel cascade on M40's kernel rows at 2^31 - 1.

    census.py run   --catalog CATALOG --matrix M34_MATRIX --out RECORDS [--rows a,b]
    census.py table RECORDS > tables.md

`run` takes each row with `m34_matrix --engine sig --stages`, built with
`--features research-cascade-census,research-abandon-census`, one fresh process an attempt and
one process at a time:

- `serial`: one worker, no census. The basis digest and the one-worker products.
- at 4 and at 8 workers:
  - `plain`: no census. The digest and counters the counted attempts are held to.
  - `one`: `--cascade-census 1`, five runs. The cascade as shipped: a worker claims one target
    when it comes free. Which worker gets which target is scheduling, so the worker bands differ
    from run to run and `table` prints their least and greatest.
  - `four`: `--cascade-census 4`, two runs. A claim takes four adjacent targets.

`table` refuses the records unless what the note leans on holds; see `check`. It then applies P's
go rule (`docs/MILESTONE-SERIAL-STAGES.md` §6).

Only counts are kept: `run` drops every time and memory figure a reply carries.
"""
import argparse
import gzip
import json
import re
import subprocess
import sys

ROWS = (('eco-13', 'Eco-13'), ('katsura-13', 'Katsura-13'),
        ('gen-chandrasekhar-h-13', 'Chandrasekhar-H 13'), ('mq-full-12-s0', 'dense MQ-12'))
RULE_ROWS = ('eco-13', 'katsura-13', 'gen-chandrasekhar-h-13')
RULE_WORKERS = 8
FIELD = 'm31'
WORKERS = (4, 8)
RUNS = {'plain': 1, 'one': 5, 'four': 2}
WIDTH = {'one': 1, 'four': 4}
WALL_S = 3600
BAR = 0.50
TIMED = re.compile(r'(_ns|_ticks|ticks|rss_bytes|live_bytes|_bytes|khz\w*)$')
# Counters that depend on the schedule by construction: how often a worker waited.
SCHEDULED = re.compile(r'wait')
KINDS = ('kept', 'abandoned')
PASSES = ('block_pass', 'finish')
ARMS = ('sparse', 'dense', 'field')
LANES = (1, 2, 3, 4)
BOTH = ('block', 'target')


def scrub(reply):
    def clean(x):
        if isinstance(x, dict):
            return {k: clean(v) for k, v in x.items() if not TIMED.search(k)}
        if isinstance(x, list):
            return [clean(v) for v in x]
        return x
    reply = clean(reply)
    abandoned = reply.pop('abandoned_batches', None)
    if abandoned is not None:
        reply['abandoned_cascade_products'] = sum(b['cascade_products'] for b in abandoned)
    for key in ('build_metadata', 'split_batches', 'symbolic_split'):
        reply.pop(key, None)
    return reply


def attempt(argv):
    argv = ['timeout', '--signal=INT', '--kill-after=60s', str(WALL_S + 120)] + argv
    done = subprocess.run(argv, capture_output=True, text=True)
    if done.returncode != 0:
        sys.exit(f'{" ".join(argv)}: exit {done.returncode}\n{done.stderr[-2000:]}')
    return json.loads(done.stdout.strip().splitlines()[-1])


def run(a):
    rows = [r for r in ROWS if not a.rows or r[0] in a.rows.split(',')]
    with gzip.open(a.out, 'at') as out:
        def take(rid, arm, workers, index, extra):
            argv = [a.matrix, '--catalog', a.catalog, '--id', f'{rid}@{FIELD}', '--workers',
                    str(workers), '--wall-s', str(WALL_S), '--engine', 'sig', '--stages'] + extra
            reply = scrub(attempt(argv))
            record = {'row': rid, 'arm': arm, 'workers': workers, 'run': index, 'reply': reply}
            out.write(json.dumps(record, sort_keys=True) + '\n')
            out.flush()
            print(rid, arm, workers, index, reply.get('status'), file=sys.stderr)

        for rid, _ in rows:
            take(rid, 'serial', 1, 0, [])
            for workers in WORKERS:
                for arm, runs in RUNS.items():
                    for index in range(runs):
                        extra = ['--cascade-census', str(WIDTH[arm])] if arm in WIDTH else []
                        take(rid, arm, workers, index, extra)


def load(path):
    by = {}
    for line in gzip.open(path, 'rt'):
        record = json.loads(line)
        assert record['reply']['status'] == 'complete', (record['row'], record['arm'])
        by.setdefault((record['row'], record['arm'], record['workers']), []).append(record['reply'])
    return by


def counters(reply):
    """The engine's counters that must not depend on the run."""
    return {k: v for k, v in reply['counters'].items()
            if not SCHEDULED.search(k) and not isinstance(v, (dict, list))}


def total(c, kinds, passes, sources, arm='sparse'):
    return sum(c[f'{kind}_{p}_{source}_{arm}_products']
               for kind in kinds for p in passes for source in sources)


def grouped(c, kinds, grouping, sources, lanes, what='products', passes=PASSES, arm='sparse'):
    return sum(c[f'{kind}_{p}_{grouping}_{source}_{arm}_{what}_{k}']
               for kind in kinds for p in passes for source in sources for k in lanes)


def cascade_products(c, kinds):
    return sum(total(c, kinds, PASSES, BOTH, arm) for arm in ARMS)


def check(by):
    """What the note leans on. Any failure refuses the records."""
    for rid, _ in ROWS:
        serial = by[(rid, 'serial', 1)][0]
        work = set()
        for workers in WORKERS:
            digests, fixed = set(), set()
            plain = by[(rid, 'plain', workers)][0]
            assert plain['basis_sha256'] == serial['basis_sha256'], rid
            for arm in WIDTH:
                runs = by[(rid, arm, workers)]
                where = (rid, arm, workers)
                assert len(runs) == RUNS[arm], where
                for reply in runs:
                    c = reply['cascade_census']
                    assert reply['basis_sha256'] == serial['basis_sha256'], where
                    assert counters(reply) == counters(plain), (where, 'counting moved a counter')
                    digests.add(c['rows_digest'])
                    work.add(c['work_digest'])
                    fixed.add(unbanded(c))
                    for kind in KINDS:
                        assert cascade_products(c, (kind,)) == c[f'{kind}_outcome_products'], where
                        for p in PASSES:
                            assert c[f'{kind}_{p}_rows'] == c[f'{kind}_targets'], where
                        assert total(c, (kind,), ('block_pass',), ('target',)) == 0, where
                    fallbacks = reply['counters']['claim_promotion_fallbacks']
                    assert c['abandoned_batches'] == fallbacks, where
                    assert c['kept_batches'] + c['abandoned_batches'] == reply['batches'], where
                    if 'abandoned_cascade_products' in reply:
                        assert reply['abandoned_cascade_products'] == \
                            c['abandoned_outcome_products'], where
                    for grouping in ('worker', 'adjacent'):
                        for source, names in (('block', ('block',)), ('target', ('outer', 'inner'))):
                            for of in ARMS:
                                assert grouped(c, KINDS, grouping, names, LANES, arm=of) == \
                                    total(c, KINDS, PASSES, (source,), of), where
                    if arm == 'four':
                        # A claim of four adjacent targets is an adjacent band.
                        for k, v in c.items():
                            if '_worker_' in k:
                                assert v == c[k.replace('_worker_', '_adjacent_')], (where, k)
            # At one worker count no target's work depends on the schedule or the claim width.
            assert len(digests) == 1, (rid, workers, 'a target did different work in two attempts')
            assert len(fixed) == 1, (rid, workers, 'a count outside the worker bands moved')
        # Between worker counts only the storage of a batch's rows may differ (the lane rule).
        assert len(work) == 1, (rid, 'the eliminations depend on the worker count')
        counted = {by[(rid, 'plain', w)][0]['counters']['coefficient_products'] for w in WORKERS}
        assert len(counted) == 1, (rid, 'the counted products depend on the worker count')


def unbanded(c):
    """Every count that no worker band enters, as one comparable value."""
    return json.dumps({k: v for k, v in c.items() if '_worker_' not in k}, sort_keys=True)


def worker_counts(by, rid):
    """`(label, workers)`: one line for both counts when nothing outside the worker bands differs."""
    cs = [by[(rid, 'one', w)][0]['cascade_census'] for w in WORKERS]
    if all(unbanded(c) == unbanded(cs[0]) for c in cs):
        return [(', '.join(str(w) for w in WORKERS), WORKERS[-1])]
    return [(str(w), w) for w in WORKERS]


def counted_lines(by):
    return [(rid, name, text, workers) for rid, name in ROWS
            for text, workers in worker_counts(by, rid)]


def pct(part, whole):
    return f'{100 * part / whole:.1f}%' if whole else 'n/a'


def span(values, fmt):
    low, high = fmt(min(values)), fmt(max(values))
    return low if low == high else f'{low}–{high}'


def share(v):
    return f'{100 * v:.1f}%'


def varying(runs):
    """Census and counter names whose value differs between two runs of one attempt."""
    names = set()
    for reply in runs[1:]:
        for source in ('cascade_census', 'counters'):
            for k, v in reply[source].items():
                if runs[0][source][k] != v:
                    names.add(f'{source}.{k}')
    return names


def lanes_row(runs, grouping, kinds=KINDS, passes=PASSES, sources=('block',), whole=None):
    """Reads, mean lanes a read, the share in reads of 1, 2, 3 and 4 lanes, and of 2 or more."""
    cs = [reply['cascade_census'] for reply in runs]
    whole = whole or (lambda c: total(c, kinds, PASSES, BOTH))
    reads = [grouped(c, kinds, grouping, sources, LANES, 'reads', passes) for c in cs]
    applications = [sum(k * grouped(c, kinds, grouping, sources, (k,), 'reads', passes)
                        for k in LANES) for c in cs]
    cells = [span(reads, lambda v: f'{v:,}'),
             span([x / r if r else 0 for x, r in zip(applications, reads)], lambda v: f'{v:.2f}')]
    for lanes in ((1,), (2,), (3,), (4,), (2, 3, 4)):
        cells.append(span([grouped(c, kinds, grouping, sources, lanes, passes=passes) / whole(c)
                           if whole(c) else 0 for c in cs], share))
    return cells


def bandings(by, rid):
    lines = [(str(w), 'worker', by[(rid, 'one', w)]) for w in WORKERS]
    return lines + [(text, 'adjacent', by[(rid, 'one', w)]) for text, w in worker_counts(by, rid)]


def table(a):
    by = load(a.records)
    check(by)
    label = dict(ROWS)
    out = ['# #1654: the band census of the parallel cascade', '',
           'Generated by `census.py table records.jsonl.gz`. Do not edit.', '',
           'Products are coefficient products at 2³¹ − 1. At one worker count every figure outside',
           'the *worker* bands is the same in every attempt of a row: with claims of one and of',
           'four, in every run. Between 4 and 8 workers the eliminations are the same and the arm',
           'a batch is on may differ, because the lane rule reads the worker count. `census.py`',
           'asserts all of it. A row with one line for "4, 8" workers is the same at both.', '']

    out += ['## 1. The run', '',
            '*Counted* is the engine\'s product counter. *Cascade* is what the parallel cascade',
            'made, on the batches the engine kept and on those it abandoned at a promotion and',
            'redid on one thread; the abandoned attempts are in no counter.',
            '*On the lane* counts the batches reduced in lane form, kept and abandoned.', '',
            '| Row | Workers | Batches | Kept | Abandoned | On the lane | Targets, kept '
            '| Targets, abandoned | Counted, 1 worker | Counted, cascade | Cascade, kept '
            '| Cascade, abandoned |',
            '|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|']
    for rid, name, text, workers in counted_lines(by):
        reply = by[(rid, 'one', workers)][0]
        c = reply['cascade_census']
        lane = c['kept_lane_batches'] + c['abandoned_lane_batches']
        out.append(f"| {name} | {text} | {reply['batches']} | {c['kept_batches']} "
                   f"| {c['abandoned_batches']} | {lane} "
                   f"| {c['kept_targets']:,} | {c['abandoned_targets']:,} "
                   f"| {by[(rid, 'serial', 1)][0]['counters']['coefficient_products']:,} "
                   f"| {reply['counters']['coefficient_products']:,} "
                   f"| {c['kept_outcome_products']:,} | {c['abandoned_outcome_products']:,} |")

    out += ['', '## 2. The cascade\'s products by pass, source and arm', '',
            '*Block pass* is phase A: every target against the reducer block alone. *Finish* is the',
            'cascade pass: reducers the signature rule now admits, and earlier targets\' final rows.',
            '*All* is every batch the cascade ran; *kept* leaves out the abandoned ones. A',
            'percentage beside a count is its share of the sparse arm.', '',
            '| Row | Workers | Batches | Cascade products | Sparse arm | Share '
            '| Block pass: reducers | Finish: reducers | Finish: earlier targets '
            '| Reducers, of the sparse arm |',
            '|---|--:|---|--:|--:|--:|--:|--:|--:|--:|']
    for rid, name, text, workers in counted_lines(by):
        c = by[(rid, 'one', workers)][0]['cascade_census']
        for scope, kinds in (('all', KINDS), ('kept', ('kept',))):
            every = cascade_products(c, kinds)
            sparse = total(c, kinds, PASSES, BOTH)
            a_block = total(c, kinds, ('block_pass',), ('block',))
            c_block = total(c, kinds, ('finish',), ('block',))
            c_target = total(c, kinds, ('finish',), ('target',))
            out.append(f'| {name} | {text} | {scope} | {every:,} | {sparse:,} '
                       f'| {pct(sparse, every)} '
                       f'| {a_block:,} ({pct(a_block, sparse)}) '
                       f'| {c_block:,} ({pct(c_block, sparse)}) '
                       f'| {c_target:,} ({pct(c_target, sparse)}) '
                       f'| {pct(a_block + c_block, sparse)} |')
    out += ['', 'The dense arm and the field rows, all batches:', '',
            '| Row | Workers | Dense arm: reducers | Dense arm: earlier targets '
            '| Field rows: reducers | Field rows: earlier targets |',
            '|---|--:|--:|--:|--:|--:|']
    for rid, name, text, workers in counted_lines(by):
        c = by[(rid, 'one', workers)][0]['cascade_census']
        cells = [total(c, KINDS, PASSES, (source,), arm)
                 for arm in ('dense', 'field') for source in BOTH]
        out.append(f'| {name} | {text} | ' + ' | '.join(f'{v:,}' for v in cells) + ' |')

    lanes_head = ['| Row | Workers | Bands | Reads | Mean lanes a read | 1 lane | 2 lanes | 3 lanes '
                  '| 4 lanes | **2 or more** |',
                  '|---|--:|---|--:|--:|--:|--:|--:|--:|--:|']
    out += ['', '## 3. Lanes a reducer read', '',
            'Sparse arm, reducer reads of both passes, all batches. A read is one reducer row in',
            'one band; its lanes are the band\'s rows that applied it. Every share is of the',
            'cascade\'s sparse-arm products at that worker count (§2, *all*). *Worker* bands are',
            'each worker\'s claims of a pass, four at a time in the order it made them, with claims',
            'of one target: a range is the least and greatest of five runs. *Adjacent* bands are',
            'targets 4i to 4i + 3 in signature order.', ''] + lanes_head
    for rid, name in ROWS:
        for workers, grouping, runs in bandings(by, rid):
            cells = lanes_row(runs, grouping)
            cells[-1] = f'**{cells[-1]}**'
            out.append(f'| {name} | {workers} | {grouping} | ' + ' | '.join(cells) + ' |')

    out += ['', '### 3a. By pass', '',
            'The share of each pass\'s own sparse-arm reducer products that reads of two or more',
            'lanes hold, all batches, and the mean lanes a read.', '',
            '| Row | Workers | Bands | Block pass: 2 or more | lanes a read '
            '| Finish, reducers: 2 or more | lanes a read |',
            '|---|--:|---|--:|--:|--:|--:|']
    for rid, name in ROWS:
        for workers, grouping, runs in bandings(by, rid):
            cells = []
            for p in PASSES:
                row = lanes_row(runs, grouping, passes=(p,),
                                whole=lambda c, p=p: total(c, KINDS, (p,), ('block',)))
                cells += [row[-1], row[1]]
            out.append(f'| {name} | {workers} | {grouping} | ' + ' | '.join(cells) + ' |')

    out += ['', '### 3b. Reads of an earlier target', '',
            'The finish also applies earlier targets\' final rows. A band shares such a read as it',
            'shares a reducer\'s when the earlier target is no row of the band (*outside*). When it',
            'is one of the band\'s own rows (*inside*) the band has to keep the relations among its',
            'rows, as the one-worker sweep does. Shares of the cascade\'s sparse-arm products, all',
            'batches, in reads of two or more lanes; the last column is every read of a row of the',
            'band, one lane included.', '',
            '| Row | Workers | Bands | Outside the band | Inside the band | Reducers and outside '
            '| Reducers, outside and inside | Inside the band, any lanes |',
            '|---|--:|---|--:|--:|--:|--:|--:|']
    for rid, name in ROWS:
        for workers, grouping, runs in bandings(by, rid):
            cells = [lanes_row(runs, grouping, sources=sources)[-1]
                     for sources in (('outer',), ('inner',), ('block', 'outer'),
                                     ('block', 'outer', 'inner'))]
            cells.append(span([grouped(r['cascade_census'], KINDS, grouping, ('inner',), LANES) /
                               total(r['cascade_census'], KINDS, PASSES, BOTH) for r in runs],
                              share))
            out.append(f'| {name} | {workers} | {grouping} | ' + ' | '.join(cells) + ' |')

    out += ['', '### 3c. Kept batches only', '',
            '§3 with the abandoned batches left out of both the reads and the whole.', '']
    out += lanes_head
    for rid, name in ROWS:
        for workers, grouping, runs in bandings(by, rid):
            cells = lanes_row(runs, grouping, kinds=('kept',))
            out.append(f'| {name} | {workers} | {grouping} | ' + ' | '.join(cells) + ' |')

    out += ['', '### 3d. What a worker band holds', '',
            'The ranks a worker\'s band of four claims spans, last less first plus one, in the mean',
            'over a run\'s bands: 4.0 when a full band is adjacent targets. Least and greatest of',
            'five runs, all batches.', '',
            '| Row | Workers | Block pass: rows a band | ranks a band spans | Finish: rows a band '
            '| ranks a band spans |',
            '|---|--:|--:|--:|--:|--:|']
    for rid, name in ROWS:
        for workers in WORKERS:
            cs = [reply['cascade_census'] for reply in by[(rid, 'one', workers)]]
            cells = []
            for p in PASSES:
                def mean(c, what, p=p):
                    bands = sum(c[f'{kind}_{p}_worker_bands'] for kind in KINDS)
                    return sum(c[f'{kind}_{p}_worker_{what}'] for kind in KINDS) / bands
                cells.append(span([mean(c, 'band_rows') for c in cs], lambda v: f'{v:.2f}'))
                cells.append(span([mean(c, 'span') for c in cs], lambda v: f'{v:.1f}'))
            out.append(f'| {name} | {workers} | ' + ' | '.join(cells) + ' |')

    out += ['', '## 4. Claiming four against claiming one', '',
            'The cascade run with a claim taking four adjacent targets, against the cascade as',
            'shipped. *Refusals* are nonzero cells at a reducer\'s column that the signature rule',
            'kept the reducer from, in both passes, all batches. The two wait counts are the',
            'engine\'s own and depend on the schedule: a target that waited for an earlier target to',
            'announce its lead, and one that waited for an earlier target\'s final row. Each is the',
            'least and greatest of the attempt\'s runs, five with claims of one and two with claims',
            'of four.', '',
            '| Row | Workers | Claim | Counted products | Cascade products, all batches '
            '| Sparse arm | Refusals | Abandoned batches | Basis | Every target\'s applications '
            '| Announcement waits | Final-row waits |',
            '|---|--:|--:|--:|--:|--:|--:|--:|---|---|--:|--:|']
    for rid, name in ROWS:
        for workers in WORKERS:
            base = by[(rid, 'one', workers)][0]
            for arm in WIDTH:
                reply = by[(rid, arm, workers)][0]
                c = reply['cascade_census']
                refused = sum(c[f'{kind}_{p}_refused'] for kind in KINDS for p in PASSES)
                rows = c['rows_digest'] == base['cascade_census']['rows_digest']
                basis = reply['basis_sha256'] == base['basis_sha256']
                out.append(f"| {name} | {workers} | {WIDTH[arm]} "
                           f"| {reply['counters']['coefficient_products']:,} "
                           f"| {cascade_products(c, KINDS):,} | {total(c, KINDS, PASSES, BOTH):,} "
                           f"| {refused:,} | {c['abandoned_batches']} "
                           f"| {'the same' if basis else 'DIFFERS'} "
                           f"| {'the same' if rows else 'DIFFER'} "
                           + ''.join(' | ' + span([r['counters'][k] for r in by[(rid, arm, workers)]],
                                                  lambda v: f'{v:,}')
                                     for k in ('claim_announcement_waits', 'claim_final_waits'))
                           + ' |')

    out += ['', '## 5. What depends on the run', '',
            'Names whose value differs between two runs of one attempt, over every row and worker',
            'count. `ARM` stands for an arm and `N` for a lane count; the prefix naming the batches',
            'and the pass is dropped.', '',
            '| Claim | Runs an attempt | Census counts that differ | Engine counters that differ |',
            '|--:|--:|---|---|']
    for arm in WIDTH:
        names = set()
        for rid, _ in ROWS:
            for workers in WORKERS:
                names |= varying(by[(rid, arm, workers)])
        census = {re.sub(r'^(kept|abandoned)_(block_pass|finish)_', '', n.split('.', 1)[1])
                  for n in names if n.startswith('cascade_census.')}
        assert all(n.startswith('worker_') for n in census), census
        census = sorted({re.sub(r'_(sparse|dense|field)_', '_ARM_', re.sub(r'_\d$', '_N', n))
                         for n in census})
        engine = sorted(n.split('.', 1)[1] for n in names if n.startswith('counters.'))
        out.append(f"| {WIDTH[arm]} | {RUNS[arm]} "
                   f"| {', '.join(f'`{n}`' for n in census) or 'none'} "
                   f"| {', '.join(f'`{n}`' for n in engine) or 'none'} |")

    out += ['', '## 6. P\'s go rule', '',
            '> On two of Eco-13, Katsura-13 and Chandrasekhar-H 13 at 8 workers, claims that two or',
            '> more lanes of a band share hold at least 50% of the cascade\'s sparse-arm products.',
            '',
            'Reducer reads of two or more lanes, both passes, over the cascade\'s sparse-arm',
            'products, at 8 workers. *All* counts every batch the cascade ran; *kept* leaves the',
            'abandoned ones out of both. A worker band\'s row passes on the greatest of its five',
            'runs. The last column is not the rule\'s: the same reads over every product the',
            'cascade made, the dense arm and field rows included, all batches.', '',
            '| Row | Bands | All batches | Passes | Kept batches | Passes | Of all cascade products |',
            '|---|---|--:|---|--:|---|--:|']
    verdicts = {}
    for grouping in ('adjacent', 'worker'):
        for rid in RULE_ROWS:
            cs = [reply['cascade_census'] for reply in by[(rid, 'one', RULE_WORKERS)]]
            cells = []
            for kinds in (KINDS, ('kept',)):
                shares = [grouped(c, kinds, grouping, ('block',), (2, 3, 4)) /
                          total(c, kinds, PASSES, BOTH) for c in cs]
                ok = max(shares) >= BAR
                verdicts.setdefault((grouping, kinds), []).append(ok)
                cells += [span(shares, share), '**yes**' if ok else '**no**']
            cells.append(span([grouped(c, KINDS, grouping, ('block',), (2, 3, 4)) /
                               cascade_products(c, KINDS) for c in cs], share))
            out.append(f'| {label[rid]} | {grouping} | ' + ' | '.join(cells) + ' |')
    out.append('')
    for grouping, what in (('adjacent', 'Four adjacent targets to a claim'),
                           ('worker', 'Each worker\'s claims, four at a time, as it makes them now')):
        for kinds, scope in ((KINDS, 'all batches'), (('kept',), 'kept batches')):
            passed = sum(verdicts[(grouping, kinds)])
            out.append(f"- {what}, {scope}: {passed} of 3 rule rows at or above 50%; the rule "
                       f"needs 2. **{'PASS' if passed >= 2 else 'FAIL'}**")
    print('\n'.join(out))


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = parser.add_subparsers(dest='command', required=True)
    r = sub.add_parser('run')
    r.add_argument('--catalog', required=True)
    r.add_argument('--matrix', required=True)
    r.add_argument('--out', required=True)
    r.add_argument('--rows')
    r.set_defaults(go=run)
    t = sub.add_parser('table')
    t.add_argument('records')
    t.set_defaults(go=table)
    a = parser.parse_args()
    a.go(a)


if __name__ == '__main__':
    main()
