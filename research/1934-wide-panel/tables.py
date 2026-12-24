#!/usr/bin/env python3
"""Records and tables of the wide-system panel (#1934).

    tables.py extract JOB_DIR... --out records.jsonl.gz    one line per attempt, from bench-job journals
    tables.py tables records.jsonl.gz                      the tables in tables.md
    tables.py --self-test

A record is one attempt: where it ran (`source`: a bench-job id, or `laptop` for `run.py`), its
cell (instance, arm, workers, repetition), its status, the in-process call (`clock_ns`: Zeebra's
`call_ns`, grobx's `solve_ns`), the `reduced-basis-v1` digest, the process's peak resident set
and the reply. A Zeebra record keeps the whole `m34_matrix` reply; a grobx record keeps its
identity and statistics and drops the echoed input.

A sample is a complete, unflagged attempt. A cell's figure is the median over its samples. A
ratio is the median of per-repetition ratios, with `tools/bench_stats.py`'s paired bootstrap
where the two arms share three repetitions or more; with fewer it is a bare ratio and carries no
interval. The rules the tables apply are `panel.py`'s constants, which are the issue's.

Digests come first: a row is `one digest` only when every complete attempt of every arm, both
engines, returned the same `reduced-basis-v1` digest, and it is compared with the digest an
earlier publication job recorded for the same row (`REFERENCES`).
"""
import argparse
import collections
import gzip
import json
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
sys.path.insert(0, str(HERE))
import bench_stats  # noqa: E402
import panel  # noqa: E402
from research_records import iter_jsonl  # noqa: E402

# Committed records of earlier publication jobs that ran these rows: (file, what to call it).
REFERENCES = ((ROOT / 'research/2274-f4-switches/records.jsonl.gz', '#2274'),
              (ROOT / 'research/2161-integration/records.jsonl.gz', '#2161'))
GROBX_KEEP = ('solve_ns', 'basis_reduced_v1', 'stopped', 'flaw', 'version', 'revision', 'signatures',
              'exact_reduction', 'threads', 'stats', 'build', 'guarantee')
PAIRS_FOR_INTERVAL = 3
# #1935's split of a conventional F4 call: (label, the reply's group, its key). The first five are
# the named stages; the rest divide `remainder_ns` (docs/guide/benchmarking.md, *The remainder*).
STAGES = (('symbolic', 'stages', 'symbolic_ns'), ('construction', 'stages', 'construction_ns'),
          ('elimination', 'stages', 'elimination_ns'), ('extraction', 'stages', 'extraction_ns'),
          ('interreduction', 'stages', 'interreduction_ns'),
          ('selection', 'remainder_stages', 'selection_ns'), ('pair update', 'remainder_stages', 'pairs_ns'),
          ('criteria', 'remainder_stages', 'criteria_ns'), ('basis insert', 'remainder_stages', 'update_ns'),
          ('setup', 'remainder_stages', 'setup_ns'), ('other', 'remainder_stages', 'other_ns'))


def record_of(source, cell, library, stdout, **extra):
    """One attempt's record from its cell (`instance`, `arm`, `workers`, `rep`) and its stdout."""
    try:
        reply = json.loads(stdout.strip().splitlines()[-1])
    except (ValueError, IndexError):
        reply = {}
    record = dict(source=source, instance=cell['instance'], row=panel.row_id(cell['instance']),
                  arm=cell['arm'], library=library, workers=cell['workers'], rep=cell['rep'],
                  flagged=False, reasons=[], **extra)
    if library.startswith('grobx'):
        done = (reply.get('basis_reduced_v1') is not None and not reply.get('stopped')
                and not reply.get('flaw') and reply.get('solve_ns') is not None)
        record.update(clock_ns=reply.get('solve_ns'), digest=reply.get('basis_reduced_v1'),
                      status='complete' if done else ('stopped' if reply.get('stopped') else 'no-reply'),
                      reply={k: reply.get(k) for k in GROBX_KEEP})
    else:
        done = reply.get('status') == 'complete' and reply.get('call_ns') is not None
        record.update(clock_ns=reply.get('call_ns'), digest=reply.get('basis_sha256'),
                      status=reply.get('status') or 'no-reply', route=reply.get('route'), reply=reply)
    if extra.get('stop'):
        record['status'] = 'not finished: ' + extra['stop']
    record['complete'] = bool(done) and not extra.get('stop')
    return record


def write_records(records, out):
    with gzip.GzipFile(out, 'wb', mtime=0) as raw:
        for r in records:
            raw.write((json.dumps(r, sort_keys=True) + '\n').encode())


def extract(job_dirs, out):
    records = []
    for job_dir in map(pathlib.Path, job_dirs):
        manifest = json.loads((job_dir / 'manifest.json').read_text())
        libraries = {arm['name']: arm['library'] for arm in manifest['arms']}
        journal = job_dir / 'journal'
        for text in (journal / 'journal.jsonl').read_text().splitlines():
            line = json.loads(text)
            if line.get('kind') != 'exit':
                continue
            meta = line['metadata']
            blob = journal / 'blobs' / f"{line['stdout']}.gz"
            stdout = gzip.open(blob, 'rt', errors='replace').read() if blob.exists() else ''
            verdict = (meta.get('contamination') or {}).get('verdict') or {}
            peak = meta.get('solver_peak_rss_bytes') or (meta.get('cgroup') or {}).get('memory_peak_bytes')
            record = record_of(job_dir.name, line['cell'], libraries[line['cell']['arm']], stdout,
                               exit=meta.get('exit'), stop=meta.get('stop'),
                               process_wall_ns=meta.get('process_wall_ns'), peak_rss_bytes=peak,
                               median_khz=(meta.get('freq') or {}).get('median_khz'))
            record.update(flagged=bool(verdict.get('contaminated')), reasons=verdict.get('reasons', []))
            records.append(record)
    write_records(records, out)
    print(f'{len(records)} attempts, {sum(r["complete"] for r in records)} complete, '
          f'{sum(r["flagged"] for r in records)} flagged', file=sys.stderr)


def references():
    """{instance: (digest, job label)} from the committed records of earlier publication jobs."""
    out = {}
    for path, label in REFERENCES:
        for r in iter_jsonl(path):
            if r.get('complete') and r.get('digest'):
                digest, _ = out.setdefault(r['instance'], (r['digest'], label))
                if digest != r['digest']:
                    raise ValueError(f"{r['instance']}: the earlier records hold two digests")
    return out


def base(arm):
    """An arm's variant, whichever group it reads: `zeebra-only-mask-stages` -> `only-mask`."""
    name = arm[:-len('-stages')] if arm.endswith('-stages') else arm
    return name.split('-', 1)[1]


def samples(records, instance, arm, workers, metric='clock_ns'):
    """{repetition: value} of a cell's samples."""
    return {r['rep']: r[metric] for r in records
            if (r['instance'], r['arm'], r['workers']) == (instance, arm, workers)
            and r['complete'] and not r['flagged'] and r.get(metric)}


def ratio(num, den, label):
    """(median ratio, interval or None, pairs) of two cells' samples, paired by repetition."""
    pairs = bench_stats.paired_ratios(num, den)
    if not pairs:
        return None
    if len(pairs) < PAIRS_FOR_INTERVAL:
        return statistics.median(pairs), None, len(pairs)
    ci = bench_stats.paired_ratio(pairs, seed=label)
    return ci.median, (ci.lo, ci.hi), len(pairs)


def show(found):
    if found is None:
        return '–'
    median, ci, pairs = found
    return f'{median:.2f}' + (f' [{ci[0]:.2f}, {ci[1]:.2f}]' if ci else '') + f' ({pairs})'


def seconds(values):
    return f'{statistics.median(values.values()) / 1e9:.3f}' if values else '–'


def mib(values):
    return f'{statistics.median(values.values()) / 2**20:,.0f}' if values else '–'


def grobx_arm(kind, workers):
    return f'grobx-{kind}-t{workers}'


def digest_table(records):
    known = references()
    print('## 1. Digests\n')
    print('Every complete attempt of a row, over every arm, worker count and engine.\n')
    print('| Row | Attempts | Complete | Not finished | Distinct digests | Digest | Earlier record | Result |')
    print('|---|--:|--:|--:|--:|---|---|---|')
    bad = 0
    for instance in dict.fromkeys(r['instance'] for r in records):
        mine = [r for r in records if r['instance'] == instance]
        done = [r for r in mine if r['complete']]
        digests = sorted({r['digest'] for r in done})
        earlier, label = known.get(instance, (None, None))
        if len(digests) != 1:
            result = 'no complete attempt' if not digests else '**DISAGREE**'
        elif earlier is None:
            result = 'one digest'
        else:
            result = f'one digest, {label}\'s' if digests[0] == earlier else f'**not {label}\'s**'
        bad += '**' in result
        print(f"| `{panel.row_id(instance)}` | {len(mine)} | {len(done)} | {len(mine) - len(done)} | "
              f"{len(digests)} | {', '.join(f'`{d[:12]}…`' for d in digests) or '–'} | "
              f"{f'`{earlier[:12]}…` ({label})' if earlier else 'none'} | {result} |")
    stopped = [r for r in records if not r['complete']]
    print(f'\n{len(records)} attempts, {len(records) - len(stopped)} complete; {bad} rows disagree.')
    for r in stopped:
        print(f"- not complete: `{r['row']}`, `{r['arm']}` at {r['workers']}: {r['status']}")
    for instance in dict.fromkeys(r['instance'] for r in records):
        by = collections.defaultdict(list)
        for r in records:
            if r['instance'] == instance and r['complete']:
                by[r['digest']].append(f"{r['arm']}@{r['workers']}")
        if len(by) > 1:
            for digest, arms in sorted(by.items()):
                print(f"- `{panel.row_id(instance)}` `{digest}`: {', '.join(arms)}")
    print()


def chain_table(records, wide, counts):
    print('## 2. The wide rows, arm by arm\n')
    print('Median call in seconds (Zeebra `call_ns`, grobx `solve_ns`), its ratio to grobx\'s plain F4 '
          'at the same count (pairs in brackets), and the process\'s peak resident set.\n')
    if {r['source'] for r in records} == {'laptop'}:
        print('The laptop\'s peak is the whole process\'s, which parses the row\'s catalog record (129 MB '
              'and 490 MB of JSON for the two chain rows) before the call; `call_peak_rss_bytes` needs '
              '`/proc`. It is recorded and is not a figure of the engine.\n')
    for instance in wide:
        print(f'### `{panel.row_id(instance)}`\n')
        print('| Arm | ' + ' | '.join(f'{w}: call (s) | ÷ plain | peak (MiB)' for w in counts) + ' | Route |')
        print('|---|' + '--:|--:|--:|' * len(counts) + '---|')
        arms = dict.fromkeys(r['arm'] for r in records
                             if r['instance'] == instance and not r['arm'].endswith('-stages'))
        names = dict.fromkeys('grobx-' + a.split('-')[1] if a.startswith('grobx-') else a for a in arms)
        for name in names:
            cells, routes = [], set()
            for w in counts:
                arm = f'{name}-t{w}' if name.startswith('grobx-') else name
                clock = samples(records, instance, arm, w)
                plain = samples(records, instance, grobx_arm('plain', w), w)
                cells.append(f"{seconds(clock)} | {show(ratio(clock, plain, f'{instance} {arm} {w}'))} | "
                             f"{mib(samples(records, instance, arm, w, 'peak_rss_bytes'))}")
                routes |= {r.get('route') for r in records
                           if (r['instance'], r['arm'], r['workers']) == (instance, arm, w) and r.get('route')}
            print(f"| `{name}` | " + ' | '.join(cells) + f" | {', '.join(sorted(routes)) or '–'} |")
        print()


def goal_table(records, wide, counts):
    print('## 3. The workstream goal\n')
    print(f'At most {panel.GOAL:.0f}× of grobx\'s plain F4 on the complete call, at each count read '
          f'(the issue\'s are {" and ".join(map(str, panel.GOAL_COUNTS))}).\n')
    print('| Row | Workers | Default route ÷ grobx plain | Forced F4 ÷ grobx plain | Default ÷ grobx default | Goal |')
    print('|---|--:|--:|--:|--:|---|')
    for instance in wide:
        for w in counts:
            cell = lambda arm: samples(records, instance, arm, w)  # noqa: E731
            plain = ratio(cell('zeebra-default'), cell(grobx_arm('plain', w)), f'{instance} goal {w}')
            forced = ratio(cell('zeebra-f4'), cell(grobx_arm('plain', w)), f'{instance} f4 {w}')
            default = ratio(cell('zeebra-default'), cell(grobx_arm('default', w)), f'{instance} default {w}')
            verdict = '–' if plain is None else ('met' if (plain[1] or (plain[0],) * 2)[1] <= panel.GOAL else 'not met')
            print(f'| `{panel.row_id(instance)}` | {w} | {show(plain)} | {show(forced)} | {show(default)} | {verdict} |')
    print()


def switch_table(records, wide, counts):
    print('## 4. Each switch alone, and what it adds to the others\n')
    print(f'*Alone* is every switch off ÷ only this one on; *among the others* is every switch but this '
          f'one ÷ every switch on. Over 1 is a gain; the bar is {panel.SWITCH_GAIN:.2f}× on the chain rows. '
          '*All* is every switch off ÷ every switch on.\n')
    print('| Row | Workers | ' + ' | '.join(f'`{k}` alone | among' for k in panel.KEYS) + ' | All |')
    print('|---|--:|' + '--:|--:|' * len(panel.KEYS) + '--:|')
    for instance in wide:
        for w in counts:
            cell = lambda variant: samples(records, instance, f'zeebra-{variant}', w)  # noqa: E731
            cells = []
            for k in panel.KEYS:
                cells.append(show(ratio(cell('none'), cell(f'only-{k}'), f'{instance} only {k} {w}')))
                cells.append(show(ratio(cell(f'without-{k}'), cell('all'), f'{instance} without {k} {w}')))
            every = show(ratio(cell('none'), cell('all'), f'{instance} all {w}'))
            print(f'| `{panel.row_id(instance)}` | {w} | ' + ' | '.join(cells) + f' | {every} |')
    print()


def guard_table(records, guards, counts):
    print('## 5. The narrow guards\n')
    print(f'On ÷ off, so over 1 is slower: the bars are {panel.GUARD_TIME:.2f}× on the call and '
          f'{panel.GUARD_PEAK:.2f}× on the peak. *Default* is the build with no flag.\n')
    if {r['source'] for r in records} == {'laptop'}:
        print('One run a cell on a shared laptop: these ratios show the arms ran, and the digests are '
              'the check. The peak is the whole process\'s, and one run does not bound it.\n')
    print('| Row | Workers | Off: call (s) | All on ÷ off | Default ÷ off | Peak, all on ÷ off | Digests |')
    print('|---|--:|--:|--:|--:|--:|---|')
    for instance in guards:
        prefix = next(r['arm'] for r in records if r['instance'] == instance).split('-')[0]
        for w in counts:
            cell = lambda v, metric='clock_ns': samples(records, instance, f'{prefix}-{v}', w, metric)  # noqa: E731
            digests = {r['digest'] for r in records
                       if (r['instance'], r['workers']) == (instance, w) and r['complete']}
            print(f"| `{panel.row_id(instance)}` | {w} | {seconds(cell('none'))} | "
                  f"{show(ratio(cell('all'), cell('none'), f'{instance} guard all {w}'))} | "
                  f"{show(ratio(cell('default'), cell('none'), f'{instance} guard default {w}'))} | "
                  f"{show(ratio(cell('all', 'peak_rss_bytes'), cell('none', 'peak_rss_bytes'), f'{instance} peak {w}'))} | "
                  f"{'equal' if len(digests) == 1 else f'**{len(digests)} digests**'} |")
    print()


def stage_table(records, wide, counts):
    staged = [r for r in records if r['arm'].endswith('-stages') and r['complete']]
    print('## 6. Stage clocks\n')
    if not staged:
        print('No `-stages` arm in these records.\n')
        return
    print("#1935's clocks from the `-stages` arms, median seconds a cell: the five named stages, then "
          'the parts of the remainder. A staged attempt is not a timing record.\n')
    print('| Row | Workers | Arm | Call | ' + ' | '.join(label for label, _, _ in STAGES) + ' |')
    print('|---|--:|---|--:|' + '--:|' * len(STAGES))
    for instance in wide:
        for w in counts:
            for arm in dict.fromkeys(r['arm'] for r in staged if r['instance'] == instance):
                mine = [r for r in staged if (r['instance'], r['arm'], r['workers']) == (instance, arm, w)]
                if not mine:
                    continue
                med = lambda f: statistics.median(f(r) for r in mine) / 1e9  # noqa: E731
                clocks = ' | '.join(f"{med(lambda r, g=group, k=key: (r['reply'].get(g) or {}).get(k) or 0):.3f}"
                                    for _, group, key in STAGES)
                print(f"| `{panel.row_id(instance)}` | {w} | `{base(arm)}` | {med(lambda r: r['clock_ns']):.3f} | {clocks} |")
    print()


def tables(path):
    records = list(iter_jsonl(path))
    sources = sorted({r['source'] for r in records})
    counts = sorted({r['workers'] for r in records})
    instances = list(dict.fromkeys(r['instance'] for r in records))
    wide = [i for i in instances if any(r['arm'].startswith('zeebra-') for r in records if r['instance'] == i)]
    guards = [i for i in instances if i not in wide]
    print('# #1934: the wide-system panel\n')
    print(f'Generated by `tables.py tables` from `{pathlib.Path(path).name}`; do not edit. '
          f'Source: {", ".join(sources)}. '
          + ('**Development figures:** direct invocation on a laptop, unpinned, one run a cell unless a '
             'ratio shows more pairs. No time or ratio here is the read.\n' if sources == ['laptop'] else '\n'))
    digest_table(records)
    chain_table(records, wide, counts)
    goal_table(records, wide, counts)
    switch_table(records, wide, counts)
    guard_table(records, guards, counts)
    stage_table(records, wide, counts)


def self_test():
    cell = dict(instance='babybear/poseidon2-air-chain-1', arm='zeebra-only-mask', workers=8, rep=2)
    reply = json.dumps(dict(status='complete', call_ns=5, basis_sha256='ab', route='Shipping(SparseCubic)'))
    z = record_of('laptop', cell, 'zeebra', 'note\n' + reply, stop=None, peak_rss_bytes=9)
    assert z['complete'] and z['clock_ns'] == 5 and z['digest'] == 'ab' and z['row'].endswith('@babybear')
    assert z['route'] == 'Shipping(SparseCubic)' and z['status'] == 'complete'
    killed = record_of('laptop', cell, 'zeebra', reply, stop='timeout')
    assert not killed['complete'] and killed['status'] == 'not finished: timeout'
    assert not record_of('laptop', cell, 'zeebra', '')['complete']
    g = record_of('laptop', dict(cell, arm='grobx-plain-t8'), 'grobx-plain',
                  json.dumps(dict(solve_ns=7, basis_reduced_v1='ab', stopped=False, flaw=None, input='x')))
    assert g['complete'] and g['clock_ns'] == 7 and g['digest'] == 'ab' and 'input' not in g['reply']
    stopped = record_of('laptop', dict(cell, arm='grobx-plain-t8'), 'grobx-plain', json.dumps(dict(stopped=True)))
    assert not stopped['complete'] and stopped['status'] == 'stopped'
    assert base('zeebra-only-mask-stages') == 'only-mask' and base('guard-all') == 'all'
    records = [z, g, dict(z, rep=1, clock_ns=10), dict(g, rep=1, clock_ns=7)]
    a = samples(records, cell['instance'], 'zeebra-only-mask', 8)
    b = samples(records, cell['instance'], 'grobx-plain-t8', 8)
    assert a == {2: 5, 1: 10} and ratio(a, b, 'x') == (statistics.median([5 / 7, 10 / 7]), None, 2)
    assert show(None) == '–' and show((1.5, None, 1)) == '1.50 (1)' and ratio({}, b, 'x') is None
    many = {k: 2.0 for k in range(5)}
    assert show(ratio(many, {k: 1.0 for k in range(5)}, 'x')) == '2.00 [2.00, 2.00] (5)'
    assert samples([dict(z, flagged=True)], cell['instance'], 'zeebra-only-mask', 8) == {}
    known = references()
    assert known['babybear/poseidon2-air-chain-1'][1] == '#2274' and len(known['w59/noon-9'][0]) == 64
    assert all(panel.instance_name(r) in known for r in panel.CHAIN + panel.TALL + panel.m40_rows())
    print('tables.py: self-test passed')


def main():
    if sys.argv[1:] == ['--self-test']:
        return self_test()
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    ex = sub.add_parser('extract')
    ex.add_argument('job_dirs', nargs='+')
    ex.add_argument('--out', required=True)
    tb = sub.add_parser('tables')
    tb.add_argument('records')
    a = p.parse_args()
    if a.command == 'extract':
        return extract(a.job_dirs, a.out)
    tables(a.records)


if __name__ == '__main__':
    sys.exit(main())
