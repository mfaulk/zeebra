#!/usr/bin/env python3
"""Tables for docs/research/release-profile.md from the retained records in this directory.

    summarize.py build   build-*.jsonl                 build-time table (median [min, max] seconds)
    summarize.py extract <job-id> <out.json.gz>        one runtime job's attempts, reduced to figures
    summarize.py runtime [--clean|--unfenced|--cycles] runtime-*.json.gz
                                                       ratio tables against P0, per row and per class

`extract` reads a bench-job journal (it needs `tools/` and the job directory); the other two read
only files committed here. A runtime figure is a ratio of an arm to P0 inside one repetition of one
cell; the table prints the median of those ratios with a 95% bootstrap interval
(`tools/bench_stats.py`), so a value above 1 means the profile is slower than fat LTO.
"""
import csv
import gzip
import json
import re
import statistics as st
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
sys.path.insert(0, str(ROOT / 'tools/external'))
BASE = 'P0'
ORDER = ['P0', 'P4', 'P1', 'P1n', 'P1i', 'P2', 'P2i', 'P3a', 'P3b', 'P5']
UNITS = {'ps': 1e-3, 'ns': 1.0, 'µs': 1e3, 'us': 1e3, 'ms': 1e6, 's': 1e9}
CRITERION = re.compile(r'^(field/\S+)?\s*time:\s+\[\S+ \S+ (\S+) (\S+) \S+ \S+\]', re.M)


def criterion_estimates(text):
    """{benchmark id: point estimate in ns} from Criterion's stdout. A long id is printed on the
    line before its `time:` line."""
    out, previous = {}, None
    for line in text.splitlines():
        m = CRITERION.match(line)
        if m:
            name = m.group(1) or previous
            out[name] = float(m.group(2)) * UNITS[m.group(3)]
        elif line.startswith('field/'):
            previous = line.strip()
    return out


def kind_of(arm, instance):
    """Which workload an attempt is: the second job carries all four under one lock hold."""
    if arm.endswith('.field'):
        return 'field'
    if arm.endswith('.matvec'):
        return 'matvec'
    return 'f4m35' if '__' in instance and instance.split('__')[1] in M35_SUFFIXES else 'f4'


M35_SUFFIXES = {'babybear', 'koalabear', 'w59', 'p31', 'p64'}


def extract(job, out):
    import attempt_journal as aj
    jobs = Path('/buildcache/bench-jobs')
    state = aj.load(jobs / job / 'journal')
    manifest = json.loads((jobs / job / 'manifest.json').read_text())
    report = json.loads(subprocess.check_output([str(ROOT / 'tools/bench-job'), 'report', job, '--json',
                                                 '--baseline', BASE]))
    flagged = {v['attempt'] for v in report['verification'] if v['contaminated']}
    reasons = ((state['stop'] or {}).get('contamination') or {}).get('flagged') or {}
    rows = []
    for a in state['attempts']:
        md, cell = a['metadata'], a['cell']
        kind = kind_of(cell['arm'], cell['instance'])
        row = dict(attempt=md['attempt_id'], arm=cell['arm'].split('.')[0], kind=kind, instance=cell['instance'],
                   workers=cell['workers'], rep=cell['rep'], status=a['status'],
                   contaminated=md['attempt_id'] in flagged, wall_ms=md['process_wall_ns'] / 1e6,
                   binary_sha256=md['binary_sha256'],
                   # Why the attempt was flagged: `clock` alone means only the 3% clock rule fired.
                   flags=sorted({r.split()[1] for r in reasons.get(md['attempt_id'], [])}),
                   cycles=(md.get('perf') or {}).get('cycles'), khz=(md.get('perf') or {}).get('effective_khz'))
        stdout = a['stdout'].decode(errors='replace')
        if kind == 'field':
            row['estimates_ns'] = criterion_estimates(stdout)
        elif kind == 'matvec':
            path = Path(md['argv'][md['argv'].index('--csv') + 1])
            row['csv'] = [{k: r[k] for k in ('kind', 'field', 'matrix', 'format', 'width', 'threads', 'steps',
                                             'seconds')} for r in csv.DictReader(path.open())]
        else:
            try:
                child = json.loads(stdout)
                row['digest'] = child.get('digest')
                row['basis'] = child.get('basis_sha256') or child.get('basis_m33')
                row['call_ms'] = child['call_ns'] / 1e6 if child.get('call_ns') else None
            except ValueError:
                pass
        rows.append(row)
    doc = dict(job=job, mode=manifest['mode'], cpus=manifest['run']['cpus'],
               arms={a['name']: dict(commit=a['commit'], sha256=a['sha256'], flags=a['build']['flags'],
                                     recipe=a['build']['recipe']) for a in manifest['arms']},
               journal_sha256=state['journal_sha256'], session=report.get('attempts'), attempts=rows)
    payload = json.dumps(doc, sort_keys=True, separators=(',', ':')).encode() + b'\n'
    Path(out).write_bytes(gzip.compress(payload, compresslevel=9, mtime=0))
    print(f'{out}: {len(rows)} attempts, {len(flagged)} contaminated, '
          f"{sum(r['status'] != 'ok' for r in rows)} not ok")


def samples(doc, read='clean'):
    """{(class, row): {arm: {rep: value}}} over completed attempts.

    `clean` keeps what the #968 verdict left unflagged. `unfenced` also keeps the attempts whose only
    flag is the clock rule, so it drops just the ones that shared their CPUs. `cycles` is `unfenced`
    with the solver's cycle count in place of its wall: a count does not move with the clock."""
    table = defaultdict(lambda: defaultdict(dict))
    for a in doc['attempts']:
        shared = set(a.get('flags', [])) - {'clock'}
        if a['status'] != 'ok' or (a['contaminated'] if read == 'clean' else shared):
            continue
        if read == 'cycles' and a['kind'] in ('f4', 'f4m35'):
            if a.get('cycles'):
                cls = f"F4 {'M35 panel' if a['kind'] == 'f4m35' else 'M33 rows'}, {a['workers']} worker(s)"
                table[(cls, a['instance'])][a['arm']][a['rep']] = a['cycles'] / 1e6
            continue
        if a['kind'] == 'field':
            for name, ns in a['estimates_ns'].items():
                _, *op, field = name.split('/')
                table[('field microbench', f'{"/".join(op)} {field}')][a['arm']][a['rep']] = ns
        elif a['kind'] == 'matvec':
            cells = defaultdict(list)
            for r in a['csv']:
                key = (r['kind'], r['field'], r['matrix'], r['format'], r['width'], r['threads'])
                cells[key].append(float(r['seconds']) / int(r['steps']))
            for (kind, field, matrix, fmt, width, threads), v in cells.items():
                if kind == 'Bandwidth':
                    continue
                cls = 'field loop (L1 arrays)' if kind == 'Arith' else f'sparse matvec, {threads} thread(s)'
                table[(cls, f'{field} | {matrix} | {fmt} | w{width}')][a['arm']][a['rep']] = st.median(v)
        else:
            cls = f"F4 {'M35 panel' if a['kind'] == 'f4m35' else 'M33 rows'}, {a['workers']} worker(s)"
            table[(cls, a['instance'])][a['arm']][a['rep']] = a['wall_ms']
    return table


def runtime(paths, read='clean'):
    import bench_stats as bs
    per_class = defaultdict(lambda: defaultdict(list))  # class -> arm -> [(row, ci, base value)]
    counts = []
    for path in paths:
        doc = json.loads(gzip.decompress(Path(path).read_bytes()))
        bad = sum(a['contaminated'] for a in doc['attempts'])
        clock = sum(a.get('flags') == ['clock'] for a in doc['attempts'])
        failed = sum(a['status'] != 'ok' for a in doc['attempts'])
        void = 'session VOID (more than 20% flagged)' if bad > 0.2 * len(doc['attempts']) else 'session stands'
        counts.append(f"`{doc['job']}` ({doc['mode']} mode, CPUs {doc['cpus']}): {len(doc['attempts'])} attempts, "
                      f"{failed} not ok, {bad} flagged of which {clock} by the clock rule alone; {void}")
        for (cls, row), arms in sorted(samples(doc, read).items()):
            for arm in ORDER[1:]:
                pairs = bs.paired_ratios(arms.get(arm, {}), arms.get(BASE, {}))
                if pairs:
                    ci = bs.paired_ratio(pairs, seed=f'{cls} {row} {arm}')
                    per_class[cls][arm].append((row, ci, st.median(arms[BASE].values())))
    what = {'clean': 'wall, attempts the contamination verdict left unflagged',
            'unfenced': 'wall, every attempt except those flagged for foreign or sibling CPU time',
            'cycles': 'solver cycle counts, every attempt except those flagged for foreign or sibling CPU time'}
    print(f'# Runtime ratios against P0: {what[read]}\n')
    print('A value above 1 is slower than P0 (`lto=fat`, `codegen-units=1`). Each ratio is paired inside one '
          'repetition of one cell; cells print the median of those ratios, a 95% bootstrap interval, and n.\n')
    for c in counts:
        print(f'- {c}')
    arms = [a for a in ORDER[1:] if any(a in v for v in per_class.values())]
    print('\n## Per workload class\n')
    print('Median over rows of each row\'s median ratio, then the range of row medians, then how many rows '
          'lose more than 5%.\n')
    print('| class | ' + ' | '.join(arms) + ' |')
    print('|---|' + '---|' * len(arms))
    for cls, by_arm in sorted(per_class.items()):
        cells = []
        for arm in arms:
            rows = by_arm.get(arm, [])
            if not rows:
                cells.append('—')
                continue
            m = [r[1].median for r in rows]
            cells.append(f'{st.median(m):.3f} [{min(m):.3f}, {max(m):.3f}], {sum(x > 1.05 for x in m)}/{len(m)}')
        print(f'| {cls} | ' + ' | '.join(cells) + ' |')
    print('\n## Per row\n')
    for cls, by_arm in sorted(per_class.items()):
        print(f'### {cls}\n')
        f4 = cls.startswith('F4')
        unit = ('Mcycles' if read == 'cycles' else 'ms') if f4 else 'ns'
        print(f'| row | P0, {unit} | ' + ' | '.join(arms) + ' |')
        print('|---|---:|' + '---:|' * len(arms))
        rows = defaultdict(dict)
        base = {}
        for arm, items in by_arm.items():
            for row, ci, b in items:
                rows[row][arm] = ci
                base[row] = b
        scale = 1.0 if f4 or cls.startswith('field microbench') else 1e9
        for row, cis in sorted(rows.items()):
            cells = [f'{cis[a].median:.3f} [{cis[a].lo:.3f}, {cis[a].hi:.3f}] {cis[a].n}' if a in cis else '—'
                     for a in arms]
            print(f'| {row} | {base[row] * scale:,.1f} | ' + ' | '.join(cells) + ' |')
        print()


def spread(values, digits=0):
    """`median [min, max] n=k`, the form every build-time cell takes."""
    if not values:
        return '—'
    f = f'{{:.{digits}f}}'
    return f'{f.format(st.median(values))} [{f.format(min(values))}, {f.format(max(values))}] n={len(values)}'


def build(paths):
    recs = [json.loads(line) for p in paths for line in Path(p).read_text().splitlines() if line.strip()]
    for r in recs:  # `bte` is P0's many-target lane, run apart from its library lane; one profile, one row
        r['variant'] = 'bt' if r['variant'] == 'bte' else r['variant']
    loop = [r for r in recs if r['variant'] in ('warm', 'inc2')]
    recs = [r for r in recs if r['variant'] not in ('warm', 'inc2')]
    keys = sorted({(r['profile'], r['variant']) for r in recs},
                  key=lambda k: (k[1] != 'bt', ORDER.index(k[0])))

    def rows(key, step):
        return [r for r in recs if (r['profile'], r['variant']) == key and r['step'] == step and r['rc'] == 0]

    def label(key):
        r = next(r for r in recs if (r['profile'], r['variant']) == key)
        return f"| {key[0]} | {r['lto']} | {r['codegen_units']} | {'yes' if r['incremental'] else 'no'} |"

    def loads(key, steps):
        v = [r['load1'] for r in recs if (r['profile'], r['variant']) == key and r['step'] in steps]
        return f'{min(v):.0f}–{max(v):.0f}' if v else '—'

    lib = ['cold-lib', 'edit-fields', 'edit-f4', 'edit-hot']
    print('## Library builds (wall seconds, median [min, max])\n')
    print('| profile | lto | cgu | incr | cold `--lib` | `zeebra` unit: front end + codegen | edit `src/fields` '
          '| edit `src/grobner/f4` | edit hot multiply | peak RSS GiB | load1 |')
    print('|---|---|---:|---|---:|---:|---:|---:|---:|---:|---:|')
    for key in keys:
        units = [r['zeebra_unit'] for r in rows(key, 'cold-lib') if (r.get('zeebra_unit') or {}).get('rmeta_s')]
        unit = (f"{st.median(u['rmeta_s'] for u in units):.0f} + "
                f"{st.median(u['duration_s'] - u['rmeta_s'] for u in units):.0f}" if units else '—')
        rss = [r['max_rss_kb'] / 2**20 for s in lib for r in rows(key, s)]
        cells = [spread([r['wall_s'] for r in rows(key, s)]) for s in lib]
        print(f'{label(key)} {cells[0]} | {unit} | {cells[1]} | {cells[2]} | {cells[3]} | '
              f'{max(rss):.1f} | {loads(key, lib)} |')
    many = ['examples', 'edit-example', 'bench-no-run']
    print('\n## Many-target builds (wall seconds, median [min, max]; library already built)\n')
    print('| profile | lto | cgu | incr | `--examples` | CPU-hours | slowest example unit | all but the slowest done '
          '| edit, then the first `--example` | `cargo bench --no-run` | peak RSS GiB | `-j` | load1 |')
    print('|---|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
    for key in keys:
        ex = rows(key, 'examples')
        if key[1] != 'bt' or (not ex and not rows(key, 'edit-example')):
            continue  # an incremental lane's first example build is in the warm-loop table
        slow = [r['slowest'] for r in ex if r.get('slowest')]
        unit = (f"{slow[0]['top'][0][0].split()[0]} {st.median(s['top'][0][1] for s in slow):.0f}" if slow else '—')
        rest = f"{st.median(s['all_but_slowest_s'] for s in slow):.0f}" if slow else '—'
        cpu = f"{st.median((r['user_s'] + r['sys_s']) / 3600 for r in ex):.1f}" if ex else '—'
        rss = [r['max_rss_kb'] / 2**20 for s in many for r in rows(key, s)]
        jobs = ', '.join(sorted({str(r.get('jobs', 48)) for r in ex})) or '—'
        print(f"{label(key)} {spread([r['wall_s'] for r in ex])} | {cpu} | {unit} | {rest} | "
              f"{spread([r['wall_s'] for r in rows(key, 'edit-example')])} | "
              f"{spread([r['wall_s'] for r in rows(key, 'bench-no-run')])} | {max(rss):.1f} | {jobs} | "
              f'{loads(key, many)} |')
    if loop:
        print('\n## Warm research loop (wall seconds): edit the hot multiply, rebuild one example\n')
        print('The examples\' library unit is already built, so this is the edit loop as it repeats.\n')
        print('| profile | lto | cgu | incr | first example build after `--lib` | hot edit, then `--example f4_profile` '
              '| peak RSS GiB | load1 |')
        print('|---|---|---:|---|---:|---:|---:|---:|')
        for key in sorted({(r['profile'], r['variant']) for r in loop}, key=lambda k: (k[1] != 'warm', ORDER.index(k[0]))):
            mine = [r for r in loop if (r['profile'], r['variant']) == key and r['rc'] == 0]
            first = [r['wall_s'] for r in mine if r['step'] == 'edit-example']
            warm = [r for r in mine if r['step'] == 'edit-hot-example']
            r0 = mine[0]
            print(f"| {key[0]} | {r0['lto']} | {r0['codegen_units']} | {'yes' if r0['incremental'] else 'no'} | "
                  f"{spread(first)} | {spread([r['wall_s'] for r in warm])} | "
                  f"{max(r['max_rss_kb'] for r in warm) / 2**20:.1f} | "
                  f"{min(r['load1'] for r in mine):.0f}–{max(r['load1'] for r in mine):.0f} |")
        recs = recs + loop
    failed = [r for r in recs if r['rc'] != 0]
    widths = sorted({r['cpus'] for r in recs})
    print(f"\n{len(recs)} records, {len(failed)} failed; cpuset width {', '.join(map(str, widths))}; "
          f"taken {min(r['at'] for r in recs)} to {max(r['at'] for r in recs)}.")


if __name__ == '__main__':
    command, *rest = sys.argv[1:]
    if command == 'extract':
        extract(*rest)
    elif command == 'runtime':
        read = rest.pop(0)[2:] if rest[0] in ('--clean', '--unfenced', '--cycles') else 'clean'
        runtime(rest, read)
    elif command == 'build':
        build(rest)
    else:
        sys.exit(__doc__)
