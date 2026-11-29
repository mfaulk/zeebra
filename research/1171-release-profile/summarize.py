#!/usr/bin/env python3
"""Tables for docs/research/release-profile.md from the retained records in this directory.

    summarize.py build   build-*.jsonl                 build-time table (median [min, max] seconds)
    summarize.py extract <kind> <job-id> <out.json.gz> one runtime job's attempts, reduced to figures
    summarize.py runtime runtime-*.json.gz             ratio tables against P0, per row and per class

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
ORDER = ['P0', 'P4', 'P1', 'P2', 'P3a', 'P3b']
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


def extract(kind, job, out):
    import attempt_journal as aj
    jobs = Path('/buildcache/bench-jobs')
    state = aj.load(jobs / job / 'journal')
    manifest = json.loads((jobs / job / 'manifest.json').read_text())
    report = json.loads(subprocess.check_output([str(ROOT / 'tools/bench-job'), 'report', job, '--json',
                                                 '--baseline', BASE]))
    flagged = {v['attempt'] for v in report['verification'] if v['contaminated']}
    rows = []
    for a in state['attempts']:
        md, cell = a['metadata'], a['cell']
        row = dict(attempt=md['attempt_id'], arm=cell['arm'], instance=cell['instance'], workers=cell['workers'],
                   rep=cell['rep'], status=a['status'], contaminated=md['attempt_id'] in flagged,
                   wall_ms=md['process_wall_ns'] / 1e6, binary_sha256=md['binary_sha256'])
        stdout = a['stdout'].decode(errors='replace')
        if kind == 'field':
            row['estimates_ns'] = criterion_estimates(stdout)
        elif kind == 'matvec':
            path = Path(md['argv'][md['argv'].index('--csv') + 1])
            row['csv'] = list(csv.DictReader(path.open()))
        else:
            try:
                child = json.loads(stdout)
                row['digest'] = child.get('digest')
                row['basis_sha256'] = child.get('basis_sha256') or child.get('basis_m33')
                row['call_ms'] = child['call_ns'] / 1e6 if child.get('call_ns') else None
            except ValueError:
                pass
        rows.append(row)
    doc = dict(kind=kind, job=job, mode=manifest['mode'], cpus=manifest['run']['cpus'],
               arms={a['name']: dict(commit=a['commit'], sha256=a['sha256'], flags=a['build']['flags'])
                     for a in manifest['arms']},
               journal_sha256=state['journal_sha256'], session=report.get('attempts'), attempts=rows)
    payload = json.dumps(doc, sort_keys=True, indent=0).encode() + b'\n'
    Path(out).write_bytes(gzip.compress(payload, compresslevel=9, mtime=0))
    print(f'{out}: {len(rows)} attempts, {len(flagged)} contaminated')


def samples(doc):
    """{(class, row): {arm: {rep: value}}} over clean, completed attempts."""
    table = defaultdict(lambda: defaultdict(dict))
    for a in doc['attempts']:
        if a['status'] != 'ok' or a['contaminated']:
            continue
        if doc['kind'] == 'field':
            for name, ns in a['estimates_ns'].items():
                _, *op, field = name.split('/')
                table[('field microbench', f'{"/".join(op)} {field}')][a['arm']][a['rep']] = ns
        elif doc['kind'] == 'matvec':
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
            cls = f"F4 {'M35 panel' if doc['kind'] == 'f4m35' else 'M33 rows'}, {a['workers']} worker(s)"
            table[(cls, a['instance'])][a['arm']][a['rep']] = a['wall_ms']
    return table


def runtime(paths):
    import bench_stats as bs
    per_class = defaultdict(lambda: defaultdict(list))  # class -> arm -> [(row, ci, base_ms)]
    counts = []
    for path in paths:
        doc = json.loads(gzip.decompress(Path(path).read_bytes()))
        bad = sum(a['contaminated'] for a in doc['attempts'])
        failed = sum(a['status'] != 'ok' for a in doc['attempts'])
        counts.append(f"`{doc['job']}` ({doc['kind']}, {doc['mode']} mode, CPUs {doc['cpus']}): "
                      f"{len(doc['attempts'])} attempts, {failed} not ok, {bad} contaminated")
        for (cls, row), arms in sorted(samples(doc).items()):
            for arm in ORDER[1:]:
                pairs = bs.paired_ratios(arms.get(arm, {}), arms.get(BASE, {}))
                if pairs:
                    ci = bs.paired_ratio(pairs, seed=f'{cls} {row} {arm}')
                    per_class[cls][arm].append((row, ci, st.median(arms[BASE].values())))
    print('Jobs:\n')
    for c in counts:
        print(f'- {c}')
    arms = [a for a in ORDER[1:] if any(a in v for v in per_class.values())]
    print('\n## Per workload class\n')
    print('Median over rows of each row\'s median ratio; worst row and its 95% interval in brackets.\n')
    print('| class | rows | ' + ' | '.join(arms) + ' |')
    print('|---|---:|' + '---|' * len(arms))
    for cls, by_arm in sorted(per_class.items()):
        cells = []
        for arm in arms:
            rows = by_arm.get(arm, [])
            if not rows:
                cells.append('—')
                continue
            worst = max(rows, key=lambda r: r[1].median)
            cells.append(f'{st.median(r[1].median for r in rows):.3f} (worst {worst[1].median:.3f} '
                         f'[{worst[1].lower:.3f}, {worst[1].upper:.3f}])')
        print(f'| {cls} | {len(next(iter(by_arm.values())))} | ' + ' | '.join(cells) + ' |')
    print('\n## Per row\n')
    for cls, by_arm in sorted(per_class.items()):
        print(f'### {cls}\n')
        print('| row | P0 value | ' + ' | '.join(arms) + ' |')
        print('|---|---:|' + '---:|' * len(arms))
        rows = defaultdict(dict)
        base = {}
        for arm, items in by_arm.items():
            for row, ci, b in items:
                rows[row][arm] = ci
                base[row] = b
        unit = 'ms' if cls.startswith('F4') else 'ns'
        for row, cis in sorted(rows.items()):
            scale = 1.0 if cls.startswith('F4') or cls.startswith('field microbench') else 1e9
            cells = [f'{cis[a].median:.3f} [{cis[a].lower:.3f}, {cis[a].upper:.3f}] n={cis[a].n}' if a in cis else '—'
                     for a in arms]
            print(f'| {row} | {base[row] * scale:,.1f} {unit} | ' + ' | '.join(cells) + ' |')
        print()


def build(paths):
    recs = [json.loads(line) for p in paths for line in Path(p).read_text().splitlines() if line.strip()]
    steps = ['cold-lib', 'edit-fields', 'edit-f4', 'edit-hot', 'edit-example', 'examples', 'bench-no-run']
    keys = sorted({(r['profile'], r['variant']) for r in recs},
                  key=lambda k: (ORDER.index(k[0]), k[1] != 'bt', k[1]))
    print('| profile | lto | cgu | incr | ' + ' | '.join(steps) + ' | zeebra unit (front end) | peak RSS GiB | load1 |')
    print('|---|---|---:|---:|' + '---:|' * (len(steps) + 3))
    for profile, variant in keys:
        mine = [r for r in recs if (r['profile'], r['variant']) == (profile, variant)]
        cells = []
        for s in steps:
            v = [r['wall_s'] for r in mine if r['step'] == s and r['rc'] == 0]
            bad = sum(r['step'] == s and r['rc'] != 0 for r in mine)
            cells.append((f'{st.median(v):.1f} [{min(v):.1f}, {max(v):.1f}] n={len(v)}' if v else '—')
                         + (f' ({bad} failed)' if bad else ''))
        units = [r['zeebra_unit'] for r in mine if r.get('zeebra_unit')]
        unit = (f"{st.median(u['duration_s'] for u in units):.1f} ({st.median(u['rmeta_s'] for u in units):.1f})"
                if units else '—')
        rss = max(r['max_rss_kb'] for r in mine) / 2**20
        loads = [r['load1'] for r in mine]
        label = profile if variant == 'bt' else f'{profile} ({variant})'
        print(f"| {label} | {mine[0]['lto']} | {mine[0]['codegen_units']} | {mine[0]['incremental']} | "
              + ' | '.join(cells) + f' | {unit} | {rss:.1f} | {min(loads):.0f}–{max(loads):.0f} |')
    widths = sorted({r['cpus'] for r in recs})
    print(f"\n{len(recs)} records; cpuset width {', '.join(map(str, widths))}; "
          f"taken {min(r['at'] for r in recs)} to {max(r['at'] for r in recs)}.")


if __name__ == '__main__':
    command, *rest = sys.argv[1:]
    if command == 'extract':
        extract(*rest)
    elif command == 'runtime':
        runtime(rest)
    elif command == 'build':
        build(rest)
    else:
        sys.exit(__doc__)
