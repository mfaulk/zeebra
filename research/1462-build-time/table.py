#!/usr/bin/env python3
"""table.py <results.tsv> [logs-dir]: one markdown row per timed build, with the per-unit split from --timings."""
import json, os, re, sys

logs = sys.argv[2] if len(sys.argv) > 2 else os.path.join(os.path.dirname(sys.argv[1]), 'logs')


def units(label):
    path = os.path.join(logs, label + '.html')
    if not os.path.exists(path):
        return '', '', ''
    m = re.search(r'const UNIT_DATA = (\[.*?\]);\n', open(path).read(), re.S)
    lib = fe = exe = ''
    for u in json.loads(m.group(1)):
        if u['name'] != 'zeebra':
            continue
        target = u.get('target', '').strip()
        if target in ('', 'lib'):
            lib = f"{u['duration']:.0f}"
            for name, span in u.get('sections') or []:
                if name == 'frontend':
                    fe = f"{span['end'] - span['start']:.0f}"
        elif 'build-script' not in target:
            exe = f"{u['duration']:.0f}"
    return lib, fe, exe


print('| build | incr | wall s | CPU s | library unit s (front end) | example unit s | peak RSS GiB | load1 before -> after |')
print('|---|---:|---:|---:|---:|---:|---:|---|')
for line in open(sys.argv[1]):
    f = line.rstrip('\n').split('\t')
    kv = dict(x.split('=', 1) for x in f[2:9])
    lib, fe, exe = units(f[1])
    cpu = float(kv['user']) + float(kv['sys'])
    print(f"| `{f[1]}` | {kv['incr']} | {float(kv['wall']):.0f} | {cpu:.0f} | {lib}{' (' + fe + ')' if fe else ''} | {exe} | "
          f"{int(kv['maxrss_kb']) / 2**20:.1f} | {kv['load'].replace('->', ' -> ')} |" + ('' if kv['rc'] == '0' else ' FAILED'))
