#!/usr/bin/env python3
"""pivot.py <results.tsv> <tag>: the cold / one-line-edit matrix of one tree as a markdown table."""
import json, os, re, sys

path, tag = sys.argv[1], sys.argv[2]
logs = os.path.join(os.path.dirname(os.path.abspath(path)), 'logs')
NAMES = {'lib': '`--lib`', 'quick': '`--example quickstart`', 'sig': '`--features research-sigf4 --example sig_f4_study`',
         'm34': '`--example m34_matrix`'}


def units(label):
    p = os.path.join(logs, label + '.html')
    if not os.path.exists(p):
        return None, None, None
    m = re.search(r'const UNIT_DATA = (\[.*?\]);\n', open(p).read(), re.S)
    lib = fe = exe = None
    for u in json.loads(m.group(1)):
        if u['name'] != 'zeebra':
            continue
        target = u.get('target', '').strip()
        if target in ('', 'lib'):
            lib = u['duration']
            for name, span in u.get('sections') or []:
                if name == 'frontend':
                    fe = span['end'] - span['start']
        elif 'build-script' not in target:
            exe = u['duration']
    return lib, fe, exe


rows = {}
for line in open(path):
    f = line.rstrip('\n').split('\t')
    m = re.fullmatch(rf'{tag}-(release|ci-release|dev)-(lib|quick|sig|m34)-(cold|edit)-i([01])', f[1])
    if not m:
        continue
    kv = dict(x.split('=', 1) for x in f[2:9])
    kv['label'] = f[1]
    rows[m.groups()] = kv

fmt = lambda v: '—' if v is None else f'{v:.0f}'
print('| profile | incr | target | cold wall s | cold CPU s | library unit s (front end + codegen) | example unit s | peak RSS GiB | edit rebuild wall s | edit CPU s | load1 over the two builds |')
print('|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---|')
for prof in ('release', 'ci-release', 'dev'):
    for incr in ('0', '1'):
        for tgt in ('lib', 'quick', 'sig', 'm34'):
            c, e = rows.get((prof, tgt, 'cold', incr)), rows.get((prof, tgt, 'edit', incr))
            if not c:
                continue
            lib, fe, exe = units(c['label'])
            cpu = lambda k: float(k['user']) + float(k['sys'])
            loads = [float(x) for k in (c, e) if k for x in k['load'].split('->')]
            libcell = '—' if lib is None else (f'{lib:.0f} ({fe:.0f} + {lib - fe:.0f})' if fe is not None else f'{lib:.0f}')
            print(f"| `{prof}` | {incr} | {NAMES[tgt]} | {float(c['wall']):.0f} | {cpu(c):.0f} | {libcell} | {fmt(exe)} | "
                  f"{int(c['maxrss_kb']) / 2**20:.1f} | {fmt(float(e['wall'])) if e else '—'} | {fmt(cpu(e)) if e else '—'} | "
                  f"{min(loads):.1f}–{max(loads):.1f} |")
