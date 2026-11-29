#!/usr/bin/env python3
"""Prints the `zeebra` library unit of a `cargo build --timings` report as JSON.

    timings.py <cargo-timing.html>
    timings.py --slowest N <cargo-timing.html>     the N longest units of any build

`duration_s` is the unit's whole compile; `rmeta_s` is the end of its `frontend` section, so
`duration_s - rmeta_s` is code generation, the part `codegen-units` and `lto` change.
"""
import json
import re
import sys

text = open(sys.argv[-1], encoding='utf-8').read()
units = json.loads(re.search(r'const UNIT_DATA = (\[.*?\]);\n', text, re.S).group(1))
if sys.argv[1] == '--slowest':
    # The units that bound the wall of a many-target build, and when all but the slowest were done.
    ends = sorted(u['start'] + u['duration'] for u in units)
    top = sorted(units, key=lambda u: -u['duration'])[:int(sys.argv[2])]
    print(json.dumps(dict(units=len(units), all_but_slowest_s=ends[-2] if len(ends) > 1 else None,
                          top=[[u['target'].strip() or u['name'], u['duration']] for u in top])))
    sys.exit()
libs = [u for u in units if u['name'] == 'zeebra' and 'build script' not in u.get('target', '')
        and u.get('target', '').strip() in ('', 'lib')]
u = max(libs or [u for u in units if u['name'] == 'zeebra'], key=lambda u: u['duration'])
front = dict(u.get('sections') or []).get('frontend', {}).get('end')
print(json.dumps(dict(duration_s=u['duration'], rmeta_s=front, start_s=u['start'],
                      total_s=max(x['start'] + x['duration'] for x in units))))
