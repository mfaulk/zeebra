#!/usr/bin/env python3
"""Prints the `zeebra` library unit of a `cargo build --timings` report as JSON.

    timings.py <cargo-timing.html>

`duration_s` is the unit's whole compile; `rmeta_s` is the front end (until metadata is written),
so `duration_s - rmeta_s` is code generation, the part `codegen-units` and `lto` change.
"""
import json
import re
import sys

text = open(sys.argv[1], encoding='utf-8').read()
units = json.loads(re.search(r'const UNIT_DATA = (\[.*?\]);\n', text, re.S).group(1))
libs = [u for u in units if u['name'] == 'zeebra' and 'build script' not in u.get('target', '')
        and u.get('target', '').strip() in ('', 'lib')]
u = max(libs or [u for u in units if u['name'] == 'zeebra'], key=lambda u: u['duration'])
print(json.dumps(dict(duration_s=u['duration'], rmeta_s=u.get('rmeta_time'), start_s=u['start'],
                      total_s=max(x['start'] + x['duration'] for x in units))))
