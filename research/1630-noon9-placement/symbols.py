#!/usr/bin/env python3
"""symbols.py BINARY...: the variable counts at which two callers are functions of their own.

`Engine::reject_by_syzygy` and `MonomialTable::intern_times` are inlined into their callers in
`main`. A shape listed here has one of them out of line in that binary, with its size in bytes.
"""
import collections
import hashlib
import pathlib
import re
import subprocess
import sys

WATCHED = (('reject_by_syzygy', re.compile(r'sigf4::engine::Engine<(\d+), .*>>::reject_by_syzygy$')),
           ('intern_times', re.compile(r'sigf4::table::MonomialTable<(\d+)>>::intern_times$')))

for binary in sys.argv[1:]:
    out = subprocess.run(['nm', '-S', '-C', binary], capture_output=True, text=True, check=True).stdout
    found = {name: collections.defaultdict(set) for name, _ in WATCHED}
    for line in out.splitlines():
        parts = line.split(' ', 3)
        if len(parts) < 4 or parts[2] not in 'tT':
            continue
        for name, pattern in WATCHED:
            hit = pattern.search(parts[3])
            if hit:
                found[name][int(hit.group(1))].add(int(parts[1], 16))
    digest = hashlib.sha256(pathlib.Path(binary).read_bytes()).hexdigest()[:16]
    print(f'{pathlib.Path(binary).name} {digest}')
    for name, _ in WATCHED:
        shapes = ', '.join(f'{n}: {"/".join(map(str, sorted(sizes)))}'
                           for n, sizes in sorted(found[name].items()))
        print(f'  {name}: {shapes or "none"}')
