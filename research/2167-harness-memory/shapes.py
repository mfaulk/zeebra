#!/usr/bin/env python3
"""The (field, variable count) shapes each engine is compiled for, from `-Zprint-mono-items=yes`.

usage: shapes.py MONO_ITEMS.txt   (the harness rustc's stdout; see README.md)
"""
import collections
import re
import sys

ENTRY = {
    'f4': 'grobner::f4::f4_run::<',
    'sigf4': 'grobner::sigf4::engine::run_session::<',
}
SHAPE = re.compile(r'(\d+), (fields::[A-Za-z0-9_:]+<[^<>]*(?:<[^<>]*>)?[^<>]*>)')


def short(field):
    return re.sub(r'fields::\w+::', '', field)


shapes = {name: collections.defaultdict(set) for name in ENTRY}
items = 0
for line in open(sys.argv[1]):
    if not line.startswith('MONO_ITEM fn '):
        continue
    items += 1
    body = line[13:]
    for name, prefix in ENTRY.items():
        if body.startswith(prefix) and '{closure' not in body:
            if match := SHAPE.match(body[len(prefix):]):
                shapes[name][short(match[2])].add(int(match[1]))
print(f'functions {items}')
for name in ENTRY:
    print(f'{name} shapes {sum(map(len, shapes[name].values()))} fields {len(shapes[name])}')
for field in sorted(shapes['f4'], key=lambda f: (-len(shapes['f4'][f]), f)):
    counts = sorted(shapes['f4'][field])
    print(len(counts), field, ' '.join(map(str, counts)))
