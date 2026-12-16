#!/usr/bin/env python3
"""Write the four bilinear input records of #2137's validation and check them against M43's.

    inputs.py [--out DIR]

The catalog is #2156's (`research/2156-ranked-cascade/catalog.json.gz`, #2147's generator). Where M43
kept a record of the same row (4x12 at BabyBear, 8x8 at both fields) the two must be equal as JSON apart from the `generator` and `source` stamps, so
Z0's old reads and these arms read one input. 4x12 at Goldilocks has no M43 record and is the
catalog's alone. One file per row, a one-element list as `m34_matrix --catalog` reads it. Prints the
path, SHA-256 and normalized-equation digest of each row as JSON.
"""
import argparse
import gzip
import hashlib
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
CATALOG = HERE.parent / '2156-ranked-cascade' / 'catalog.json.gz'
JOBS = pathlib.Path('/buildcache/bench-jobs')
# row id -> (instance name, M43 record to be equal to, or None)
ROWS = {
    'bilinear-4x12-s1@babybear': ('babybear/bilinear-4x12-s1',
                                  JOBS / '0edb1713f692/inputs/babybear__bilinear-4x12-s1/record/record.json'),
    'bilinear-4x12-s1@goldilocks': ('goldilocks/bilinear-4x12-s1', None),
    'bilinear-8x8-s1@babybear': ('babybear/bilinear-8x8-s1',
                                 JOBS / 'e437cb18abf0/inputs/babybear__bilinear-8x8-s1/record/record.json'),
    'bilinear-8x8-s1@goldilocks': ('goldilocks/bilinear-8x8-s1',
                                   JOBS / '1a2e8a2d75b0/inputs/goldilocks__bilinear-8x8-s1/record/record.json'),
}


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('--out', default='/buildcache/cargo-target/zeebra-2137/inputs')
    a = p.parse_args()
    catalog = {row['id']: row for row in json.load(gzip.open(CATALOG))}
    out = {}
    for rid, (name, m43) in ROWS.items():
        row = catalog[rid]
        if m43 is not None:
            old = json.loads(m43.read_text())
            drop = ('generator', 'source')  # provenance of the run that wrote the file, not of the system
            if [{k: v for k, v in x.items() if k not in drop} for x in old] != [{k: v for k, v in row.items() if k not in drop}]:
                raise SystemExit(f'{rid}: the catalog row differs from M43 record {m43}')
        path = pathlib.Path(a.out) / name.replace('/', '__') / 'record.json'
        path.parent.mkdir(parents=True, exist_ok=True)
        text = json.dumps([row], separators=(',', ':'))
        path.write_text(text)
        out[name] = dict(id=rid, path=str(path), sha256=hashlib.sha256(text.encode()).hexdigest(),
                         equals_m43=str(m43) if m43 else None)
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
