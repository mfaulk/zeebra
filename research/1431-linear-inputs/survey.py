#!/usr/bin/env python3
"""#1431 step 1: every SymbolicData polynomial system, by its number of linear generators.

    survey.py CHECKOUT SURVEY.jsonl CATALOG.json

Reads each `XMLResources/IntPS/*.xml` of a checkout at the revision `research/m34-public-corpus`
pins. `SURVEY.jsonl` gets one record per file, an unreadable file included, with the reason.
`CATALOG.json` gets the systems with at least `MIN_LINEAR` linear generators as corpus-instance-v1
records at 2^31 - 1, through the M34 importer's own parser and reduction.
"""
import json
import sys
import xml.etree.ElementTree as ET
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import m34_public_corpus as m34  # noqa: E402

MIN_LINEAR = 3
P31 = 2**31 - 1


def read(path):
    tree = ET.fromstring(path.read_bytes())
    variables = [v.strip() for v in (tree.findtext('vars') or '').split(',') if v.strip()]
    basis = tree.find('basis')
    if not variables or basis is None:
        raise ValueError('no variables or no basis')
    texts = [p.text.strip() for p in basis]
    return variables, texts, [m34.parse_integer_polynomial(t, variables) for t in texts]


def survey(variables, polynomials):
    linear = [p for p in polynomials if p and max(map(sum, p)) <= 1]
    # A generator in one variable, such as 625*D6 + 1143, fixes that variable to a number.
    fixing = [p for p in linear if sum(1 for e in p if sum(e)) == 1]
    return {'variables': len(variables), 'generators': len(polynomials), 'linear': len(linear),
            'fixing': len(fixing), 'degree': max((max(map(sum, p)) for p in polynomials if p), default=0)}


def main():
    checkout, survey_path, catalog_path = map(Path, sys.argv[1:])
    source = m34.json.loads(m34.PANEL.read_text())['sources']['symbolicdata']
    lines, records = [], []
    for path in sorted((checkout / source['path']).glob('*.xml')):
        try:
            variables, texts, polynomials = read(path)
        except (ValueError, ET.ParseError, AttributeError) as error:
            lines.append({'system': path.stem, 'unread': str(error)[:120]})
            continue
        row = {'system': path.stem, **survey(variables, polynomials)}
        lines.append(row)
        if row['linear'] < MIN_LINEAR:
            continue
        entry = {'variables': variables, 'equations': texts, 'license': source['license'],
                 'revision': source['revision'],
                 'url': f'{source["url"]}/blob/{source["revision"]}/{source["path"]}/{path.name}'}
        problem = {'id': path.stem, 'formulation_id': f'symbolicdata/{path.stem}',
                   'source_id': f'symbolicdata/{path.stem}', 'family_id': f'sd/{path.stem.lower()}',
                   'family_parameters': {'n': len(variables)}}
        records.append(m34.reduce_record(problem, entry, 'p31', P31))
    survey_path.write_text(''.join(json.dumps(r, sort_keys=True) + '\n' for r in lines))
    catalog_path.write_text(m34.dump_catalog(records))
    unread = sum('unread' in r for r in lines)
    print(f'{len(lines)} files, {unread} unread, {len(records)} with {MIN_LINEAR} or more linear generators')


if __name__ == '__main__':
    main()
