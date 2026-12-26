#!/usr/bin/env python3
"""Check the points Zeebra's point attempts returned against the input, outside the engine (#2278).

    point_check.py --attempts records/zeebra-attempts.jsonl --record record.json \
        [--comparand records/point-from-reply.json]

For every attempt of the record's row that replied with coordinates: the row's reference
implementation (`point_pipeline.verifier`, the one the comparand's point was checked by) must
accept the point and reject each one-coordinate mutation, and the point must be a zero of every
equation of the record. `--comparand` adds whether it is the point read from the comparand's basis.
"""
import argparse
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
sys.path.insert(0, str(ROOT / 'tools' / 'external'))
import point_pipeline as pp  # noqa: E402


def zero_of(record, point, p):
    for equation in record['equations']:
        total = 0
        for term in equation:
            value = int(term['coefficient'][0])
            for x, e in zip(point, term['exponents']):
                if e:
                    value = value * pow(x, e, p) % p
            total += value
        if total % p:
            return False
    return True


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('--attempts', required=True)
    p.add_argument('--record', required=True)
    p.add_argument('--comparand')
    a = p.parse_args()
    record = json.loads(pathlib.Path(a.record).read_text())[0]
    prime = int(record['field']['characteristic'])
    name, accepts, statement_point = pp.verifier(record)
    comparand = json.loads(pathlib.Path(a.comparand).read_text())['point'] if a.comparand else None
    out, ok = [], True
    for line in pathlib.Path(a.attempts).read_text().splitlines():
        attempt = json.loads(line)
        reply = attempt.get('record') or {}
        if reply.get('id') != record['id'] or not reply.get('coordinates'):
            continue
        point = [int(x) for x in reply['coordinates']]
        mapped = statement_point(point)
        row = dict(attempt=attempt['attempt'], point=[str(x) for x in point], verifier=name,
                   accepted=bool(accepts(mapped)), mutations_rejected=pp.mutations_rejected(accepts, mapped, prime),
                   zero_of_every_equation=zero_of(record, point, prime), engine_point_verified=reply.get('point_verified'),
                   equals_comparand_point=None if comparand is None else [str(x) for x in point] == comparand)
        ok = ok and row['accepted'] and row['mutations_rejected'] and row['zero_of_every_equation']
        out.append(row)
    print(json.dumps(dict(schema='point-check-2278-v1', id=record['id'], checked=len(out), all_verified=ok and bool(out),
                          attempts=out), indent=1))
    return 0 if ok and out else 1


if __name__ == '__main__':
    sys.exit(main())
