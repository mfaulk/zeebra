#!/usr/bin/env python3
"""Read one verified point from the lex basis a completed `lex_arm.py` attempt kept (#2278).

    point_from_reply.py --reply DIR/reply.json --record record.json --roots flint-primitives-driver

The extraction and the verifier are `tools/external/point_pipeline.py`'s, the ones its grobx arm
runs after the driver replies. This step is outside the arm's clock: its times are a development
read on unreserved CPUs and are reported apart from the solve.
"""
import argparse
import hashlib
import json
import pathlib
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
sys.path.insert(0, str(ROOT / 'tools' / 'external'))
import point_pipeline as pp  # noqa: E402


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('--reply', required=True)
    p.add_argument('--record', required=True)
    p.add_argument('--roots', required=True)
    a = p.parse_args()
    record = json.loads(pathlib.Path(a.record).read_text())[0]
    reply = json.loads(pathlib.Path(a.reply).read_text())
    prime, variables = int(record['field']['characteristic']), record['variables']
    name, accepts, statement_point = pp.verifier(record)
    out = dict(schema='point-from-reply-2278-v1', id=record['id'], verifier=name,
               reply_sha256=hashlib.sha256(pathlib.Path(a.reply).read_bytes()).hexdigest(),
               basis_text_sha256=hashlib.sha256(reply['basis'].encode()).hexdigest(),
               solve_ns=reply['solve_ns'], roots=a.roots)
    clock = time.monotonic_ns()
    basis = pp.parse_lex_basis(reply['basis'], variables, prime)
    out.update(parse_ns=time.monotonic_ns() - clock, basis_elements=len(basis))
    extraction, check, candidates = 0, 0, 0
    with tempfile.TemporaryDirectory() as scratch:
        def roots(f):
            nonlocal extraction
            tick = time.monotonic_ns()
            try:
                return pp.flint_roots(f, prime, a.roots, scratch)
            finally:
                extraction += time.monotonic_ns() - tick

        clock = time.monotonic_ns()
        for point in pp.lex_points(basis, len(variables), prime, roots):
            candidates += 1
            mapped = statement_point(point)
            tick = time.monotonic_ns()
            ok = accepts(mapped)
            check += time.monotonic_ns() - tick
            if ok:
                whole = time.monotonic_ns() - clock
                out.update(outcome='verified-point', point=[str(x) for x in point], candidates=candidates,
                           mutations_rejected=pp.mutations_rejected(accepts, mapped, prime),
                           extraction_ns=extraction, check_ns=check, reconstruction_ns=whole - extraction - check)
                print(json.dumps(out))
                return 0
    out.update(outcome='rejected-point' if candidates else 'no-base-field-point', candidates=candidates,
               extraction_ns=extraction, check_ns=check)
    print(json.dumps(out))
    return 1


if __name__ == '__main__':
    sys.exit(main())
