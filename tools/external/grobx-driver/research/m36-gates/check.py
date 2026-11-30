#!/usr/bin/env python3
"""#1332 item 4: the control arms' bases equal the default route's by digest, on small controls.

    check.py --stock BIN --gated BIN [--rows N] > table.md

Runs the smallest N rows of the M34 public corpus through grobx's default route, its public
plain-only route (`signatures: false`, the stock binary) and the gated build, compares their
`basis_m33` digests and applies the observed-mode check (`observe.py`) to every reply. Exits 1 on
any disagreement or refusal. Times are not read: this is a correctness check.
"""
import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / 'tools'))
import observe  # noqa: E402
import m34_public_corpus as public  # noqa: E402

ARMS = (('grobx', 'stock', {}), ('grobx-plain', 'stock', {'signatures': False}), ('grobx-gated', 'gated', {}))


def solve(binary, request):
    with tempfile.NamedTemporaryFile('w', suffix='.json') as f:
        json.dump(request, f)
        f.flush()
        done = subprocess.run([binary, f.name], capture_output=True, timeout=600)
    if done.returncode:
        return None, done.stderr.decode(errors='replace').strip()[-200:]
    return json.loads(done.stdout.decode().strip().splitlines()[-1]), None


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--stock', required=True)
    p.add_argument('--gated', required=True)
    p.add_argument('--rows', type=int, default=12)
    a = p.parse_args()
    catalog = json.loads((ROOT / 'research/m34-public-corpus/catalog.json').read_text())
    rows = sorted(catalog, key=lambda r: (len(json.dumps(r)), r['id']))[:a.rows]
    binaries = dict(stock=a.stock, gated=a.gated)
    print('| Row | Arm | Run modes | Draws | Digest | Check |\n|---|---|---|--:|---|---|')
    failed = 0
    for record in rows:
        base = dict(variables=record['variables'], modulus=int(record['field']['characteristic']),
                    order='grevlex', workers=1, mode='raw', digest_only=True, wall_ns=60 * 10**9,
                    rss_bytes=4 << 30, generators=public.generator_texts(record))
        digests = set()
        for arm, build, keys in ARMS:
            reply, error = solve(binaries[build], dict(base, **keys))
            if reply is None:
                failed += 1
                print(f'| `{record["id"]}` | {arm} | | | | error: {error} |')
                continue
            reason = 'stopped' if reply.get('stopped') else observe.observed(arm, reply)
            modes = sorted({f'{r.get("engine")}/{r.get("reduce")}' for r in observe.run_lines(reply['report'])})
            draws = (reply.get('research_gates') or {}).get('draws', '')
            digests.add(reply.get('basis_m33'))
            failed += reason is not None
            print(f'| `{record["id"]}` | {arm} | {", ".join(modes)} | {draws} | `{str(reply.get("basis_m33"))[:12]}` '
                  f'| {reason or "ok"} |')
        if len(digests) != 1:
            failed += 1
            print(f'| `{record["id"]}` | | | | | **digests disagree** |')
    print(f'\n{len(rows)} rows, {failed} failures.')
    sys.exit(1 if failed else 0)


if __name__ == '__main__':
    main()
