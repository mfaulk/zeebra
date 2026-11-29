#!/usr/bin/env python3
"""#1188 Mac development probe (unpinned, no RSS, decides nothing).

    mac_probe.py PIPELINE GROBX_DRIVER OUT.jsonl [REPS]

Zeebra's direct F4-lex, its grevlex-then-convert pipeline (`adaptive`) and the default planner
(`planned`, one point) against grobx's two lex routes, on #1039's panel at one worker. Arms are
interleaved per repetition. An arm that hits the cap or a stop is not repeated on that row. One
JSON line per attempt.
"""
import json
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '1039-wiedemann-lex'))
import probe  # noqa: E402

P16, P31 = 65537, 2147483647
ROWS = [('wd-4-10', P16), ('wdsq-4-10', P16), ('wd-6-6', P16), ('wd-3-30', P16), ('wd-4-12', P31),
        ('wdsq-5-6', P16), ('wdns-4-10', P16), ('wdnr-4-10', P16), ('wd-5-10', P16), ('wd-4-6', P16),
        ('cyclic-7', P16), ('katsura-11', P16), ('pquad-10-1', P16)]
ARMS = ('direct-lex', 'adaptive', 'planned', 'grobx', 'grobx-f4lex')
CAP = 300


def run(argv):
    t = time.perf_counter()
    try:
        p = subprocess.run(argv, capture_output=True, text=True, timeout=CAP + 5)
        return p.returncode, p.stdout, p.stderr, time.perf_counter() - t
    except subprocess.TimeoutExpired:
        return None, '', 'timeout', time.perf_counter() - t


def main():
    pipeline, driver, out = sys.argv[1], sys.argv[2], Path(sys.argv[3])
    reps = int(sys.argv[4]) if len(sys.argv) > 4 else 3
    scratch = out.parent / 'mac-probe-inputs'
    scratch.mkdir(exist_ok=True)
    with out.open('a') as f:
        for row, mod in ROWS:
            rc, so, se, _ = run([pipeline, '--family', row, '--modulus', str(mod), '--input-only'])
            assert rc == 0, se
            case = json.loads(so)
            cpath = scratch / f'{row}.case.json'
            cpath.write_text(json.dumps(case))
            censored = set()
            for rep in range(reps):
                for arm in ARMS:
                    if arm in censored:
                        continue
                    if arm.startswith('grobx'):
                        route = 'f4' if arm.endswith('f4lex') else 'auto'
                        req = probe.grobx_request(case, 'raw', CAP, 16 * 2**30, route)
                        req['digest_only'] = True
                        rpath = scratch / f'{row}.{route}.json'
                        rpath.write_text(json.dumps(req))
                        rc, so, se, wall = run([driver, str(rpath)])
                        raw = json.loads(so) if rc == 0 and so.strip() else {}
                        rec = dict(arm=arm, rc=rc, wall_s=wall, solve_ns=raw.get('solve_ns'),
                                   stopped=raw.get('stopped'), basis_m33=raw.get('basis_m33'),
                                   stages=probe.grobx_stages(raw.get('report') or ''))
                        done = rc == 0 and not raw.get('stopped')
                    else:
                        rc, so, se, wall = run([pipeline, '--input', str(cpath), '--arm', arm,
                                                '--workers', '1', '--wall-s', str(CAP),
                                                '--budget', 'lifted'])
                        report = json.loads(so) if rc == 0 and so.strip() else {}
                        rec = dict(arm=arm, rc=rc, wall_s=wall, report=report)
                        done = report.get('status') == 'complete'
                    if not done:
                        censored.add(arm)
                    if rc != 0:
                        rec['stderr'] = se[-300:]
                    rec.update(row=row, modulus=mod, rep=rep, input_digest=case.get('digest'))
                    f.write(json.dumps(rec, sort_keys=True) + '\n')
                    f.flush()
                    print(row, rep, arm, rc, round(wall, 3), 'done' if done else 'censored',
                          flush=True)


if __name__ == '__main__':
    main()
