#!/usr/bin/env python3
"""One grobx attempt at a lex basis under a tier's limits, with a typed outcome (#2278).

    lex_arm.py --request REQ.json --driver grobx-driver --id ROW --workers W --wall-s S \
        --output-grace-s G --rss-bytes B --tier selected --work-dir DIR

`examples/comparand_arm` reads grevlex (`T-GB`) rows only. This is the same rule (#2163,
`src/grobner/external/tier_arm.rs`) for a converting row: the wall bounds the driver's solve, which
under `order: lex` is the whole lex computation. At the wall the driver's `announce_solve` stream
is read; a solve that has not returned is killed there (`timeout`, `solve_returned: false`), and
one that has gets the grace to write its reply. Standard library only, so the pinned copy runs
alone. The reply and the announcements stay in `--work-dir`.
"""
import argparse
import hashlib
import json
import os
import pathlib
import re
import signal
import subprocess
import sys
import time

SCHEMA = 'lex-arm-2278-v1'
SELECTION = {'completed': 'complete', 'timeout': 'time-stop', 'memory': 'memory-refusal',
             'output-unfinished': 'output-unfinished'}


def sha(path):
    digest = hashlib.sha256()
    with open(path, 'rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            digest.update(block)
    return digest.hexdigest()


def status_bytes(pid, key):
    try:
        for line in pathlib.Path(f'/proc/{pid}/status').read_text().splitlines():
            if line.startswith(key + ':'):
                return int(line.split()[1]) * 1024
    except (OSError, ValueError, IndexError):
        pass
    return None


def solve_seen(events):
    """What the driver's announcements say: (announced, stopped, solve_ns of a returned solve)."""
    announced, stopped, returned = False, False, None
    for line in events.splitlines():
        try:
            event = json.loads(line)
        except ValueError:
            continue
        if not isinstance(event, dict):
            continue
        if event.get('event') == 'solve_started':
            announced = True
        elif event.get('event') == 'solve_returned':
            stopped = event.get('stopped') is not None
            returned = None if stopped else event.get('solve_ns')
    return announced, stopped, returned


def supervise(argv, cwd, reply, events, wall_s, grace_s, rss_bytes, poll_s=0.05):
    """Run argv to its exit, the wall, the end of the grace or the ceiling."""
    start = time.monotonic_ns()
    with open(reply, 'wb') as out, open(events, 'wb') as err:
        child = subprocess.Popen(argv, cwd=cwd, stdout=out, stderr=err, start_new_session=True)
    peak, timed_out, memory_limited, in_grace, usage, status = 0, False, False, False, None, None

    def kill():
        try:
            os.killpg(child.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass

    while True:
        pid, status, usage = os.wait4(child.pid, os.WNOHANG)
        if pid:
            break
        peak = max(peak, status_bytes(child.pid, 'VmHWM') or 0)
        elapsed = (time.monotonic_ns() - start) / 1e9
        if rss_bytes and peak > rss_bytes:
            memory_limited = True
        elif elapsed > wall_s and not in_grace:
            _, _, returned = solve_seen(pathlib.Path(events).read_text(errors='replace'))
            if returned is not None and returned <= wall_s * 1e9:
                in_grace = True
            else:
                timed_out = True
        elif elapsed > wall_s + grace_s:
            timed_out = True
        if memory_limited or timed_out:
            kill()
            _, status, usage = os.wait4(child.pid, 0)
            break
        time.sleep(poll_s)
    wall = time.monotonic_ns() - start
    code = child.returncode = os.waitstatus_to_exitcode(status)
    return dict(wall_ns=wall, exit_code=code, timed_out=timed_out, memory_limited=memory_limited,
                peak=max(peak, usage.ru_maxrss * 1024))


def report_stages(report):
    """grobx's report in ns, as `point_pipeline.py` reads it: grevlex runs and the FGLM change."""
    basis = sum(float(t) for t in re.findall(r' ran number=\d+ .*?\btime=([0-9.]+)', report))
    fglm = re.search(r' fglm verdict=\S+ staircase=(\d+) find=([0-9.]+) change=([0-9.]+)', report)
    out = dict(basis_ns=int(basis * 1e9))
    if fglm:
        out.update(conversion_ns=int((float(fglm[2]) + float(fglm[3])) * 1e9), quotient_dimension=int(fglm[1]))
    return out


def classify(process, seen, reply, a):
    """(outcome, limit, detail), by `tier_arm::classify`'s rule."""
    announced, stopped, returned = seen
    if process['memory_limited']:
        return 'memory', f'rss_bytes={a.rss_bytes}', f'the supervisor stopped it at {process["peak"]} resident bytes'
    if process['timed_out']:
        if returned is not None and returned <= a.wall_s * 1e9:
            return ('output-unfinished', f'output_grace_seconds={a.output_grace_s}',
                    'the solve returned inside the wall; the supervisor stopped the process at the end of its output grace')
        if not announced and not stopped:
            return 'error', None, 'the supervisor stopped it at the wall and grobx-driver had announced no solve'
        return 'timeout', f'wall_seconds={a.wall_s}', 'the supervisor stopped it at the wall, its solve not returned'
    if process['exit_code'] != 0:
        return 'error', None, f'exit {process["exit_code"]}'
    if reply is None:
        return 'error', None, "grobx-driver's reply is not JSON"
    stop = reply.get('stopped')
    if stop is None:
        return 'completed', None, None
    if stop == 'deadline':
        return 'timeout', f'wall_seconds={a.wall_s}', 'grobx stopped at its own deadline'
    if stop == 'memory':
        return 'memory', f'rss_bytes={a.rss_bytes}', 'grobx stopped at its own memory budget'
    return 'error', None, f'grobx stopped: {stop}'


def attempt(a):
    request = json.loads(pathlib.Path(a.request).read_text())
    expected = dict(order='lex', workers=a.workers, wall_ns=a.wall_s * 10**9, rss_bytes=a.rss_bytes,
                    announce_solve=True, mode='raw', exact_reduction=True)
    wrong = {k: request.get(k) for k, v in expected.items() if request.get(k) != v}
    out = dict(schema=SCHEMA, id=a.id, arm='grobx', task='lex', workers=a.workers, tier=a.tier,
               characteristic=str(request.get('modulus')), variables=len(request.get('variables') or ()),
               limits=dict(wall_seconds=a.wall_s, output_grace_seconds=a.output_grace_s, rss_bytes=a.rss_bytes),
               request_sha256=sha(a.request), digest_only=bool(request.get('digest_only')),
               engine_clock='solve_ns')
    if wrong:
        return dict(out, outcome='error', limit=None, detail=f'the request does not state this arm: {wrong}')
    if not os.access(a.driver, os.X_OK):
        return dict(out, outcome='error', limit=None, detail=f'{a.driver} is unavailable')
    work = pathlib.Path(a.work_dir)
    work.mkdir(parents=True, exist_ok=True)
    reply_path, events_path = work / 'reply.json', work / 'events.log'
    process = supervise([a.driver, a.request], work, reply_path, events_path, a.wall_s, a.output_grace_s,
                        a.rss_bytes)
    events = events_path.read_text(errors='replace')
    seen = solve_seen(events)
    try:
        reply = json.loads(reply_path.read_text())
        reply = reply if isinstance(reply, dict) else None
    except ValueError:
        reply = None
    outcome, limit, detail = classify(process, seen, reply, a)
    if outcome == 'error' and detail and detail.startswith('exit'):
        detail += ': ' + events.strip()[-300:]
    announced, stopped, returned = seen
    if reply is not None:
        solve_returned = reply.get('stopped') is None
        solve = reply.get('solve_ns') if solve_returned else None
    else:
        solve_returned = (returned is not None) if (announced or stopped or returned is not None) else None
        solve = returned
    completed = outcome == 'completed'
    reply = reply or {}
    stages = {k: reply[k] for k in ('parse_ns', 'solve_ns', 'basis_m33_ns') if isinstance(reply.get(k), int)}
    if not stages and returned is not None:
        stages = dict(solve_ns=returned)
    out.update(outcome=outcome, limit=limit, detail=detail, process_wall_ns=process['wall_ns'],
               engine_solve_ns=solve, engine_stages=stages, solve_returned=solve_returned,
               peak_rss_bytes=max(process['peak'], reply.get('kernel_peak_rss_bytes') or 0),
               call_peak_rss_bytes=reply.get('call_peak_rss_bytes'),
               basis_sha256=reply.get('basis_reduced_v1') if completed else None,
               basis_bytes=(reply.get('basis_bytes') or (len(reply['basis']) if isinstance(reply.get('basis'), str) else None))
               if completed else None,
               report_stages=report_stages(reply.get('report') or '') if reply.get('report') else None,
               lex_route=reply.get('lex_route'), grobx_order=reply.get('grobx_order'),
               guarantee=reply.get('guarantee'), version=reply.get('version'), build=reply.get('build'),
               driver_sha256=sha(a.driver), command=f'{a.driver} {a.request}', work_dir=str(work))
    if outcome in SELECTION:
        out.update(selection_outcome=SELECTION[outcome], reason=detail)
    return out


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('--request', required=True)
    p.add_argument('--driver', required=True)
    p.add_argument('--id', required=True)
    p.add_argument('--workers', type=int, required=True)
    p.add_argument('--wall-s', type=int, required=True)
    p.add_argument('--output-grace-s', type=int, required=True)
    p.add_argument('--rss-bytes', type=int, required=True)
    p.add_argument('--tier', required=True)
    p.add_argument('--work-dir', required=True)
    a = p.parse_args(argv)
    record = attempt(a)
    print(json.dumps(record), flush=True)
    return 2 if record['outcome'] == 'error' else 0


if __name__ == '__main__':
    sys.exit(main())
