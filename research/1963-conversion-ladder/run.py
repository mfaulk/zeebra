#!/usr/bin/env python3
"""Run a #1963 manifest by direct invocation, where `tools/bench-job` cannot (macOS).

    run.py MANIFEST OUT_DIR [--only SUBSTRING]
    run.py --self-test

The manifest is the one `tools/bench-job submit` takes (`manifest.py plan`). It is validated by
`bench-job`'s own `validate`, the plan is `bench-job`'s own `expand` (instances in turn, arms
rotated one place per repetition), and each command line is the arm's argv with the manifest's
own paths in place of a job's copies. Nothing is pinned, reserved or checked for contamination,
so every figure is a development figure. An attempt is killed at the manifest's wall, or when
its resident set, polled by its own pid, passes the manifest's `rss_bytes`.

Peak RSS is the child's own `ru_maxrss` from `wait4`, the figure `/usr/bin/time -l` prints:
`m34_matrix` reports none on macOS and grobx-driver reads `/proc`.

OUT_DIR gets `attempts.jsonl` (one `tables.py` record per attempt, appended as each finishes;
attempts already there are skipped, so a stopped run resumes) and `raw/` (each stdout and stderr).
"""
import argparse
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import time

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import manifest as plan  # noqa: E402
import tables  # noqa: E402

# `ru_maxrss` is bytes on macOS and kilobytes on Linux.
MAXRSS_UNIT = 1 if sys.platform == 'darwin' else 1024


def command(m, cell):
    """The cell's command line: `bench-job`'s `argv` with the manifest's own files."""
    arm = next(a for a in m['arms'] if a['name'] == cell['arm'])
    inst = next(i for i in m['instances'] if i['name'] == cell['instance'])
    values = dict(inst.get('params', {}), instance=inst['name'],
                  inputs={k: v['path'] for k, v in inst['inputs'].items()},
                  workers=cell['workers'], seed=cell['seed'], rep=cell['rep'],
                  rss_bytes=m['run']['limits'].get('rss_bytes'),
                  wall_seconds=m['run']['limits']['wall_seconds'])
    return [arm['binary'], *(word.format_map(values) for word in arm['argv'])]


def key(cell):
    return '-'.join(str(cell[k]) for k in ('instance', 'arm', 'workers', 'rep')).replace('/', '_')


def resident_bytes(pid):
    out = subprocess.run(['ps', '-o', 'rss=', '-p', str(pid)], capture_output=True, text=True).stdout
    return int(out) * 1024 if out.strip().isdigit() else 0


def attempt(argv, raw, wall_s, rss_bytes):
    """(exit code, stop reason or None, wall ns, the child's peak RSS in bytes)."""
    stop = None
    with open(f'{raw}.stdout', 'w') as out, open(f'{raw}.stderr', 'w') as err:
        start = time.monotonic_ns()
        child = subprocess.Popen(argv, stdout=out, stderr=err)
        while True:
            pid, status, usage = os.wait4(child.pid, os.WNOHANG)
            if pid:
                break
            time.sleep(0.05)
            if stop is None:
                if rss_bytes and resident_bytes(child.pid) > rss_bytes:
                    stop = 'rss-limit'
                elif time.monotonic_ns() - start > wall_s * 10**9:
                    stop = 'timeout'
                if stop:
                    child.kill()
        wall = time.monotonic_ns() - start
        child.returncode = os.waitstatus_to_exitcode(status)
        return child.returncode, stop, wall, usage.ru_maxrss * MAXRSS_UNIT


def run(a):
    m = json.loads(pathlib.Path(a.manifest).read_text())
    bj = plan.bench_job()
    bj.validate(m)
    out = pathlib.Path(a.out)
    (out / 'raw').mkdir(parents=True, exist_ok=True)
    journal = out / 'attempts.jsonl'
    source = m['context']['job']
    done = {tables.cell_key(r) for r in (tables.iter_jsonl(journal) if journal.exists() else [])}
    cells = [c for c in bj.expand(m) if a.only is None or a.only in key(c)]
    limits = m['run']['limits']
    rings = {i['name']: tables.ring_of(i['inputs']['frozen']['path']) for i in m['instances']}
    lineage = {i['name']: i['lineage'] for i in m['instances']}
    for index, cell in enumerate(cells, 1):
        if (source, cell['instance'], cell['arm'], cell['workers'], cell['rep']) in done:
            continue
        raw = out / 'raw' / key(cell)
        load = os.getloadavg()[0]
        code, stop, wall_ns, peak = attempt(command(m, cell), raw, limits['wall_seconds'],
                                            limits.get('rss_bytes'))
        record = tables.record_of(source, cell, pathlib.Path(f'{raw}.stdout').read_text(),
                                  pathlib.Path(f'{raw}.stderr').read_text(), rings[cell['instance']],
                                  lineage[cell['instance']], exit=code, stop=stop,
                                  process_wall_ns=wall_ns, peak_rss_bytes=peak, load1=load, order=index,
                                  rss_limit_bytes=limits.get('rss_bytes'),
                                  wall_limit_s=limits['wall_seconds'])
        with journal.open('a') as f:
            f.write(json.dumps(record, sort_keys=True) + '\n')
        print(f"{index}/{len(cells)} {key(cell)}: {'complete' if record['complete'] else 'INCOMPLETE'} "
              f"{(record['conversion_ns'] or 0) / 1e9:.3f} s conversion, "
              f"{peak / 2**30:.2f} GiB, load {load:.1f}", flush=True)


def self_test():
    m = dict(arms=[dict(name='a', binary='/bin/echo', argv=['--id', '{frozen_id}', '{inputs[frozen]}',
                                                           '--workers', '{workers}', '{rss_bytes}'])],
             instances=[dict(name='w59/r7', params=dict(id='r7@w59', frozen_id='frozen-r7@w59'),
                             inputs=dict(frozen=dict(path='/tmp/f.json')))],
             run=dict(limits=dict(rss_bytes=7, wall_seconds=60)))
    cell = dict(instance='w59/r7', arm='a', workers=8, seed=0, rep=2)
    assert command(m, cell) == ['/bin/echo', '--id', 'frozen-r7@w59', '/tmp/f.json', '--workers', '8', '7']
    assert key(cell) == 'w59_r7-a-8-2'
    assert resident_bytes(os.getpid()) > 0
    with tempfile.TemporaryDirectory() as scratch:
        code, stop, wall, peak = attempt(['/bin/sh', '-c', 'echo out; exit 3'], f'{scratch}/a', 60, None)
        assert (code, stop) == (3, None) and wall > 0 and peak > 0
        assert pathlib.Path(f'{scratch}/a.stdout').read_text() == 'out\n'
        code, stop, _, _ = attempt(['/bin/sleep', '30'], f'{scratch}/b', 0, None)
        assert stop == 'timeout' and code != 0
    print('run.py: self-test passed')


def main():
    if sys.argv[1:] == ['--self-test']:
        return self_test()
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('manifest')
    p.add_argument('out')
    p.add_argument('--only', help='run only the cells whose key contains this')
    run(p.parse_args())


if __name__ == '__main__':
    sys.exit(main())
