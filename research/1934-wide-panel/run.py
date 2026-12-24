#!/usr/bin/env python3
"""Run a #1934 manifest by direct invocation, where `tools/bench-job` cannot (macOS).

    run.py MANIFEST OUT_DIR [--rss-gib 24] [--only SUBSTRING]
    run.py --self-test

The manifest is the one `tools/bench-job submit` takes (`panel.py plan`). It is validated by
`bench-job`'s own `validate`, the plan is `bench-job`'s own `expand`, and each command line is the
arm's argv with the manifest's own paths in place of a job's copies. Nothing is pinned, reserved
or checked for contamination, so every time is a development figure. An attempt is killed at the
manifest's wall, or when its resident set, polled by its own pid, passes `--rss-gib`; an attempt
killed either way is recorded as not finished. The peak resident set is the kernel's own figure
for the child (`wait4`), not the poll.

OUT_DIR gets `attempts.jsonl` (one `tables.py` record per attempt, appended as each finishes;
attempts already there are skipped, so a stopped run resumes) and `raw/` (each stdout and stderr).
"""
import argparse
import json
import os
import pathlib
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import panel  # noqa: E402
import tables  # noqa: E402


def command(m, cell, out):
    """The cell's command line: `bench-job`'s `argv` with the manifest's own files."""
    arm = next(a for a in m['arms'] if a['name'] == cell['arm'])
    inst = next(i for i in m['instances'] if i['name'] == cell['instance'])
    values = dict(inst.get('params', {}), instance=inst['name'],
                  inputs={k: v['path'] for k, v in inst['inputs'].items()},
                  workers=cell['workers'], seed=cell['seed'], rep=cell['rep'],
                  rss_bytes=m['run']['limits'].get('rss_bytes'), heartbeat=str(out / f'{key(cell)}.beat'))
    return [arm['binary'], *(word.format_map(values) for word in arm['argv'])]


def key(cell):
    return '-'.join(str(cell[k]) for k in ('instance', 'arm', 'workers', 'rep')).replace('/', '_')


def resident_kb(pid):
    out = subprocess.run(['ps', '-o', 'rss=', '-p', str(pid)], capture_output=True, text=True).stdout
    return int(out) if out.strip().isdigit() else 0


def attempt(argv, raw, wall_s, rss_kb):
    """(exit code, stop reason or None, wall ns, peak resident bytes from the child's rusage)."""
    stop = None
    with open(f'{raw}.stdout', 'w') as out, open(f'{raw}.stderr', 'w') as err:
        start = time.monotonic_ns()
        child = subprocess.Popen(argv, stdout=out, stderr=err)
        while True:
            pid, status, usage = os.wait4(child.pid, os.WNOHANG)
            if pid:
                break
            time.sleep(0.02 if time.monotonic_ns() - start < 2 * 10**9 else 0.2)
            if stop is None:
                if time.monotonic_ns() - start > wall_s * 10**9:
                    stop = 'timeout'
                elif resident_kb(child.pid) > rss_kb:
                    stop = 'rss-limit'
                if stop:
                    child.kill()
        wall = time.monotonic_ns() - start
        child.returncode = os.waitstatus_to_exitcode(status)
        # ru_maxrss is bytes on macOS and kilobytes on Linux.
        peak = usage.ru_maxrss * (1 if sys.platform == 'darwin' else 1024)
        return child.returncode, stop, wall, peak


def run(a):
    m = json.loads(pathlib.Path(a.manifest).read_text())
    bj = panel.bench_job()
    bj.validate(m)
    out = pathlib.Path(a.out)
    (out / 'raw').mkdir(parents=True, exist_ok=True)
    journal = out / 'attempts.jsonl'
    done = {(r['instance'], r['arm'], r['workers'], r['rep'])
            for r in (tables.iter_jsonl(journal) if journal.exists() else [])}
    cells = [c for c in bj.expand(m) if a.only is None or a.only in key(c)]
    libraries = {arm['name']: arm['library'] for arm in m['arms']}
    limits = m['run']['limits']
    for index, cell in enumerate(cells, 1):
        if (cell['instance'], cell['arm'], cell['workers'], cell['rep']) in done:
            continue
        raw = out / 'raw' / key(cell)
        load = os.getloadavg()[0]
        code, stop, wall_ns, peak = attempt(command(m, cell, out / 'raw'), raw, limits['wall_seconds'],
                                            a.rss_gib << 20)
        record = tables.record_of('laptop', cell, libraries[cell['arm']],
                                  pathlib.Path(f'{raw}.stdout').read_text(), exit=code, stop=stop,
                                  process_wall_ns=wall_ns, peak_rss_bytes=peak, load1=load)
        with journal.open('a') as f:
            f.write(json.dumps(record, sort_keys=True) + '\n')
        print(f"{index}/{len(cells)} {key(cell)}: {record['status']} {(record['clock_ns'] or 0) / 1e9:.3f} s, "
              f"{peak / 2**20:.0f} MiB, load {load:.1f}", flush=True)


def self_test():
    m = dict(arms=[dict(name='a', binary='/bin/echo', argv=['--id', '{id}', '{inputs[record]}',
                                                           '--workers', '{workers}',
                                                           '--memory-ceiling', '{rss_bytes}'])],
             instances=[dict(name='babybear/eco-12', params=dict(id='eco-12@babybear'),
                             inputs=dict(record=dict(path='/tmp/r.json')))],
             run=dict(limits=dict(rss_bytes=7)))
    cell = dict(instance='babybear/eco-12', arm='a', workers=8, seed=0, rep=2)
    assert command(m, cell, pathlib.Path('/o')) == ['/bin/echo', '--id', 'eco-12@babybear', '/tmp/r.json',
                                                    '--workers', '8', '--memory-ceiling', '7']
    assert key(cell) == 'babybear_eco-12-a-8-2'
    assert resident_kb(os.getpid()) > 0
    import tempfile
    with tempfile.TemporaryDirectory() as tmp:
        code, stop, wall, peak = attempt(['/bin/echo', 'x'], f'{tmp}/e', 5, 1 << 30)
        assert (code, stop) == (0, None) and peak > 0 and open(f'{tmp}/e.stdout').read() == 'x\n'
        code, stop, wall, _ = attempt(['/bin/sleep', '30'], f'{tmp}/s', 1, 1 << 30)
        assert stop == 'timeout' and code != 0 and wall < 10 * 10**9
    print('run.py: self-test passed')


def main():
    if sys.argv[1:] == ['--self-test']:
        return self_test()
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('manifest')
    p.add_argument('out')
    p.add_argument('--rss-gib', type=int, default=24)
    p.add_argument('--only', help='run only the cells whose key contains this')
    run(p.parse_args())


if __name__ == '__main__':
    sys.exit(main())
