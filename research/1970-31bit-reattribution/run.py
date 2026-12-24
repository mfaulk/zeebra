#!/usr/bin/env python3
"""Run a #1970 manifest by direct invocation, where `tools/bench-job` cannot (macOS).

    run.py MANIFEST OUT_DIR [--rss-gib 24] [--only SUBSTRING] [--no-compiler [--passes 3]]
    run.py --self-test

The manifest is the one `tools/bench-job submit` takes (`manifest.py plan`). It is validated by
`bench-job`'s own `validate`, the plan is `bench-job`'s own `expand` (instances in turn, arms
rotated one place per repetition), and each command line is the arm's argv with the manifest's
own paths in place of a job's copies. Nothing is pinned, reserved or checked for contamination,
so every figure is a development figure. An attempt is killed at the manifest's wall, or when
its resident set, polled by its own pid, passes `--rss-gib`.

OUT_DIR gets `attempts.jsonl` (one `tables.py` record per attempt, appended as each finishes;
attempts already there are skipped, so a stopped run resumes) and `raw/` (each stdout and stderr).

`--no-compiler` is the one start condition and the one contamination rule a shared laptop gets
(#1973): an attempt waits while a `rustc` of any session is running, and an attempt with one
running at 5% or more of its looks (one every 2 s) is recorded flagged, which `tables.py` drops,
and is tried again on the next of `--passes` passes over the plan. Every such record carries the
share as `compiler_share`. A compiler is found by its exact process name, never by command line.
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


# With `--no-compiler`: the share of an attempt's looks that may find a compiler running.
COMPILER_SHARE = 0.05


def command(m, cell):
    """The cell's command line: `bench-job`'s `argv` with the manifest's own files."""
    arm = next(a for a in m['arms'] if a['name'] == cell['arm'])
    inst = next(i for i in m['instances'] if i['name'] == cell['instance'])
    values = dict(inst.get('params', {}), instance=inst['name'],
                  inputs={k: v['path'] for k, v in inst['inputs'].items()},
                  workers=cell['workers'], seed=cell['seed'], rep=cell['rep'])
    return [arm['binary'], *(word.format_map(values) for word in arm['argv'])]


def key(cell):
    return '-'.join(str(cell[k]) for k in ('instance', 'arm', 'workers', 'rep')).replace('/', '_')


def resident_kb(pid):
    out = subprocess.run(['ps', '-o', 'rss=', '-p', str(pid)], capture_output=True, text=True).stdout
    return int(out) if out.strip().isdigit() else 0


def compiler_running():
    """Whether a `rustc` is running, of any session: by exact process name."""
    return subprocess.run(['pgrep', '-x', 'rustc'], capture_output=True).returncode == 0


def attempt(argv, raw, wall_s, rss_kb, watch=False):
    """(exit code, stop reason or None, wall ns, peak resident kB as polled, the share of looks
    that found a compiler running: one look every 2 s, and only with `watch`)."""
    peak, stop, seen, looks, polls = 0, None, 0, 0, 0
    with open(f'{raw}.stdout', 'w') as out, open(f'{raw}.stderr', 'w') as err:
        start = time.monotonic_ns()
        child = subprocess.Popen(argv, stdout=out, stderr=err)
        while child.poll() is None:
            time.sleep(0.2)
            peak = max(peak, resident_kb(child.pid))
            polls += 1
            if watch and polls % 10 == 1:
                looks += 1
                seen += compiler_running()
            if peak > rss_kb:
                stop = 'rss-limit'
            elif time.monotonic_ns() - start > wall_s * 10**9:
                stop = 'timeout'
            if stop:
                child.kill()
                child.wait()
        return child.returncode, stop, time.monotonic_ns() - start, peak, seen / looks if looks else 0.0


def run(a):
    m = json.loads(pathlib.Path(a.manifest).read_text())
    bj = plan.bench_job()
    bj.validate(m)
    out = pathlib.Path(a.out)
    (out / 'raw').mkdir(parents=True, exist_ok=True)
    journal = out / 'attempts.jsonl'
    # A flagged attempt is not done: the next pass tries its cell again.
    done = {(r['field'], r['row'], r['arm'], r['workers'], r['rep'])
            for r in (tables.iter_jsonl(journal) if journal.exists() else []) if not r['flagged']}
    cells = [c for c in bj.expand(m) if a.only is None or a.only in key(c)]
    limits = m['run']['limits']
    for turn in range(a.passes if a.no_compiler else 1):
        for index, cell in enumerate(cells, 1):
            field, row = cell['instance'].split('/')
            if (field, row, cell['arm'], cell['workers'], cell['rep']) in done:
                continue
            raw = out / 'raw' / (key(cell) + (f'-try{turn}' if turn else ''))
            waited = time.monotonic()
            while a.no_compiler and compiler_running():
                time.sleep(5)
            waited = time.monotonic() - waited
            load = os.getloadavg()[0]
            code, stop, wall_ns, peak, seen = attempt(command(m, cell), raw, limits['wall_seconds'],
                                                      a.rss_gib << 20, watch=a.no_compiler)
            record = tables.record_of('laptop', cell, pathlib.Path(f'{raw}.stdout').read_text(),
                                      exit=code, stop=stop, process_wall_ns=wall_ns,
                                      polled_peak_rss_kb=peak, load1=load, order=index)
            if a.no_compiler:
                beside = seen >= COMPILER_SHARE
                record.update(waited_s=round(waited, 1), compiler_share=round(seen, 3), flagged=beside,
                              reasons=[f'a compiler ran beside {seen:.0%} of the attempt'] if beside else [])
            if not record['flagged']:
                done.add((field, row, cell['arm'], cell['workers'], cell['rep']))
            with journal.open('a') as f:
                f.write(json.dumps(record, sort_keys=True) + '\n')
            state = 'FLAGGED' if record['flagged'] else 'complete' if record['complete'] else 'INCOMPLETE'
            print(f"{index}/{len(cells)} {key(cell)}: {state} {(record['ns'] or 0) / 1e9:.3f} s, "
                  f"load {load:.1f}", flush=True)


def self_test():
    m = dict(arms=[dict(name='a', binary='/bin/echo', argv=['--id', '{id}', '{inputs[record]}',
                                                           '--workers', '{workers}'])],
             instances=[dict(name='m31/eco-12', params=dict(id='eco-12@m31'),
                             inputs=dict(record=dict(path='/tmp/r.json')))])
    cell = dict(instance='m31/eco-12', arm='a', workers=8, seed=0, rep=2)
    assert command(m, cell) == ['/bin/echo', '--id', 'eco-12@m31', '/tmp/r.json', '--workers', '8']
    assert key(cell) == 'm31_eco-12-a-8-2'
    assert resident_kb(os.getpid()) > 0
    assert compiler_running() in (True, False)
    with tempfile.TemporaryDirectory() as tmp:
        code, stop, wall_ns, _, seen = attempt(['/bin/echo', 'x'], f'{tmp}/a', 60, 1 << 30)
        assert (code, stop, seen) == (0, None, 0.0) and wall_ns > 0
        assert pathlib.Path(f'{tmp}/a.stdout').read_text() == 'x\n'
    print('run.py: self-test passed')


def main():
    if sys.argv[1:] == ['--self-test']:
        return self_test()
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('manifest')
    p.add_argument('out')
    p.add_argument('--rss-gib', type=int, default=24)
    p.add_argument('--only', help='run only the cells whose key contains this')
    p.add_argument('--no-compiler', action='store_true',
                   help='wait while a rustc is running, and flag an attempt one ran beside')
    p.add_argument('--passes', type=int, default=3,
                   help='with --no-compiler, passes over the plan; a flagged attempt is tried again')
    run(p.parse_args())


if __name__ == '__main__':
    sys.exit(main())
