#!/usr/bin/env python3
"""The msolve and Singular job of the cryptographic-field read (#1705).

    comparands.py manifest --catalog catalog.json --inputs DIR --cli BIN --msolve BIN \
        --singular BIN --agent ID > manifest.json
    comparands.py extract JOB_DIR --inputs DIR --out records.jsonl.gz

#1351's task T1 (a reduced Gröbner basis, exact against exact) on #1189's structured rows at the
three 31-bit fields, which are below msolve's and Singular's 2^31 bound. Inputs, command lines and
answer digests are #1351's (`../1351-small-prime-panel/panel.py`), as M40's msolve read used them;
the Zeebra command line is M40's F binary from that read, checked by hash.
"""
import argparse
import importlib.util
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve()
spec = importlib.util.spec_from_file_location(
    'panel', HERE.parents[1] / '1351-small-prime-panel' / 'panel.py')
panel = importlib.util.module_from_spec(spec)
spec.loader.exec_module(panel)

CATALOG_SHA256 = 'fe3a480f13631060'
F = '420b39ee2a105c5691c733ea9aff6201eddcd061'
CLI_SHA256_PREFIX = 'cdccb0f0421c0862'      # M40 I's `zeebra` (job 5edaf7a5341e)
MSOLVE_SHA256_PREFIX = '557470de2e13aaa2'   # msolve 0.11.0, as M40 I ran it
FIELDS = ('babybear', 'koalabear', 'm31')
TASK = 'T1'
ARMS = {'zeebra-adaptive': (1, 8), 'msolve-exact': (1, 8), 'singular': (1,)}


def manifest(a):
    if not panel.sha(a.catalog).startswith(CATALOG_SHA256):
        sys.exit(f"{a.catalog} is not #1189's catalog")
    if not panel.sha(a.cli).startswith(CLI_SHA256_PREFIX):
        sys.exit(f"{a.cli} is not M40's F command line")
    if not panel.sha(a.msolve).startswith(MSOLVE_SHA256_PREFIX):
        sys.exit(f"{a.msolve} is not M40's msolve 0.11.0")
    records = [r for r in json.loads(pathlib.Path(a.catalog).read_text())
               if r['id'].split('@')[1] in FIELDS]
    instances = []
    for record in records:
        row, field = record['id'].split('@')
        d = pathlib.Path(a.inputs, field, row)
        panel.write_inputs(record, d)
        files = dict(record='record.json', ms='in.ms', t1='t1.sing')
        instances.append(dict(name=f'{field}/{row}', params=dict(id=record['id']),
                              inputs={k: dict(path=str(d / f), sha256=panel.sha(d / f))
                                      for k, f in files.items()}))
    binaries = dict(zeebra=a.cli, msolve=a.msolve, singular=a.singular)
    arms = []
    for name, workers in ARMS.items():
        declared = panel.ARMS[name]
        if declared['library'] == 'zeebra':
            commit = F
            build = dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                         recipe=f'git archive {F} | tar -x; cargo build --release --features '
                                'external-runners --bin zeebra (M40 I, job 5edaf7a5341e)')
        else:
            commit = declared['commit']
            build = dict(profile='release', flags='as provisioned', recipe=declared['provenance'],
                         comparand=declared['provenance'])
        binary = binaries[declared['library']]
        arms.append(dict(name=name, commit=commit, binary=str(binary), sha256=panel.sha(binary),
                         build=build, argv=panel.arm_argv(name, TASK), workers=list(workers),
                         library=declared['library'], guarantee=declared['guarantee']))
    run = dict(workers=[1, 8], cpus='8-23', repetitions=a.repetitions, interleave='rotate',
               seeds=[0], retries=0, mode_wait_seconds=3600,
               limits=dict(wall_seconds=panel.CAP_S + 30, kill_after_seconds=30,
                           rss_bytes=panel.RSS, live_bytes=None, output_bytes=panel.OUTPUT))
    # The label's last field is the task: `panel.py extract` reads it from there.
    print(json.dumps(dict(schema='bench-job-manifest-v1', mode=a.mode,
                          context=dict(issue=1705, agent=a.agent, job='crypto-field-comparands-t1'),
                          arms=arms, instances=instances, run=run), indent=1))


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    m = sub.add_parser('manifest')
    for flag in ('--catalog', '--inputs', '--cli', '--msolve', '--singular', '--agent'):
        m.add_argument(flag, required=True)
    m.add_argument('--repetitions', type=int, default=3)
    m.add_argument('--mode', choices=('publication', 'dev'), default='publication')
    e = sub.add_parser('extract')
    e.add_argument('job_dir')
    e.add_argument('--inputs', required=True)
    e.add_argument('--out', required=True)
    a = p.parse_args()
    if a.command == 'manifest':
        manifest(a)
    else:
        panel.run_extract(a)


if __name__ == '__main__':
    main()
