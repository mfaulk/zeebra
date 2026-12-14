"""Emit one priced bench-job manifest for a structured #1189 task using #1705's binaries."""
import argparse
import hashlib
import json
import runpy
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
M40 = runpy.run_path(str(HERE.parent / '1705-crypto-field-read' / 'manifest.py'))
GROBX_SHA = '9d23bd7193018b872bf928b75820413a5d93491a8d0f168f1a88e5135a5dc89f'
PANEL = json.loads((HERE / 'panel.json').read_text())
WORKERS = PANEL['workers']['declared']


def instance(record, inputs, requests):
    row, field = record['id'].split('@')
    out = inputs / field / row
    out.mkdir(parents=True, exist_ok=True)
    files = {}

    def write(key, payload):
        path = out / f'{key}.json'
        path.write_text(json.dumps(payload))
        files[key] = dict(path=str(path), sha256=M40['sha'](path))

    write('record', [record])
    for key, workers, exact, order in requests:
        request = M40['grobx_request'](record, workers, exact)
        request['order'] = order
        write(key, request)
    return dict(name=f'{field}/{row}', params=dict(id=record['id']), inputs=files)


def plan(task, records, inputs, zeebra, grobx, agent, repetitions):
    arm = M40['zeebra'](str(zeebra))
    arm['workers'] = WORKERS
    arm['argv'] += ['--task', task]
    arms = [arm]
    requests = []
    if task != 'point':
        for workers in WORKERS:
            for exact in (False, True):
                key = f'grobx{"-exact" if exact else ""}-t{workers}'
                arms.append(M40['grobx'](key, str(grobx), key, workers))
                requests.append((key, workers, exact, 'lex' if task == 'lex' else 'grevlex'))
    limits = dict(wall_seconds=M40['WALL_S'] + 30, kill_after_seconds=30,
                  rss_bytes=PANEL['envelope']['rss_gib'] * 2**30, live_bytes=None,
                  output_bytes=2**30)
    return dict(schema='bench-job-manifest-v1', mode='publication',
                context=dict(issue=1189, agent=agent, job=f'ao-{task}'), arms=arms,
                instances=[instance(r, inputs / task, requests) for r in records],
                run=dict(workers=WORKERS, cpus='8-23', repetitions=repetitions, interleave='rotate',
                         seeds=[0], retries=0, mode_wait_seconds=3600, limits=limits))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('task', choices=PANEL['tasks'])
    for name in ('catalog', 'inputs', 'zeebra', 'grobx'):
        p.add_argument('--' + name, type=Path, required=name != 'grobx')
    p.add_argument('--agent', required=True)
    p.add_argument('--id', action='append', help='restrict to these structured IDs (repeatable)')
    p.add_argument('--repetitions', type=int, default=3)
    a = p.parse_args()
    if a.repetitions < 1:
        p.error('repetitions must be positive')
    pins = json.loads((HERE / 'catalog-digests.json').read_text())
    catalog = a.catalog.read_bytes()
    if hashlib.sha256(catalog).hexdigest() != pins['catalog_sha256']:
        p.error('catalog differs from #1189')
    if M40['sha'](a.zeebra) != M40['F_SHA256']:
        p.error('expected #1705 Zeebra binary')
    if a.task != 'point' and (not a.grobx or M40['sha'](a.grobx) != GROBX_SHA):
        p.error('expected #1705 grobx driver')
    rows = [r for r in json.loads(catalog)
            if r['id'].split('@')[1] in M40['FIELDS']]
    if a.id:
        missing = set(a.id) - {r['id'] for r in rows}
        if missing:
            p.error(f'outside the four-field panel: {sorted(missing)}')
        rows = [r for r in rows if r['id'] in a.id]
    manifest = plan(a.task, rows, a.inputs.resolve(), a.zeebra.resolve(),
                    a.grobx.resolve() if a.grobx else None, a.agent, a.repetitions)
    bench = runpy.run_path(str(HERE.parents[1] / 'tools' / 'bench-job'))
    bench['validate'](manifest)
    count = len(bench['expand'](manifest))
    seconds = count * bench['attempt_seconds'](manifest)
    print(f'{count} attempts, {seconds} s in attempt caps including kill grace', file=sys.stderr)
    print(json.dumps(manifest, indent=1))


if __name__ == '__main__':
    main()
