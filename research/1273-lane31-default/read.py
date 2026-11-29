#!/usr/bin/env python3
"""#1273: the 31-bit lane on versus off on the dispatch controls, as declared on #1273.

    read.py inputs --qualify BIN --out DIR
    read.py manifest --read forced|rule --binary BIN --commit SHA --inputs DIR --agent ID
                     [--repetitions 1|9|12|45] [--rows field/row,...] > manifest.json
    read.py extract --job-dir DIR > attempts.jsonl

Each read is one binary at one worker and 16 workers; `decide.py` scores it.

- `forced` (main `0ebc8080`, the lane on every batch): `adaptive` and `lane` (`adaptive --lane31`)
  on the controls and the positive rows; `f4` and `f4lane` (`f4 --lane31`) on the controls and
  Eco-12.
- `rule` (the candidate default, the lane under its reuse rule): `off` (`adaptive --no-lane31`)
  and `rule` (`adaptive`) on the controls, the held-out rows and the positive rows. On the
  positive rows at one worker, also the forced signature engine without the lane, under the rule
  and with the lane on every batch (`sig-off`, `sig-rule`, `sig-forced`).

One repetition is a sizing probe, nine the read, and twelve the extension a straddling control gets.
mq-random-9-s9 is a 100 µs call and is read at 45 in the rule read (amended on #1273 before it ran).
"""
import argparse
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'research' / '1200-m35-publication'))
import campaign  # noqa: E402

FIELDS = ('m31', 'babybear')
CONTROLS = [(r, f, 'control') for r in ('noon-6', 'noon-8', 'katsura-8', 'cyclic-6', 'cyclic-7',
                                       'mq-random-9-s9', 'mq-random-10-s10', 'mq-random-11-s11')
            for f in FIELDS]
POSITIVE = [('katsura-12', 'm31', 'positive'), ('eco-12', 'babybear', 'positive'),
            ('gen-chandrasekhar-h-12', 'p31', 'positive')]
# Rows the rule was not chosen on: it was read off noon-6, noon-8, katsura-8, katsura-10, eco-10,
# cyclic-7 and mq-random-10-s10 at m31. KoalaBear appears nowhere else in this read.
HELD_OUT = [(r, f, 'held-out') for r in ('noon-7', 'noon-9', 'katsura-7', 'katsura-11', 'eco-8', 'eco-11',
                                         'mq-random-10-s3', 'mq-random-9-s2')
            for f in ('m31', 'koalabear')]
F4_ROWS = [(r, f) for r, f, _ in CONTROLS] + [('eco-12', 'babybear')]
SIG_ROWS = [(r, f) for r, f, _ in POSITIVE]
WORKERS = (1, 16)
# Per read: its rows, its (off arm, on arm) pairs, and each arm's engine, flags, rows (None for
# all) and worker counts.
READS = {
    'forced': dict(rows=CONTROLS + POSITIVE, pairs=(('adaptive', 'lane'), ('f4', 'f4lane')),
                   arms={'adaptive': ('adaptive', [], None, WORKERS),
                         'lane': ('adaptive', ['--lane31'], None, WORKERS),
                         'f4': ('f4', [], F4_ROWS, WORKERS),
                         'f4lane': ('f4', ['--lane31'], F4_ROWS, WORKERS)}),
    'rule': dict(rows=CONTROLS + HELD_OUT + POSITIVE, pairs=(('off', 'rule'),),
                 arms={'off': ('adaptive', ['--no-lane31'], None, WORKERS),
                       'rule': ('adaptive', [], None, WORKERS),
                       'sig-off': ('sig', ['--no-lane31'], SIG_ROWS, (1,)),
                       'sig-rule': ('sig', [], SIG_ROWS, (1,)),
                       'sig-forced': ('sig', ['--lane31', '--lane-min-reuse', '0'], SIG_ROWS, (1,))}),
}
ROWS = CONTROLS + HELD_OUT + POSITIVE
CAP_S = 300


def key(row, field):
    return f'{field}/{row}'


def inputs(a):
    m34 = campaign.panel_catalog.m34_records()
    for row, field, role in ROWS:
        if f'{row}@{field}' in m34:
            record = m34[f'{row}@{field}']
        else:
            family = dict(lineage=f'1273/{row.split("-")[0]}', split='development', role=role)
            record = campaign.panel_catalog.generated(family, row, field, a.qualify, None)
            del record['generator']['z0']
        d = Path(a.out, key(row, field))
        d.mkdir(parents=True, exist_ok=True)
        (d / 'record.json').write_text('[\n' + json.dumps(record, sort_keys=True) + '\n]\n')
        print(record['id'], len(record['variables']), len(record['equations']), file=sys.stderr)


def manifest(a):
    read = READS[a.read]
    rows = [(r, f) for r, f, _ in read['rows'] if not a.rows or key(r, f) in a.rows.split(',')]
    arms = []
    for name, (engine, flags, only, workers) in read['arms'].items():
        arm = dict(campaign.zeebra_arm('adaptive', a.binary, a.commit), name=name, workers=list(workers),
                   argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--engine', engine, *flags,
                         '--workers', '{workers}', '--wall-s', str(CAP_S)])
        if only is not None:
            arm['instances'] = [key(r, f) for r, f in only if (r, f) in rows]
            if not arm['instances']:
                continue
        arms.append(arm)
    instances = []
    for row, field in rows:
        path = Path(a.inputs, key(row, field), 'record.json')
        instances.append(dict(name=key(row, field), params=dict(id=f'{row}@{field}'),
                              inputs=dict(record=dict(path=str(path), sha256=campaign.sha(path)))))
    m = dict(schema='bench-job-manifest-v1', mode='dev',
             context=dict(issue=1273, agent=a.agent, job=f'{a.read}-{a.repetitions}'),
             arms=arms, instances=instances,
             run=dict(workers=list(WORKERS), cpus=a.cpus, repetitions=a.repetitions, interleave='rotate',
                      seeds=[0], retries=0,
                      limits=dict(wall_seconds=CAP_S + 30, kill_after_seconds=30, rss_bytes=campaign.CAP_BYTES,
                                  live_bytes=None)))
    json.dump(m, sys.stdout, indent=1)
    print()


def extract(a):
    job = Path(a.job_dir)
    state = campaign.aj.load(job / 'journal')
    session = (state['stop'] or {}).get('contamination') or {}
    for att in state['attempts']:
        cell, md = att['cell'], att['metadata']
        verdict = (md.get('contamination') or {}).get('verdict')
        rec = dict(job=job.name, id=cell['instance'], arm=cell['arm'], workers=cell['workers'], rep=cell['rep'],
                   harness_status=att['status'],
                   peak_rss_bytes=md.get('solver_peak_rss_bytes') or md['observed_peak_rss_bytes'],
                   contaminated=bool(verdict and verdict['contaminated'])
                   or md['attempt_id'] in session.get('flagged', {}))
        try:
            reply = json.loads(att['stdout'].decode(errors='replace').strip().splitlines()[-1])
            rec.update(status=reply.get('status'), call_ns=reply.get('call_ns'), route=reply.get('route'),
                       basis_sha256=reply.get('basis_sha256'), error=reply.get('error'),
                       lane_batches=reply.get('prime31_lane_batches'), batches=reply.get('batches'))
        except (ValueError, IndexError):
            rec.update(status='unparsed')
        print(json.dumps(rec, sort_keys=True))


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest='cmd', required=True)
    i = sub.add_parser('inputs')
    i.add_argument('--qualify', required=True)
    i.add_argument('--out', required=True)
    m = sub.add_parser('manifest')
    m.add_argument('--read', choices=sorted(READS), required=True)
    m.add_argument('--binary', required=True)
    m.add_argument('--commit', required=True)
    m.add_argument('--inputs', required=True)
    m.add_argument('--repetitions', type=int, choices=(1, 9, 12, 45), default=9)
    m.add_argument('--rows', help='only these field/row instances')
    m.add_argument('--agent', required=True)
    m.add_argument('--cpus', default='8-23')
    e = sub.add_parser('extract')
    e.add_argument('--job-dir', required=True)
    a = p.parse_args()
    {'inputs': inputs, 'manifest': manifest, 'extract': extract}[a.cmd](a)


if __name__ == '__main__':
    main()
