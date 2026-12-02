#!/usr/bin/env python3
"""#1184 item 2: the row-sketch count over the M37 rows, one fresh `sig_f4_study --row-sketch` process a row.

    run.py --study BIN --inputs DIR [--out runs.jsonl] [--ids a,b]

`DIR/<field>/<row>/record.json` is the M37 scoreboard's input tree (`m37_scoreboard.py inputs`): a
one-record `corpus-instance-v1` catalog a row. Each output record is the study's JSON line plus `id`
and `commit`, with the per-batch records dropped. Counts only: nothing here is timed.
"""
import argparse
import json
import subprocess
import sys

ROWS = ['eco-12', 'eco-13', 'katsura-12', 'gen-chandrasekhar-h-12', 'mq-full-11-s0', 'mq-full-12-s0',
        'noon-9']
FIELDS = ['m31', 'w59']


def commit():
    return subprocess.run(['git', 'rev-parse', 'HEAD'], capture_output=True, text=True,
                          check=True).stdout.strip()


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--study', required=True)
    p.add_argument('--inputs', required=True)
    p.add_argument('--out', default='runs.jsonl')
    p.add_argument('--ids')
    args = p.parse_args()
    wanted = set(args.ids.split(',')) if args.ids else None
    head = commit()
    with open(args.out, 'a') as out:
        for row in ROWS:
            for field in FIELDS:
                rid = f'{row}@{field}'
                if wanted and rid not in wanted:
                    continue
                # A live budget stops a run or not; it changes no count. Without lanes the dense
                # rows need more than the default.
                argv = [args.study, '--field', field, '--name', rid, '--engine', 'sigf4',
                        '--row-sketch', '--digest-only', '--wall-s', '86400', '--live-gib', '64',
                        '--catalog', f'{args.inputs}/{field}/{row}/record.json']
                done = subprocess.run(argv, capture_output=True, text=True)
                if done.returncode != 0:
                    sys.exit(f'{rid}: exit {done.returncode}\n{done.stderr}')
                record = json.loads(done.stdout)
                count = record['statistics']['row_sketch']
                record['statistics']['row_sketch'] = {'total': count['total'],
                                                      'batches': len(count['batches'])}
                record = {'id': rid, 'commit': head, **record}
                out.write(json.dumps(record, sort_keys=True) + '\n')
                out.flush()
                print(rid, record['status'], file=sys.stderr)


if __name__ == '__main__':
    main()
