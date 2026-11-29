#!/usr/bin/env python3
"""#1296: the run-test census over the issue's panel, one fresh `sig_f4_study --run-test` process a row.

    run.py --study BIN --catalog M35_CATALOG [--out runs.jsonl] [--ids a,b]

Rows of the M35 catalog (`research/1162-m35-baseline/catalog.py build`) are read by id; Katsura-11
and MQ11 at the 64-bit prime, which it does not hold, are generated (`--generate`). Each record is the
study's JSON line plus `id` and `commit`. Counts only: nothing here is timed.
"""
import argparse
import json
import subprocess
import sys

# (id, field, how): catalog rows by id, generated rows by generator name.
ROWS = [
    ('eco-12@m31', 'm31', 'catalog'), ('eco-12@w59', 'w59', 'catalog'),
    ('eco-13@m31', 'm31', 'catalog'), ('eco-13@w59', 'w59', 'catalog'),
    ('katsura-11@m31', 'm31', 'generate'), ('katsura-11@w59', 'w59', 'generate'),
    ('katsura-12@m31', 'm31', 'catalog'), ('katsura-12@w59', 'w59', 'catalog'),
    ('gen-chandrasekhar-h-11@p31', 'm31', 'catalog'), ('gen-chandrasekhar-h-11@p64', 'w59', 'catalog'),
    ('gen-chandrasekhar-h-12@p31', 'm31', 'catalog'), ('gen-chandrasekhar-h-12@p64', 'w59', 'catalog'),
    ('gen-chandrasekhar-h-13@p31', 'm31', 'catalog'), ('gen-chandrasekhar-h-13@p64', 'w59', 'catalog'),
    ('mq-random-11-s11@m31', 'm31', 'catalog'), ('mq-random-11-s11@w59', 'w59', 'generate'),
]


def commit():
    return subprocess.run(['git', 'rev-parse', 'HEAD'], capture_output=True, text=True,
                          check=True).stdout.strip()


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--study', required=True)
    p.add_argument('--catalog', required=True)
    p.add_argument('--out', default='runs.jsonl')
    p.add_argument('--ids')
    args = p.parse_args()
    wanted = set(args.ids.split(',')) if args.ids else None
    head = commit()
    with open(args.out, 'a') as out:
        for rid, field, how in ROWS:
            if wanted and rid not in wanted:
                continue
            name = rid.split('@')[0]
            argv = [args.study, '--field', field, '--name', name, '--engine', 'sigf4',
                    '--run-test', '--digest-only', '--wall-s', '3600',
                    # The M35 panel's live budget (#1248): without lanes MQ11 needs 582 MB of the
                    # default 512 MB. A budget stops a run or not; it changes no count.
                    '--live-gib', '6']
            if how == 'catalog':
                argv[4:5] = [rid]
                argv += ['--catalog', args.catalog]
            else:
                argv.append('--generate')
            done = subprocess.run(argv, capture_output=True, text=True)
            if done.returncode != 0:
                sys.exit(f'{rid}: exit {done.returncode}\n{done.stderr}')
            record = json.loads(done.stdout)
            record = {'id': rid, 'commit': head, **record}
            out.write(json.dumps(record, sort_keys=True) + '\n')
            out.flush()
            print(rid, record['status'], file=sys.stderr)


if __name__ == '__main__':
    main()
