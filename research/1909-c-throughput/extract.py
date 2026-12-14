#!/usr/bin/env python3
"""One line an attempt from this study's `bench-job` directories.

    extract.py JOB_DIR [JOB_DIR ...] --out records.jsonl.gz

`research/1908-z0/tables.py`'s `attempt`, which reads an arm's library off its name's prefix. This
study's Zeebra arms are named `stages` and `wall`, so each is read as `zeebra-<name>` and its own
name is put back in the record.
"""
import argparse
import copy
import gzip
import importlib.util
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('z0_tables', HERE.parent / '1908-z0' / 'tables.py')
z0 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(z0)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job_dirs', nargs='+', type=pathlib.Path)
    p.add_argument('--out', required=True)
    a = p.parse_args()
    records = []
    for job_dir in a.job_dirs:
        manifest = json.loads((job_dir / 'manifest.json').read_text())
        library = {arm['name']: arm.get('library', 'zeebra') for arm in manifest['arms']}
        logs = {arm['name']: arm['argv'][arm['argv'].index('--work-dir') + 1]
                for arm in manifest['arms'] if '--work-dir' in arm['argv']}
        for text in (job_dir / 'journal' / 'journal.jsonl').read_text().splitlines():
            line = json.loads(text)
            if line.get('kind') != 'exit':
                continue
            name = line['cell']['arm']
            if library[name] == 'zeebra':
                line = copy.deepcopy(line)
                line['cell']['arm'] = f'zeebra-{name}'
            record = z0.attempt(job_dir, manifest['context'].get('job'), line, logs)
            records.append(dict(record, arm=name))
    with gzip.open(a.out, 'wt') as f:
        for r in records:
            f.write(json.dumps(r, sort_keys=True) + '\n')
    wall = sum(r['process_wall_ns'] or 0 for r in records) / 3.6e12
    print(f'{len(records)} attempts, {sum(r["complete"] for r in records)} complete, '
          f'{sum(r["flagged"] for r in records)} flagged, {wall:.2f} h of child wall', file=sys.stderr)


if __name__ == '__main__':
    main()
