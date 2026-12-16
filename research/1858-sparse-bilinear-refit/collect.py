#!/usr/bin/env python3
"""Append lane outputs to a record file, stamping each record: collect.py COMMIT OUT.jsonl LANE...

Each LANE is a `run.py` output (one per pinned process); OUT gains every record with `commit`
set to COMMIT, the Zeebra commit the instrument was built from.
"""
import json
import sys


def main():
    commit, out, lanes = sys.argv[1], sys.argv[2], sys.argv[3:]
    with open(out, 'a') as sink:
        for lane in lanes:
            for line in open(lane):
                record = json.loads(line)
                record['commit'] = commit
                sink.write(json.dumps(record) + '\n')


if __name__ == '__main__':
    main()
