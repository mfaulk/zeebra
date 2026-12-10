#!/usr/bin/env python3
"""Pack a working census or timing file into a committed `.jsonl.gz`, without input text.

    pack.py census CENSUS.json OUT.jsonl.gz
    pack.py timing TIMING.jsonl OUT.jsonl.gz

The gamba fixtures are GPL-3.0 and stay out of the repository, so every generator text, input
echo and basis text is dropped: what remains are digests, counters, reports and clocks. The
input's `normalized_input_digest` identifies it.
"""
import gzip
import json
from pathlib import Path
import sys

DROP_GROBX = ('basis', 'basis_m33', 'input', 'input_text', 'generator_echoes')


def strip_grobx(reply):
    return {k: v for k, v in reply.items() if k not in DROP_GROBX}


def main():
    mode, source, target = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3])
    out = []
    if mode == 'census':
        data = json.loads(source.read_text())
        out.append({k: v for k, v in data.items() if k != 'rows'})
        for row in data['rows']:
            row = dict(row)
            if 'request' in row:
                row['request'] = {k: v for k, v in row['request'].items() if k != 'generators'}
                row['grobx'] = strip_grobx(row['grobx'])
            out.append(row)
    else:
        for line in source.read_text().splitlines():
            line = json.loads(line)
            if line.get('arm') == 'grobx':
                line['reply'] = strip_grobx(line['reply'])
            out.append(line)
    with gzip.open(target, 'wt') as handle:
        for line in out:
            handle.write(json.dumps(line, sort_keys=True) + '\n')


if __name__ == '__main__':
    main()
