#!/usr/bin/env python3
"""One line per cell of `run.py`'s records: times in seconds, the peak resident set in GiB.

    tables.py FILE.jsonl[.gz]...
"""
import gzip
import json
import sys

COLUMNS = ('build', 'row', 'workers', 'outcome', 'route', 'D', 'cells', 'basis_s', 'conversion_s',
           'sequence_s', 'reconstruction_s', 'certificate_s', 'certificate_share', 'products',
           'peak_gib', 'load', 'basis_sha256')


def seconds(ns):
    return '' if ns is None else f'{ns / 1e9:.1f}'


def line(record):
    reply = record['reply'] or {}
    fglm = reply.get('fglm') or {}
    certificate, conversion = fglm.get('scalar_certificate_ns'), reply.get('fglm_ns')
    share = f'{certificate / conversion:.0%}' if certificate and conversion else ''
    peak = record.get('peak_rss_bytes')
    return (record['build'], record['row'].split('@')[0].replace('conv-', ''), record['workers'],
            reply.get('status') or str(record['status']), fglm.get('route') or '',
            fglm.get('quotient_dimension', ''), fglm.get('operator_cells', ''),
            seconds(reply.get('grevlex_ns')), seconds(conversion),
            seconds(fglm.get('scalar_sequence_ns')), seconds(fglm.get('scalar_reconstruction_ns')),
            seconds(certificate), share, fglm.get('wiedemann_products', ''),
            '' if peak is None else f'{peak / 2**30:.2f}', f"{record['load_before']:.0f}",
            (reply.get('basis_sha256') or '')[:12])


def main():
    print('| ' + ' | '.join(COLUMNS) + ' |')
    print('|' + '---|' * len(COLUMNS))
    for path in sys.argv[1:]:
        with (gzip.open if path.endswith('.gz') else open)(path, 'rt') as f:
            for text in f:
                print('| ' + ' | '.join(str(x) for x in line(json.loads(text))) + ' |')


if __name__ == '__main__':
    main()
