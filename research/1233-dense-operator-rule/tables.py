#!/usr/bin/env python3
"""One line per cell of `run.py`'s records: times in seconds, sizes in GiB, the counts the rule reads.

    tables.py FILE.jsonl[.gz]...
"""
import gzip
import json
import sys

COLUMNS = ('row', 'arm', 'workers', 'outcome', 'route', 'declined', 'call_s', 'basis_s',
           'conversion_s', 'operators_s', 'sequence_s', 'certificate_s', 'walk_s', 'peak_gib',
           'D', 'operators', 'cells', 'normal_forms', 'row_operations', 'products', 'load',
           'basis_sha256')


def seconds(ns):
    return '' if ns is None else f'{ns / 1e9:.1f}'


def line(record):
    reply = record['reply'] or {}
    fglm = reply.get('fglm') or {}
    scalar = sum(fglm.get(k) or 0 for k in
                 ('scalar_sequence_ns', 'scalar_reconstruction_ns', 'scalar_certificate_ns'))
    dependence = fglm.get('dependence_ns')
    on_wiedemann = fglm.get('route') == 'Wiedemann'
    outcome = reply.get('status') or ('guard' if record['guard'] == 3 else str(record['status']))
    peak = reply.get('call_peak_rss_bytes') or reply.get('peak_rss_bytes')
    return (record['row'].split('@')[0].replace('conv-', ''), record['arm'], record['workers'],
            outcome, fglm.get('route') or '', fglm.get('wiedemann_fallback') or '',
            seconds(reply.get('call_ns')) or f"{record['wall_s']:.1f}",
            seconds(reply.get('grevlex_ns')),
            seconds(reply.get('fglm_ns')), seconds(fglm.get('operator_construction_ns')),
            seconds(fglm.get('scalar_sequence_ns')), seconds(fglm.get('scalar_certificate_ns')),
            '' if dependence is None or on_wiedemann else seconds(dependence - scalar),
            '' if peak is None else f'{peak / 2**30:.2f}', fglm.get('quotient_dimension', ''),
            fglm.get('operators_built', ''), fglm.get('operator_cells', ''),
            fglm.get('normal_form_calls', ''), fglm.get('span_row_operations', ''),
            fglm.get('wiedemann_products', ''), f"{record['load_before']:.0f}",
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
