#!/usr/bin/env python3
"""One line per cell of `run.py`'s records: times in seconds, sizes in GiB, the counts the rule reads.

    tables.py FILE.jsonl[.gz]...

A returned point is checked against the row's original statement by `tools/permutation_models.py`,
which shares no evaluation code with the equations, and so is each one-coordinate mutation of it.
"""
import gzip
import json
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / 'tools'))
import permutation_corpus  # noqa: E402
import permutation_models  # noqa: E402

COLUMNS = ('row', 'arm', 'workers', 'team', 'outcome', 'route', 'declined', 'call_s', 'basis_s',
           'conversion_s', 'operators_s', 'sequence_s', 'certificate_s', 'walk_s', 'peak_gib',
           'D', 'operators', 'cells', 'normal_forms', 'row_operations', 'products', 'load',
           'basis_sha256', 'point')


def seconds(ns):
    return '' if ns is None else f'{ns / 1e9:.1f}'


def point(row, reply):
    """What the search returned, and the independent verifier's answer."""
    if reply.get('point') != 'found':
        return reply.get('point') or ''
    name, _, field = row.partition('@')
    name = name.removeprefix('pt-')
    statement = permutation_corpus.statement(name, field)
    x = permutation_corpus.point(name, field, [int(c) for c in reply['coordinates']])
    p = int(permutation_models.parse(statement)[1])
    mutated = any(permutation_models.accepts(statement, x[:i] + [(x[i] + 1) % p] + x[i + 1:])
                  for i in range(len(x)))
    if permutation_models.accepts(statement, x) and not mutated:
        return 'found, verified'
    return 'found, NOT VERIFIED'


def line(record):
    reply = record['reply'] or {}
    fglm = reply.get('fglm') or {}
    scalar = sum(fglm.get(k) or 0 for k in
                 ('scalar_sequence_ns', 'scalar_reconstruction_ns', 'scalar_certificate_ns'))
    dependence = fglm.get('dependence_ns')
    on_wiedemann = fglm.get('route') == 'Wiedemann'
    outcome = reply.get('status') or ('guard' if record['guard'] == 3 else str(record['status']))
    peak = reply.get('call_peak_rss_bytes') or reply.get('peak_rss_bytes')
    argv = record['argv']
    team = argv[argv.index('--wiedemann-workers') + 1]
    return (record['row'].split('@')[0].replace('conv-', ''), record['arm'], record['workers'],
            team, outcome, fglm.get('route') or '', fglm.get('wiedemann_fallback') or '',
            seconds(reply.get('call_ns')) or f"{record['wall_s']:.1f}",
            seconds(reply.get('grevlex_ns')),
            seconds(reply.get('fglm_ns')), seconds(fglm.get('operator_construction_ns')),
            seconds(fglm.get('scalar_sequence_ns')), seconds(fglm.get('scalar_certificate_ns')),
            '' if dependence is None or on_wiedemann else seconds(dependence - scalar),
            '' if peak is None else f'{peak / 2**30:.2f}', fglm.get('quotient_dimension', ''),
            fglm.get('operators_built', ''), fglm.get('operator_cells', ''),
            fglm.get('normal_form_calls', ''), fglm.get('span_row_operations', ''),
            fglm.get('wiedemann_products', ''), f"{record['load_before']:.0f}",
            (reply.get('basis_sha256') or '')[:12], point(record['row'], reply))


def main():
    print('| ' + ' | '.join(COLUMNS) + ' |')
    print('|' + '---|' * len(COLUMNS))
    for path in sys.argv[1:]:
        with (gzip.open if path.endswith('.gz') else open)(path, 'rt') as f:
            for text in f:
                print('| ' + ' | '.join(str(x) for x in line(json.loads(text))) + ' |')


if __name__ == '__main__':
    main()
