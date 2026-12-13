#!/usr/bin/env python3
"""Rebuild #1788 identities and optionally smoke only the small rungs."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'tools'))
import campaign_manifest as campaign  # noqa: E402
import corpus_lineage as lineage  # noqa: E402
import m34_public_corpus as oracle  # noqa: E402
sys.path.insert(0, str(HERE.parent / '1351-small-prime-panel'))
import panel  # noqa: E402
from research_records import sha256_file  # noqa: E402


def grid(gamba):
    for field in ('gf31', 'm31'):
        for n in (8, 18, 20, 22):
            for seed in ([n] if n == 8 else [n, 178800 + n]):
                name = f'mq-dense-{n}-s{seed}'
                yield n == 8, f'{name}@{field}', dict(kind='sig_f4_study', name=name, field=field)
    for field, bits in [('gf32003', 15), ('m31', 31)]:
        for q in (3, 7, 8):
            name = f'minrank_d_3_p_2_q_{q}_r_2-{bits}'
            file = name + '.txt'
            yield q == 3, 'gamba-' + name, dict(kind='gamba', file=file, sha256=sha256_file(gamba / file),
                                                revision='f18c2db3a288f20f63f752b44e0171cf1cb86163')
        for m, k in [(4, 4), (5, 6), (6, 8)]:
            for model in ('ks', 'minors', 'sm'):
                yield m == 4, f'minrank-{model}-m{m}-n4-k{k}-r2-s1@{field}', dict(kind='minrank-pencil')


def run(*argv):
    return subprocess.run(argv, text=True, capture_output=True, check=True, timeout=300).stdout


def smoke(record, args, path):
    source = path / 'in.ms'
    source.write_text(panel.ms_text(record))

    def answer(binary, arm):
        argv = [x.replace('{inputs[ms]}', str(source)).replace('{workers}', '1')
                for x in panel.arm_argv(arm, 'T1')]
        return panel.text_answer('T1', run(binary, *argv), record)

    z = answer(args.cli, 'zeebra-adaptive')
    ms = answer(args.msolve, 'msolve-exact')
    request = path / 'request.json'
    variables = record['variables']
    request.write_text(json.dumps(dict(variables=variables, modulus=int(record['field']['characteristic']),
                                       generators=oracle.generator_texts(record), order='grevlex',
                                       wall_ns=300_000_000_000, rss_bytes=4 * 2**30,
                                       workers=1, mode='raw', exact_reduction=True)))
    g = json.loads(run(args.grobx, request))
    if not g.get('exact_reduction'):
        sys.exit('grobx did not confirm exact reduction')
    basis = oracle.parse_grobx_basis(g['basis'], variables)
    return dict(zeebra=z, grobx=oracle.basis_digest(record, basis), msolve=ms)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ('bin', 'gamba', 'grobx'):
        parser.add_argument('--' + option, type=Path, required=True)
    parser.add_argument('--cli', default='zeebra')
    parser.add_argument('--msolve', default='msolve')
    parser.add_argument('--smoke', action='store_true')
    args = parser.parse_args()
    inputs, tiny = [], []
    for small, name, source in grid(args.gamba):
        row = dict(id=name, task='T-GB', source=source)
        record = campaign.build(row, args.bin, args.gamba)
        lineage.validate_record(record)
        inputs.append(dict(row, tier='smoke' if small else 'discovery',
                           formulation=record['lineage']['formulation_id'],
                           support=lineage.support_digest(record), identity=campaign.identity(record)))
        if small:
            tiny.append(record)
    if not args.smoke:
        print(json.dumps(inputs, indent=2))
        return
    if inputs != json.loads((HERE / 'inputs.json').read_text()):
        sys.exit('Input drift. Check the generator revision and fixture hashes.')
    for record in tiny:
        with TemporaryDirectory() as scratch:
            results = smoke(record, args, Path(scratch))
        print(json.dumps(dict(id=record['id'], input=record['normalized_input_digest'], basis=results)), flush=True)
        if not results['zeebra'] or len(set(results.values())) != 1:
            sys.exit('Basis mismatch on ' + record['id'])


if __name__ == '__main__':
    main()
