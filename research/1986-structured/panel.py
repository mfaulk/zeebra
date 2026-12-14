"""Replay the structured subset of #1986 against pinned public corpus identities."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import air_chain_corpus
import m34_public_corpus
import minrank_corpus
import permutation_corpus


def cases(binary, air, revision):
    smoke = ROOT / 'research/1789-minrank/smoke.jsonl'
    for line in smoke.read_text().splitlines()[1:]:
        row = json.loads(line)
        record = minrank_corpus.record(row['id'], revision)
        labels = [int(not v.startswith('x')) for v in record['variables']]
        yield row['model'], record, labels, row, row['references']['singular']

    manifest = json.loads((ROOT / 'research/1442-campaign/manifest.json').read_text())
    identities = {r['id']: r['identity'] for r in manifest['rows'] if 'identity' in r}
    record = air_chain_corpus.record(1, binary / 'air_chain', air, revision)
    yield 'air', record, [0]*16 + [1]*298, identities[record['id']], None
    for rounds in (4, 6, 8):
        record = permutation_corpus.record(f'feistel-mimc-r{rounds}', 'w59', revision)
        yield 'feistel', record, list(range(rounds)), identities[record['id']], None
    shape = permutation_corpus.models.FIELDS['goldilocks']
    for partial in range(3):
        name = f'poseidon2-rf2-rp{partial}-s0'
        record = permutation_corpus.record(name, 'goldilocks', revision)
        labels = [0]*len(shape['zero']) + list(range(1, partial+1)) + [partial+1]*shape['t']
        yield 'poseidon2', record, labels, identities[record['id']], None


def encode(record, labels, expected):
    if (record['normalized_input_digest'] != expected['normalized_input_digest']
            or record['order'] != 'grevlex' or len(labels) != len(record['variables'])):
        raise ValueError(record['id'])
    data = [record['field']['characteristic'], len(labels), len(record['equations']), *labels]
    for equation in record['equations']:
        data.append(len(equation))
        for term in equation:
            coefficient, = term['coefficient']
            data.extend([coefficient, *term['exponents']])
    return ' '.join(map(str, data))


def measure(binary, family, record, labels, expected, oracle):
    command = [binary / 'structured_census']
    if oracle:
        command.append('--basis')
    output = subprocess.check_output(command, input=encode(record, labels, expected), text=True)
    lines = iter(output.splitlines())
    _, size, degree, homogeneous = next(lines).split()
    basis, batches = [], []
    for line in lines:
        if line == 'poly':
            basis.append({})
        elif line.startswith('term '):
            _, c, powers = line.split(maxsplit=2)
            basis[-1][tuple(json.loads(powers))] = int(c)
        else:
            tag, *values, bound = line.split(maxsplit=8)
            if tag != 'batch':
                raise ValueError(tag)
            batches.append([*map(int, values), json.loads(bound)])
    if oracle and (int(size) != oracle['basis_size'] or
                   m34_public_corpus.basis_digest(record, basis) != oracle['reduced_basis_digest']):
        raise ValueError(f"{record['id']} differs from Singular")
    return dict(id=record['id'], family=family, digest=record['normalized_input_digest'],
                widths=[labels.count(i) for i in range(max(labels)+1)],
                basis_size=int(size), basis_degree=int(degree),
                homogeneous=homogeneous == 'true', batches=batches)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('air', type=Path)
    args = parser.parse_args()
    revision = subprocess.check_output(['git', '-C', ROOT, 'rev-parse', 'HEAD'], text=True).strip()
    for case in cases(args.binary, args.air, revision):
        print(case[1]['id'], file=sys.stderr)
        print(json.dumps(measure(args.binary, *case), separators=(',', ':')), flush=True)
