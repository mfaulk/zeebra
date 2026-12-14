"""Replay the chain-1 AIR with offsets 1 through 6 on the public inputs."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

from panel import HEADER, ROOT
import air_chain_corpus


def encode(equations):
    for equation in equations:
        yield str(len(equation))
        for term in equation:
            yield term['coefficient'][0]
            yield ' '.join(map(str, term['exponents']))


def bind(p, seed):
    for i in range(16):
        powers = [0]*314
        powers[i] = 1
        terms = [dict(coefficient=['1'], exponents=powers)]
        if i + seed:
            terms.append(dict(coefficient=[str(p-i-seed)], exponents=[0]*314))
        yield terms


def run(directory, fixtures):
    record = air_chain_corpus.record(1, directory / 'air_chain', fixtures, '0'*40)
    rows = json.loads((ROOT / 'research/1442-campaign/manifest.json').read_text())['rows']
    row = next(r for r in rows if r['id'] == record['id'])
    if record['normalized_input_digest'] != row['identity']['normalized_input_digest']:
        raise ValueError('AIR fixture drift')
    p = int(record['field']['characteristic'])
    equations = record['equations']
    for actual, expected in zip(equations[-16:], bind(p, 0), strict=True):
        if sorted(actual, key=lambda t: t["exponents"]) != sorted(expected, key=lambda t: t["exponents"]):
            raise ValueError('unexpected public binder')
    body = ' '.join([str(len(equations)), *encode(equations[:-16])]).encode()
    keys = []
    with tempfile.TemporaryFile() as stream:
        stream.write(f'{p} 314\n'.encode())
        for seed in range(7):
            if seed:
                stream.write(f'{seed}\n'.encode())
            suffix = (' ' + ' '.join(encode(bind(p, seed)))).encode()
            stream.write(body)
            stream.write(suffix)
            stream.write(b'\n')
            if seed:
                digest = sha256(body)
                digest.update(suffix)
                keys.append(digest.hexdigest())
        stream.seek(0)
        output = subprocess.check_output([directory / 'round_replay'], stdin=stream, text=True)
    print(*HEADER, sep='\t')
    for digest, line in zip(keys, output.splitlines(), strict=True):
        print(record['id'], 'public', digest, line, sep='\t')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('fixtures', type=Path)
    args = parser.parse_args()
    run(args.directory, args.fixtures)
