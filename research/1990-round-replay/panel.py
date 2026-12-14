"""Produce one TSV per public round shape for #1990."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import permutation_corpus as corpus

HEADER = ('shape variant input_sha256 seed learned cold matched divergence fallback '
          'full_forward full_backward prefix apply_forward apply_backward check').split()


def system(shape, variant, seed):
    name, field = shape.split('@')
    if variant == 'slice':
        name = name.replace('-s0', f'-s{seed}')
    refusal = corpus.refusal(name, field)
    if refusal:
        raise ValueError(refusal)
    model, params = corpus.parse(name, field)
    shift = seed if variant == 'round' else 0
    if model == 'feistel-mimc':
        rounds = params['rounds']
        constants = corpus.models.feistel_mimc_constants(rounds)
        changed = [(x + shift) % corpus.models.W59 for x in constants]
        with patch.object(corpus.models, 'feistel_mimc_constants', return_value=changed):
            result = corpus._feistel_mimc(rounds)
    else:
        spec = corpus.models.FIELDS[field]
        rf, rp = params['r_f'], params['r_p']
        *matrices, constants = corpus.models.poseidon2_parameters(spec['p'], spec['t'], rf, rp)
        changed = [[(x + shift) % spec['p'] for x in row] for row in constants]
        with patch.object(corpus.models, 'poseidon2_parameters', return_value=(*matrices, changed)):
            result, _ = corpus._poseidon2(field, rf, rp, params['seed'])
    if variant == 'target':
        last = result.equations[-1]
        last[()] = (last.get((), 0) - seed) % result.p
        if not last[()]:
            del last[()]
    variables, equations = result.rendered()
    if seed == 0 or variant == 'slice':
        reference = corpus.record(name, field, '0'*40)
        if variables != reference['variables'] or equations != reference['equations']:
            raise ValueError(f'{name} differs from the corpus')
    values = [len(equations)]
    for equation in equations:
        values.append(len(equation))
        for term in equation:
            values.extend([*term['coefficient'], *term['exponents']])
    return (result.p, len(variables)), ' '.join(map(str, values))


def run(binary, shape):
    dims, base = system(shape, 'target', 0)
    inputs = [*map(str, dims), base]
    keys = []
    variants = ['target', 'round']
    if shape.startswith('poseidon2'):
        variants.insert(0, 'slice')
    for variant in variants:
        for seed in range(1, 7):
            size, data = system(shape, variant, seed)
            if size != dims or data == base:
                raise ValueError((variant, seed))
            inputs.extend([str(seed), data])
            keys.append((variant, seed, sha256(data.encode()).hexdigest()))
    output = subprocess.check_output([binary], input='\n'.join(inputs), text=True)
    print(*HEADER, sep='\t')
    for (variant, seed, digest), line in zip(keys, output.splitlines(), strict=True):
        if int(line.split()[0]) != seed:
            raise ValueError('out of order')
        print(shape, variant, digest, line, sep='\t')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('shape')
    args = parser.parse_args()
    run(args.binary, args.shape)
