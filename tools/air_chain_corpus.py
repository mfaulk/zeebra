"""Turn the pinned, bound Plonky3 chain export into a campaign catalog record."""

import subprocess

import campaign_record
import corpus_lineage

PLONKY3 = 'https://github.com/Plonky3/Plonky3'
REVISION = '0d803737b681774186cd283b1fd2d8e493655c82'
HEIGHTS = (1, 2, 3, 4)
FIELD = '2013265921'


def record(height, binary, directory, revision):
    if height not in HEIGHTS:
        raise ValueError(f'unrecognized Poseidon2 chain height {height}')
    result = subprocess.run([str(binary), str(directory), str(height)],
                            capture_output=True, text=True)
    if result.returncode:
        raise ValueError(f'Poseidon2 chain height {height}: {result.stderr.strip()}')
    variables, characteristic, generators = campaign_record.gamba_system(result.stdout, 'AIR chain')
    if characteristic != int(FIELD) or len(variables) != 16 + 298 * height:
        raise ValueError('AIR chain field or width differs from the pinned fixture')

    params = dict(height=height, width=16, full_rounds=8, partial_rounds=13,
                  public_input=list(range(16)))
    family = 'air/plonky3-poseidon2-chain'
    slug = f'poseidon2-air-chain-{height}@babybear'
    record = {
        'schema': 'corpus-instance-v1',
        'id': slug,
        'field': {'characteristic': FIELD, 'extension_degree': 1, 'defining_polynomial': []},
        'variables': variables,
        'order': 'grevlex',
        'task': 'T-GB',
        'equations': [corpus_lineage.parse_prime(g, characteristic, variables) for g in generators],
        'generator': {
            'repository': campaign_record.REPOSITORY,
            'revision': revision,
            'path': 'examples/air_chain.rs',
            'call': ['air_chain', 'DIRECTORY', str(height)],
            'seed': None,
            'parameters': params,
        },
        'source': {
            'url': f'{PLONKY3}/blob/{REVISION}/poseidon2-air/src/air.rs',
            'revision': REVISION,
            'license': 'MIT OR Apache-2.0',
        },
        'transformations': [{
            'kind': 'generation',
            'description': 'Chain full trace rows by equality of output and next input; bind the first input.',
        }],
        'lineage': {
            'support_id': None,
            'formulation_id': f'{family}/{height}',
            'family_id': family,
            'source_id': f'plonky3/{REVISION}/poseidon2-air',
            'presentation_parent': None,
            'family_parameters': params,
        },
    }
    record['lineage']['support_id'] = corpus_lineage.support_digest(record)
    record['normalized_input_digest'] = corpus_lineage.input_digest(record)
    corpus_lineage.validate_record(record)
    return record
