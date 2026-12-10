#!/usr/bin/env python3
"""Write `rows.json` for `count.py` (#1805): M40's 24 guard rows, M41's panel, and small rungs.

    rows.py --bin DIR --inputs DIR --campaign DIR > rows.json

`--bin` holds the `m33_qualify` generator example; guard records are regenerated under `--inputs`.
`--campaign` holds package A's saved campaign records (`<field>/<row>/record.json`, as
`../1732-z0/manifest.py` wrote them) for the panel and its smaller rungs.
"""
import argparse
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_manifest as campaign  # noqa: E402
import campaign_record  # noqa: E402

FIELDS = {'babybear': '2013265921', 'w59': '18446744073709551557'}
GUARD = {
    'babybear': ('eco-12', 'eco-13', 'eco-14', 'gen-chandrasekhar-h-11', 'gen-chandrasekhar-h-12',
                 'gen-chandrasekhar-h-13', 'gen-chandrasekhar-h-14', 'katsura-12', 'katsura-13',
                 'mq-full-11-s0', 'mq-full-12-s0', 'noon-9', 'noon-10'),
    'w59': ('eco-12', 'eco-13', 'gen-chandrasekhar-h-11', 'gen-chandrasekhar-h-12',
            'gen-chandrasekhar-h-13', 'katsura-12', 'katsura-13', 'mq-full-11-s0', 'mq-full-12-s0',
            'noon-9', 'noon-10'),
}
# M40's guard command line: a 300 s wall and the default limits.
GUARD_FLAGS = ['--wall-s', '300']
# M41's panel (`m41-a-z0.md`), under the discovery tier's explicit limits. The two named rows come
# first. Poseidon2 R_P = 3 has no one-worker read at M41 and is not given one here, and the other
# five rows are read from 8 workers, where a forced arm fits the session.
WIDE = [8, 16, 32]
PANEL = (
    ('gamba', 'gamba-minrank_d_3_p_2_q_8_r_2-15', None),
    ('goldilocks', 'poseidon2-rf2-rp3-s0', [8, 16, 32]),
    ('goldilocks', 'mq-full-13-s0', WIDE), ('m31', 'mq-dense-20-s20', WIDE),
    ('babybear', 'bilinear-4x12-s1', WIDE), ('babybear', 'mq-full-14-s0', WIDE),
    ('gf31', 'mq-dense-20-s20', WIDE),
)
# The forced signature arm stops Poseidon2 R_P = 3 on the tier's live bytes after 420-560 s
# (`m41-c-stage-table.md`, section 8); the dispatcher's own attempt is that arm, so it is not run
# twice.
SKIP = {'goldilocks/poseidon2-rf2-rp3-s0': {str(w): ['sig'] for w in (8, 16, 32)}}
# Smaller rungs of the two named rows' families, and dense MQ below the panel's.
RUNGS = (
    ('gamba', 'gamba-minrank_d_3_p_2_q_6_r_2-15'), ('gamba', 'gamba-minrank_d_3_p_2_q_7_r_2-15'),
    ('goldilocks', 'poseidon2-rf2-rp0-s0'), ('goldilocks', 'poseidon2-rf2-rp1-s0'),
    ('goldilocks', 'poseidon2-rf2-rp2-s0'), ('goldilocks', 'mq-full-8-s0'),
    ('goldilocks', 'bilinear-3x3-s1'), ('w59', 'feistel-mimc-r6'), ('w59', 'feistel-mimc-r7'),
)


# Permutation models beside the Poseidon2 ladder at Goldilocks: the second seed, the degree-5 model
# at 2^31 - 1, the degree-3 model at KoalaBear and Feistel-MiMC, for the sparse high-degree rule.
PERMUTATION = (
    ('goldilocks', 'poseidon2-rf2-rp2-s1'), ('m31', 'poseidon2-rf2-rp0-s0'),
    ('m31', 'poseidon2-rf2-rp2-s0'), ('koalabear', 'poseidon2-rf2-rp0-s0'),
    ('koalabear', 'poseidon2-rf2-rp2-s0'), ('koalabear', 'poseidon2-rf2-rp3-s0'),
    ('w59', 'feistel-mimc-r8'), ('w59', 'feistel-mimc-r9'),
)


def guard_record(binaries, field, name):
    if name.startswith('gen-chandrasekhar-h-'):
        source = dict(n=int(name.rsplit('-', 1)[1]), c=[51, 50], field=field,
                      characteristic=FIELDS[field])
        return campaign.chandrasekhar_record(source)
    call = [str(Path(binaries) / 'm33_qualify'), '--field', field, '--name', name, '--input-only']
    out = subprocess.run(call, capture_output=True, text=True, check=True)
    return campaign_record.record(json.loads(out.stdout), 'm33_qualify', campaign_record.head())


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('--bin', required=True)
    p.add_argument('--inputs', type=Path, required=True)
    p.add_argument('--campaign', type=Path, required=True)
    a = p.parse_args()
    manifest = json.loads(campaign.MANIFEST.read_text())
    tier = campaign.flags(manifest, 'discovery', 'x')[2:]
    rows = []
    for field, names in GUARD.items():
        for name in names:
            row = f'{name}@{field}'
            path = a.inputs / field / name / 'record.json'
            if not path.exists():
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(json.dumps([dict(guard_record(a.bin, field, name), id=row, task='T-GB')]))
            rows.append(dict(set='guard', name=f'{field}/{name}', record=str(path), id=row,
                             flags=GUARD_FLAGS))
    for group, listed in (('panel', PANEL), ('rung', [(f, n, None) for f, n in RUNGS]),
                          ('permutation', [(f, n, None) for f, n in PERMUTATION])):
        for field, name, workers in listed:
            path = a.campaign / field / name / 'record.json'
            row = dict(set=group, name=f'{field}/{name}', record=str(path),
                       id=json.loads(path.read_text())[0]['id'], flags=tier)
            if workers:
                row['workers'] = workers
            if row['name'] in SKIP:
                row['skip'] = SKIP[row['name']]
            rows.append(row)
    print(json.dumps(rows, indent=1))


if __name__ == '__main__':
    main()
