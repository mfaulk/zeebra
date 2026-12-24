#!/usr/bin/env python3
"""Catalog records for #2274's claimed rows, built as research/2018-pair-update-guards/records.py
builds its rows: one file a row, from `sig_f4_study --generate --input-only`.

    records.py SIG_F4_STUDY REVISION OUT_DIR

Each row with an earlier frozen record is checked against that record's
`normalized_input_digest`; a difference is an error, and the script exits 1 without writing it.
"""
import json
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_record  # noqa: E402

# (field, name): the normalized input digest of the record an earlier job froze, and that job.
ROWS = {
    ('m31', 'katsura-12'): ('59cf18ff316301b9e39e95a3b647df7306d31f2a2648f24642a88b7e6ecd1b3b', '112e3c9c3013'),
    ('m31', 'eco-11'): ('08c085f92c01ea75e0e05582fcc55928eee90c71d8a78171e76297ba6615928d', '112e3c9c3013'),
    ('m31', 'eco-12'): ('10eb962fb9c96028d04a4a9db6df21a9ab3e3cb3a3648486aed3b93283ec0614', '1bdd3a3a7f57'),
    ('m31', 'noon-7'): ('2f1a399c86cf70f15d66ea4bfd4fc8d6e3a465a2be03fe43dc10c6a088b77971', '112e3c9c3013'),
    ('m31', 'mq-random-10-s3'): ('72d9a614ad864cfd81ad9254ece8fd70a56f3f22df6b2377bdc028b48a087c6d', '112e3c9c3013'),
    ('m31', 'mq-random-10-s1'): (None, None),
    ('goldilocks', 'katsura-11'): ('d87c09ab44c2864df60abb4f688da802bf6acd7d9f8cb19276de533e1e070be3', '1bdd3a3a7f57'),
    ('goldilocks', 'noon-9'): ('c606fdf7c7d7f5b2ea012482b54192c2211813944a29ff0236c72fae4c737300', '1bdd3a3a7f57'),
    ('goldilocks', 'mq-random-10-s0'): (None, None),
}


def main():
    binary, revision, out = sys.argv[1], sys.argv[2], pathlib.Path(sys.argv[3])
    out.mkdir(parents=True, exist_ok=True)
    bad = 0
    for (field, name), (frozen, job) in ROWS.items():
        call = [binary, '--generate', '--engine', 'f4', '--field', field, '--name', name, '--input-only']
        done = subprocess.run(call, capture_output=True, text=True, check=True)
        record = campaign_record.record(json.loads(done.stdout), 'sig_f4_study', revision)
        row_id = f'{name}@{field}'
        digest = record['normalized_input_digest']
        if frozen and digest != frozen:
            print(f'{row_id}: digest {digest} is not job {job}\'s {frozen}', file=sys.stderr)
            bad += 1
            continue
        (out / f'{row_id}.json').write_text(json.dumps([dict(record, id=row_id, task='gb')]))
        print(row_id, digest, f'identical to job {job}' if frozen else 'no earlier record')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
