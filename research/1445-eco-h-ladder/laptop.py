#!/usr/bin/env python3
"""Replay the campaign input verification for #1445."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_manifest as campaign
import campaign_record
from corpus_lineage import normalized_equations

REVISION = 'f18c2db3a288f20f63f752b44e0171cf1cb86163'
FIXTURES = {
    'eco15-15.txt': ('gf32003', '1fba8b1b2dc47ccd0ceda5959035d32aeb3add7aab891e221ac0358751756a10'),
    'eco15-31.txt': ('m31', '277ac5cfc2fde8317861ac2d2b57cde9c6cb35c737a8e92fa7e76ee79df3fe0a'),
}


def ordered_equations(record):
    return [
        normalized_equations(dict(record, equations=[equation]))[0]
        for equation in record['equations']
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bin', type=Path, required=True, help='directory containing sig_f4_study')
    parser.add_argument('--gamba', type=Path, required=True, help='directory containing both fixtures')
    args = parser.parse_args()

    manifest = json.loads(campaign.MANIFEST.read_text())
    campaign.validate(manifest)
    rows = [row for row in manifest['rows'] if row['issue'] == 1445]
    if not rows:
        raise SystemExit('No #1445 rows in the manifest')
    for row in rows:
        record = campaign.build(row, binaries=args.bin)
        campaign.check_identity(row, record)
        print(row['id'], record['normalized_input_digest'])

    for filename, (field, checksum) in FIXTURES.items():
        data = (args.gamba / filename).read_bytes()
        if hashlib.sha256(data).hexdigest() != checksum:
            raise SystemExit(f'{filename}: SHA-256 disagrees with the pinned fixture')
        fixture = campaign_record.gamba_record(data, filename, REVISION)
        row = {
            'id': f'eco-15@{field}',
            'task': 'T-GB',
            'source': {'kind': 'sig_f4_study', 'name': 'eco-15', 'field': field},
        }
        generated = campaign.build(row, binaries=args.bin)
        if (fixture['field'] != generated['field']
                or ordered_equations(fixture) != ordered_equations(generated)):
            raise SystemExit(f'{filename}: ordered equations differ after positional renaming')
        print(filename, 'matches', row['id'], generated['normalized_input_digest'])


if __name__ == '__main__':
    main()
