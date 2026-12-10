#!/usr/bin/env python3
"""point_record.py ROOT ROW COMMIT OUT: write a T-PT1 permutation row's record, and print the tiers' flags."""
import json
import pathlib
import sys

root, row, commit, out = sys.argv[1:5]
sys.path.insert(0, root + '/tools')
import campaign_manifest as campaign  # noqa: E402
import permutation_corpus  # noqa: E402

m = json.loads(campaign.MANIFEST.read_text())
for tier in ('discovery', 'selected'):
    print(tier, ' '.join(campaign.flags(m, tier, 'adaptive')), campaign.job_limits(m, tier))
model, field = row.removeprefix('pt-').split('@')
record = dict(permutation_corpus.record(model, field, commit, task='T-PT1'), id=row)
path = pathlib.Path(out)
path.parent.mkdir(parents=True, exist_ok=True)
path.write_text(json.dumps([record]))
print(path, {k: v for k, v in record.items() if len(json.dumps(v)) < 100})
