"""Write one catalog file per row: gen_records.py ROOT BINDIR OUTDIR ID..."""
import json
import pathlib
import sys

root, bindir, out = map(pathlib.Path, sys.argv[1:4])
sys.path.insert(0, str(root / 'tools'))
import campaign_manifest as campaign  # noqa: E402

rows = {r['id']: r for r in json.loads((root / 'research/1442-campaign/manifest.json').read_text())['rows']}
out.mkdir(parents=True, exist_ok=True)
for rid in sys.argv[4:]:
    record = campaign.build(rows[rid], bindir)
    campaign.check_identity(rows[rid], record)
    (out / f'{rid}.json').write_text(json.dumps([record]))
    print(rid, 'ok')
