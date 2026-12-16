"""Catalog records for #2018's Katsura-7, Katsura-11, Cyclic-5 and Cyclic-7 rows at 2^31 - 1, built
as research/1935-f4-remainder-clocks/records.py builds its rows, one file per row.
Usage: records.py REPO SIG_F4_STUDY REVISION OUT_DIR"""
import json, subprocess, sys
from pathlib import Path

repo, binary, revision, out = sys.argv[1], sys.argv[2], sys.argv[3], Path(sys.argv[4])
sys.path.insert(0, str(Path(repo) / 'tools'))
import campaign_record  # noqa: E402

out.mkdir(parents=True, exist_ok=True)
for name in ('katsura-7', 'katsura-11', 'cyclic-5', 'cyclic-7'):
    call = [binary, '--generate', '--engine', 'f4', '--field', 'm31', '--name', name, '--input-only']
    done = subprocess.run(call, capture_output=True, text=True, check=True)
    record = campaign_record.record(json.loads(done.stdout), 'sig_f4_study', revision)
    row_id = f'{name}@m31'
    (out / f'{row_id}.json').write_text(json.dumps([dict(record, id=row_id, task='gb')]))
    print(row_id)
