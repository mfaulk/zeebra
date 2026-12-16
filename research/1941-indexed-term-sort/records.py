"""The narrow control rows' catalog records, as #2177's records.py builds them, with Eco-12 in
place of Cyclic-7. Usage: records.py REPO SIG_F4_STUDY OUT"""
import json, subprocess, sys
from pathlib import Path

repo, binary, out = sys.argv[1], sys.argv[2], sys.argv[3]
sys.path.insert(0, str(Path(repo) / 'tools'))
import campaign_record  # noqa: E402

rows = [('katsura-11@m31', 'm31', 'katsura-11'),
        ('mq-dense-16-s16@m31', 'm31', 'mq-dense-16-s16'),
        ('eco-12@m31', 'm31', 'eco-12')]
records = []
for row_id, field, name in rows:
    call = [binary, '--generate', '--engine', 'f4', '--field', field, '--name', name, '--input-only']
    done = subprocess.run(call, capture_output=True, text=True, check=True)
    record = campaign_record.record(json.loads(done.stdout), 'sig_f4_study', campaign_record.head())
    records.append(dict(record, id=row_id, task='gb'))
json.dump(records, open(out, 'w'))
print(len(records))
