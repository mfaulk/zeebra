"""Write the point rows' corpus records for #1878 into one catalog file."""
import json
import sys

sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[2] / 'tools'))
import permutation_corpus  # noqa: E402

commit, out = sys.argv[1], sys.argv[2]
rows = sys.argv[3:]
records = []
for rid in rows:
    model, field = rid.removeprefix('pt-').split('@')
    records.append(dict(permutation_corpus.record(model, field, commit, task='T-PT1'), id=rid))
json.dump(records, open(out, 'w'))
for r in records:
    print(r['id'], r['variables'] if isinstance(r['variables'], int) else len(r['variables']))
