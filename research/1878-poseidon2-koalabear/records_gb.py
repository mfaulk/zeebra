"""Write T-GB permutation-row records (`name@field`) for #1878's held-out set into one catalog."""
import json
import sys

sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[2] / 'tools'))
import permutation_corpus  # noqa: E402

commit, out = sys.argv[1], sys.argv[2]
records = []
for rid in sys.argv[3:]:
    model, field = rid.split('@')
    records.append(dict(permutation_corpus.record(model, field, commit, task='T-GB'), id=rid))
json.dump(records, open(out, 'w'))
print(len(records), 'records')
