"""Build one private runner input. Store wide exponents as index/value pairs after hashing."""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import air_chain_corpus
import campaign_manifest
import campaign_record


def compact(record):
    for equation in record["equations"]:
        for term in equation:
            term["nonzero"] = [[i, x] for i, x in enumerate(term.pop("exponents")) if x]
    return record


if __name__ == "__main__":
    if sys.argv[1] == "controls":
        records = []
        for name in ("cyclic-7", "katsura-11", "mq-dense-12-s12", "mq-dense-16-s16"):
            row = dict(id=name + "@m31", task="T-GB",
                       source=dict(kind="sig_f4_study", name=name, field="m31"))
            records.append(campaign_manifest.build(row, sys.argv[2]))
    else:
        height, binary, directory = sys.argv[1:]
        records = [compact(air_chain_corpus.record(int(height), binary, directory, campaign_record.head()))]
    json.dump(records, sys.stdout, separators=(",", ":"))
