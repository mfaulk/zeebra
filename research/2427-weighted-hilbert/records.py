"""Read the study's output: a stream of JSON objects, one per instance."""

import gzip
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent


def load(path=HERE / "runs.json.gz"):
    opener = gzip.open if str(path).endswith(".gz") else open
    with opener(path, "rt") as handle:
        text = handle.read()
    decoder = json.JSONDecoder()
    at, rows = 0, []
    while True:
        while at < len(text) and text[at].isspace():
            at += 1
        if at >= len(text):
            return rows
        row, at = decoder.raw_decode(text, at)
        rows.append(row)
