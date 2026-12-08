#!/usr/bin/env python3
"""Verify raw record helpers and the starter summary."""

import gzip
import hashlib
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

TOOLS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TOOLS))
from research_records import iter_jsonl, sha256_file  # noqa: E402


class ResearchRecordsTest(unittest.TestCase):
    def test_plain_and_compressed_records(self):
        payload = b'{"row":"alpha"}\n\n{"row":"beta"}\n'
        with tempfile.TemporaryDirectory() as directory:
            for name, raw in [("runs.jsonl", payload), ("runs.jsonl.gz", gzip.compress(payload))]:
                with self.subTest(name=name):
                    record = Path(directory) / name
                    record.write_bytes(raw)
                    digest = hashlib.sha256(raw).hexdigest()
                    self.assertEqual(list(iter_jsonl(record)), [{"row": "alpha"}, {"row": "beta"}])
                    self.assertEqual(sha256_file(record), digest)
                    output = subprocess.check_output(
                        [sys.executable, TOOLS / "templates/research-campaign/summarize.py", record],
                        text=True,
                    )
                    self.assertEqual(output, f"Rows: 2\nSHA-256: {digest}\n")

    def test_invalid_record_has_line_number(self):
        with tempfile.TemporaryDirectory() as directory:
            record = Path(directory) / "runs.jsonl"
            record.write_text("{}\ninvalid\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, r"runs\.jsonl:2:"):
                list(iter_jsonl(record))


if __name__ == "__main__":
    unittest.main()
