"""Read and identify the raw records backing a research note."""

import gzip
import hashlib
import json
from pathlib import Path


def iter_jsonl(path):
    """Yield one JSON value per nonblank line from a plain or gzip-compressed record."""
    path = Path(path)
    open_record = gzip.open if path.suffix == ".gz" else open
    with open_record(path, "rt", encoding="utf-8") as stream:
        for line_number, line in enumerate(stream, 1):
            if line.strip():
                try:
                    yield json.loads(line)
                except json.JSONDecodeError as error:
                    raise ValueError(f"{path}:{line_number}: {error.msg}") from error


def sha256_file(path):
    """Return the SHA-256 of the artifact as stored, including any compression."""
    digest = hashlib.sha256()
    with open(path, "rb") as stream:
        for block in iter(lambda: stream.read(128 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()
