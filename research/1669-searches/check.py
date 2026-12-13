"""Negative tests against a disposable copy of the pinned Eco-13 trace."""
import subprocess
import sys
import tempfile
from pathlib import Path

scratch = Path(sys.argv[1]).resolve()
binary = scratch / "replay/target/release/examples/search"
original = (scratch / "traces/eco-13.tabletrace").read_bytes()
end = 16 + int.from_bytes(original[8:16], "little")
# Eco opens with 13 searches on an empty basis. The second batch has one
# lead, one signature and a rank. Both id 0 and NONE fit as answer words.
second = end + 4 + 13 * 20
assert original[second:second+4] == (1).to_bytes(4, "little")
query = second + 4 + (2 * 13 + 2) * 4
with tempfile.TemporaryDirectory() as directory:
    path = Path(directory) / "bad.tabletrace"

    def reject(data, reason):
        path.write_bytes(data)
        run = subprocess.run([binary, path], capture_output=True, text=True, timeout=60)
        assert run.returncode and reason in run.stderr, run.stderr

    reject(original[:-4], "short search data")
    reject(original + bytes(4), "extra search data")
    wrong_id = bytearray(original)
    wrong_id[query] ^= 1
    reject(wrong_id, "search out of order")
    wrong_choice = bytearray(original)
    for i in range(query + 16, query + 20):
        wrong_choice[i] ^= 255
    reject(wrong_choice, "reducer choice differs")
