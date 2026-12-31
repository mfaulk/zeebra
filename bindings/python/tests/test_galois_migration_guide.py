"""Execute every Python example in the versioned galois migration guide."""

from pathlib import Path
import re
import subprocess
import sys

import pytest


GUIDE = (Path(__file__).resolve().parents[3] /
         "docs/guide/galois-migration-0.4.12.md")
BLOCKS = re.findall(r"```python\n(.*?)\n```", GUIDE.read_text(), re.S)


@pytest.mark.parametrize("example", BLOCKS)
def test_guide_example(example):
    assert len(BLOCKS) == 5
    subprocess.run([sys.executable, "-c", example], check=True)
