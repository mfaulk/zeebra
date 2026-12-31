"""The base wheel keeps NumPy optional after the coding classes are exported."""

import subprocess
import sys


def test_import_without_numpy():
    script = """
import builtins
original_import = builtins.__import__
def without_numpy(name, *args, **kwargs):
    if name == 'numpy' or name.startswith('numpy.'):
        raise ImportError('NumPy is unavailable')
    return original_import(name, *args, **kwargs)
builtins.__import__ = without_numpy
import zeebra
assert int(zeebra.GF(13)(15)) == 2
"""
    subprocess.run([sys.executable, "-c", script], check=True)
