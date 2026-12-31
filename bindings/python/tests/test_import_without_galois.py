"""The production package must import with galois unavailable."""

import subprocess
import sys


def test_base_import_without_galois():
    code = """
import builtins
original = builtins.__import__
def without_galois(name, *args, **kwargs):
    if name == 'galois' or name.startswith('galois.'):
        raise ModuleNotFoundError("No module named 'galois'")
    return original(name, *args, **kwargs)
builtins.__import__ = without_galois
import zeebra
assert zeebra.GF(7)(8) == 1
"""
    subprocess.run([sys.executable, "-c", code], check=True)
