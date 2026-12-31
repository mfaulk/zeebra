"""Opt-in qLDPC 0.5.1 consumer check; run with the qLDPC test environment."""

from importlib.metadata import version
import subprocess
import sys

import numpy as np
import pytest

galois = pytest.importorskip("galois")
qldpc = pytest.importorskip("qldpc")

import zeebra


def test_classical_code_adapter_matches_unmodified_qldpc():
    assert version("qldpc") == "0.5.1"
    assert version("galois") == "0.4.12"
    from qldpc.codes import ClassicalCode

    parity = [[1, 1, 0, 1], [0, 1, 1, 1]]
    baseline = ClassicalCode(parity, field=2)
    F = zeebra.field_array_class(2)
    check = F(parity)
    generator = check.null_space()

    assert isinstance(check, np.ndarray)
    assert not isinstance(check, galois.FieldArray)
    assert np.asarray(check).tolist() == baseline.matrix.tolist()
    assert np.linalg.matrix_rank(check) == baseline.rank == 2
    assert generator.shape == baseline.generator.shape == (2, 4)
    assert np.asarray(generator.row_space()).tolist() == baseline.generator.row_space().tolist()
    with pytest.raises(TypeError, match="numpy.any"):
        np.any(check @ generator.T)
    assert not np.any(np.asarray(check @ generator.T))
    assert np.asarray(check.row_reduce()).tolist() == baseline.matrix.row_reduce().tolist()

    # The unmodified consumer accepts our ndarray as integer input, then converts it to galois.
    imported = ClassicalCode(check, field=2)
    assert isinstance(imported.matrix, galois.FieldArray)
    assert imported.generator.tolist() == baseline.generator.tolist()


def test_one_line_import_replacement_fails_at_fieldarray_type_alias():
    script = 'import sys, zeebra; sys.modules["galois"] = zeebra; import qldpc'
    result = subprocess.run([sys.executable, "-c", script], capture_output=True, text=True)
    assert result.returncode != 0
    assert "AttributeError: module 'zeebra' has no attribute 'FieldArray'" in result.stderr
