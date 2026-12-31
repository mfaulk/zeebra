# qLDPC classical code migration check

This opt-in check pins [qLDPC 0.5.1](https://pypi.org/project/qldpc/0.5.1/) and
`galois==0.4.12`. From the repository root, after building the Python extension:

```sh
python3.12 -m venv /tmp/zeebra-qldpc-venv
/tmp/zeebra-qldpc-venv/bin/python -m pip install -r bindings/python/tests/optional/requirements-qldpc.txt
PYTHONPATH=bindings/python/python /tmp/zeebra-qldpc-venv/bin/python -m pytest -q \
  bindings/python/tests/optional/test_qldpc_workflow.py
```

The test uses the unmodified `qldpc.codes.ClassicalCode` as its galois baseline. A small binary
parity-check matrix gives dimension 2. The local Zeebra adapter uses `field_array_class(2)` and
compares rank, row-reduced parity checks, generator row span and zero syndromes against qLDPC.
The field-array constructor, ndarray view, matrix product, row reduction and null space reflect
operations in qLDPC's `codes/common.py`. This is an extracted workflow fixture; it does not run
qLDPC's own test suite or modify its source. The original fixture uses
`np.any(np.asarray(...))` for the Boolean syndrome check; the integrated array API now also
supports `np.any(field_array)` directly.

The direct `ClassicalCode(zeebra_array, field=2)` call succeeds by converting the integer ndarray
back to a galois field array, so it is not downstream use of Zeebra's arithmetic. A one-line
`galois` import replacement fails during qLDPC import at `galois.FieldArray` in `qldpc/math.py`:
`AttributeError: module 'zeebra' has no attribute 'FieldArray'`. qLDPC also uses galois class
identity, `GF2`, field-class views and cached field metadata. Those are migration blockers for
unmodified qLDPC; a local adapter can use Zeebra's array methods without changing qLDPC.
