# Local Zeebra / galois comparison

Install the Python test extra and NumPy in a virtual environment, then run from the repository
root with the current Zeebra extension on `PYTHONPATH`:

```sh
PYTHONPATH=bindings/python/python python bindings/python/benchmarks/compare_galois.py \
  --profile laptop --out /tmp/zeebra-galois.json --report /tmp/zeebra-galois.md
```

`--profile workstation` increases array, matrix and point sizes and takes nine warm samples.
Each engine and case runs in a separate Python process. The JSON records import time, input
conversion time, first-call time and every warm sample in nanoseconds, plus process peak RSS,
versions, platform, field, dtype, shape and thread environment. The result is checked against
an independent modular-integer oracle before warm timing. No speed threshold is imposed.

Construction and arithmetic use field arrays on both sides. Matrix and polynomial cases use
Zeebra's existing scalar APIs until their field-array bridges land; the `variant` field makes
that distinction explicit. The transform case is marked unsupported until explicit Zeebra
transform bindings are available. Unsupported rows are retained in the report without timings.
The report is a local development measurement; pinned workstation comparisons belong in #2691.
