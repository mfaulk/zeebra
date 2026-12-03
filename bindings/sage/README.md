# sage-zeebra

Gröbner bases and point solving for Sage ideals over prime fields, computed by the `zeebra` binary or, on request, by
the `zeebra` Python package in the same process.

```sh
cargo install zeebra
sage -pip install ./bindings/sage
```

Usage, limits and exceptions are in [`docs/guide/sage.md`](../../docs/guide/sage.md).

| Tests | Command |
|---|---|
| Formats and exit statuses, no Sage needed | `python3 -m unittest discover -s bindings/sage/tests` |
| Agreement with Sage | `ZEEBRA=<binary> sage -python bindings/sage/tests/sage_checks.py` |
| The same, in process | `ZEEBRA_TRANSPORT=inprocess sage -python bindings/sage/tests/sage_checks.py` |
