# sage-zeebra

Gröbner bases and point solving for Sage ideals over prime fields, computed by the `zeebra` binary.

```sh
cargo install zeebra
sage -pip install ./bindings/sage
```

Usage, limits and exceptions are in [`docs/guide/sage.md`](../../docs/guide/sage.md).

| Tests | Command |
|---|---|
| Formats and exit statuses, no Sage needed | `python3 -m unittest discover -s bindings/sage/tests` |
| Agreement with Sage | `ZEEBRA=<binary> sage -python bindings/sage/tests/sage_checks.py` |
