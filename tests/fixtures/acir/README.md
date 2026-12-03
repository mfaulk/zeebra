# ACIR fixtures

Each `<name>.acir` is the standard output of

```sh
nargo compile --print-acir
```

with `nargo` 1.0.0 (`275d3ab1a5c916c6ea73e8d6b943f685f574500c`), in a package whose `src/main.nr` is
`<name>.nr`. The programs were written for this repository.

`is_zero_bug` is deliberately under-constrained, and `nargo` warns about it. `memory` compiles to
opcodes the reader refuses.
