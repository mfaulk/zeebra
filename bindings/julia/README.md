# Zeebra.jl

Gröbner bases and point solving for Oscar, Nemo and AbstractAlgebra ideals over prime fields,
computed by the `zeebra` binary.

```sh
cargo install zeebra
julia -e 'using Pkg; Pkg.develop(path="bindings/julia")'
```

Usage, limits and exceptions are in [`docs/guide/julia.md`](../../docs/guide/julia.md).

| Tests | Command |
|---|---|
| Formats, exit statuses and refusals, no Oscar or binary needed | `julia --project=bindings/julia -e 'using Pkg; Pkg.test()'` |
| Agreement with Oscar, in an environment with Oscar, JSON and this package | `ZEEBRA=<binary> julia --project=<env> bindings/julia/test/oscar_checks.jl` |
