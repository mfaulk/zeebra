# OpenF4 driver

A small C++ driver (#2006) that reads a polynomial system from a file, calls one of OpenF4's
three library entry points, and writes the reduced grevlex basis. It is Zeebra's own code against
the functions `libopenf4.h` declares; no OpenF4 source is copied. OpenF4 is GPL-3.0-or-later, so
the executable is too: it is built outside the repository, run only as a subprocess by
`src/grobner/external/openf4.rs`, and never linked into Zeebra
([`docs/research/2006-openf4-binary-extensions.md`](../../../docs/research/2006-openf4-binary-extensions.md)).

```sh
tools/external/provision-openf4.sh           # serial; prints the installed path
tools/external/provision-openf4.sh openmp    # OpenMP, where the compiler has it
```

Both install `$ZEEBRA_EXT_PREFIX/bin/openf4-driver` with a `.build` sidecar, so the two variants
need two prefixes.

## Interface

```text
openf4-driver [--threads <n>] <system> <basis>
openf4-driver --version
```

`<system>` holds one `field` line, one `vars` line and one polynomial a line:

```text
field gf2ext t^8+t^4+t^3+t+1
vars v000 v001
(t^3+1)*v000^2+(t)*v001^1+(1)
(1)*v000^1*v001^1+(t^2+1)
```

The field is `prime <p>` (3 ≤ p ≤ 4,294,967,291), `gf2`, or `gf2ext <modulus in t>`. Over an
extension a coefficient is a parenthesised polynomial in `t`. `<basis>` gets OpenF4's own text,
one basis element a line. stdout gets `solve_ns` (the clock around the library call), `threads`
(the effective count) and `polynomials`.

The driver refuses two inputs OpenF4 would misread: a variable name that occurs inside another,
and, over an extension, a variable name that contains `t`. It does not merge repeated monomials,
which OpenF4 also misreads; the Rust adapter does that before writing the file. The serial
variant refuses `--threads` above 1.

Exit status is 0 on a basis and 2 on a usage error, a refused input or an empty result.
