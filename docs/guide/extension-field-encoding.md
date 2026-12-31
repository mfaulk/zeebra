# Extension-field identity and encoding for Python arrays

This contract accompanies the [galois compatibility inventory](galois-compatibility.md) at
`galois==0.4.12`. The current Python `GF(p, k)` object serves polynomial-ring coefficients;
extension `FieldArray` support follows in #2683. The fixtures in
[`extension_encoding_cases.json`](../../bindings/python/tests/extension_encoding_cases.json)
record the representation that later arrays must preserve.

## Field identity

An extension field's arithmetic representation is `(p, k, m)`: a prime characteristic, a positive
degree, and a normalized monic irreducible polynomial `m` of degree `k` over `GF(p)`. Equal order
`p^k` alone does not identify a representation. A value may cross libraries as the same integer
only after both libraries agree on all three components. Conversion between different defining
polynomials requires an explicit isomorphism; no array constructor or mixed-field operation may
reinterpret the integer silently.

Generator metadata also matters to the public object. The existing Zeebra `GF` equality key
contains `(p, k, m, name)`, where `name` is the printed polynomial generator. Preserve this key
for existing ring callers. A future array class must additionally track an explicitly selected
primitive element, if its class factory offers that choice: galois 0.4.12 creates distinct
classes for distinct primitive-element choices even when `(p, k, m)` is equal. Primitive-element
metadata does not change addition or multiplication, but it changes power representation and
class identity. The polynomial generator `a = x mod m` need not be primitive: for the AES modulus
of `GF(2^8)`, its integer encoding is `2` while galois chooses `3` as primitive element.

## Coefficients and integers

Both libraries' tested integer representation is `sum(c[i] * p**i for i in range(k))`, where
`c[0]` is the constant coefficient of a polynomial in the generator. For example, `5` in
`GF(2^8)` denotes `1 + a^2`. A defining polynomial is also stored constant coefficient first in
Zeebra: `GF(2, 8, modulus=[1, 1, 0, 1, 1, 0, 0, 0, 1])` selects the AES polynomial
`x^8 + x^4 + x^3 + x + 1`. galois `Poly` takes the same coefficients in reverse order.
An array's integer dtype stores these packed values, never an implicit coefficient-vector view;
vectors have exactly `k` base-`p` digits. Reject integers outside `[0, p^k)` before narrowing.

## Defaults and compatibility

`GF(2, 2)`, `GF(2, 8)` and `GF(3, 5)` select the shipped Conway polynomials. In galois 0.4.12,
the same orders select those same moduli and primitive element `p`. The committed fixtures check
all three and a custom AES representation of `GF(2^8)`. The two `GF(2^8)` representations have
the same sum for the chosen inputs but different products, `49` and `193`; they cannot mix.

Zeebra's Conway table covers primes through 97, up to degree 12 for `p <= 7`, degree 8 for
`p <= 19`, and degree 7 for the remaining table entries; Python extension fields currently stop
at degree 8. Outside the table, Zeebra deterministically chooses its first monic irreducible
polynomial. That fallback is **not** a galois-compatible default. For example, Zeebra's
`GF(101, 2)` uses `[2, 0, 1]`, while galois 0.4.12 uses `[2, 97, 1]`. A caller needing identical
integer arithmetic must pass the latter explicitly as
`GF(101, 2, modulus=[2, 97, 1])`. A future array class must reject a request for a
*galois-compatible* default where it cannot establish one, or require an explicit modulus; it
must never claim the deterministic fallback is byte-compatible without checking it.

## Provenance and licence review

The crate's Conway table in [`irreducible.rs`](../../src/poly/univariate/irreducible.rs) was
computed from the mathematical definition by
[`2350-conway.sage`](../../tools/reference/2350-conway.sage). Its 199 entries were checked against
Sage's database as an oracle; no database entries were copied into Zeebra. Sage's
[`conway_polynomials` package](https://doc.sagemath.org/html/en/reference/spkg/conway_polynomials.html)
is GPL-3.0-or-later, while [galois](https://github.com/mhostetter/galois) is MIT. This change
adds no Conway table entries or third-party code. The small cross-library fixture records
field parameters and arithmetic results verified against `galois==0.4.12`, not a database dump.

Run `pytest bindings/python/tests/test_extension_encoding.py` with the Python package built.
The Zeebra fixture checks run without galois; the galois check is skipped when the optional
reference package is absent.
