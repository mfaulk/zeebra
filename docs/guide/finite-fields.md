# Finite fields

Prime fields from 31 to 255 bits, binary and extension fields, and what their arithmetic costs.

`PrimeFieldElement64<P>` holds elements in **Montgomery form** when `P` is odd and at least
2^32, storing `a * 2^64 mod P` rather than `a`. Below 2^32 it stores the canonical residue: the
product of two residues then fits a `u64`, whose remainder by a constant LLVM lowers to a
reciprocal multiply, and `P = 2^31 - 1` reduces by shift and add. That made `Zp2147483647`'s F4
call on MQ10 25% faster (#270; [the measurements](../research/field-arithmetic-specialization.md)).
Goldilocks (`Zp18446744069414584321`, 2^64 - 2^32 + 1) is the one modulus above 2^32 that is also
canonical: 2^64 = 2^32 - 1 and 2^96 = -1 reduce its 128-bit product more cheaply than Montgomery
does, 0.63x on a throughput multiply and 3-4% off an F4 call or an NTT (#781). This is an
internal representation and is not observable through the public API: `value()`, `Display`, and
the serialized form all give the canonical residue in `[0, P)`, and the serialized bytes are
unchanged by it.

The reason is that multiplication used to compute `(a as u128 * b as u128) % P as u128`. A
const-generic modulus does not save that — LLVM does not strength-reduce a 128-bit remainder, so
every field multiplication compiled to a call to `__umodti3`, compiler-rt's *software* 128-bit
division. Montgomery reduction replaces the division with two multiplications and a shift.

Two consequences worth knowing:

- For a Montgomery modulus, `value()` is a Montgomery reduction, not a field read. A hot loop
  should hold field elements and convert at the boundary rather than call `value()` per iteration.
- `P = 2` is supported and takes the canonical path, because `2^64` is not invertible modulo
  an even number. The branch is on a const generic, so it is resolved at compile time.
- A loop that multiplies many elements by one factor can call `factor.prepare_factor()` once and
  `x.mul_prepared(&prepared)` per element. Every field supports it (the default is a plain
  multiply); for Montgomery moduli below 2^63 it is Shoup's method, which takes F4's call
  0.81–0.97x across MQ10 and five public families at a 62-bit prime (#779, §6 of the
  measurements).

`PrimeFieldElement128<P>` reduced a 256-bit product by allocating software long division, which
made it the slowest field in the crate — slower than one four times as wide. It was deprecated
rather than converted (#163) and **removed in #1719**; the paragraph after the table says why, and
[`Proth68Fr`](../../src/fields/prime_field_256.rs) is the replacement. Its row stays as the record.
`cargo bench --bench field_arithmetic`, per operation:

| field | width | mul | add | sub | inverse |
|---|---:|---:|---:|---:|---:|
| `Mersenne31` | 31, in 4 bytes | 1.35 ns | 0.75 ns | 0.75 ns | **100 ns** |
| `Zp2147483647` | 31 | 1.76 ns | 1.10 ns | 0.95 ns | **124 ns** |
| `Zp18446744073709551557` | 64 | 1.71 ns | 1.05 ns | 0.97 ns | **236 ns** |
| `PrimeFieldElement128` — removed | 68 | **130.6 ns** | 2.10 ns | 1.90 ns | **17.84 µs** |
| `Bn254Fr` | 254 | 18.71 ns | 3.69 ns | 3.41 ns | 3.77 µs |
| `Bls12_381Fr` | 255 | 19.34 ns | 3.52 ns | 3.27 ns | 3.97 µs |

The `Zp2147483647` row predates #270's move off Montgomery form for moduli below 2^32 and has not
been re-measured through this bench; `examples/field_reduction` has the current per-kernel figures.
The three bold inversion figures are from #160 and replace 227, 246 and 509 ns. Those three fields
invert by Fermat, and Fermat went through a *recursive* `pow` when the trait already had the
iterative `pow_limbs` next to it — 2.0x to 2.3x for one line per field, with no change to the
result. The other three rows do not use that route and are unchanged;
`docs/MILESTONE-LARGE-PRIME-FIELDS.md` §4.1.1 has the before/after table, the controls, and why
replacing Fermat with binary extended Euclid measured *slower* at these widths.

Read the last three rows together: a 254-bit multiply is **7.0x faster** than the 68-bit one, and
10.9x slower than the 64-bit one. A claim about what field width costs has to say which baseline
it means. Inversion over a wide field is 202 multiplies, so pivot normalization should multiply by
a precomputed inverse rather than divide per entry.

### Why the 128-bit field was removed rather than converted

#163 asked whether to put `PrimeFieldElement128` into Montgomery form, and the question it asked
be settled first was: *is there a modulus between 2^64 and 2^128 that this crate wants to compute
over, which `PrimeFieldElement256` does not already serve better?* The answer is no.

The type had **no non-test caller** — its only consumers were the field conformance tests, the
`for_each_field!` arm, and the benchmark that measured how slow it was. And `PrimeModulus256` takes
its modulus as `[u64; 4]`, so any prime in that range is simply the low two limbs with the top two
zero. The one candidate justification was an NTT-friendly prime in the range, since `two_adicity`
is a property of the order rather than of the backing width; `Proth68Fr` is exactly that prime
(3*2^66 + 1, two-adicity 66) over `PrimeFieldElement256`.

Measured at `ece0d05`, `cargo bench --bench field_arithmetic` under `tools/benchlock.sh` with
`taskset --cpu-list 0-7`, one criterion process, 256 operations per iteration divided out. The
same modulus on both 68-bit rows, so the comparison is the representation alone:

| field | backing | mul | inverse |
|---|---|---:|---:|
| `Zp18446744073709551557` | 64-bit Montgomery | 1.81 ns | 274 ns |
| `PrimeFieldElement128` — removed | `u128`, long division | **136.8 ns** | **18.36 µs** |
| `Proth68Fr` — the replacement | 2-limb CIOS | **14.01 ns** | **847 ns** |
| `Bn254Fr` | 4-limb CIOS | 19.78 ns | 3.825 µs |

Same field, same modulus: **9.8x on multiplication and 21.7x on inversion**, for declaring it as
two limbs of a `PrimeModulus256` instead of a `u128`. `Proth68Fr` also beats `Bn254Fr` by 1.4x and
4.5x, which is what two CIOS limbs against four should do — so the "cost of width" really is a
cost of limbs, and the 68-bit field was never paying it.

The outer rows are **controls**: nothing in this change touches them, and they reproduce the table
above to within this machine's noise (1.81 against 1.71 ns, 19.78 against 18.71 ns), which is what
licenses reading the two middle rows against each other.

The type was first deprecated, because it was `pub`, and then removed in #1719 with
`integers::U256`, which only it used. `Proth68Fr` takes its place in `for_each_field!`, and the
`p68` bench row went with it: the figures above are the record of what a dividing multiply cost.

Two other field types gained the same treatment, each measured on the operation rather than on a
whole computation, because at the time both modules were private and no bench target could reach
them:

- `BinaryFieldElement<P>` multiplies with `PCLMULQDQ` and reduces by Barrett rather than by a
  bit-at-a-time loop and long division — **212.70 to 2.02 ns** per multiply over GF(2^63). The
  instruction is probed at run time, since it is not implied by the `x86-64-v3` floor, and the
  scalar fallback is kept and tested. On aarch64 the same product is `PMULL` (`vmull_p64`, the
  `aes` extension), probed with `is_aarch64_feature_detected!("aes")`, which is a compile-time
  `true` on `aarch64-apple-darwin` (#1847): GF(16) multiply-subtract on an M4 Pro went from 64 to
  1.2 ns ([`research/1847-pmull/`](../../research/1847-pmull/README.md)).
- `ExtensionFieldElement<P, N, M>` reduces once per output coefficient instead of once per partial
  product, O(N) instead of O(N^2), under a compile-time overflow bound; the per-multiplication heap
  allocation is gone.

Both are public now. `Gf16`, `Gf32`, `Gf256`, `Gf13Pow4` and `Gf256Mq` are the declared
instantiations. `Gf16` reduces modulo `x^4 + x + 1`, as Singular's `(2^4,a)` and M4GB do.

**`Gf256` and `Gf256Mq` are both GF(2^8) and are not interchangeable.** `Gf256` reduces modulo
`x^8 + x^4 + x^3 + x + 1` (`0x11B`, the AES polynomial); `Gf256Mq` modulo
`x^8 + x^4 + x^3 + x^2 + 1` (`0x11D`), which is what the Fukuoka MQ Challenge specifies for its
GF(2^8) families. The two are isomorphic and the arithmetic differs: over the first
`0x57 * 0x83 = 0xc1` (FIPS-197 §4.2), over the second it does not, and more than fifty thousand of
the 65025 nonzero operand pairs separate them. An order check cannot tell them apart — both have
order 256 — so the field is named at the type level rather than inferred.
The Fukuoka MQ Challenge files use the second, which is why an importer for them must name it.

**An integer names an element of an extension field in two different ways, and the API keeps them
apart.** `FiniteField::new` is the image of an integer under the unique ring homomorphism from the
integers — `val mod p` — so over an extension it only ever reaches the prime subfield, and walking
it over `0..q` is not an enumeration. `KnownOrder::element_at` is the bijection from `0..q`, and
`FiniteField::from_str` reads the text `Display` writes, which is the coefficient bit pattern over
GF(2^m) and the bracketed coefficient list over GF(p^k):

```rust
use zeebra::{fields::{Gf13Pow4, Gf256}, FiniteField, KnownOrder, One};

// `new` is the embedding: 5 copies of one, which in characteristic two is one.
assert_eq!(<Gf256 as FiniteField>::new(5), Gf256::one());

// `from_str` is the representation, and inverts `Display`.
let x2_plus_1 = <Gf256 as FiniteField>::from_str("5").unwrap();
assert_eq!(x2_plus_1.to_string(), "5");
assert_eq!(Gf256::element_at(5), Some(x2_plus_1));

// Out of range is a `Result`, not a panic.
assert!(<Gf256 as FiniteField>::from_str("256").is_err());

// Over GF(13^4) a bare decimal is the base-13 digits; `Display`'s own form reads back too.
assert_eq!(
    <Gf13Pow4 as FiniteField>::from_str("170").unwrap().to_string(),
    "[1, 0, 1, 0]",
);
assert_eq!(
    <Gf13Pow4 as FiniteField>::from_str("[1, 0, 1, 0]"),
    <Gf13Pow4 as FiniteField>::from_str("170"),
);
```

`element_at`'s default is `new`, which is that bijection exactly when `q = p`, and returns `None`
for every index over a field whose order and characteristic differ — so a field that has not
overridden it reports that it cannot be enumerated rather than enumerating its prime subfield and
returning a count that is wrong rather than failed.

## Characteristic two in the solver, and field equations

The Gröbner stack is generic over `FiniteField` and had never been run in even characteristic. It
works: `grobner::tests::test_the_whole_pipeline_over_gf2` and its `Gf256` twin take a planted
system through F4, agreement with Buchberger, FGLM, both routes to lex, and `solve_one`, with the
recovered point re-evaluated against the original system. Neither needed a change to the solver.

One trap, asserted rather than described. `benchmark_systems::planted` **degenerates in
characteristic two**: its first generator per variable pair is `x^2 + y^2 - (a^2 + b^2)`, and since
`x^2 + y^2 = (x + y)^2` here that is a perfect square, so the ideal is nonradical. A reader who
assumed the generator behaves the same in every characteristic would mis-read every
characteristic-two measurement taken with it, so
`grobner::tests::test_planted_degenerates_to_a_square_in_characteristic_two` pins it.

A system over `F_q` has two different solution sets — the points of the variety over the algebraic
closure, and the points with coordinates in `F_q` itself. Most applications ask for the second,
which is cut out by adjoining the field equations `x_i^q - x_i`:

```rust
use zeebra::{
    fields::Zp2,
    grobner::{classify_ideal, f4, field_equations::with_field_equations, IdealClass},
    MonomialOrder, Monomial, MultivariatePolynomial, One,
};

let grevlex = MonomialOrder::GradedReverseLexicographic;

// x*y, in two Boolean variables: positive-dimensional over the closure.
let system: Vec<MultivariatePolynomial<2, Zp2>> =
    vec![MultivariatePolynomial::new(&[(Monomial::new(&[1, 1]), Zp2::one())])];
let bare = f4(&system, grevlex).unwrap();
assert_eq!(classify_ideal(&bare, grevlex), IdealClass::PositiveDimensional);

// Adjoining x^2 - x per variable forces zero dimension.
let extended = with_field_equations(&system).unwrap();
let basis = f4(&extended, grevlex).unwrap();
assert_eq!(classify_ideal(&basis, grevlex), IdealClass::ZeroDimensional);
```

Because `x^q - x` is squarefree and splits completely over `F_q`, the extended ideal is **radical**,
so `dim F_q[x]/I` is exactly the number of `F_q`-rational points — counted once each, however many
times they occur in `I`. That makes a solution count a machine-independent invariant, and
`field_equations`' tests check it against exhaustive enumeration at `n = 8` over GF(2).

**Adjoining them is a judgement about `q`, not a default, and nothing here chooses for the caller.**
The generator has degree `q`, so it only pays when `q` is below the degree the computation would
reach anyway. Over GF(2) that is degree 2 and the answer is essentially always yes. Over GF(31) it
is degree 31 against measured solving degrees of 4 to 9 on dense quadratic systems, so the answer
is no. Over GF(65521), degree 65521 is absurd.
`field_equations` refuses outright only when `q` exceeds a monomial exponent, which is a
representation limit rather than a policy.

The *solving* half is covered end to end over both characteristic-two fields by
`tests/boolean_readiness.rs`. Over GF(2), `fglm_to_lex` converts the field-equation ideal and
`solve_zero_dimensional` returns **exactly** the point set an exhaustive walk of all 256 assignments
finds — no dropped solution and none invented over an extension. Over GF(2^8) the degree-256
equations are usable rather than merely representable, and `roots` works, which exercises the
characteristic-two trace splitter at `m = 8` where every earlier test had `m = 1`.

Three caveats a caller should know, each asserted rather than described:

- **GF(2) is `Zp2`, not `BinaryFieldElement<0b11>`.** The two are the same field — the full operation
  tables agree — but `Zp2` is 4 bytes to the other's 8 and needs no carry-less multiply for a field
  where multiplication is `and`.
- **A GF(2^8) coefficient is written as its bit pattern.** `MultivariatePolynomial::parse` works over
  `Gf256`, reading each decimal `0..255` as the coefficient bit pattern `Display` writes — so
  `from_str` inverts `Display` over every field, and over an extension it is deliberately not
  `FiniteField::new`, which only ever reaches the prime subfield. `KnownOrder::element_at` is the
  route that enumerates all `q` elements. #377.
- **Omitting the field equations is diagnosed on both routes, but the default route pays to find
  out.** `SolveStrategy::GrevlexF4ThenFglm` classifies the basis it already has; the default
  `DirectLexF4` exhausts a Macaulay-matrix budget first, and only then computes a grevlex basis to
  tell a crossed budget from a positive-dimensional ideal. Both report `PositiveDimensional`, whose
  remedy is `with_field_equations` rather than a larger limit, and a zero-dimensional ideal that
  really is out of budget still reports a *resource* failure. #376.

[`docs/research/boolean-solving.md`](../research/boolean-solving.md) is the readiness write-up:
what runs in characteristic two, what does not and why, and the Singular oracle's position (it has
covered GF(2) all along — 40 of the 240 committed differential fixtures are at characteristic 2 —
and is prime-field only, so there is no GF(2^8) oracle yet: #378).

## A 32-bit prime field

`PrimeFieldElement32<P>` is the same field as `PrimeFieldElement64<P>` for any modulus both can
hold, in half the bytes. Montgomery form with R = 2^32, the representation unobservable in the same
two ways; the one place the arithmetic is not a mechanical substitution is that `t + m*P` needs 65
bits only when P exceeds 2^31, and that predicate is on the const generic, so every declared
modulus gets a reduction with no carry handling in it. `Mersenne31` is the exception: it stores the
canonical residue and folds the product at bit 31, since 2^31 = 1 modulo 2^31 − 1. That took its F4
forward elimination on the adaptive backend to 0.77–0.78x and put the 4-byte type back ahead of
`Zp2147483647` (#780; [the measurements](../research/field-arithmetic-specialization.md#3b-end-to-end-gate-mersenne31-780)).

```rust
use zeebra::{fields::{BabyBear, Mersenne31, Zp2147483647}, FiniteField, KnownOrder};

assert_eq!(std::mem::size_of::<Mersenne31>(), 4);
assert_eq!(std::mem::size_of::<Zp2147483647>(), 8);
assert_eq!(Mersenne31::order_u128(), Zp2147483647::order_u128());

let a = Mersenne31::new(827376);
assert_eq!(a.pow(2).value(), 1651245630);   // the canonical residue, whatever is stored
assert_eq!(BabyBear::order_u128(), Some(2013265921));
```

Declared: `Zp2` (GF(2), Boolean systems), `Zp31` (a small odd prime for dense quadratic systems),
`Zp32003` (the cross-library corpus's small-prime reference characteristic, and the field every
published Gröbner timing table uses), `Zp65537_32`, `Mersenne31`, `BabyBear` (`2^31 - 2^27 + 1`) and
`KoalaBear` (`2^31 - 2^24 + 1`). The two Bear fields are NTT-friendly;
`Zp65537_32` and `Zp2147483647` are the same mathematical fields as `Zp65537` and `Mersenne31`'s
64-bit twin, so a caller picks a width rather than a field. `Zp2` is the one declared modulus that
is not odd, so it keeps the wide-remainder path rather than reaching Montgomery form.

**What it is worth, and where.** `cargo run --release --example field_width`. The kernel is
`target -= factor * source` with the nonzero counters the dense backend maintains, at a fixed
*entry* count so that both widths do the same number of cell updates:

| working set (u32/u64) | u64 ns/entry | u32 ns/entry | u32 GB/s | AVX2 8 lanes | AVX2 GB/s |
|---|---:|---:|---:|---:|---:|
| 8 / 16 KB | 1.802 | 0.765 | 15.7 | **0.264** | 45.4 |
| 256 / 512 KB | 1.770 | 0.751 | 16.0 | **0.253** | 47.5 |
| 16 / 32 MB | 1.783 | 0.753 | 15.9 | **0.262** | 45.8 |
| 128 / 256 MB | 1.897 | 0.786 | 15.3 | **0.446** | 26.9 |

*Measured at `59d29b94`, when both library columns were Montgomery multiplies.* #782 and #791 since
moved `Zp2147483647` and `Mersenne31` to canonical residues, so the u64 and u32 columns no longer
describe the shipped types; the AVX2 column and the example's `scalar u32 (replica)` row still do.
Re-running before #795 also understated both library columns, because fat LTO folded the constant
factor into the kernel and left no multiply in it (u64 0.44 ns/entry folded against 0.53-0.56 with
the factor opaque, at `810b29c3`).

Two things in that table correct the premise it was built on. **The scalar kernel is ALU-bound at
both widths, not bandwidth-bound**: ns/entry is flat to within 7% over a working set spanning four
orders of magnitude — the 256 MB row re-ran at 1.804 — and 15.9 GB/s is well under what one core
can pull. So the 2.36x is not
halved bytes — it is that a 64-bit Montgomery reduction is 128-bit arithmetic that does not
vectorize, and a 32-bit one is 64-bit arithmetic that does. **Only the AVX2 kernel is fast enough
for the bytes to bind**, and it is where halving them pays: 45 GB/s in cache falling to 26.9 GB/s
out of it, which at 24 bytes an entry would have been 0.89 ns rather than 0.446.

That also reverses M19-D's answer. At four lanes over `u64` hand-written AVX2 ran 0.86x to 1.07x
against autovectorization; at eight lanes over `u32` it runs **1.7x to 3.0x**, against a scalar
comparand LLVM did vectorize (`vpmuludq` present in both, verified in the artifact). No intrinsics
are shipped — the kernel lives in the example, cross-checked cell for cell and counter for counter
against the scalar one — but the question is no longer closed.

Whole eliminations, same matrices at both widths:

| | u64 | u32 | ratio |
|---|---:|---:|---:|
| dense echelon, 1500x1500 at 5% | 2515.6 ms, 17.2 MB | 882.9 ms, 8.6 MB | 2.85x |
| dense echelon, 3000x3000 at 2% | 19789.6 ms, 68.7 MB | 6868.0 ms, 34.3 MB | 2.88x |
| F4 elimination, katsura-6 grevlex, `Backend::Dense` | 70.78 ms | 25.27 ms | 2.80x |
| F4 elimination, katsura-6 grevlex, `Backend::Sparse` | 35.03 ms | 25.90 ms | 1.35x |
| F4 elimination, katsura-6 grevlex, `Backend::Adaptive` | 6.60 ms | 6.41 ms | 1.03x |

**The last row is why no benchmark switched its field.** `Backend::Adaptive` is what
`F4Options::default()` selects and it is 4x faster than the dense backend at either width, so it is
the configuration that matters — and it gains nothing, because its cost is sparse-index traversal
and scatter/gather into a buffer rather than cell traffic. The sparse backend gains little for a
related reason: a sparse entry is `(usize, F)`, which the index's alignment pads to **16 bytes at
either width**, so sparse storage does not shrink at all and `F4Options::live_entry_allowance` is
unchanged. The narrower field is a 2-3x win on the dense path, a memory halving wherever cells are
stored bare, and the enabler for eight-lane SIMD. It is not a free 2x on F4 as shipped.

The dense entry-budget conversion in `linalg::dense::rows` does move, and not by the factor a
reader would guess: `cells_per_entry` goes from two to **four**, since the entry cost is pinned at
16 bytes by the index while the cell cost halves.

## A prime chosen at run time

`RuntimePrimeField` serves any prime up to `2^31 - 1` from one monomorphization. Every other prime
field here fixes its modulus as a const generic, so each prime is another copy of everything
generic over the field. That is how the `zeebra` command line could serve only seven primes
(#1315). Here the modulus is process state:

```rust
use zeebra::{fields::RuntimePrimeField, FiniteField};

// SAFETY: once, before any other thread exists and before the first element.
unsafe { RuntimePrimeField::set_modulus(65521) }.unwrap();
let a = RuntimePrimeField::new(65520);
assert_eq!((a * a).value(), 1);
```

- **One at a time per process.** Setting the modulus already in force again is a no-op. Setting a
  different one returns `ModulusError::AlreadySet`. `replace_modulus` changes it, under a stricter
  contract: no other thread is using the type, and no element made under the old modulus is used
  again. Two `RuntimePrimeField` moduli cannot coexist; use `PrimeFieldContext` below for
  independent bulk-operation contexts.
- **`set_modulus` is `unsafe`.** Arithmetic reads the modulus from a plain static so loops can
  hoist it: with an atomic read, F4 on Katsura-9 ran 1.8x slower than over the const-generic
  fields, and with a plain read it is level with them. The contract is that no other thread uses
  the type while the first call runs. Setting it at program start satisfies that.
- **Canonical residues**, so `ZERO` and `ONE` are constants under every modulus, including 2.
  Multiplication reduces by Barrett, with a reciprocal computed when the modulus is set.
- **Branch-free corrections.** With the modulus a load, not a constant, LLVM's x86 back end
  compiled each `x >= p` correction to a branch that mispredicts on random residues: Cyclic-7 ran
  2.5x slower than over the const-generic fields on x86-64, though level on AArch64 (#1742). The
  corrections use `std::hint::select_unpredictable`, which keeps them as `cmov`.
- **Both elimination lanes** take their modulus at run time, so F4's dense kernels serve it as
  they serve `PrimeFieldElement32<P>`.

### Independent prime-field contexts

`PrimeFieldContext` validates the same `2..=2^31-1` prime range, but stores the modulus in each
descriptor and element rather than process state. It is suitable for simultaneous Python array
calls over different primes. `import` accepts only canonical `u32` residues in `[0, p)`;
`reduce` is the explicit alternative for arbitrary unsigned integers. `export` checks field
identity before returning a canonical `u32`, and `add`, `sub` and `mul` check both operands.
Contexts and elements can be copied across threads; an element stays valid when the original
context variable goes out of scope. No global modulus is installed.

```rust
use zeebra::fields::PrimeFieldContext;

let seven = PrimeFieldContext::new(7).unwrap();
let eleven = PrimeFieldContext::new(11).unwrap();
let six = seven.import(6).unwrap();
assert_eq!(seven.add(six, seven.import(3).unwrap()).unwrap().residue(), 2);
assert!(eleven.export(six).is_err());
```

The stored element representation is its canonical `u32` residue plus a `u32` field identity.
These context operations use ordinary `u64` arithmetic and are not a replacement for the solver's
optimized `RuntimePrimeField` kernels.

For equal-length `u32` slices, `add_slices`, `sub_slices`, `mul_slices`, `div_slices`, `neg_slices`,
`reciprocal_slices` and `pow_slices` write canonical residues to a caller-provided output slice.
They validate every input residue and length before writing any output. Division and reciprocal
reject zero, as does a negative power of zero. On any error, the output is unchanged. Empty slices
are accepted. `pow_slices` uses a signed `i64` exponent, including `i64::MIN`, and defines `0^0`
as one. Run `cargo run --release --example prime_slices` for an end-to-end example.

## An extension field chosen at run time

`RuntimeExtensionField` is `GF(p^k)` with the characteristic, the degree and the modulus
polynomial as process state (`src/fields/runtime_extension.rs`, #2394): any prime `p` up to
`2^31 - 1` and any degree up to `MAX_RUNTIME_EXTENSION_DEGREE`, which is 8.
`ExtensionFieldElement` and `BinomialExtension` write all three in their type, so a program that
reads its field from its input cannot name one. This type is one monomorphization for all of
them, under `RuntimePrimeField`'s contract.

```rust
use zeebra::{fields::RuntimeExtensionField, FiniteField, KnownOrder};

// GF(7^2) with the default modulus: the Conway polynomial a^2 + 6a + 3, constant term first.
let modulus = RuntimeExtensionField::default_modulus(7, 2).unwrap();
assert_eq!(modulus, [3, 6, 1]);
// SAFETY: once, before any other thread exists and before the first element.
unsafe { RuntimeExtensionField::set_field(7, &modulus) }.unwrap();
assert_eq!(RuntimeExtensionField::order_u128(), Some(49));

let a = RuntimeExtensionField::generator();
let b = a * a + RuntimeExtensionField::new(5);
assert_eq!(b.to_string(), "[2, 1]");
assert_eq!(b.to_polynomial_string("a"), "a + 2");
assert_eq!(RuntimeExtensionField::from_polynomial_str("a^2 + 5", "a"), Ok(b));
assert_eq!(b * b.inverse(), RuntimeExtensionField::new(1));
```

- **One field at a time per process**, with `RuntimePrimeField`'s two calls. `set_field` fixes
  the field; setting the one in force again is a no-op, and a different one is
  `ExtensionFieldError::AlreadySet`. `replace_field` changes it under the stricter contract: no
  other thread is using the type, and no element made under the old field is used again. Both
  are `unsafe` for the reason `set_modulus` is. The same characteristic and degree with another
  modulus is another field.
- **The modulus is checked.** It is given constant term first and ending with its leading one,
  each coefficient below `p`. A characteristic that is not a prime in range, a degree outside
  `1..=8`, a modulus that is not monic or not reduced, and a reducible modulus are each a variant
  of `ExtensionFieldError`. Irreducibility is Rabin's test, run on the type's own arithmetic, so
  the check needs no other process state. It agrees with `is_irreducible` on 1,400 random
  polynomials over GF(2), GF(3), GF(13) and GF(2^31 - 1).
- **`default_modulus(p, k)`** is the modulus to use when the caller names none: the Conway
  polynomial where the crate's table has one ([Polynomials](polynomials.md)), which is the
  modulus Sage, Magma and GAP use, and otherwise the polynomial `first_irreducible` returns over
  `GF(p)`. It reads and sets no process state.
- **The element is eight 32-bit residues** at every degree, 32 bytes, low order first, with
  zeros from the degree up. That is what lets `ZERO` and `ONE` be constants before any field is
  set. A field of degree 2 carries six unused words in each element.
- **Arithmetic.** Addition and subtraction are coefficientwise with branch-free corrections.
  Multiplication is the schoolbook product with a Barrett reduction for each coefficient
  product, folded down by the modulus. Inversion is the extended Euclidean algorithm against the
  modulus, not a Fermat power.
- **Text.** `Display` writes the bracketed coefficient list `ExtensionFieldElement` writes, and
  `from_str` reads it back, or a bare decimal index whose base-`p` digits are the coefficients.
  `to_polynomial_string(name)` and `from_polynomial_str(text, name)` write and read a polynomial
  in a generator of the caller's naming.
- **Everything generic over `KnownOrder` serves it**: `element_at`, the element algebra below
  (trace, norm, conjugates, minimal polynomial), F4. Deserialization refuses an unreduced
  residue and a nonzero coefficient at or above the degree.

It agrees with `ExtensionFieldElement` at the same modulus on GF(3^2), GF(5^3), GF(13^4),
GF(251^4) and GF(2^8), operation by operation and on F4's reduced bases, and with SageMath 10.10
on 1,841 records in GF(7^5), GF(2^7), GF(3^8), GF(101^6), GF(65537^3) and GF((2^31 - 1)^2) and
GF((2^31 - 1)^8), none of which has a compiled modulus (`tests/runtime_extension.rs`). No front
end sets this field yet; the command line and the Python package reach it through #2395.

## Prime fields up to 256 bits

`PrimeFieldElement256<M>` is a prime field of up to 256 bits, such as the scalar field of a
pairing-friendly curve, held in Montgomery form over four 64-bit limbs — CIOS multiplication,
batched-step binary GCD inversion, and `R mod p` / `R^2 mod p` as compile-time constants. The two
pairing-curve scalar fields:

```rust
use zeebra::{fields::{Bls12_381Fr, Bn254Fr}, FiniteField, KnownOrder, One};

let a = <Bn254Fr as FiniteField>::from_str("123456789012345678901234567890").unwrap();
assert_eq!(a * a.inverse(), Bn254Fr::one());

// The order does not fit in a machine integer, which is why `KnownOrder` reports limbs.
assert_eq!(Bn254Fr::order_u128(), None);
assert_eq!(Bn254Fr::order_limbs().len(), 4);
assert_eq!(Bls12_381Fr::order_limbs().len(), 4);
```

The modulus arrives through the `PrimeModulus256` trait rather than a const generic, because a
const generic parameter cannot be 256 bits wide — the same device `IrreduciblePolynomial` already
uses for extension fields. A new field is its modulus limbs and nothing else:

```rust
use zeebra::fields::{PrimeFieldElement256, PrimeModulus256};

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
struct MyModulus;

impl PrimeModulus256 for MyModulus {
    // Must be an odd prime: R = 2^256 is not invertible modulo an even number.
    const MODULUS: [u64; 4] = [0xffffffff00000001, 0x53bda402fffe5bfe,
                               0x3339d80809a1d805, 0x73eda753299d7d48];
}

type MyField = PrimeFieldElement256<MyModulus>;
```

Any odd prime up to 256 bits works, not only one that fills all four limbs. A narrower modulus
leaves its high limbs zero, and the bit width that `new` and `random` depend on is derived from the
highest occupied limb rather than assumed — the tests cover moduli at one, two, three and four
limbs, with GF(7) checked exhaustively against `PrimeFieldElement64<7>`. Below 2^128 the order
fits a machine integer again, so `KnownOrder::order_u128` starts returning `Some`.

`BN254_FR_MODULUS_DECIMAL` and `BLS12_381_FR_MODULUS_DECIMAL` are public so the compiled-in limbs
can be checked against the published values, which the module's own tests do.

The fields that hash functions and circuits are instantiated over are declared the same way, each
with its `*_MODULUS_DECIMAL` constant and checked against an `ark-ff` oracle (#1369):

| Type | Field | Bits | Two-adicity |
|---|---|---|---|
| `Bn254Fq` | BN254 base field, Grumpkin's scalar field | 254 | 1 |
| `Bls12_377Fr` | BLS12-377 scalar field | 253 | 47 |
| `PallasFr` (= `VestaFq`) | Pallas scalar field, Vesta base field | 255 | 32 |
| `VestaFr` (= `PallasFq`) | Vesta scalar field, Pallas base field | 255 | 32 |
| `Secp256k1Fq` | secp256k1 base field, 2^256 - 2^32 - 977 | 256 | 1 |
| `Secp256k1Fr` | secp256k1 scalar field | 256 | 6 |
| `Curve25519Fq` | Curve25519 / Ed25519 base field, 2^255 - 19 | 255 | 2 |
| `Curve25519Fr` | Curve25519 / Ed25519 scalar field | 253 | 2 |

A field of two-adicity 1 has no power-of-two root of unity beyond -1, so the radix-2 NTT is not
available over `Bn254Fq` or `Secp256k1Fq`. Roots of any other order dividing `q - 1` are (#1393),
so FFT domains of odd or mixed size are, and the FFT-domain Reed-Solomon code is tested over both
fields. F4, FGLM and `solve_one` are tested over `Secp256k1Fq` and `PallasFr`.

### Six-limb prime fields

The base fields of the BLS12 curves are wider than 256 bits. They are served by
`PrimeFieldElement384<M>`, the same Montgomery representation at `R = 2^384` (#1369), over a
`PrimeModulus384` that any odd prime up to 384 bits can implement:

| Type | Field | Bits | Two-adicity |
|---|---|---|---|
| `Bls12_381Fq` | BLS12-381 base field | 381 | 1 |
| `Bls12_377Fq` | BLS12-377 base field | 377 | 46 |

Both are checked against `ark-ff` and run F4, FGLM and `solve_one` in the tests. The type is a
sibling of `PrimeFieldElement256` and not a limb count on it, so the 4-limb fields compile to the
code they did before. Inversion is the binary algorithm; the batched inverse of the 4-limb fields
is not ported. The byte encoding is 48 bytes. Use the 4-limb type for any modulus that fits it.

### Representation and encoding

What the representation means for a caller:

- `canonical_limbs()`, `to_bytes_le()` and `Display` are Montgomery reductions, not field reads.
  Hold field elements in a hot loop and convert at the boundary.
- Serialization and `to_bytes_le` emit the **canonical residue**, never the stored Montgomery
  value, so an encoding does not depend on an internal representation choice.
- `from_canonical_limbs` and `try_from_bytes_le` **reject** an input at or above the modulus, as
  does deserialization. `from_limbs_reduced` is the separately named constructor that reduces.
- `random` is masked rejection sampling. Reducing a uniform 256-bit draw modulo a 254-bit prime
  would favour the low residues.
- `try_primitive_element` returns `Err(RootOfUnityError::NoKnownGenerator)`: finding a generator of
  the multiplicative group means factoring a 254-bit `q - 1`, which no algorithm here needs and
  which should not start by accident. `try_root_of_unity` needs no generator for any order `n`
  dividing `q - 1`. A **power-of-two** `n` takes the two-adic construction below. Any other `n`
  raises a random element to `(q - 1)/n` and keeps it when its order is exactly `n`, which means
  factoring `n` alone; a `φ(n)/n` fraction of draws succeed (#1393). Its `n: u64` names no
  order above `2^63`, so over a modulus of two-adicity beyond 63 the higher power-of-two roots
  are reachable only through `try_two_adic_root_of_unity`, which takes `log_n: u32`.

## A generator under an explicit effort budget

`try_primitive_element` has nowhere to put an effort bound, so it still declines. The opt-in entry
point is `try_primitive_element_with_budget::<F>(&EcmBudget, rng)`, which factors `q - 1` with
Lenstra ECM (`integers::factor_with_budget`) and either returns a generator certified against the
**complete** factorization or reports the cofactors the budget could not split:

```rust
use zeebra::{
    fields::{try_primitive_element_with_budget, Bls12_381Fr, Bn254Fr, GeneratorSearchError},
    integers::EcmBudget,
};
use rand::{prelude::StdRng, SeedableRng};

let mut rng = StdRng::seed_from_u64(5);

// BLS12-381's r - 1 = 2^32 * 3 * 11 * 19 * 10177 * 125527 * 859267 * 906349^2 * 2508409
//                     * 2529403 * 52437899 * 254760293^2 — nine decimal digits at worst.
let g = try_primitive_element_with_budget::<Bls12_381Fr, _>(&EcmBudget::for_digits(9), &mut rng);
assert!(g.is_ok());

// BN254's r - 1 has a 29-digit prime factor, past what this ECM reaches. The honest answer names
// what a larger budget would have to split.
let refused = try_primitive_element_with_budget::<Bn254Fr, _>(&EcmBudget::for_digits(9), &mut rng);
assert!(matches!(
    refused,
    Err(GeneratorSearchError::IncompleteFactorization { .. })
));
```

**The cost is not a function of the field's width.** Both fields above are 255 bits and they land on
opposite sides of this, because what the search pays for is the largest prime factor of `q - 1` and
not the size of `q`. So the budget is the caller's to choose, and a budget that does not finish is
an error rather than a weaker guarantee — a partial factorization cannot certify a generator,
since an untested prime divisor is one whose quotient the candidate might fix.

The search itself is HAC Algorithm 4.80, the same one `KnownOrder::try_primitive_element`'s default
runs, lifted off `u128` exponents onto `FiniteField::pow_limbs` so that it reaches a field whose
order a `u128` cannot hold. It is generic over `KnownOrder`, so it is not limited to the 256-bit
fields; it is simply the only place the refusal was load-bearing.

The whole stack works over these fields, not just the arithmetic:
`grobner::mod`'s `test_the_whole_pipeline_over_bn254_fr` and its BLS12-381 twin take a planted
zero-dimensional system through F4, check the basis against Buchberger's criterion, convert to lex
with FGLM, compare that against a direct lex F4, and then recover a solution with `solve_one` and
re-evaluate it against the original system.

Root finding over a wide field works because `pow_mod_limbs` takes its exponent as little-endian
limbs rather than a `u128`; `roots` passes `F::order_limbs()` straight through. `pow_mod` is now a
thin wrapper over it and is unchanged for callers.

The arithmetic is checked against `ark-ff` as a **dev-dependency oracle**, in the role Singular
already plays for Gröbner bases: 20,000 random cases per field on add, sub, mul, square, negate,
invert and divide, plus the edge residues. Nothing third-party is in the shipped crate.

Squaring has its own routine at four limbs: `FiniteField::square` defaults to `self * self`, and
the 256-bit fields override it with one that computes each cross product once, so every squaring
in `pow_limbs` (and so in Fermat inversion, `sqrt` and the Frobenius power) takes it (#1365;
[the measurements](../research/montgomery-squaring.md)).

Inversion over a modulus of 226 to 255 bits, which is every provided field but the two secp256k1
ones, is Pornin's
optimized binary GCD: 31 steps at a time on 64-bit approximations, with the full-width update applied
once per batch. On a laptop it is 3.0x faster than the binary extended Euclid it replaced and 3.2x
faster than `ark-ff`'s (#1366; [the measurements](../research/batched-inverse.md)). Narrower
moduli, and the full 256-bit secp256k1 ones, keep the binary routine. The inverse column of the table above predates the change.

## `FiniteField` and `KnownOrder`

A coefficient type implements `FiniteField`: arithmetic, inversion, parsing, uniform sampling,
`new`, and exponentiation by a `u128`. The field's *order* is not there. It lives in a separate
trait:

```rust
use zeebra::{fields::Zp2147483647, KnownOrder};

assert_eq!(Zp2147483647::order_limbs(), &[2147483647]);
assert_eq!(Zp2147483647::order_u128(), Some(2147483647));
```

`KnownOrder` gives the order q and the characteristic p as little-endian 64-bit limbs — a width
that covers 64-, 128- and 256-bit orders without allocating — plus `order_u128` and
`characteristic_u128` for callers that need a machine integer and can fail without one, plus
`primitive_element`, `root_of_unity`, `two_adicity`, `two_adic_root_of_unity`, the predicates
`is_generator` and `is_primitive_nth_root`, and `sqrt`. For an extension field q = p^k, so the
order and the characteristic are genuinely different; both are reported.

`FiniteField::transform_root_of_unity(log_n)` is the one root-of-unity method on `FiniteField`
itself, so algorithms bounded on `FiniteField` alone can use a transform (#783). It takes no rng,
returns the same root on every call, and defaults to `None`; the prime-field families override it
up to their two-adicity. `lagrange_interpolate` and `multipoint_evaluate` use it to move the
subproduct tree's large products onto the transform, and the univariate `Mul` uses it to take the
transform above `fft_multiplication_crossover` (#1225). A field implemented outside the crate keeps
the Karatsuba tree and the Karatsuba product unless it overrides the hook, and any `Some` it returns must have order exactly
`2^log_n`.

Constructing a generator or a root of unity **fails as a value**. Whether `n` divides `q - 1`, and
whether a field has a generator this crate will look for **without being asked**, are facts about
the field and the requested order rather than programmer errors, so `try_primitive_element`,
`try_root_of_unity` and `try_two_adic_root_of_unity` return `Result<Self, RootOfUnityError>`.
`NoKnownGenerator` is a statement about what the trait method will start unprompted, not about the
field: `try_primitive_element_with_budget` is the opt-in route, and the 256-bit-field section above
has the two cases it separates. The failures as values:

```rust
use zeebra::{fields::{RootOfUnityError, Zp13}, KnownOrder};
use rand::{prelude::StdRng, SeedableRng};

let mut rng = StdRng::seed_from_u64(1);

// 6 divides 12, so Z/13 holds an element of order exactly 6.
let w = Zp13::try_root_of_unity(6, &mut rng).expect("6 divides q - 1");
assert!(w.is_primitive_nth_root(6, &mut rng));

// 5 does not.
assert_eq!(
    Zp13::try_root_of_unity(5, &mut rng),
    Err(RootOfUnityError::OrderDoesNotDivide { n: 5 }),
);
```

The names without `try_` are kept as thin panicking wrappers, so existing call sites are
unchanged; the fallible form is the one an implementation overrides. `is_generator` needs the
factorization of `q - 1` and so is fallible for the same reason, while `is_primitive_nth_root`
factors only `n` and therefore works over the 254-bit fields — which is what makes it the
independent check on the two-adic construction rather than a restatement of it.

### Square roots, and which elements have one

`sqrt` is Tonelli-Shanks, and one implementation covers every field in the crate because what
changes between them is the two-adicity of `q - 1` rather than the algorithm:

```rust
use zeebra::{fields::{legendre_symbol, Zp65537}, FiniteField, KnownOrder};
use rand::{prelude::StdRng, SeedableRng};

let mut rng = StdRng::seed_from_u64(1);
let x = Zp65537::new(7);

match x.sqrt(&mut rng) {
    Some(r) => assert_eq!(r * r, x),
    None => assert_eq!(legendre_symbol(&x), -1),
}
```

`legendre_symbol` is Euler's criterion: 0 on zero, 1 on the squares, -1 on the rest. Over a prime
field it is the Legendre symbol; over an extension field of odd characteristic it is the same
character on the larger group. In characteristic two squaring is a bijection, so every element is a
square and the root is `x^(q/2)` — a different computation, reached by the same call.

With `q = 3 (mod 4)` the two-adicity is 1, Tonelli-Shanks degenerates to the single exponentiation
`a^((q+1)/4)`, and no random element is consumed at all; the rng is drawn from only to find a
quadratic non-residue, which only the correction loop needs. Of the two roots `±r`, which one is
returned is unspecified.

The loop corrects by powers of a generator of the 2-Sylow subgroup, `z^m` for a non-residue `z`. A
field may keep one as a constant through `KnownOrder::two_sylow_generator` (#1894). The 4- and
6-limb prime fields compute theirs at compile time, so their `sqrt` is one exponentiation and the
loop, and it draws nothing from the rng. Every other field returns `None` there and searches as
above.

`integers::jacobi_symbol` is the integer counterpart, by the binary algorithm, so it needs no
factorization. For prime `n` it agrees with `legendre_symbol` on the same residue — two
computations sharing no code, which is how each is checked — and for composite `n` it is not a
residue test at all: `(2/15) = 1` though 2 is not a square mod 15.

The split is there because a 254-bit prime field has no order that fits in a machine integer, and
because **nothing in the algebraic core asks for one**: the multivariate polynomials, the linear
algebra, F4, FGLM and Buchberger are all generic over `FiniteField` alone. Only root finding,
factorization and enumerating the field itself need `KnownOrder`, and they say so in their bounds.
`grobner::mod`'s `test_the_grobner_stack_needs_no_field_cardinality` fails to compile if that
stops being true.

Every field type in the crate implements both traits. Two consequences for anything generic over
`F: FiniteField`:

- `F::order()` and `F::characteristic()` are gone. Add `F: KnownOrder` and call `order_limbs()`,
  or `order_u128()` where the old `u128` is what you want.
- `inverse()` is a required method rather than a provided one. Its only sensible default was
  `a^(q-2)`, which needs the order — and the order is in `KnownOrder`, not here. A field that has
  one writes Fermat as `pow_limbs` over a `q - 2` subtracted on the limbs, so no width caps that
  route; a field without one, or with a faster inversion, writes its own.

`docs/MILESTONE-LARGE-PRIME-FIELDS.md` records the audit this came out of.

## Trace, norm, conjugates, minimal polynomial and order of an element

`fields::element_algebra`'s functions answer the standard questions about one element of a field
of order `q = p^n`. They are free functions generic over `KnownOrder`, so they serve every field
type and the traits are unchanged (#2348).

| Function | Result |
|---|---|
| `extension_degree::<F>()` | `n` |
| `frobenius(&a)` | `a^p` |
| `conjugates(&a)` | the distinct `a, a^p, a^(p^2), ...`: the roots of the minimal polynomial |
| `degree_over_prime_field(&a)` | the degree of the smallest subfield holding `a` |
| `in_subfield(&a, k)` | whether `a` lies in `GF(p^k)`; `false` when `k` does not divide `n` |
| `absolute_trace(&a)`, `absolute_norm(&a)` | trace and norm down to `GF(p)`, as elements of `F` |
| `minimal_polynomial_in(&a)` | the minimal polynomial over `GF(p)`, coefficients left in `F` |
| `minimal_polynomial::<F, P>(&a)` | the same, over the prime field type `P` |
| `prime_subfield_element::<F, P>(&c)` | an element of `F`'s prime subfield, as a `P` |
| `a.prime_subfield_residue()` | the integer in `0..p` that `a` is the image of, as limbs; `None` outside `GF(p)` |
| `integer_image::<F>(&limbs)` | the image in `F` of an integer of any width |
| `multiplicative_order(&a, &budget, rng)` | the least `e >= 1` with `a^e = 1`, as a `BigUInt` |
| `is_primitive(&a, &budget, rng)` | whether that order is `q - 1` |

```rust
use rand::{prelude::StdRng, SeedableRng};
use zeebra::{
    fields::{
        absolute_norm, absolute_trace, conjugates, in_subfield, is_primitive, minimal_polynomial,
        multiplicative_order, prime_subfield_element, Bn254Fr, Gf256, MultiplicativeOrderError,
        Zp2,
    },
    integers::{big_uint::BigUInt, EcmBudget},
    is_irreducible, FiniteField, KnownOrder, UnivariatePolynomial,
};

// x in the AES field GF(2)[x] / (x^8 + x^4 + x^3 + x + 1). Its minimal polynomial over GF(2) is
// the modulus, so it has eight conjugates.
let x = Gf256::new(0b10);
let modulus = UnivariatePolynomial::new(&[1, 1, 0, 1, 1, 0, 0, 0, 1].map(Zp2::new));
let minimal = minimal_polynomial::<_, Zp2>(&x).unwrap();
assert_eq!(minimal, modulus);
assert!(is_irreducible(&minimal));
assert_eq!(conjugates(&x).len(), 8);

// The trace is the coefficient of x^7 in that polynomial and the norm its constant term. Both
// lie in GF(2); they come back as elements of the field, and `prime_subfield_element` carries
// one into the prime field type.
assert_eq!(prime_subfield_element::<_, Zp2>(&absolute_trace(&x)), Ok(Zp2::new(0)));
// The integer behind it is a typed coordinate: the norm is 1, and x is outside GF(2).
assert_eq!(absolute_norm(&x).prime_subfield_residue(), Some(vec![1]));
assert_eq!(x.prime_subfield_residue(), None);
assert_eq!(absolute_norm(&x), Gf256::new(1));

// x has order 51, so it is not primitive; x + 1 is. x^17 has order 3 and lies in GF(4).
let mut rng = StdRng::seed_from_u64(1);
let budget = EcmBudget::for_digits(10);
assert_eq!(multiplicative_order(&x, &budget, &mut rng), Ok(BigUInt::new_from_u64(51)));
assert_eq!(is_primitive(&x, &budget, &mut rng), Ok(false));
assert_eq!(is_primitive(&Gf256::new(0b11), &budget, &mut rng), Ok(true));
assert!(in_subfield(&x.pow(17), 2));

// BN254's r - 1 has a 29-digit prime factor, which this budget (trial division, no curves) does
// not reach. An element whose order avoids the unfactored part still gets its exact order; one
// whose order involves it gets the cofactor a larger budget would have to split.
let trial_division = EcmBudget { b1: 100, b2: 0, curves: 0 };
let root = Bn254Fr::two_adic_root_of_unity(28, &mut rng);
assert_eq!(
    multiplicative_order(&root, &trial_division, &mut rng),
    Ok(BigUInt::new_from_u64(1 << 28))
);
assert!(matches!(
    multiplicative_order(&Bn254Fr::new(5), &trial_division, &mut rng),
    Err(MultiplicativeOrderError::IncompleteFactorization { .. })
));
```

**What costs what.** The Galois functions take at most `n` exponentiations by `p`, a cost fixed by
the field type, so they take no budget. The generic Frobenius map is that exponentiation;
`BinomialExtension::frobenius` reads a table and stays the faster route for those types. The
order needs the factorization of `q - 1`, so `multiplicative_order` and `is_primitive` take the
`EcmBudget` of the generator search above and return
`MultiplicativeOrderError::IncompleteFactorization` when the answer depends on a cofactor the
budget did not split. They do not need the whole factorization: an unsplit cofactor `c` is
discarded when `a^((q-1)/c) = 1`, and `is_primitive` answers `false` as soon as any known divisor
refutes.

**The prime field is a type the caller names.** A field type does not say which type its prime
subfield is, so `minimal_polynomial::<F, P>` and `prime_subfield_element::<F, P>` take it as `P`
and return `PrimeSubfieldError` if `P` is not a prime field of `F`'s characteristic. The integer
itself is typed: `KnownOrder::prime_subfield_residue` returns it as little-endian 64-bit limbs with
no trailing zero limb (zero is the empty list), read from the element's stored coordinates, and
`None` for an element the Frobenius map moves. A prime field returns its residue at any width; an
extension returns its constant coefficient when the others are zero, through each level of a
tower. `integer_image` is the way back, and into any other field: `FiniteField::new` for an
integer wider than a word. Every implementor of `KnownOrder` provides the method.

The functions agree with SageMath 10.10 on 1,031 recorded elements of GF(2), GF(13), Goldilocks,
BN254 `Fr`, GF(5^3), GF(13^4), GF(2^8), the binary towers of 8, 16 and 32 bits and `BabyBear4`.
`tools/reference/2348-element-algebra.py` generates the records, which are committed as
`tests/fixtures/fields/2348-element-algebra.txt`, and the module's tests read them.

## Discrete logarithms and `r`-th roots

`fields::discrete_log` and `fields::{nth_root, all_nth_roots, is_nth_power}` are free functions
generic over `KnownOrder`, like the element algebra above (#2349). Both are bounded by a
`DiscreteLogBudget`, and what the budget does not cover is a typed outcome.

| Function | Result |
|---|---|
| `discrete_log(&base, &target, &budget, rng)` | `DiscreteLog::Log(x)` with the least `x >= 0` such that `base^x = target`, `NotInSubgroup`, or `BudgetExceeded { largest_factor_bits }` |
| `is_nth_power(&a, r)` | whether some `x` has `x^r = a`: one exponentiation, no budget |
| `nth_root(&a, r, &budget, rng)` | `Ok(Some(x))` with `x^r = a`, `Ok(None)` if there is none, or an `NthRootError` |
| `all_nth_roots(&a, r, max_roots, &budget, rng)` | every root: `gcd(r, q - 1)` of them or none for a nonzero `a` |

```rust
use rand::{prelude::StdRng, SeedableRng};
use zeebra::{
    fields::{
        all_nth_roots, discrete_log, is_nth_power, nth_root, Bn254Fr, DiscreteLog,
        DiscreteLogBudget, Gf256, NthRootError, Zp13, Zp18446744069414584321,
    },
    integers::{big_uint::BigUInt, EcmBudget},
    FiniteField, One,
};

let mut rng = StdRng::seed_from_u64(1);
let budget = DiscreteLogBudget::default();

// x + 1 generates the group of the AES field, and (x + 1)^25 = x.
let (g, x) = (Gf256::new(0b11), Gf256::new(0b10));
assert_eq!(discrete_log(&g, &x, &budget, &mut rng), DiscreteLog::Log(BigUInt::new_from_u64(25)));

// The base need not be a generator. 4 generates the squares of GF(13), and 2 is not a square.
let (two, three, four) = (Zp13::new(2), Zp13::new(3), Zp13::new(4));
assert_eq!(discrete_log(&four, &three, &budget, &mut rng).log(), Some(BigUInt::new_from_u64(2)));
assert_eq!(discrete_log(&four, &two, &budget, &mut rng), DiscreteLog::NotInSubgroup);

// Goldilocks: p - 1 = 2^32 * 3 * 5 * 17 * 257 * 65537, so every logarithm is a few hundred
// multiplications. The exponent is a `BigUInt`, the form `pow_limbs` takes.
type Goldilocks = Zp18446744069414584321;
let seven = Goldilocks::new(7);
let target = seven.pow(0x0123_4567_89ab_cdef);
let log = discrete_log(&seven, &target, &budget, &mut rng).log().unwrap();
assert_eq!(seven.pow_limbs(log.as_le_words()), target);

// BN254's r - 1 has a 29-digit prime factor. With no factoring effort the order of a generic
// base is unknown, and the outcome says how large the obstacle is: a 191-bit unsplit cofactor.
let no_curves = DiscreteLogBudget {
    factoring: EcmBudget { b1: 100, b2: 0, curves: 0 },
    ..DiscreteLogBudget::default()
};
let five = Bn254Fr::new(5);
assert_eq!(
    discrete_log(&five, &five.pow(1000), &no_curves, &mut rng),
    DiscreteLog::BudgetExceeded { largest_factor_bits: 191 }
);

// 8 has three cube roots in GF(13), since 3 divides 12; 2 has none.
let eight = Zp13::new(8);
let roots = all_nth_roots(&eight, 3, 16, &budget, &mut rng).unwrap();
assert_eq!(roots.len(), 3);
assert!([2, 5, 6].iter().all(|root| roots.contains(&Zp13::new(*root))));
assert!(is_nth_power(&eight, 3) && !is_nth_power(&two, 3));
assert_eq!(nth_root(&two, 3, &budget, &mut rng), Ok(None));

// A root factors gcd(r, q - 1) and not q - 1, so the same BN254 budget takes a cube root.
let cube = five.pow(3);
let root = nth_root(&cube, 3, &no_curves, &mut rng).unwrap().unwrap();
assert_eq!(root.pow(3), cube);

// The 2^32-th roots of one over Goldilocks are 2^32 elements. The caller states how many roots
// it will take, and more than that is an error before anything is allocated.
assert!(matches!(
    all_nth_roots(&Goldilocks::one(), 1 << 32, 1000, &budget, &mut rng),
    Err(NthRootError::TooManyRoots { limit: 1000, .. })
));
```

**The method and its limit.** `discrete_log` is the generic-group method: Pohlig–Hellman over the
factored order of the base, so the cost is about the square root of the *largest prime factor* of
that order, in field multiplications, and not a function of the width of the field. It is exact,
and practical on a laptop while that prime factor is under about `2^50`. **Index calculus is out
of scope**: a logarithm in a 200-bit prime field whose `p - 1` has a large prime factor, or in a
large field of small characteristic, is `BudgetExceeded` here.

A logarithm in a subgroup of prime order `r` is found by a scan for `r <= 64`; by baby-step
giant-step, with a table of `ceil(sqrt(r))` elements, while that table fits; and above that by
Pollard's rho with Floyd's cycle detection, which keeps a constant number of elements and takes
about as many multiplications.

**The budget.** `DiscreteLogBudget` has three public fields, and `DiscreteLogBudget::default()` is
set for the range above.

| Field | Bounds | Default |
|---|---|---|
| `factoring` | the `EcmBudget` spent factoring `q - 1` (or `gcd(r, q - 1)` for a root) | `EcmBudget::for_digits(15)` |
| `max_table_entries` | the elements in a baby-step giant-step table, which is the memory | `2^18`, for prime factors to `2^36` |
| `max_group_operations` | the multiplications reckoned for one prime factor: `2 sqrt(r)` by table, `4 sqrt(r)` by rho | `2^27`, for prime factors to `2^50` |

Every prime factor is checked against the bounds before work starts on any, so a refusal costs
only the factoring. A rho walk is random: one that runs to four times its reckoning is cut off
and refused, which bounds the work at four times `max_group_operations`. `largest_factor_bits` is the bit length of what stopped the logarithm: a
prime factor of the base's order past the bounds, or a composite cofactor of `q - 1` the
factoring did not split. As with `multiplicative_order`, the whole factorization is not needed:
a base whose order avoids the unsplit cofactor gets its logarithms.

**The exponent is a `BigUInt`** for every field, since the group order of a 4- or 6-limb field
fits no machine integer. It is the least non-negative one, below the order of the base, which is
what Sage's `target.log(base)` returns. Zero is outside the group: a zero base or target is
`NotInSubgroup`.

**Roots.** `is_nth_power` is the generalization of Euler's criterion: with `d = gcd(r, q - 1)`, a
nonzero `a` is an `r`-th power exactly when `a^((q-1)/d) = 1`. `nth_root` is one exponentiation
when `d = 1`, which covers every `p`-th root in characteristic `p`. Otherwise it is
Adleman–Manders–Miller, the generalization of Tonelli–Shanks from 2 to `r`: the root is corrected
inside the Sylow subgroups of the primes of `d`, by a Pohlig–Hellman logarithm there. Its cost
therefore depends on the primes of `d` and on the power of each in `q - 1`, and it is refused
with `NthRootError::BudgetExceeded` on the same bounds as a logarithm. Only `d` is factored, so
roots are available over a field whose `q - 1` this crate cannot factor. `r` is a `u64`, and
`r = 0` is `NthRootError::ZeroDegree`. Which root `nth_root` returns is unspecified. For `r = 2`
it is one of the two that `sqrt` returns, and `sqrt` stays the faster call.

The functions agree with SageMath 10.10's `log`, `nth_root` and `nth_root(all=True)` on 1,241
recorded logarithms and 1,285 recorded root sets over GF(2), GF(13), Goldilocks, BN254 `Fr`,
GF(5^3), GF(13^4), GF(2^8), the 16-bit binary tower (logarithms only) and `BabyBear4`.
`tools/reference/2349-discrete-log-roots.py` generates the records, which are committed as
`tests/fixtures/fields/2349-discrete-log-roots.txt`, and the two modules' tests read them.

## Batch inversion

Inversion is the most expensive operation a prime field has. `batch_invert` and `batch_inverse`
apply Montgomery's trick — prefix products turn n inversions into **one** inversion and `3(n-1)`
multiplications:

```rust
use zeebra::{fields::{batch_inverse, batch_invert, Bn254Fr}, FiniteField, One, Zero};

let values = [Bn254Fr::new(3), Bn254Fr::zero(), Bn254Fr::new(5)];
let inverses = batch_inverse(&values);

// Each nonzero element is inverted...
assert!((values[0] * inverses[0]).is_one());
assert!((values[2] * inverses[2]).is_one());
// ...and a zero is left as zero rather than panicking.
assert!(inverses[1].is_zero());

// The in-place form, for a vector you already own.
let mut owned = vec![Bn254Fr::new(7); 4];
batch_invert(&mut owned);
assert!(owned.iter().all(|x| (*x * Bn254Fr::new(7)).is_one()));
```

**A zero is left as zero.** A batch comes from a container, and a container of field elements may
legitimately hold zeros, so panicking would make the routine unusable where it is most wanted.
`FiniteField::inverse` keeps its panic because there the caller named the one element it was asking
about.

The crossover is **n = 2** in every field; a single-element batch loses by a few percent to the
copy. The plateau is the ratio between an inversion and three multiplications, so it tracks
whatever inversion costs — and #160 halved inversion over the fields that invert by Fermat.
`field_arithmetic`'s `isolated/inverse` against its `batch/inverse` over the same 256 operands,
before and after #160: **29.6x to 14.8x** over `Mersenne31`, **54.6x to 27.6x** over the largest
64-bit prime, against **60.4x to 60.7x** over BN254 `Fr`, which does not use that route and holds
still. Montgomery's trick still wins by more than an order of magnitude everywhere; it has less to
beat. `docs/research/batch-inversion.md`'s table predates #160 and is its own instrument, so read
its Mersenne-31 and Goldilocks columns as roughly halved rather than substituting these figures
for them.

`FFTDomain::inverse` is where it is wired in, and `fft::interpolate` additionally hoists the one
`1/n` it used to compute per coefficient. Together those make the inverse transform cost what the
forward transform costs; see "Number-Theoretic Transform" below and
[`docs/research/batch-inversion.md`](../research/batch-inversion.md) for the measurements and for
why F4's pivot normalization is deliberately *not* batched.

## Binomial extensions

The challenge fields of STARK systems are binomial extensions `F[x]/(x^D − W)` of a 31- or 64-bit
prime field, or of such an extension. Six are declared, with the moduli Plonky3 uses, so a challenge value means the same
thing in both:

| Type | Field | Bits |
|---|---|---|
| `BabyBear4` | `BabyBear[x]/(x⁴ − 11)` | 124 |
| `KoalaBear4` | `KoalaBear[x]/(x⁴ − 3)` | 124 |
| `Goldilocks2` | `GF(2⁶⁴ − 2³² + 1)[x]/(x² − 7)` | 128 |
| `Goldilocks3` | `GF(2⁶⁴ − 2³² + 1)[x]/(x³ − 2)` | 192 |
| `Mersenne31Complex` | `GF(2³¹ − 1)[i]/(i² + 1)` | 62 |
| `Mersenne31Complex3` | `Mersenne31Complex[x]/(x³ − 5i)` | 186 |

Each is a `BinomialExtension<F, D, M>`. It is a `FiniteField` and `KnownOrder` like any other, and
it uses the binomial modulus in three places where `ExtensionFieldElement` does general work:

- **Multiplication** is a schoolbook product in the base field, folded by `x^D = W`. There is no
  polynomial division. `square` takes `D(D+1)/2` base products instead of `D²`.
- **Frobenius** (`frobenius(k)`, which is `a^{q^k}` with `q` the order of `F`, so `p` for a prime
  base) multiplies coefficient `i` by `W^{ik(q−1)/D}`, from a table built once per process.
- **Inversion** goes through the norm. `r = φ(a)⋯φ^{D−1}(a)` makes `a·r = N(a)` a base element, so
  `a⁻¹ = r·N(a)⁻¹` costs one base inversion. Fermat's little theorem would cost about `D log p`
  extension products.

```rust
use zeebra::{fields::{BabyBear, BabyBear4}, FiniteField, KnownOrder, One};

let a = BabyBear4::new([1, 2, 3, 4].map(BabyBear::new));
assert_eq!(a * a.inverse(), BabyBear4::one());
// Frobenius is the p-th power, and the norm lies in the base field.
assert_eq!(a.frobenius(1), a.pow(2013265921));
let norm = a * a.frobenius(1) * a.frobenius(2) * a.frobenius(3);
assert_eq!(norm, BabyBear4::from_base(a.norm()));
assert_eq!(BabyBear4::order_limbs().len(), 2);
```

`binomial_extension!` declares another one: a name, a modulus type, the base field, `D` and `W`, an
integer or an expression in parentheses. `x^D − W` must be irreducible, the base field's order `q`
must fit in a `u64`, and `D` must divide `q − 1`. The module's tests check these for the six
declared fields, along with the field laws. Wherever the generic type's `u128` order holds the
field (all but `Goldilocks3` and `Mersenne31Complex3`), they also check every product, square and inverse against
`ExtensionFieldElement` at the same modulus, which stays the oracle.

Timings against the generic type and against Plonky3 are #1371's gate and are taken on the bench
host.

## Binary towers

Binius works over a tower of quadratic extensions of GF(2), and `BinaryTower<T>` is that tower in
the same basis, so a bit pattern means the same element in both:

| Type | Field | Pattern |
|---|---|---|
| `BinaryTower8` | GF(2⁸) | `u8` |
| `BinaryTower16` | GF(2¹⁶) | `u16` |
| `BinaryTower32` | GF(2³²) | `u32` |
| `BinaryTower64` | GF(2⁶⁴) | `u64` |
| `BinaryTower128` | GF(2¹²⁸) | `u128` |

Each level adjoins a root of `X_k² + X_{k−1}X_k + 1` to the one below, starting from
`X_0² + X_0 + 1` over GF(2). The low half of a pattern is the part in the subfield, so embedding a
smaller field (`From`) keeps the pattern.

```rust
use zeebra::{fields::{BinaryTower128, BinaryTower64}, FiniteField, KnownOrder, One};

let a = BinaryTower64::new(0x6b44000404006b44);
assert_eq!(a * a, BinaryTower64::new(0xc59751e6f1769000)); // Binius's value
assert_eq!(a * a.inverse(), BinaryTower64::one());
assert_eq!(BinaryTower128::from(a).square(), BinaryTower128::from(a * a));
assert_eq!(BinaryTower128::order_limbs(), &[0, 0, 1]);
```

- **Multiplication** is Karatsuba at each level down to GF(2⁸), which is a log-table lookup. It
  does not use `PCLMULQDQ`: that needs a change of basis on both operands and on the product.
- **Inversion** goes through the norm to the level below, down to a lookup at GF(2⁸).
- **`BinaryTower8` is not `Gf256`.** The two are isomorphic, and the patterns differ. As for
  `BinaryFieldElement`, the inherent `new` takes a pattern and `FiniteField::new` embeds an integer.

The table lookups are indexed by field elements, so this arithmetic is not constant-time. The
tests check it against the tower's definition, against products from Binius's test suite, and
through an isomorphism with the AES field. No timing has been taken.
