# OpenF4 on binary extension fields: a checked comparator at GF(16) and both GF(256) moduli (#2006)

**Verdict:** adopted as a comparand. OpenF4 `7155c6ec` builds unmodified on both hosts' toolchains and takes a binary extension's modulus as input, so it is the first independent basis comparator for AES's GF(256) (0x11B). All 35 development cells verify against Zeebra coefficient for coefficient, and against Singular where Singular has the field. Its text parsers misread three legal inputs without a warning; the adapter removes all three. On planted MQ-14 it is 1.8× faster than Zeebra at the extension fields and level at prime fields, which is one hypothesis for #1848.

**Status:** laptop stage done, 2026-12-22. The pinned comparison is #2010's.

**Measured at:** Zeebra `92b55cbcbaec810a85c69641005435995bfdf21e`, with
[`openf4_rows.rs`](../../research/2006-openf4-binary-extensions/openf4_rows.rs) copied into
`examples/`. OpenF4 `7155c6ec4e5f776e0e12202716dc7da58469e77b` (serial build, Apple clang 17.0.0,
`-O3 -DNDEBUG`), Singular 4.4.1. Apple M4 Pro laptop (macOS arm64), rustc 1.95.0, release build
with thin LTO, one worker, three repetitions, unpinned: every time below is a **development
figure**. Every verification outcome is machine-independent. Records and recipe:
[`research/2006-openf4-binary-extensions/`](../../research/2006-openf4-binary-extensions/README.md).

## Summary

| Question | Answer |
|---|---|
| **Is it freely usable and buildable?** | Yes. GPL-3.0-or-later, so subprocess only. It is a header library and one `.cpp`; `provision-openf4.sh` compiles it with Zeebra's driver in 6 s, with no autotools, Givaro or FFLAS-FFPACK (§1) |
| **Which fields and orders?** | Reduced grevlex bases only. Primes below 2³², GF(2) with no field equations added, and GF(2ⁿ) for n < 64 at a modulus the caller states (§2) |
| **Is the field the same field?** | Yes, by construction: the modulus is input, not a built-in default. The adapter admits t⁴ + t + 1, 0x11D and 0x11B, each tied to a crate type by arithmetic. No isomorphism is needed. A basis posed over one GF(256) modulus fails against Zeebra over the other, in both directions (§2) |
| **What goes wrong silently?** | Three parser behaviours: a variable whose name is a prefix of another is dropped, a repeated monomial keeps its first term only, and a coefficient variable inside a ring variable's name is misread. The adapter renames variables, merges terms and the driver refuses the rest (§3) |
| **Does it agree?** | 35 of 35 cells verified against Zeebra; 28 of 28 equal to Singular's basis where Singular serves the field. Singular has no 0x11B, so OpenF4 is the only outside check there (§4) |
| **Who normalizes?** | OpenF4 returns the monic reduced basis itself. The adapter maps centred coefficients to 0..p and bit polynomials to bit patterns, and nothing else (§2) |
| **One hypothesis** | Zeebra pays 4.6–5.7× its GF(31) time for an extension field on planted MQ-14; OpenF4 pays 2.4–2.9× with a windowed table per multiplier. A table kernel is what #1848 already gates; this is a second measured reason for it (§4) |

## 1. Source, terms and build

- **Source.** `https://github.com/nauotit/openf4`, commit `7155c6ec` (2018-04-06, the last
  upstream commit), version 1.0.1. Authors Joux, Vitse and Coladon; the algorithm is Joux and
  Vitse's F4 variant (CT-RSA 2011).
- **Terms.** GPL-3.0-or-later (`COPYING`, every file header). Under
  [`external-provenance-policy.md`](external-provenance-policy.md) it runs as a subprocess only.
  The driver, [`tools/external/openf4-driver`](../../tools/external/openf4-driver/README.md), is
  Zeebra's own code against the three functions `libopenf4.h` declares. The executable is GPL and
  is never committed or linked into the crate.
- **Build.** Upstream uses autotools. The only generated header is `config.h`, which carries
  feature switches, so the provisioner writes it: empty for the serial variant, `USE_OPENMP` for
  the `openmp` variant. Upstream's SSE and AVX switches are left off on both hosts, so the
  portable kernels are what is compared. The tree stays at the pinned commit; `config.h` lives
  outside it. Apple clang compiles it with warnings only (variable-length arrays).
- **Prerequisites.** A C++11 compiler. OpenMP for the `openmp` variant, which Apple clang lacks.
- **Threading.** OpenMP, in the matrix elimination (`matrix.inl`,
  `specialisation-echelonize-prime.inl`). The serial variant refuses `--threads` above 1 instead
  of running one thread under another label.
- **Limits.** One byte an exponent (`monomial-array.h:141`), so exponents stop at 255. A monomial
  is an `int` index into the monomials of each degree (`term.h:198`), so the count of monomials
  up to the working degree must stay below 2³¹. The matrix is dense (`matrix.h:480`).

## 2. Fields, encodings and the output contract

| `FieldSpec` | Zeebra type | OpenF4 entry point | Element type |
|---|---|---|---|
| `prime(p)`, 3 ≤ p ≤ 4,294,967,291 | any prime type | `groebnerBasisF4` | 16-bit to p = 251, 32-bit to 65,521, 64-bit above |
| `prime(2)` | `Zp2` | `groebnerBasisGF2F4` | one `bool` |
| `extension(2, 4, "t^4+t+1")` | `Gf16` | `groebnerBasisGF2ExtensionF4` | 16-bit |
| `extension(2, 8, "t^8+t^4+t^3+t^2+1")` | `Gf256Mq` (0x11D) | the same | 16-bit |
| `extension(2, 8, "t^8+t^4+t^3+t+1")` | `Gf256` (0x11B, AES) | the same | 16-bit |

- **The modulus is an argument.** `groebnerBasisGF2ExtensionF4` takes the defining polynomial as
  text and reduces by it (`element-gf2-extension.inl:83`). Singular's `(2^8,a)` and M4GB's
  `gf_2n_poly` fix theirs (#1791). So the same defining polynomial is always available, and the
  adapter requires it: no field isomorphism is applied anywhere.
- **Encoding.** An instance writes a coefficient as the decimal of its bit pattern. The adapter
  writes it to OpenF4 as a parenthesised polynomial in `t` (`13` is `(t^3+t^2+1)`) and reads
  OpenF4's `((t^3+t^2+1)*v000^2) + ((+1)*1)` back to bit patterns. A coefficient that is not
  reduced below the modulus' degree is a failure, not a basis.
- **Admitted moduli.** Three, in `openf4::ADMITTED_MODULI`. A test ties each to the crate's type
  by arithmetic (`CaseField::matches`). OpenF4 does not check irreducibility, so an unlisted
  modulus is refused by name. The issue's rule holds: larger extensions come after these pass.
- **Extension arithmetic, not Boolean relations.** OpenF4 adds no field equations at any field.
  Over GF(2) the ideal (x₁² + x₁₀, x₁x₁₀ + 1, x₁₀₀ + x₁) keeps quotient dimension 3, which the
  Boolean ring would cut to 1. This is the opposite of M4GB at q = 2.
- **Order.** Grevlex with the first variable largest, which is Zeebra's. Nothing else is offered.
- **Normalization.** OpenF4 returns a monic reduced basis. Prime coefficients come back centred
  (`-5`); the adapter maps them to 0..p. The unit ideal is `(1*1)`.
- **Mismatch control.** The MQ-8 row drawn over 0x11B, relabelled 0x11D, verifies over its own
  modulus each way and disagrees with Zeebra's basis over the other each way. A wrong modulus
  cannot pass.

## 3. Three inputs OpenF4 misreads without a warning

Each was reproduced on the pinned build, and each returns a plausible basis of a different ideal.

| Input | What OpenF4 computes | Where | What Zeebra's side does |
|---|---|---|---|
| Variables `x1`, `x10` and the generator `x10*x1+3` | the basis of `x10+3`: `x1` is dropped | `monomial.inl:521` finds the first occurrence of `x1`, which is inside `x10`, sees a digit after it and takes the variable as absent | the adapter renames to fixed-width `v000`, `v001`, …; the driver refuses a name inside another |
| `40*a+a+b` over GF(31) | the basis of `9*a+b`: the second `a` term is dropped | `polynomial.inl:41` builds a term list and does not merge equal monomials | the adapter merges terms on one monomial before sending |
| An extension-field ring variable whose name contains the generator's (`t1` with generator `t`) | the coefficient is cut at the wrong place | `term.inl:233` finds a monomial's start by substring | the adapter's names hold no `t`; the driver refuses one that does |

The first two are legal in the contract's text, and the first arises in any system with ten or
more variables named `x1`, `x2`, …. A driver that passed instance text through would return a
wrong reference basis with no failed run.

## 4. Agreement and development times

Every cell is `Verified`: OpenF4's basis equals Zeebra's coefficient for coefficient in the
field's arithmetic. Where Singular serves the field its basis equals OpenF4's too, in all 28
cells. Singular has no 0x11B.

| Row | Field | Basis | Zeebra | OpenF4 | Singular |
|---|---|--:|--:|--:|--:|
| `mq-n12-m24` | GF(16) | 12 | 0.088 | 0.097 | 0.206 |
| | GF(256), 0x11D | 12 | 0.097 | 0.099 | 0.219 |
| | GF(256), 0x11B | 12 | 0.111 | 0.110 | |
| | GF(31) | 12 | 0.027 | 0.050 | 0.144 |
| | GF(2³¹ − 1) | 12 | 0.032 | 0.060 | 0.173 |
| `mq-n14-m28` | GF(16) | 14 | 0.849 | 0.481 | 2.530 |
| | GF(256), 0x11D | 14 | 1.053 | 0.571 | 2.536 |
| | GF(256), 0x11B | 14 | 1.050 | 0.573 | |
| | GF(31) | 14 | 0.186 | 0.200 | 1.895 |
| | GF(2³¹ − 1) | 14 | 0.294 | 0.299 | 2.097 |
| `bilinear-6x6-m14` | GF(16) | 12 | 0.708 | 1.420 | 2.461 |
| | GF(256), 0x11D | 12 | 0.784 | 1.504 | 2.486 |
| | GF(256), 0x11B | 12 | 0.782 | 1.501 | |
| | GF(31) | 12 | 0.267 | 0.509 | 1.776 |
| | GF(2³¹ − 1) | 12 | 0.293 | 0.866 | 2.059 |

Seconds, the least of three. Zeebra is the in-process call at default options, one worker. OpenF4
and Singular are process wall, which includes about 10 ms of process start. The smaller rows are
in `rows.jsonl`.

- **Dense MQ-14, extension fields: OpenF4 is 1.8× faster** (0.48 against 0.85 s at GF(16), 0.57
  against 1.05 s at GF(256)). At the two prime fields the engines are level (0.93× and 0.98×).
- **Bilinear 6×6: Zeebra is 1.9–3.0× faster at every field.** OpenF4's matrix is dense and its
  reducer search is a linear scan of the basis (`ideal.inl:764`), which costs more on sparse
  bilinear rows than on dense MQ.
- **The extension-field premium differs.** From GF(31) to an extension field on MQ-14, Zeebra's
  time grows 4.6× (GF(16)) and 5.7× (GF(256)); OpenF4's grows 2.4× and 2.9×. On bilinear 6×6
  both grow by 2.7–3.0×.
- **The mechanism in OpenF4.** A row operation `y += c·x` builds one table for the multiplier `c`
  and reuses it across the row (`specialisation-echelonize-gf2-extension.inl:151`):
  `addMultBase16` holds 16 multiples of `c` for each 4-bit window of the element type
  (`element-gf2-extension.inl:314`), so a product is one lookup and one XOR a window, four
  windows for the 16-bit type both fields here use. It needs no 2ᵏ × 2ᵏ table and works to
  degree 63. Zeebra
  multiplies each pair with a carry-less product and a Barrett reduction (`PMULL` on aarch64
  since #1847).
- **The hypothesis.** On dense batches at GF(2ᵏ), k ≤ 8, a per-multiplier table kernel would
  recover about the 1.8× that separates the engines on MQ-14, and bring Zeebra's extension premium
  near OpenF4's. That is the kernel #1848 gates on a bench-host per-product read. This note adds
  a second engine's evidence for it, and one design point: OpenF4's windowed form is the one that
  extends past k = 8. It does not show the gain on bilinear rows, where Zeebra already leads.
- **What this does not show.** These are small rows on an unpinned laptop. #1791 measured M4GB at
  0.064 s on its MQ-14 row at GF(16), so OpenF4 is not the fastest extension-field engine; it is
  the one that takes any modulus.

## 5. What is left for the bench host (#2010)

- **Pinned times** at one worker on held-out rows and larger n, with peak RSS. The recipe is in
  the records' README.
- **The `openmp` variant.** Never built here. `addMultBase16` keeps its table in function-local
  statics, so the multi-threaded extension-field path needs its results checked against the
  serial variant before any timing is read.
- **Upstream's SSE and AVX kernels** are off in the pinned build on both hosts. Turning them on
  is a different comparand and needs its own sidecar.

## 6. Eligible pairs

| Field | Order | Eligible | Why |
|---|---|---|---|
| GF(p), 3 ≤ p < 2³² | grevlex | yes | verified at GF(31) and GF(2³¹ − 1) |
| GF(2) | grevlex | yes, as a plain field | no field equations; not a Boolean-ring comparand |
| GF(16), t⁴ + t + 1 | grevlex | yes | verified; Singular agrees |
| GF(256), 0x11D | grevlex | yes | verified; Singular agrees |
| GF(256), 0x11B | grevlex | yes | verified against Zeebra; no second outside engine has this modulus |
| any other GF(2ⁿ), n < 64 | grevlex | not yet | OpenF4 serves it; the adapter admits a modulus only once it is tied to a crate type |
| any field | lex, elimination, weighted | no | OpenF4 has grevlex only |
| GF(p), p > 2³² | | no | needs Givaro, which the pinned build leaves out |
