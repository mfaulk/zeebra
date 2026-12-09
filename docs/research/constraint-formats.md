# Constraint-system interchange formats (#1368, item 1)

**Verdict:** adopted. The ACIR, Plonky3 and halo2 interchange adapters were integrated.

**Measured at:** not measured here. A reading of upstream sources on 2026-12-02; no timing.

Which formats exist on disk for Plonkish, AIR, ACIR and CCS constraint systems, and which are worth
an importer. `zeebra::ccs::Ccs` is the form each would lower to.

## Decision

1. **ACIR text (Noir): imported** as `zeebra::acir`. `nargo` prints the whole circuit, it needs no
   code on the producing side, and its arithmetic opcode is a polynomial of degree at most 2.
2. **Plonky3 symbolic constraints: imported** as `zeebra::air`. The JSON needs a small Rust harness on
   the producing side, `tests/fixtures/air/export.rs`.
3. **halo2 (zcash) JSON fixtures: imported** as `zeebra::halo2`. The harness is again Rust, behind an
   unstable feature upstream: `tests/fixtures/halo2/export.rs`.
4. The rest have no stable format, or add nothing over a format already read.

No format surveyed carries a promise of long-term stability.

## Formats

| Format | On disk | Whole constraint set | Producing side | Licence |
|---|---|---|---|---|
| ACIR artifact (`target/*.json`) | `artifact_version` 1; bytecode is base64, gzip, a format byte, then msgpack by default | Opcodes; black boxes by name | `nargo compile` | MIT OR Apache-2.0 |
| ACIR text | No stability statement found; changed during the 1.0.0 betas | As above | `nargo compile --print-acir` | same |
| halo2, zcash, JSON fixtures | Behind `unstable-circuit-fixtures` | Yes, with both the constraint-system and the layout file | A Rust harness | MIT OR Apache-2.0 |
| halo2, zcash, pinned verifying key | Rust `Debug` text | No: fixed columns and permutations are commitments | A Rust harness | same |
| halo2, PSE | None found for circuits | — | A custom serializer | MIT OR Apache-2.0 |
| Plonky3 symbolic constraints | Serde form, no version field; upstream calls it "the stable on-wire form" | AIR assertions; not the trace height or the preprocessed values | A Rust harness | MIT OR Apache-2.0 |
| CCS | None found | — | — | — |
| gnark | Binary with CBOR; "not guaranteed to be stable across versions" | Apparently; blueprints need interpreting | `cs.WriteTo` | Apache-2.0 |
| circom PLONK `.zkey` | Binary, version 1 | Yes, but it is made from the `.r1cs` that `zeebra::r1cs` reads | `snarkjs plonk setup` | GPL-3.0 |
| PIL2 `pilout` | Protobuf, no version field | Expressions and fixed columns; lookups not checked | The PIL2 compiler | MIT OR Apache-2.0 |
| pilcom `.pil.json` | JSON; last commit 2023-12 | Expressions; constant columns apparently apart | pilcom | MIT OR Apache-2.0 |

Read at: noir `275d3ab1` (v1.0.0) and `f96bc7ee`, zcash/halo2 `2e58ffaf`, PSE halo2 `198e9ae3`,
Plonky3 `0d803737`, gnark `4807887a`, snarkjs `22003fbc`, pil2-compiler `0cbfe74a`, pilcom
`36bfb6ab`, sonobe `7f042351`.

## Traps for the next importers

- **ACIR bytecode.** Dispatch on the format byte, not on `artifact_version`, which older files leave
  out. Byte 4 was reassigned between betas.
- **Plonky3.** `MontyField31` constants are written in Montgomery form, in JSON too
  (`monty-31/src/monty_31.rs`). `get_symbolic_constraints` returns the base-field constraints only.
  Expressions come as a node list with the root last (`air/src/symbolic/flatten.rs`).
- **halo2 JSON.** A query index resolves through the query layout to a column and a rotation. The
  layout writes field elements as bare JSON integers of any size, and the constraint system writes
  them as strings. The number of usable rows is in neither file; it follows from the advice query
  layout (`ConstraintSystem::blinding_factors`).

## Lookups and range checks (item 3)

For ACIR the question arises as `RANGE`, `AND` and `XOR`. Each lowers by bit decomposition, which
adds one variable per bit and keeps every row at degree 2. The alternative, a vanishing polynomial
over the table, has degree `2^bits`, which is past any useful solve at eight bits.

halo2 has general tables. The decision per case:

- **A single column that holds `0..2^b`:** a range check, by bits, as for ACIR.
- **Any other fixed table:** one selector `s_t` per table row `t`, with `s_t·(input − t) = 0` for each
  input and `Σ s_t = 1`. The degree is one above the input's, whatever the table's size, and it
  serves tables of several columns, which a vanishing polynomial does not. The cost is one variable
  per table row and use, so `max_wires` is what refuses a large table.
- **A table that depends on the witness:** refused with a typed error.

ACIR's memory opcodes lower by the same selectors.

## Not checked

- Only `nargo` and, for the `zeebra::air` and `zeebra::halo2` fixtures, Plonky3 `0d803737` and halo2
  `2e58ffaf` were run. The other producers were read, not executed.
- "None found" means a search that was not exhaustive: GitHub code search was rate-limited.
- gnark's blueprints, Plonky3's lookup export and the PIL2 hints were not read in detail.
