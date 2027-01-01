# External engines: differential testing and comparison

Differential testing against Singular, and the contract for driving Singular, msolve, Groebner.jl
Sagebrush and the pinned sdiehl/groebner driver as comparands.

## Differential testing against Singular

`zeebra-differential` generates deterministic polynomial systems, asks a local Singular about each
one, and compares **every intermediate result** — not only the lex basis. It is a maintainer tool,
behind the non-default `differential-tool` feature so that `cargo install zeebra` installs only the
[`zeebra` command line](cli.md):

```sh
cargo run --release --features differential-tool --bin zeebra-differential -- --help
cargo run --release --features differential-tool --bin zeebra-differential -- --systems 500
cargo run --release --features differential-tool --bin zeebra-differential -- --systems 500 --jobs 8   # eight at a time
cargo run --release --features differential-tool --bin zeebra-differential -- --seed 777 --systems 240 \
    --max-degree 4 --max-terms 5 \
    --fixtures src/grobner/differential/fixtures.rs   # regenerate the committed cases
cargo run --release --features differential-tool --bin zeebra-differential -- --fields 2^8/283 --seed 3780 --systems 40 \
    --max-degree 4 --max-terms 5 --fixture-table FIXTURES_GF256 \
    --fixtures src/grobner/differential/fixtures_gf256.rs   # the AES-modulus GF(2^8) table
cargo run --release --features differential-tool --bin zeebra-differential -- --fields 2^8/285 --seed 4210 --systems 40 \
    --max-degree 4 --max-terms 5 --timeout 300 --fixture-table FIXTURES_GF256MQ \
    --fixtures src/grobner/differential/fixtures_gf256mq.rs   # the Fukuoka-modulus table
```

**Three committed tables, over eight fields.** The split is per sweep rather than per field: a
generated header's regeneration command is only true of the sweep that wrote it, so adding a field
to an existing sweep's `--fields` list would change which field every later seed is generated over
and replace every answer already recorded. The two GF(2^8) tables are the two *moduli* — `0x11B`,
which HFE is posed over, and `0x11D`, which the **Fukuoka MQ Challenge** is posed over — and they
are not two samples of one field: `test_both_degree_eight_binary_fields_are_supported_and_distinct`
asserts the moduli differ *and* that `0x57 * 0x83` differs under them, so a harness sweeping one
field twice fails rather than looking like coverage. Each table is checkable only against its own
modulus, which
`test_a_gf256mq_case_checked_modulo_the_other_polynomial_is_rejected` pins in both directions.

`--timeout` appears in the third header because it had to: at the default 30 s one five-variable
system in that seed's range outruns Singular and the sweep records 39 fixtures instead of 40, so a
header omitting it would not reproduce its own table. It is the one flag echoed into a header that
does not change *which* systems are generated — only which of them get an answer.

**`--fields` names a field and not a characteristic**, because a characteristic does not determine
one: `GF(2)` and `GF(2^8)` share it, and `2^8/283` and `2^8/285` are two fields of the same order in
which the same byte has two different squares — `Gf256` and `Gf256Mq`. A case records its modulus,
and the modulus is *asserted* to agree on both sides rather than assumed: Zeebra's end by
multiplying (`x^m = r` determines `P = x^m + r`, so one exponentiation accepts exactly one modulus),
and Singular's by declaring `ring R = (2,a),...` with an explicit `minpoly` — its own `(2^8,a)`
Galois fields take theirs from an internal table a script cannot choose — and comparing the echo.
A ring reducing by something else is an oracle failure and never a comparison. `--characteristics`
is still accepted as the old name, so the committed tables' regeneration commands keep running.

**`--jobs` does not change the answer.** Each system is a Gröbner basis, an FGLM conversion and a
blocking Singular subprocess, and `system(index)` is a pure function of `(seed, index)` — nothing
in a system's check reads another's result, so the sweep fans out over whole systems. Each worker
gets its own `SingularOracle` with its own `worker-<i>` scratch subdirectory, because a run's
scratch files are named from a per-oracle counter and two workers in one directory would overwrite
each other's script. The report is assembled **in index order and not in completion order**, and
the progress callback is held back to index order too: a seeded sweep whose failure list depended
on which worker finished first could not be reproduced. `--jobs 1` is the sequential sweep, which
is the default, and the report is pinned equal across one, four and eight jobs by
`test_a_concurrent_sweep_reproduces_the_sequential_report`. `--jobs` is deliberately *not* recorded
in a generated fixture module's regeneration command, since it cannot change a recorded answer.

The comparison runs outwards from the source basis and stops at the first disagreement, so what it
reports is the earliest thing that differs rather than everything downstream of it:

| check | Zeebra | Singular |
|---|---|---|
| source basis | `f4` under grevlex | `std` in a `dp` ring |
| quotient dimension | `QuotientBasis` | `vdim` |
| standard monomials | `QuotientBasis::monomials` | `kbase` |
| border normal forms | `normal_form` of each `u` in `∂B` | `reduce(u, G)` |
| operator columns | each column of each `T_i` | the normal form of the monomial it stands for |
| lex basis | `fglm_to_lex` | `std` in an `lp` ring, cross-checked against Singular's own `fglm` |

**Multiplication-operator columns are compared individually.** Each has a precise mathematical
answer, so a wrong column is caught directly rather than only when it happens to change the lex
basis. On two 1,000-system sweeps under the shipped defaults, over GF(2), GF(3), GF(7), GF(13),
GF(65537) and GF(2^31 - 1) in two to five variables, every system agreed: 949 zero-dimensional, 572
unit ideals, and 479 positive-dimensional ideals that both sides rejected, with no oracle
failures.

**An oracle that did not answer is never agreement.** Singular exits 0 after a script error, so a
successful exit proves nothing: every run must reach an end-of-script marker *and* have printed no
error line, and a timeout, a missing binary, a characteristic above Singular's `2^31` limit, or an
answer Singular's own `fglm` contradicts each make the sweep exit non-zero.

A failing case is written out as a fixture literal, shrunk first — generators dropped, terms
dropped, coefficients flattened, exponents lowered — while it keeps failing *the same* check. The
original system and its seed are kept beside the shrunk one, since a shrunk system is no longer
what the seed generates.

**CI needs no Singular.** A sweep's agreeing cases are emitted as Rust literals into
`src/grobner/differential/fixtures.rs`, and an ordinary test replays the same comparison against
them — a table of constants where the subprocess was. A separate test corrupts a fixture six ways
and requires each to be detected, so a passing table is evidence rather than an absence of
checking. The live sweep is also available as an `#[ignore]`d test:

```sh
cargo test --release --lib -- --ignored --exact \
    grobner::differential::tests::test_a_live_sweep_against_singular_agrees
```


### Ideal operations

`--ideal-operations` sweeps the operations on ideals (#1356, #2353) at 2 to 4 variables instead:
`saturate`, `ideal_quotient`, `intersect`, `saturate_by_variable`, `eliminate` on one variable and
on two, `ideal_sum`, `ideal_product`, `ideal_power`, and the questions `ideal_contains`,
`radical_contains`, `is_subideal`, `ideals_equal` and `is_proper`. Singular answers with its kernel
`quotient` and `intersect`, and saturates by repeating the quotient until it stops growing. Zeebra
eliminates an added variable, so the two constructions are different. Radical membership is asked
of Singular as "the saturation by the probe is the unit ideal"; elimination, sums, products, powers
and membership are its `eliminate`, `+`, `*`, `^` and `reduce`. The sweep takes no `--jobs` and
does not shrink a failure; it prints the question. `--fixtures` writes a text table:

```sh
cargo run --release --features differential-tool --bin zeebra-differential -- \
    --ideal-operations --seed 1356 --systems 48 \
    --fixtures src/grobner/differential/ideal_operations.txt   # regenerate the committed cases
```

The 48 committed cases cover every supported field at 2, 3 and 4 variables. A 2,400-system sweep
from seed 500,000 agreed on every one (Singular build 44105, 2026-12-24).

Singular's `ring` takes a characteristic below 2^31, so the sweep stops at 2147483647.
`src/grobner/differential/ideal_operations_large_fields.txt` holds 8 cases in the same layout over
the 64-bit prime 2^64 − 2^32 + 1 and BN254's scalar field, at 2 and 3 variables. SageMath 10.10
wrote them, and a test beside the table replays them:

```sh
sage tools/reference/2353-ideal-operations.sage \
    > src/grobner/differential/ideal_operations_large_fields.txt
```

## Completed processes and RSS evidence

A child can exit after the supervisor checks its status but before `/proc` supplies its first RSS
sample. The supervisor rechecks completion in this window and preserves the actual exit status,
matching the existing path for a child that completes before the first status check. The peak
stays unavailable rather than becoming zero. Missing RSS while the child is still live remains
a conservative harness error when a cap is required; observed cap crossings and wall limits still
kill and reap the child.

An unavailable peak does not establish that a completed process stayed inside its memory cap.
Adapters with a child self-high-water protocol must validate that snapshot and reject a result
above its requested cap. Other consumers must retain missing evidence explicitly. This change
neither repairs historical measurements nor turns a nonzero exit into success. The Linux
regression uses a release barrier and a zombie-state observation to force the exit window.

## Other external engines, for comparison

Singular is the oracle above because it is the one this repository has always had installed.
Three more comparands — **msolve**, **Groebner.jl** and **Sagebrush** — are provisioned into a
user prefix by one script, with pinned versions and no root:

```sh
tools/external/provision.sh          # ~5 min cold, 0.2 s warm; no root needed
. tools/external/env.sh              # PATH, LD_LIBRARY_PATH, JULIA_DEPOT_PATH
tools/external/smoke/smoke.sh        # all four on one system; non-zero exit on disagreement
```

msolve is pinned at **0.12.0** (tag `v0.12.0`, #2256), built with `CFLAGS="-O2 -march=native"` so
that its AVX2 or AVX-512 kernels are compiled in; `configure` adds neither flag by itself. Each
version has its own prefix and build record, and `bin/msolve` is a link to the pin:

```sh
tools/external/provision.sh msolve                               # the msolve step alone
ZEEBRA_EXT_MSOLVE_VERSION=0.11.0 tools/external/provision.sh msolve   # the previous pin, beside it
cat "$ZEEBRA_EXT_PREFIX/bin/msolve-0.12.0.build"                 # commit, archive hash, CFLAGS, kernels
```

`$ZEEBRA_EXT_PREFIX/bin/msolve-<version>` is the binary to name when a read must not move with
the pin. The 0.12.0 source is GitHub's unconfigured archive, so the script also builds pinned
autoconf, automake and libtool into the prefix; `ZEEBRA_EXT_MSOLVE_CFLAGS` overrides the flags.

Since 0.12.0 msolve runs a **signature-based F4 by default** over prime fields
(`--signature-f4 -1`), handing over to F4 where it does not pay off. The basis it returns is the
same, but its `-v 2` round log (`deg sel pairs mat …`) is then a signature engine's, with about
half the columns of its conventional F4 at the middle degrees on homogeneous MQ. A read of
msolve's matrix sizes against conventional F4, Zeebra's or the literature's (ePrint 2026/3150
logged 0.9.5 and 0.11.0), passes `--signature-f4 0`; the two arms are recorded side by side in
[`docs/research/2425-f4-matrix-growth.md`](../research/2425-f4-matrix-growth.md) §1.5.

The same prefix's FLINT 3.6.0 (built for msolve) is also a **univariate-factoring comparand**
(#784): `tools/external/provision-flint-factor.sh` builds a small C driver against it,
`tools/external/smoke/flint-factor.sh` checks two hand-verified factorizations, and
`tools/external/flint-factor-compare.sh` times Zeebra's `factorize` against FLINT's on identical
inputs after checking the factorizations agree. The recipe is
[`tools/external/flint-factor-driver/README.md`](../../tools/external/flint-factor-driver/README.md);
the results are [`modular-composition.md`](../research/modular-composition.md) §6.

FLINT and **NTL** are also **per-primitive univariate comparands** (#1206).
`tools/external/provision-univariate-primitives.sh` builds two small drivers, one per library,
from the prefix's FLINT or from Homebrew's FLINT and NTL. `tools/external/univariate-primitives-compare.sh`
times ten primitives against Zeebra's entry points on identical jobs, after checking that the
outputs agree byte for byte. The primitives are multiplication, division, gcd, xgcd, the Frobenius
power, roots, multipoint evaluation, interpolation, modular composition and the resultant. The
recipe is
[`tools/external/univariate-primitives/README.md`](../../tools/external/univariate-primitives/README.md),
and the results are in
[`univariate-primitives-comparison.md`](../research/univariate-primitives-comparison.md). Since
#2428 the harness also takes seeded input structures (`STRUCTURES`: sparse operands, planted
common factors, a small squarefree part), a thread count for every arm (`THREADS`), explicit
sizes (`SIZES`), and a JSONL record of first-call, RSS and allocation figures (`RECORDS`); those
results are in [`2428-primitive-axes.md`](../research/2428-primitive-axes.md).

Two **SAT solvers** are provisioned as oracles for #220, never as components:
`tools/external/provision-sat.sh` builds kissat 4.0.4 and CryptoMiniSat 5.18.0 (with GMP, and with
CaDiCaL/CadiBack disabled so configure fetches nothing over git) from pinned tarballs, plus the
small CMS XOR driver in
[`tools/external/cms-xor-driver/`](../../tools/external/cms-xor-driver/README.md).
`examples/sat_algebra.rs` runs them; the decision they informed is
[`sat-and-algebra.md`](../research/sat-and-algebra.md).

**cvc5** is an oracle for constraint-system questions (#2742): satisfiability, a witness, and whether
a circuit's inputs force its output. Only its GPL release build solves over finite fields, and it is
run by hand from
[`research/2742-cvc5-finite-fields/`](../../research/2742-cvc5-finite-fields/README.md). The results are
in [`2742-cvc5-finite-fields.md`](../research/2742-cvc5-finite-fields.md).

**Magma remains outside the provisioned roster** (#430). Magma is the fastest engine in
every column of the published comparisons and it cannot be provisioned: it is commercial and there
is no licence here, so every Magma figure in this repository is read from a page or a paper and
quoted, never measured — `docs/research/classical-benchmarks.md` §2.3 is the current one, V2.27 on an
i7-7700. Macaulay 2 is free and provisionable and is deliberately not provisioned, being a
Buchberger-era engine that would measure little.

Nothing is linked and nothing is vendored: every one of them is run as a **separate process**,
which is what makes a GPL engine usable from an MIT crate at all. The rules are
`docs/research/external-provenance-policy.md`; what got installed, how to invoke each tool for a
basis, for an eliminant and for solutions, what each one means by "degrevlex", the prime-field
ceilings (Singular stops at 2^31 − 1; msolve's basis runs below 2^62), and the smoke-test agreement are in
`docs/research/external-comparands.md`.

Each engine is driven through one trait, `grobner::external::ExternalSolver`, behind the
`external-runners` feature — on by default, and adding no dependency, because the interface to
every one of these tools is text. **Zeebra goes through the same trait**, so the in-crate row
cannot acquire a privilege the subprocess rows lack — including the refusals: `ZeebraSolver` serves
the basis, lex-basis, conversion and univariate-eliminant tasks and refuses the two solution tasks
(no comparand offers either) and the cryptanalytic witness (it belongs to the other scoreboard).
The eliminant is served as the *projection* it is — `I ∩ k[x_n]` is generated by the one element of
a reduced lex basis involving no other variable — so it adds no algorithm; it was previously refused
alongside the solution tasks under a reason that was true for them and false for it, which left the
one task with two external engines and no in-crate operand (#465). Note the field that comparison
lives at: msolve's eliminant bound, 1515531528, is below 2^31 − 1, so use the corpus's `GF(32003)`
or `GF(2^30 + 3)` identity rather than the reference prime.
`msolve::tests::test_a_real_msolve_and_zeebra_return_the_same_eliminant` compares the two
engines' eliminants as **polynomials** rather than as text.

The default sweep adds `univariate-eliminant` at those two published primes. An explicit
`--task univariate-eliminant` also works at the other published fields: every adapter checks its
own capability before execution, and msolve records `unsupported` outside its safe range without
starting the solver. Groebner.jl and Sagebrush currently refuse this task; Sagebrush's FGLM route
returns a lex basis, which its adapter does not substitute for an eliminant.

```sh
. tools/external/env.sh
cargo run --profile release-fat --example competitive_sweep -- --characteristic 32003 --list
ZEEBRA_MACHINE="$(hostname)" ZEEBRA_AFFINITY=2 \
  tools/benchlock.sh eliminant taskset -c 2 \
  cargo run --profile release-fat --example competitive_sweep -- \
  --characteristic 32003 --row katsura-6 --task univariate-eliminant --measure --write
cargo run --release --example competitive -- --write
```

Use one `--row` and one `--task` per measured process. The generated measurement table includes
the eliminant degree. Both wall and engine-internal ratios require that degree on both operands,
nonempty invariant overlap, and no disagreement on shared invariants. Engine-internal eliminant
times include basis construction **and** conversion. The startup-floor and resolution gates still
apply; small answered rows need not yield a publishable ratio.

`SingularSolver` is the reference adapter and `MsolveSolver` the one with the most to say:

```rust
use std::time::Duration;
use zeebra::grobner::external::{ExternalSolver, FieldSpec, Instance, Limits, MsolveSolver, Task};
use zeebra::MonomialOrder;

let mut solver = MsolveSolver::new("msolve", std::env::temp_dir().join("zb-msolve-doc"));
let instance = Instance::new(
    "pair",
    "doc",
    FieldSpec::prime(1073741827),
    vec!["x".to_string(), "y".to_string()],
    vec!["x^2-2".to_string(), "y-x-1".to_string()],
    MonomialOrder::GradedReverseLexicographic,
);

// Capability is answered without running anything, and a `no` is never a timing.
assert!(solver.supports(&instance, Task::ReducedGrobnerBasis).is_supported());
// Since 0.12.0 msolve converts to lex with `-x 2`, so the conversion task is served below 2^31.
assert!(solver.supports(&instance, Task::LexBasisByConversion).is_supported());
// `LexBasis` asks for an instance stated in lex order, and this one is degrevlex.
assert!(!solver.supports(&instance, Task::LexBasis).is_supported());

// An absent binary is reported, never fatal — so a sweep continues past it.
let report = solver.run(&instance, Task::ReducedGrobnerBasis, &Limits::wall(Duration::from_secs(30)));
assert!(report.status.answered() || report.was_skipped());
```

An absent binary is resolved by `process::unavailable_binary`, a path lookup that starts nothing,
**before** the run writes its input file and before the supervisor's clock starts — so the
"unavailable" verdict never competes with the wall budget the run was given and the row is skipped
under any budget, including none. Only definite absence takes that short cut; a file that exists
but may not be executable is left to the spawn, whose reason is the kernel's rather than a guess.

`RunReport::was_skipped()` is true for the four outcomes that mean **the tool did not run**:
`Unsupported` (the input is unrepresentable), `RunFailure::Unavailable` (the tool is absent),
`RunFailure::Environment` (the harness's own environment would have invalidated the measurement)
and `RunFailure::Harness` (the harness's own filesystem work failed).
`Environment` is why it exists: an adapter can set a child's environment but cannot *clear* it, so an
inherited switch that selects a different algorithm — or writes a trace into the stream the basis
is parsed from — cannot be undone from inside the run, and the honest answer is to refuse rather
than to measure something no user of the tool gets. It is deliberately not `Reported`, which means
"the tool printed an error"; there was no execution to print one. The variant names the variable so
an operator knows what to unset and the effect so the refusal can be judged. Sagebrush has seven
such switches (`sagebrush::PINNED_SWITCHES`), every one read with `env::var(..).is_ok()` — truthy
if set, so `SB_SIGF4=0` *enables* the experimental signature path.

`RunFailure::Harness` is the same argument applied to the filesystem, and the two I/O variants are
split by **which side failed**. Every adapter writes its own scratch files — the input or the
script, and through `Supervisor` the work directory and the output the child's streams are
redirected to. A failed write there is the harness's, the tool was never started, and a full disk
or an exhausted fd table says nothing about msolve. `RunFailure::Io` is the other side: I/O the
tool itself reported, such as msolve's `Cannot open output file`, which is an attempted run and so
is **not** skipped. `From<std::io::Error>` lands on `Harness` because an adapter only ever sees a
`std::io::Error` from work it did itself; the tool's own complaints arrive as text in a log and are
classified by reading it. `SpawnError::Harness` and `OracleError::Harness` are the same
distinction one layer down — the supervisor and the Singular oracle never speak for the tool.

What msolve 0.12.0 takes, read off the pinned binary and not off its release notes (#2256). Each
bound is a named constant in `grobner::external::msolve`, and
`msolve::tests::test_a_real_msolve_states_the_bounds_the_adapter_declares` runs the binary on both
sides of every one:

| Field | `-g 2`, degrevlex basis | `-x 2`, lex basis | default mode, eliminant |
|---|---|---|---|
| GF(2) | yes | yes | yes, written as a lex basis |
| prime, 3 ≤ p < 2^15 | yes | yes | yes, written as a lex basis |
| prime, 2^15 ≤ p < 1515531528 | yes | yes | yes, a rational parametrization |
| prime, 1515531528 ≤ p < 2^31 | yes | yes | exit 1, `Prime <p> is too large.` |
| prime, 2^31 ≤ p < 2^62 | yes | exit 255 | exit 255 |
| p ≥ 2^62 | exit 1 | exit 1 | exit 1 |
| GF(16), GF(256) (`2^4`, `2^8` on line 2) | yes, served under msolve's moduli | exit 255 | exit 255 |
| boolean ring (`boolean` on line 2) | yes, served by `in_boolean_ring()` | exit 255 | exit 255 |

* `msolve::MAX_CHARACTERISTIC` is `2^62`. A basis is returned at 2147483659, 4294967311 and
  2^62 − 57 and agrees with Zeebra's there; `2^62` on line 2 exits 1 with
  `characteristic must be < 2^62`. It was `2^31` under 0.11.0.
* `msolve::MAX_CHARACTERISTIC_LEX` is `2^31`: `-x 2` returns the reduced lex basis by FGLM, and
  serves `Task::LexBasis` and `Task::LexBasisByConversion`. Unlike the default mode it also runs
  from 1515531528 up to 2^31.
* `msolve::MAX_CHARACTERISTIC_ELIMINANT` is `1515531528` and `MIN_CHARACTERISTIC_ELIMINANT` is
  `2`. At or above the bound 0.12.0 stops with an error; 0.11.0 guarded at `1518500213` and then
  retried without bound. Below 2^15 the default mode writes the reduced lex basis inside the
  parametrization's envelope, which the adapter reads the eliminant from; 0.11.0 looped at GF(2).
* GF(16) and GF(256) are served for `Task::ReducedGrobnerBasis` under msolve's own moduli
  (#2259): `msolve::GF16_MODULUS` is t^4 + t + 1 (`Gf16`) and `msolve::GF256_MODULUS` is
  t^8 + t^4 + t^3 + t + 1 (`0x11B`, `Gf256`). The table under *Binary extension fields* below has
  the `FieldSpec` for each. Any other task there is `Unsupported::Task`, another modulus
  `Unsupported::Representation`, and any other `q^k` `Unsupported::ExtensionField` (msolve calls
  it `Bad file format`).
* The boolean ring GF(2)[x]/(x^2 + x) is served by `MsolveSolver::in_boolean_ring()` (#2259), for
  a GF(2) instance that carries `x^2 + x` for every variable. Line 2 reads `boolean`, the field
  equations are left out of the file, and the answer puts back `x^2 + x` for each variable that
  is not a leading monomial, so it is the reduced basis of the instance's ideal: the one an
  unswitched solver returns from the same instance over GF(2). An instance without the field
  equations is refused, and so is `--boolean` as a tool cap, by the `#boolean ring:` header.
* A solver whose `probe_version` found a release before `msolve::MIN_VERSION_BINARY_FIELDS`
  (0.12.0) refuses the two extension lines and `boolean`.

msolve has **two** failure modes that exit 0, and one it lost. On a staircase that is not generic
enough it permutes the variables and appends a new one carrying a random linear form, then writes
a well-formed parametrization of the ideal it substituted — so the adapter compares the output's
variable list against the instance's on every run. A composite on line 2 (`4`, `15`) is computed
over that ring with no warning. A generator naming a variable that is not on line 1 is now refused
(`Error when parsing term`, exit 1), where 0.11.0 **silently dropped** the factor; `supports()`
still checks every identifier in every generator against the declared order before anything runs.
0.12.0 also refuses a variable repeated inside one term (`x*x`), so write `x^2`.

msolve is safe at ten or more variables, where `x1` is a prefix of `x10`: it matches factor names
with a full `strcmp` rather than greedily, verified by handing it 53 distinct degree-2 monomials
over `x1..x14` and getting the same set back. Cross-engine agreement cannot catch a tokenizer
bug — every engine is handed the same bytes, so all of them agree on the same wrong ideal — which
is why that check is against the input rather than against another tool.

0.12.0's default Gröbner engine is its **signature-based F4**; `--signature-f4 0` selects the
classical F4 that 0.11.0 ran, and both return the same `-g 2` bytes. With `-v 1` the log now ends
with `msolve computation time`, `msolve output time` and `msolve overall time`, which the adapter
records as stages, so a long basis's printing can be told from its computation.

The mapping from msolve's F4 stage names onto Zeebra's, and what of its design is worth
reimplementing, are in `docs/research/msolve-implementation.md`, which describes the 0.11.0 tree.

**`-l 42` at 2³¹ − 1 depends on the host's `rand()` (#1593), in 0.12.0 as in 0.11.0.** msolve draws
`-l 42`'s multipliers as `rand() % p`; where `rand()` is the Park–Miller generator (macOS, BSD) and
p = 2³¹ − 1, the output generates a strictly smaller ideal. `MsolveSolver::run` probes the C
library's `rand()` once and returns `Unsupported` for a `-l 42` tool cap (any getopt spelling, last
`-l` wins) at 2³¹ − 1 on such a host; a host it cannot probe counts as Park–Miller. On the bench
host's glibc `-l 42` returns `-l 2`'s basis, and 0.12.0 run there under an interposed Park–Miller
`rand()` returns the wrong basis again, so the refusal stays
([`msolve-l42-mersenne31.md`](../research/msolve-l42-mersenne31.md) §7, §9). The campaign arm
(`tier_arm`, `examples/comparand_arm`) runs exact `-l 2` regardless, and `-l 44` is unaffected
everywhere. `research/1351-small-prime-panel/panel.py` applies the same rule to its arms.

The msolve adapter's corpus agreement test builds **Zeebra's side by parsing the rung's own text**
and dispatching on **variable count**, so a corpus family added at a width already present — 4, 5,
6, 7, 10 or 14 — gets an oracle with no edit. It is also the stronger check: the bytes parsed are
the bytes every engine is handed, so a round-trip failure in either direction shows up as a
disagreement rather than as a silently different problem. Every reference-field rung has an
oracle; the wide planted family is explicitly excluded because it needs another field type.

The ladder is the public benchmark set: Katsura, Cyclic, random MQ, planted MQ, and wide planted MQ. A caller
benchmarking systems of its own builds `CorpusEntry` values for them — each with its recorded
`Equivalence` — and passes them to `CompetitiveBoard::with_corpus`, which applies the same
publication gates to those rows as to the ladder's. The Zeebra adapter also compiles KoalaBear
(`corpus::KOALABEAR_CHARACTERISTIC`) at caller widths and `2^64 - 353`
(`corpus::WIDE_64_CHARACTERISTIC`) at widths 2, 4, 6, 10 and 14. The last three serve the wide
planted ladder. `mq-planted-wide-*` names fix their field independently of the requested
characteristic; `digest_at` and the sweep publish them only at `2^64 - 353`.

### Hard wide-field ladder

The opt-in `wide_corpus` example covers Katsura, squarefree Cyclic (7 and 11), unplanted
**dense** random MQ, Eco and Noonburg at `2^64 - 353`, Goldilocks (`2^64 - 2^32 + 1`),
and BN254 r. The [catalog README](../../research/wide-corpus/README.md) gives exact identities,
build/run commands and the measurement policy; the [board](../../research/wide-corpus/BOARD.md)
retains successful full bases and resource stops. This catalog has its own decimal-characteristic
identity format because `FieldSpec` and `ZeebraSolver::with_instantiation` accept only `u64`
characteristics. BN254 runs directly through native F4 and is capability-only, without an external
oracle or cross-engine ratio. Its field is never truncated to fit `FieldSpec`.

Every 64-bit completed reduced basis is parsed and normalized in the declared field and compared
coefficient for coefficient with all other completed answers. The independent live engines are
Groebner.jl, groebner-rs and grobx. A limit stop does not supply oracle evidence. Startup controls
are fresh Katsura-4 processes at each field; ratios require **both** wall operands at least twice
the corresponding control. Native wall includes the complete runner; external wall is the
supervised engine process, excluding version probing. Engine-internal timings remain separate.


The frozen #738 campaign retains 141 attempts: 74 completions and 67 limit stops. All 70 shared
64-bit answers agree on complete normalized bases. Dense MQ-11's fastest comparand takes 2.925 s
at `2^64−353` and 3.326 s at Goldilocks; Zeebra times out on both. Every family has native wall
comparisons above the startup floor, and the native comparands are faster on all eligible pairs
in these single observations. Julia wall ratios remain withheld because its approximately 8-second
process startup controls dominate the smaller shared completions. The corpus README records the
measured controller and binary source stamps, exact ratios, uncorroborated single-engine outcomes,
and the three successful BN254 capability rows. These hard-rung results do not support extending
the easy planted-MQ speedup claim to the wider corpus.

### Wide planted MQ ladder

`mq-planted-wide-6`, `mq-planted-wide-10`, and `mq-planted-wide-14` reuse the generic planted
quadratic construction, with quotient dimensions 64, 1,024, and 16,384. Each has one frozen digest
at `18446744073709551263`. Their provenance is `LiveOracle { tool: "Groebner.jl" }`. A known
planted point checks the input; the live test separately checks every coefficient of the complete
reduced bases from Zeebra, Groebner.jl, groebner-rs and grobx. Grobx also checks its wide-field
answers with its exact cofactor certificate. The measured [board](../../research/competitive/COMPETITIVE.md)
and [verification evidence](../../research/competitive/results/wide-planted-675-verification.json)
record the live comparison; these easy structured instances do not establish a general speedup.

Build and test before acquiring the benchmark lock. Use private build and temporary directories
on the build cache, then source `tools/external/env.sh` for the provisioned Julia binary and depot:

```sh
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-wide
export TMPDIR="$CARGO_TARGET_DIR/tmp"
export RUSTC_WRAPPER=""
mkdir -p "$TMPDIR"
. tools/external/env.sh
cargo test --lib grobner::external::corpus::tests
cargo build --profile release-fat --example competitive_sweep
# Checks all three rungs against the provisioned Julia, groebner-rs and grobx drivers.
tools/benchlock.sh wide-planted-verify taskset -c 2 \
  cargo test --lib test_wide_planted_live_groebner_jl_agrees_on_complete_bases \
  -- --ignored --nocapture
# Repeat for each wide rung; keep each measured row in its own process.
ZEEBRA_MACHINE="$(hostname)" ZEEBRA_AFFINITY=2 \
  tools/benchlock.sh wide-planted taskset -c 2 \
  "$CARGO_TARGET_DIR/release-fat/examples/competitive_sweep" \
  --characteristic 18446744073709551263 --row mq-planted-wide-6 \
  --task reduced-grobner-basis --wall 60 --measure --write
```

The live test compares every coefficient of the complete monic reduced bases from all four engines
and emits their inputs, digests, bases, driver identities and proof outputs as JSON. Each child has
60 seconds and one worker; Julia also has a 2 GiB RSS cap. The optional RSS cap is omitted for
native drivers because these small children can exit before the supervisor obtains a sample.
Their kernel RSS snapshots remain in the retained outputs. Verification is a separate run;
its runtime is excluded from board solve times. The sweep retains unsupported-engine outcomes.
Groebner.jl does not offer FGLM, so use `--task reduced-grobner-basis` for this comparison.
The sweep includes grobx; `--engines zeebra,groebner.jl,groebner-rs,grobx` selects only the supported
wide-field engines. msolve, Singular, Sagebrush and Sylvester stop below this characteristic.

Issue #675 predates the groebner-rs and grobx integrations. Its requested sole-comparand label is
now stale: both newer adapters accept this field, and groebner-rs already has verified wide-control
results. The original-four `corpus::ENGINES` capability survey remains historical; its `SoleEngine`
answer at this field does not describe all current adapters. This family therefore records live
oracle evidence and does not claim to exercise the obsolete sole-comparand acceptance condition.

The msolve corpus agreement test runs whenever msolve is installed, so by default it builds
oracles only up to seven variables, which is 1.4 s for nine rungs where `mq-random-10` alone did
not finish in ten minutes. **`ZEEBRA_FULL_CORPUS_ORACLE=1` lifts that ceiling** for a machine that
wants the ten- and fourteen-variable rungs covered. Rungs left out are printed with the remedy,
never silently dropped. (`F4Limits::max_wall_time` does not substitute for the ceiling: it is
checked once per batch, so one long matrix reduction overruns it.)

Callers can compile additional prime fields and variable counts in their own harness without
changing that table:

```rust
use zeebra::{fields::Zp13, grobner::external::{
    ExternalSolver, FieldSpec, Instance, Limits, RunStatus, Task, ZeebraSolver,
}, MonomialOrder};
use std::time::Duration;

let input = Instance::new(
    "caller-gf13", "caller", FieldSpec::prime(13),
    vec!["x".into(), "y".into()],
    vec!["x^2 - 1".into(), "y - x".into()],
    MonomialOrder::GradedReverseLexicographic,
);
let mut solver = ZeebraSolver::new().with_instantiation::<2, Zp13>().unwrap();
let report = solver.run(&input, Task::ReducedGrobnerBasis, &Limits::wall(Duration::from_secs(5)));
assert!(matches!(report.status, RunStatus::Complete(_)));
```

`with_instantiation::<N, F>()` infers the characteristic from `F: KnownOrder`, rejects zero
widths, extension fields and characteristics above `u64`, and retains the compiled defaults.
Registrations match the exact characteristic and variable count; repeated registration of the
same pair replaces its implementation. Task/order checks and F4/FGLM options apply to registered
pairs too. Each pair monomorphizes the engine in the caller's build; no process-global registry
or new dependency is used. Add the resulting `CompetitiveRecord` to a board as usual, and supply
`CorpusEntry` provenance through `with_corpus` before publishing cross-engine ratios.
Registered reports leave `command_line` unset because the stock `competitive_sweep` executable
does not contain the caller's registration. Reproduce custom rows using that caller's harness
and record its build and invocation (for example with `RunReport::with_command_line`).

`with_binary_instantiation::<N, P>()` registers GF(2)[t] / (`P`) at `N` variables, for example
`X4_X_1` (`Gf16`) or `X8_X4_X3_X2_1` (`Gf256Mq`). It serves an instance whose `FieldSpec` is the
extension of degree `deg P` with that defining polynomial, in any indeterminate name. Coefficients
are bit patterns in decimal, as `BinaryFieldElement` prints them. The next section uses it.

### GF(16) and GF(256) in the Singular and M4GB adapters (#1849)

Two binary extension fields are admitted by the Singular and M4GB adapters, at the moduli #1791
verified on Singular 4.4.1 and M4GB `01860a52`
([`1791-binary-extension-fields.md`](../research/1791-binary-extension-fields.md) §3):

| `FieldSpec` | Zeebra type | Singular | M4GB |
|---|---|---|---|
| `FieldSpec::extension(2, 4, "t^4+t+1")` | `Gf16` | `ring r = (2^4,a),…` | `m4gb_n<n>_gf16` |
| `FieldSpec::extension(2, 8, "t^8+t^4+t^3+t^2+1")` | `Gf256Mq` (`0x11D`) | `ring r = (2^8,a),…` | `m4gb_n<n>_gf256` |

Every other defining polynomial is refused by name with `Unsupported::Representation`. That
includes AES's `t^8+t^4+t^3+t+1` (`0x11B`, `Gf256`): a basis compared across two moduli disagrees
for no mathematical reason. Other extensions stay `Unsupported::ExtensionField`.

msolve 0.12.0 reads two extension fields of its own, and `MsolveSolver` serves exactly those
(#2259). Its GF(256) is the other modulus, so msolve and M4GB or Singular never answer the same
GF(256) instance; OpenF4, which takes the modulus as input, serves both:

| `FieldSpec` | Zeebra type | msolve, line 2 | OpenF4 |
|---|---|---|---|
| `FieldSpec::extension(2, 4, "t^4+t+1")` | `Gf16` | `2^4` | yes |
| `FieldSpec::extension(2, 8, "t^8+t^4+t^3+t+1")` | `Gf256` (`0x11B`, AES's) | `2^8` | yes |
| `FieldSpec::extension(2, 8, "t^8+t^4+t^3+t^2+1")` | `Gf256Mq` (`0x11D`) | refused by name | yes |

msolve reads a decimal integer modulo 2 over these fields and exits 0: `2*x` is zero and `15*x`
is `x`. The adapter therefore writes every coefficient as a hexadecimal byte (`0x57*x1`),
refuses one that is not a reduced element, and reads the basis back from hexadecimal bytes. The
basis header names the modulus (`coefficient byte encoding via: @^8 + @^4 + @^3 + @ + 1`) and
the adapter checks it against the instance's. Given `16` on line 2 msolve computes over ℤ/16
without a warning, which is why line 2 is never the field's order. When every coefficient lies
in GF(2) msolve computes over GF(2) and prints over the field named.
`msolve::ring_input_file` is the writer.

An instance writes each coefficient as the decimal of its bit pattern. M4GB reads that format,
so its input passes through unchanged. Singular gets each coefficient as a polynomial in `a`
(`11` becomes `(a^3+a+1)`), and its Zech-log output `a^k` is read back as a bit pattern. Each
Singular script also prints whether the ring's `a` is a root of the instance's defining polynomial,
and a run whose answer is not `1` is a failure, not a basis. A variable named `a` is refused over
these fields. The M4GB adapter verifies a basis against Zeebra coefficient by coefficient, in the
field's arithmetic, so its reference must be registered at the row's width:

```rust
use zeebra::fields::X4_X_1;
use zeebra::grobner::external::{M4gbSolver, ZeebraSolver};

let reference = ZeebraSolver::new().with_binary_instantiation::<8, X4_X_1>().unwrap();
let work_dir = std::env::temp_dir().join("m4gb-gf16");
let m4gb = M4gbSolver::from_env(&work_dir).unwrap().with_reference(reference);
# let _ = (m4gb, std::fs::remove_dir_all(work_dir));
```

Binaries come from `tools/external/provision-m4gb.sh "8" "16 256"`. The live tests run a planted
dense MQ row (n = 8, m = 16) at both fields through each adapter. They skip with `NOT CHECKED`
when the engine or the binary is absent, and `ZEEBRA_REQUIRE_M4GB=1` turns a missing M4GB binary
into a failure:

```sh
cargo test --lib grobner::external::singular::tests::test_real_planted_binary_rows_are_the_planted_point
cargo test --lib grobner::external::m4gb::tests::test_real_planted_binary_rows_verify
```

### OpenF4: any stated modulus, AES's GF(256) included (#2006)

`OpenF4Solver` drives OpenF4 `7155c6ec` (GPL-3.0-or-later, subprocess only) through
`tools/external/openf4-driver`, which `tools/external/provision-openf4.sh` builds and installs as
`$ZEEBRA_EXT_PREFIX/bin/openf4-driver`. `ZEEBRA_OPENF4_DRIVER` names another path. It serves the
reduced grevlex basis and nothing else
([`2006-openf4-binary-extensions.md`](../research/2006-openf4-binary-extensions.md)):

| `FieldSpec` | Zeebra type | Served |
|---|---|---|
| `FieldSpec::prime(p)`, p ≤ 4,294,967,291 | any prime type | yes; GF(2) with no field equations added |
| `FieldSpec::extension(2, 4, "t^4+t+1")` | `Gf16` | yes |
| `FieldSpec::extension(2, 8, "t^8+t^4+t^3+t^2+1")` | `Gf256Mq` (`0x11D`) | yes |
| `FieldSpec::extension(2, 8, "t^8+t^4+t^3+t+1")` | `Gf256` (`0x11B`, AES) | yes |
| any other extension | | refused by name |

OpenF4 takes the defining polynomial as input, so it computes in the ring the instance names.
That makes it the one outside engine that can check a basis over AES's modulus, which Singular
and M4GB refuse. The adapter still admits only the three moduli above, each tied to its crate
type by a test, because OpenF4 does not check that a modulus is irreducible.

The adapter never sends an instance's text as written. OpenF4 drops a variable whose name is a
prefix of another (`x1` beside `x10`) and keeps only the first of two terms on one monomial, both
without a warning. So variables are renamed to `v000`, `v001`, …, terms are merged, and over an
extension each bit pattern becomes a polynomial in `t` and is read back from one. Exponents above
255 are refused. Every basis is verified against Zeebra coefficient by coefficient, in the
field's arithmetic, so over an extension the reference is registered at the row's width:

```rust
use zeebra::fields::X8_X4_X3_X_1;
use zeebra::grobner::external::{OpenF4Solver, ZeebraSolver};

let reference = ZeebraSolver::new().with_binary_instantiation::<8, X8_X4_X3_X_1>().unwrap();
let work_dir = std::env::temp_dir().join("openf4-gf256-aes");
let openf4 = OpenF4Solver::from_env(&work_dir).unwrap().with_reference(reference);
# let _ = (openf4, std::fs::remove_dir_all(work_dir));
```

`OpenF4Solver::unverified()` skips that reference solve and returns the basis as `Complete`
(#2010). It is for a harness that checks bases itself, outside the attempt: at the top of a
ladder Zeebra may not finish inside the same wall, and a reference solve inside the attempt would
count against the attempt's memory cap. #2010's
[`run.py`](../../research/2010-extension-field-compare/README.md) uses it.

The serial build serves one worker and fails a run that asks for more; the `openmp` variant is
unqualified until #2010 checks it. The live tests skip with `NOT CHECKED` when the driver is
absent, and `ZEEBRA_REQUIRE_OPENF4=1` turns that into a failure:

```sh
cargo test --lib grobner::external::openf4
```

`GroebnerJlSolver` and `SagebrushSolver` are built the same way, and both read what
`tools/external/env.sh` exports: `GroebnerJlSolver::from_env(work_dir)` and
`SagebrushSolver::from_env(work_dir)`. Two things about them are worth knowing before reading
a figure from either.

**Groebner.jl's process wall time is a measurement of the Julia compiler.** On the smoke system it
is 5.47 s against an inner `groebner` call of 0.18 ms. The adapter therefore warms the JIT on a
proxy system in the same ring and reports the *timed call* as the run's wall time, keeping the
process wall and CPU as stages so nothing is excluded without being recorded; the measured residue
after the warm-up is about 0.17 ms, an absolute constant rather than a factor. It is the one
adapter in the module where `wall` is not the process's, and
`src/grobner/external/groebner_jl.rs` says so at the top.

**Sagebrush is the only permissively licensed comparand, and the only one with no release.** It is
five weeks old, every engine crate is `0.1.0`, its `f4.rs` carries six tests, and no committed
oracle run in its own repository exercises the elimination. It also agrees with Zeebra **term for
term, every coefficient included** on every Katsura and Cyclic rung of the shared corpus, plus the
reference smoke system, a 62-bit prime and a fourteen-variable system — ten instances — and across
the full ladder — eighteen rungs then, twenty-six since #424 — it has **disagreed with nothing**. Both halves belong in any table that
quotes it: report its rows with the pinned SHA, and do not make it the denominator of a headline
speedup. The verdict is `docs/research/sagebrush-implementation.md` §6.3.

**It is also the only comparand that offers both routes to a lex basis.** The driver takes
`--order lex|deglex|degrevlex` and `--route f4|fglm`, so `SagebrushSolver` covers
`ReducedGrobnerBasis` under any of Zeebra's three orders, `LexBasis` by the engine's direct lex F4,
and `LexBasisByConversion` by `fglm::groebner_fglm` — which gives that last task a second comparand
beside Singular, Groebner.jl 0.10.11 having no FGLM at all. The two routes are deliberately
separate tasks: they return the same basis by different algorithms, so a column that mixed them
would compare two complexities under one heading, and the adapter checks the driver's echoed
`#route:` line on every run for exactly that reason. FGLM carries its **own** field ceiling of
`2^31`, an eighth of the basis route's `2^62`, and the adapter declares it per task rather than
letting a sweep discover it as a wall-clock stop.

Neither tool confuses `x1` with `x10`, which matters because the corpus has fourteen-variable
rungs and **cross-engine agreement cannot catch a tokenizer bug** — every engine is handed the same
bytes, so all of them would agree on the same wrong ideal. **Both adapters now check their echoed
generators against the sent system on every run**, comparing canonical term multisets so that
`x1*x10-1` and `1*x1*x10 + 1073741826` count as the same polynomial, and reporting a mismatch as
`RunFailure::SelfInconsistent`. So a `Complete` status on a fourteen-variable rung is itself the
proof, for Groebner.jl's `@gen` echo and for the Sagebrush driver's `#gen` echo alike. The
behavioural test remains, because it checks the *consequence* in the computed basis and would still
fail if a parser read the system correctly and then packed it wrongly.

Because the Sagebrush driver lives in the provisioning prefix rather than in this repository, it
prints a `#driver contract:` version that the adapter **requires**: an adapter that checked the echo
only when it happened to be present would silently stop checking against an older installed binary,
which is worse than not checking at all. A driver predating the marker fails with
`RunFailure::Incomplete` naming `tools/external/provision.sh`, so the remedy is in the error.

**That same prefix is a third way to lose the ISA floor, and it had lost it.** The driver is built
by `cd`-ing into the prefix, so cargo resolved config from there upward and the comparand was
compiled at baseline `x86-64` with no LTO while Zeebra's side of every comparison ran at
`x86-64-v3` under fat LTO at one codegen unit (#385) — "a comparison between a tool built for its
distribution's baseline and one built for the host is not a comparison of algorithms", as
`docs/research/external-comparison-protocol.md` puts it. For a comparand this repository builds
from source, the fix is to **match the floor** rather than record the gap, and raising it makes the
*comparand* faster, so it is not a self-serving change. `provision.sh` now passes
`-C target-cpu=x86-64-v3` (overridable with `ZEEBRA_EXT_DRIVER_TARGET_CPU`) and the driver's own
`Cargo.toml` restates Zeebra's profiles.

Since #1173 there are two of them, and **a head-to-head is one profile on both sides**. Up to M36
that was `release-fat`, fat LTO at one codegen unit, which the provisioning scripts and the recipes
below still name. From M37 a new read builds both sides with `--release`, because a build has to
finish in about ten minutes (#1459, `docs/guide/development.md`, *Build configuration*): build the
driver with `cargo build --release --locked` in its directory and substitute `--release` and
`release/` in the recipe. Each of the four drivers
(`sagebrush-driver`, `groebner-driver`, `grobx-driver`, `sylvester-driver`) restates
`[profile.release]` (`lto = "thin"`, 16 units) and `[profile.release-fat]`, the provisioning
scripts build and install the `--profile release-fat` binary, and the recipes below build Zeebra's
side with the same flag, into `$CARGO_TARGET_DIR/release-fat/`. `tools/check-driver-profiles.py`
fails CI when a driver's profiles stop matching the root `Cargo.toml`. A driver installed before
#1173 was built with `--release` under the old fat profile and is the same build; re-provisioning
moves it to the new target directory.

**The live tests check the build stamp, not the binary.** The `groebner-rs`, `grobx` and
`sylvester` drivers' `build.rs` stamps `PROFILE`, `CARGO_PROFILE_RELEASE_LTO` and
`CARGO_PROFILE_RELEASE_CODEGEN_UNITS` from the build environment, and each adapter refuses a stamp
without `LTO=fat` and `CODEGEN_UNITS=1` as `unrecognized release profile`. A `--profile
release-fat` build is fat LTO at one unit but stamps both empty, so the provisioning scripts also
set the two variables (#2135), which `tools/test/provision-drivers-test.sh` checks. A driver built by hand for the adapter needs the same two variables. Installs are
copies (`install-driver.sh`), so a swept build directory costs a rebuild and nothing else; on the
bench host the three default build directories also carry a `.sweep-keep` marker, which
`~/bin/buildcache-sweep.sh` honours and the host's second timer does not: a driver a job must
run again goes in the pinned store (`benchmarking.md`, *Pinned artifacts*, #2272).

The part that makes it checkable is that **the comparand reports its own floor**: the driver prints
`#isa floor:` from a compile-time `cfg!(target_feature = ..)` — the only sound instrument, since a
census of the artifact cannot separate a raised floor from an explicitly dispatched
`#[target_feature]` kernel — and the adapter records it in the row's `ToolVersion` as
`<pinned sha>, built for x86-64-v3 or better (AVX2)`. The marker arrived with contract 3, so an
older installed driver is refused rather than measured against a configuration it was not built
with. The board's existing Sagebrush rows predate the change, say so through their own build
identity, and are re-taken by #520.

The agreement checks are live tests, `#[ignore]`d because CI has neither tool installed and a test
that silently passed when the tool is absent would be worse than no test:

```sh
. tools/external/env.sh
cargo test --release --test external_comparands -- --ignored --test-threads 1
```

What is inside each engine — Groebner.jl's monomial encodings, hashtable and learn/apply traces,
and which of those are msolve's rather than its own; Sagebrush's F4, its 2^62 modulus ceiling, and
what reusing any of it would require — is in `docs/research/groebner-jl-implementation.md` and
`docs/research/sagebrush-implementation.md`.

`tools/external/groebner-jl-counts.jl` takes the other side of the comparison: it reads the
canonical text of a digest-pinned instance (`f4_profile -- mq-instance`), rebuilds it in the same
ring and ordering the adapter uses, and reports **Groebner.jl's own** pair, matrix and row counters
plus its per-stage split — the latter by enabling the package's own `TimerOutputs` timer at runtime,
which needs no patched build. It is a measurement instrument on no build path, and
`docs/research/groebner-jl-gap.md` is what it produced: the 348x on `mq-random-10` decomposed into
randomized linear algebra (4.89x, declined by policy), interreduction done by division rather than
by one Macaulay matrix (5.03x), and a per-operation representation constant (14.0x).

`tools/external/msolve-count.py` is the msolve counterpart; it takes the 0.11.0 tree, which
`provision.sh` keeps beside the pin, and since #2257 the 0.12.0 tree. For the figures below it
copied the provisioned msolve 0.11.0 source and added per-phase pivot-application and
coefficient-product counters to the exact sparse linear algebra. It then builds a private counting copy that is never installed or linked.
`examples/msolve_gap.rs` records Zeebra's per-batch matrix shapes and writes msolve's input for the
same digest. [`docs/research/msolve-gap.md`](../research/msolve-gap.md) is what they produced:
on `mq-random-10`, elimination is about 20x behind, split into 4.14x more coefficient products
(back-substitution 580 M against msolve's 0.64 M) and 4.8x more time per product.

Since #1352 the counting copy also prints the running totals at each elimination call, so
`msolve-count.py`'s `rounds` gives msolve's work round by round. It also replaces every msolve sort
with a stable merge sort. msolve's sort comparators have ties, and the platform's unstable `qsort`
otherwise decides which reducer rows are built: macOS counted 2.5% more forward products than Linux
on `mq-random-10`, for the same basis. `examples/small_prime_work.rs` (`--features research-work`)
is the Zeebra side, with per-batch counts for default F4 at one worker on any corpus row, Eco, Noon
or an msolve input file. [`msolve-small-prime-work.md`](../research/msolve-small-prime-work.md) is
what they produced: back-substitution is now 2–7% of Zeebra's products, and the remaining 1.2–1.9x
is forward elimination on matrices of about msolve's size.

Since #2257 the script also counts msolve 0.12.0, which it recognises by `la_ff_common.c`. That
release has more than one elimination, and each is counted: sparse pivots applied to one row, to
a heap of columns or to a group of interleaved rows; dense pivots, by their span, reported again
as `dense_products`; and the signature rounds, through msolve's own multiply-add count
(`sig_products`, with a `ZB_ROUND final 2` line opening each). `ZB_NO_LINEAR=1` skips its two
linear-generator mechanisms, and a `ZB_RC` line gives its row cache's tries and hits. Give the
script a configured tree: the GitHub tag archive needs `./autogen.sh` and `./configure` first.
[`msolve-012-work.md`](../research/msolve-012-work.md) is the three-arm recount it produced.

[`docs/research/m27-baseline.md`](../research/m27-baseline.md) is the frozen baseline these
ratios are quoted against: which cohort each engine's rows belong to, the cryptanalysis frontier by
class, the `poseidon31-cico-t16-rf4-rp2` row resolved across its three cost tables, and the rule for
when a ratio carries the #318/#319 systematic. **Cite it rather than re-deriving a baseline.** Three
things it establishes that are easy to get wrong: a ratio formed *within* one cohort carries no
systematic while one spanning a pre-M25 record carries +26%/−8%; `mq-random-10`'s interreduction
share was unchanged at ~80% after #437 and stayed ~80% on the default path for as long as
`F4Options::recommended()` selected the division route — **#575 moved that**, so the ~80% figure now
describes `baseline()` and not the shipping path; and the interreduction A/B measures **3.63x** end
to end on a box whose division side matches the board row, against the 4.18x measured on one 1.40x
slower than it.

#507 then took that A/B as a **five-engine board cohort** rather than a projection, and
[`docs/research/interreduction-cost.md`](../research/interreduction-cost.md) §3e is the result:
**8 333.1 ms** measured against 7 999 ms projected, **1.07x behind Singular** on
`reduced-grobner-basis` and **parity on `lex-basis-by-conversion`** (1.09x ahead, inside the box's
spread), with the matrix route ahead on
every graded rung of the ladder above the timer's noise floor (1.01x–3.78x) and behind on every lex
one (up to 6.25x, because a shape-position lex basis makes katsura-6 build 7 983 × 8 015 for a
six-element basis). #507 left the default on the division route, because `katsura-11` went 534.6 MB → 13 148.3 MB with
every limit satisfied. **#536 then budgeted that working set and #575 took the 2x2 over both flags,
and both defaults moved.** `F4Options::recommended()` now carries `reduce_batch_rows: true` and
`InterreductionRoute::ByOrder`, which on `mq-random-10` is **4 695.7 ms against Singular's
7 371.9 ms — 1.57x ahead**, where the configuration M27 opened with was 3.74x behind, and on
`katsura-11` **1.80x ahead**. The memory objection dissolved rather than being overridden: the pair
costs **418.8 MB** where the route alone cost 602.9 MB, because the closure it no longer builds was
the cost.

**Two strategy flags now sit off by default in that position, not one.** #477 found that the 80%
interreduction share is a debt the *main loop* accrues — candidates are extracted from an echelon
form that was never back-substituted, so every batch emits elements whose tails are still
reducible — and `F4Reduction::reduce_batch_rows` pays it where it is incurred. That takes the final
autoreduce matrix from 7 642 x 7 996 to **252 x 606**, which is Groebner.jl's 250 x 604 to within
six columns, and the stage from 2 400 ms to **16.4 ms**. On the shipping division route it is
**4.92x** end to end — more than `interreduce_by_matrix` is worth on its own — and the two together
are **6.54x**. Unlike that flag it regresses no classical rung, including the katsura-5 lex case
that costs the matrix route 25x. **#575 moved both defaults together**, on the 2x2 as a five-engine board cohort — §3g of
[`docs/research/interreduction-cost.md`](../research/interreduction-cost.md). They are not
independent: with batches left reduced the autoreduce matrix is 252 x 606 rather than
7 642 x 7 996, and that closure is where the route's memory went, so `matrix` + `reduced` costs
**418.8 MB** where the route alone cost 602.9 MB. On `katsura-11` the route *alone* is now worth
nothing — #536's budget refuses its pass and it falls back — while the pair is **8.10x**. So
neither flag could have been decided without the other.

## A comparand's attempt under a campaign tier (`T-GB`)

`examples/comparand_arm` (#1907) runs grobx, msolve or msolve's F4-only arm (`msolve-f4`, which
adds `--signature-f4 0`, #2256) on one campaign record under a tier's wall
and memory ceiling at a stated worker count, and prints one `comparand-arm-v3` line whose
`outcome` is `completed`, `timeout`, `output-unfinished`, `memory`, `refused` or `error`. The
tier's wall bounds the comparand's solve, and a solve that returned inside it gets a declared
grace (`--output-grace-s`) to write its answer: killed past that it is `output-unfinished`, which
is not a time stop (#2163). The line keeps two clocks
apart (#2027): `process_wall_ns`, the comparand's process, which on grobx holds the driver's
digest of the basis, and `engine_solve_ns`, the comparand's own solve clock (grobx's `solve_ns`,
msolve's F4 `overall(elapsed)`), the one comparable with Zeebra's `call_ns`. It is
`zeebra::grobner::external::tier_arm` over the same `Supervisor` the adapters use; the
`GrobxSolver` and `MsolveSolver` adapters are not used, because they answer a board row at one
worker and msolve's applies no memory ceiling. The flags, the outcome table and the `bench-job`
manifest (`campaign_manifest.py comparand-arms`) are in
[`benchmarking.md`](benchmarking.md#comparand-arms-under-a-tier-1907-m43).

## A comparand's whole route to a verified point (`T-PT1`)

`tools/external/point_pipeline.py` (#1799) runs msolve, grobx or Zeebra from a campaign row to the
first base-field point the row's verifier accepts, on M41 §1's clock, and writes one
`point-pipeline-v1` record per attempt. Neither comparand returns a point over GF(p):

| Arm | Returns | Runs at | Mode |
|---|---|---|---|
| msolve 0.12.0 | a rational parametrization, x_i = −v_i(t)/d(t) over an eliminant w(t); below 2¹⁵ the reduced lex basis | p < 1,515,531,528 (its basis alone runs below 2⁶²) | default output, `-l 2 -t W -v 2` |
| grobx 0.202.2 | the reduced lex basis | p < 2⁶⁴ | `order: lex`, `mode: raw`, `exact_reduction: true`: grevlex F4, then FGLM up to D = 65,535 and F4 in lex above |
| Zeebra | one point | every prime | `m34_matrix --task point --stages` with the tier's admission flags |

The driver does the rest of each comparand's route, timed as stages: the eliminant's roots by
FLINT's `*_roots` (`flint-primitives-driver`, built by `provision-univariate-primitives.sh`), the
other coordinates by the parametrization or by back-substitution in the lex basis, and the
verifier, which since #2532 is evaluation of the row's own equations at the point for every row.
A row outside an arm's fields is recorded
`unsupported-field`, not skipped. Every record carries one outcome: `verified-point`,
`no-base-field-point`, `unsupported-field`, `timeout`, `memory-stop`, or, apart from those,
`positive-dimensional`, `rejected-point` (a wrong answer; exit 1) and `failure` (exit 2).

```sh
. tools/external/env.sh
P=tools/external/point_pipeline.py
python3 $P capabilities                    # the table above, per T-PT1 family and field
python3 $P run --arm grobx --row pt-feistel-mimc-r3@w59 --workers 1 --wall-s 1800 \
  --grobx "$(command -v grobx-driver)" --roots "$(command -v flint-primitives-driver)" >> points.jsonl
python3 $P run --arm msolve --row ROW --catalog catalog.json --msolve "$(command -v msolve)" \
  --roots "$(command -v flint-primitives-driver)" >> points.jsonl
python3 $P run --arm zeebra --row pt-feistel-mimc-r3@w59 --bin "$CARGO_TARGET_DIR/release/examples" \
  --tier discovery --workers 8 >> points.jsonl
python3 $P table points.jsonl              # one stage table for every arm
```

A permutation row is read from its frozen catalog record (`research/1442-campaign/catalog/`,
#2532); a row an example generates (planted MQ, the AIR chain)
needs `--bin`, `--gamba` or `--air` as `tools/campaign_manifest.py` does, or a `--catalog`. The
stages are `construction`, `basis`, `conversion` (with `operators`, `sequence` and `dependence`
where the arm reports them: msolve's `-v 2` FGLM steps, Zeebra's `--stages` FGLM object),
`extraction`, `reconstruction` and `check`, beside `solve`, the arm's process wall. Zeebra extracts
inside its call (`search_ns`); its signature route's clocks come with #1680, and a reply's
`point_stages` object is copied as it stands. Without `--roots` the driver finds roots in Python,
which is for the tests only. Under `tools/bench-job` the attempt's cgroup bounds memory as well;
the driver's own wall and RSS poll make the same classes outside it. The tests are
`tools/test/point-pipeline-test.py`; `ZEEBRA_REQUIRE_POINT_DRIVERS=1` with `ZEEBRA_GROBX_DRIVER`,
`ZEEBRA_EXAMPLES` and the provisioned msolve and FLINT driver makes their live half mandatory. The
per-row table and the laptop smoke are
[`comparand-point-drivers.md`](../research/comparand-point-drivers.md).

## Zeebra as a subprocess: `zeebra-cli`

`ZeebraCliSolver` (#1316) drives the `zeebra` binary the way `MsolveSolver` drives msolve. It
writes the msolve-format input, runs `zeebra -f in -o out -t <workers> --time-limit <wall>` under
the same `Supervisor`, and reads the `gb` answer with msolve's own parser, because the output is
msolve's `-g 2` layout byte for byte. Its id is `zeebra-cli`, and `probe_version` reads
`zeebra -V`.

**How its rows relate to the in-process `zeebra` rows.** The binary computes with `ZeebraSolver`
at its default options, so the two agree on every basis
(`tests/cli.rs::test_the_subprocess_adapter_agrees_with_the_in_process_one`). It also asks for the
basis already in msolve's layout and for no quotient dimension (`answering_in_msolve_layout`,
`skipping_the_quotient_dimension`, #1824), which changes how the answer is written and not what is
computed; the board's `zeebra` rows keep the default text and the invariant. A `zeebra` row times
the library call. A `zeebra-cli` row times what a command-line user gets: process start, parsing,
the same computation, and writing the answer, with RSS accounting identical to msolve's. The gap
between the two rows is the command line's overhead, and a `zeebra-cli` row against an `msolve` row
compares like with like. `zeebra -v` attributes that overhead stage by stage ([cli.md](cli.md),
#1800), and the adapter reports its own `parse` and `text` stages beside `basis`. Only the basis task under grevlex is served, at any prime up to
`2^31 - 1` with 1 to 14 variables, and above that at the built-in pairs. The binary's exit status
3 is a limit stop, 2 is `Unsupported`, and 1 or 4 is a failure.

## sylvester

`SylvesterSolver` drives sylvester 0.4.0 at `ea34ddf3c9b9a275265576cd881c39c0c473e9f9`
through a standalone MIT/Apache dependency workspace. The adapter accepts only reduced grevlex
bases over prime fields below 2^31. It forces F4, checks the actual ring and ordered generator
echoes, and requires full coefficient-for-coefficient agreement with Singular. Unsupported
wide/extension fields, orders and tasks remain capability outcomes.

```sh
tools/external/provision-sylvester.sh
. tools/external/env.sh
cargo build --profile release-fat --example sylvester_comparison
```

Set `ZEEBRA_SYLVESTER_DRIVER` to override `sylvester-driver` on PATH. Build and scratch directories
belong on the build-cache drive. The [driver README](../../tools/external/sylvester-driver/README.md)
defines the locked toolchain/build/allocator identity, ring echoes, timing boundaries and tests.
`--engine sylvester` measures raw F4; `--engine sylvester-certified` charges trace production,
certificate writing, the independent verifier and a second replay binding accepted bytes to the
requested input/basis. The integrated certification API does not expose a separate writer timer;
its combined cost is reported explicitly. Hex certificate bytes and their size are retained.

Raw F4 may use multiple workers and reports its actual pool. Trace recording is serial;
certified multiworker requests are refused. Certified limits include
`objective=exact-certified-basis`, so no raw-basis ratio can absorb the extra proof obligation.
Only raw `solve` enters the engine-internal ratio selector. Unsupported, exhausted and rejected
configurations remain records, and a verifier exhaustion is not a mathematical rejection.

One process per digest/engine, 60 s and 2 GiB per child phase:

```sh
ZEEBRA_MACHINE=my-machine ZEEBRA_AFFINITY=2 \
  tools/benchlock.sh sylvester-one taskset -c 2 \
  "$CARGO_TARGET_DIR/release-fat/examples/sylvester_comparison" \
  --engine sylvester --row katsura-4 --modulus 32003 --workers 1 \
  --wall 60 --rss-mib 2048 --output /buildcache/cargo-target/sylvester-row.json
```

Build first, then run the three-repetition alternating cohort under the measurement lock:

```sh
ZEEBRA_MACHINE=my-machine ZEEBRA_AFFINITY=2 \
  tools/benchlock.sh sylvester-cohort taskset -c 2 python3 tools/external/sylvester-cohort.py \
  --binary "$CARGO_TARGET_DIR/release-fat/examples/sylvester_comparison" \
  --scratch /buildcache/cargo-target/sylvester-cohort \
  --output research/competitive/results/sylvester-684.json.gz
```

Use `--append-history` to extend history, then regenerate with
`cargo run --release --example competitive -- --write`. The parent watchdog covers the complete
harness process group (185 s/2 GiB); each measured child and independent reference has a separate
60 s budget. The retained cohort includes serial-certification/multiworker refusals and deliberate
wall/RSS stops. Loader/startup observations and polling quantization still constrain wall ratios.
The ignored `grobner::external::sylvester::tests::test_live_sylvester_exact_evidence_and_stops`
requires the provisioned driver and Singular; normal adapter tests need no upstream executable.

An optional `--extended-certification` cohort runs only certified MQ10 at GF(32003), with a
600 s child deadline and a 1265 s/2 GiB outer watchdog. Its distinct limits prohibit pooling it
with the default 60 s cohort. Use a separate output/scratch path and retain either completion or
exhaustion. Proof sidecars and compressed cohorts use the shared lossless reconstruction helper.

## Pinned Rust F4 comparand

`GroebnerRsSolver` runs sdiehl/groebner 0.6.0 at
`c3e1d630fba9b2155a4c389d9022f13e0ba09218` through a separate locked workspace. Its
[driver README](../../tools/external/groebner-driver/README.md) specifies the JSON protocol,
toolchain, features, allocator, ISA and build identity. No upstream source is ported and no root
runtime dependency is added.

```sh
tools/external/provision-groebner-rs.sh
. tools/external/env.sh
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-groebner-comparison
export TMPDIR="$CARGO_TARGET_DIR/tmp"
mkdir -p "$TMPDIR"
RUSTC_WRAPPER='' cargo +1.99.1 build --profile release-fat --example groebner_comparison
```

`ZEEBRA_GROEBNER_RS_DRIVER` overrides the executable; the default is `groebner-rs-driver` on PATH.
The adapter supports direct reduced bases under grevlex, grlex and lex, and direct `LexBasis` under
lex. It explicitly refuses conversion, solution and eliminant tasks, extension fields and other
orders. The driver reads the complete declared ordered variable list and full unsigned modulus,
echoes engine-parsed generators, and reports actual Rayon pool workers. Every returned basis must
match a complete independent Zeebra reduced basis, including every coefficient and exponent.
Missing trusted instantiations or failed checks cannot supply timing ratios. Verification is a
separate harness stage; it is excluded from child wall/CPU/RSS and `solve` time. Quotient dimension
is inferred from the matching trusted basis, rather than claimed as a separate engine report.

Use the one-row runner under the measurement lock, timeout and RSS guard from the benchmarking
guide, with `ZEEBRA_MACHINE` and `ZEEBRA_AFFINITY` set:

```sh
"$CARGO_TARGET_DIR/release-fat/examples/groebner_comparison"   --engine groebner-rs --row katsura-4 --modulus 32003 --workers 1   --wall 30 --rss-mib 1024 --output /buildcache/cargo-target/groebner-row.json
```

Repeat with `--engine zeebra` under identical conditions, interleaving repetitions. The runner
retains all outcomes, the full basis and raw driver JSON, revision and build identities, digest,
resource limits and a separately observed driver loader-only startup floor. `--list` prints the frozen
input digest without solving. For published fields use the existing Cyclic, Katsura and random-MQ
rungs at 32003 and 2147483647. `--row groebner-rs-wide-control` registers a focused two-variable
known-root system at 18446744073709551263 and 18446744073709551557, with pinned digests; it does
not expand the public ladder. The Zeebra adapter adds only a two-variable instantiation for the
second prime. `--workers 4` forms a separate cohort; Zeebra's adapter caps F4's parallel forward
elimination at the cohort's workers (`ParallelForward::Serial` at one), so a row's recorded
concurrency bounds the threads it used.

On Linux, `Supervisor::with_max_rss_bytes` polls the direct child's RSS and kills/reaps it on a
crossing, reporting `LimitStop::Memory`. It refuses enforcement if no process RSS reading is
available. This is a sampled ceiling and can overshoot between polls. The same wall/RSS guard
must bound the one-row parent process for an in-process Zeebra row. Incompatible worker, resource,
source revision, machine or build metadata prevents board ratios. The standard `competitive_sweep`
also accepts `--engines groebner-rs`; large sweeps remain subject to the same per-row checks.

The checked-in cohort runner repeats the eight controls three times, reversing engine order on
alternate repetitions, and retains two diagnostic resource stops. It requires Linux `/proc` and
checks that actual affinity matches the declared affinity. It bounds each parent process at
1 GiB RSS and 95 seconds, in addition to the solver's declared caps. Build both tools before
entering the measurement window:

```sh
RUSTC_WRAPPER='' cargo +1.99.1 build --profile release-fat --example groebner_comparison --example competitive
ZEEBRA_MACHINE=my-machine ZEEBRA_AFFINITY=0-3 tools/benchlock.sh groebner-rs-cohort \
  taskset -c 0-3 python3 tools/external/groebner-cohort.py \
  --binary "$CARGO_TARGET_DIR/release-fat/examples/groebner_comparison" \
  --scratch "$TMPDIR/groebner-cohort" \
  --output research/competitive/results/groebner-rs-678-v2.json
```

`--append-history` explicitly appends those attempts to the main history; it preserves preceding
records. Regenerate the display with `"$CARGO_TARGET_DIR/release-fat/examples/competitive" --write`.
The dedicated driver CI workflow tests its locked workspace separately from root-crate CI.

Completed Linux driver runs supplement supervisor RSS polling with a post-serialization kernel
high-water snapshot from inside the child (`RssBasis::ChildSelfHighWater`). Fast processes can
otherwise exit between polls. Snapshot provenance survives history regeneration; the original
serialized provenance is retained even when it is not a known enum variant. A snapshot beyond the
requested RSS cap cannot produce an admitted timing result. Final output/exit allocations follow
the snapshot, so this is an observation of the completed computational phase, not `wait4` exit
resource usage. The generated board marks old polled observations and child snapshots separately.


## grobx

The optional `GrobxSolver` adapter drives a separately built GPL-3.0-only executable at
`4062aef6b7e226675071e2732f1f9d59ed50969d` (grobx 0.202.2, `grobx::PINNED_VERSION`; the pin moved
from 0.155.1 to 0.202.1 in #1549 and to 0.202.2 in #2304, a release whose engine is 0.202.1's). It
supports prime fields below 2^64, grevlex/lex reduced bases and lex-basis tasks. It refuses graded
lex, weighted/block orders, extension fields, conversion/eliminant/solution tasks and multiworker
requests. grobx from 0.202.1 computes on several threads; the adapter asks for one, and the driver takes
any stated count (`tools/external/grobx-driver/README.md`). No GPL engine code enters the root
dependency graph.

```sh
tools/external/provision-grobx.sh
. tools/external/env.sh
cargo build --profile release-fat --example grobx_comparison
```

The adapter refuses a driver at another revision, so a host provisioned before #2304 runs
`provision-grobx.sh` again. A scored comparand cell does not use the provisioned copy: it names
the `--release` driver in the pinned store, `eba286ec…e456d` for 0.202.2
(`tools/external/grobx-driver/README.md`, *The 0.202.2 pin*).

`ZEEBRA_GROBX_DRIVER` selects the executable. The [driver contract](../../tools/external/grobx-driver/README.md)
pins source, lockfile, toolchain, allocator and build flags. Engine and independent-checker parsers
echo each ordered generator; the adapter compares exact scalar-normalized polynomials without
prefix matching. Computation receives the original generator text unchanged. Small-field full
bases must agree with Singular; wide raw bases require a separate exact cofactor-certified run and
full coefficient agreement. Missing independent evidence is inconclusive, never an answered timing.
Verification is separately timed after the measured child exits; its resource limits also apply.

The driver reads a request file up to 1 GiB by default (`--max-input-bytes N` sets the ceiling)
and refuses a larger one without holding it; until #2151 it stopped at 8 MiB, which refused the
AIR chain from height 3 on. `--parse-only` runs every check and parse a solve makes, then grobx's
read of the whole system, and computes nothing. The flags, the request sizes of the AIR chain and
the build pins (M40 to M43's `9d23bd71…` and #2151's, side by side) are in the
[driver README](../../tools/external/grobx-driver/README.md).

`grobx` denotes raw reduced-basis computation. `grobx-certified` includes tracking, certificate text
and exact independent checking, with `objective=exact-certified-basis` in its resource key. This
prevents comparisons with Zeebra's raw basis or its different certification trust boundary. The
engine-internal ratio selector accepts only raw `solve`; the certified whole-call stage remains
visible as `certified-total`. Complete reports, engine trajectories, certificate text and child
self high-water RSS remain in retained artifacts. Whole process wall includes startup and output;
startup-dominated cells cannot establish an engine speedup.

M36 adds two control arms (#1332). `grobx-plain` is the same unmodified driver with
`signatures: false`, grobx's public plain-only route. `grobx-gated` is a separate **modified**
build with every random test closed. It is the exact arm for scores Q2 and Q4, and each of its
replies carries its patch digest. Its build, the gates and the runner's check of the modes each
reply actually reports are in [`m36-gates/`](../../tools/external/grobx-driver/research/m36-gates/README.md).

For one bounded row, set a private `CARGO_TARGET_DIR` and `TMPDIR` on the build-cache drive, then:

```sh
ZEEBRA_MACHINE=my-machine ZEEBRA_AFFINITY=2 \
  tools/benchlock.sh grobx-one taskset -c 2 \
  "$CARGO_TARGET_DIR/release-fat/examples/grobx_comparison" \
  --engine grobx --row katsura-4 --modulus 32003 --workers 1 \
  --wall 60 --rss-mib 2048 --output /buildcache/cargo-target/grobx-row.json
```

Use `--engine grobx-certified` for the stronger objective or `--engine zeebra` for current defaults.
`--row groebner-rs-wide-control` reuses the existing digest-pinned wide control; it is an arithmetic
check, not a claim about large matrices. `tools/external/grobx-cohort.py` alternates the three arms
for three repetitions and supervises the complete harness process group, including verification:

```sh
ZEEBRA_MACHINE=my-machine ZEEBRA_AFFINITY=2 \
  tools/benchlock.sh grobx-cohort taskset -c 2 python3 tools/external/grobx-cohort.py \
  --binary "$CARGO_TARGET_DIR/release-fat/examples/grobx_comparison" \
  --scratch /buildcache/cargo-target/grobx-cohort \
  --output research/competitive/results/grobx-683.json.gz
cargo run --release --example competitive -- --write
```

The cohort needs `--append-history` to extend history; it never replaces old rows. Its parent
watchdog allows 185 s and 2 GiB per attempt, while each child phase has its own 60 s/2 GiB cap.
Builds and tests precede acquiring the benchmark lock. The ignored
`grobner::external::grobx::tests::test_live_grobx_exact_evidence_and_stops` checks zero, unit,
positive-dimensional, wide-field, duplicate/zero-generator, deadline and memory cases; it requires
Singular and the pinned driver. Driver workspace CI runs separately from ordinary crate builds.

Large proof literals are retained once as content-addressed gzip sidecars. The cohort itself may
use `.json.gz`; `tools/external/proof_artifacts.py COHORT INDEX` reconstructs the original child
JSON response byte for byte and verifies the proof SHA-256. This preserves full certificates
without repeating them in every response. `--small-controls-only` restricts a follow-up cohort to
Katsura-4 at 32003 and the two registered wide controls; it does not pool different affinities.

### Incremental attempt journals for bounded controllers

A controller that rewrites its whole growing cohort after every child spends quadratic write
volume inside its measured window, and a watchdog firing mid-rewrite loses the newest child's
metadata (#764, from #751's 70/75 native prefix). `tools/external/attempt_journal.py` is the
shared alternative; new and amended controllers record into it instead:

```python
journal = attempt_journal.StudyJournal.create(directory, header, plan, limits)
# resuming: StudyJournal.open(directory, header, plan, limits[, quarantine_torn=True])
refusal = journal.refusal(next_child_wall_seconds=child_wall)
if refusal: journal.record_stop(refusal.pop('reason'), **refusal)
journal.record_exit(index, plan[index], stdout_bytes, stderr_bytes, metadata)  # before parsing
journal.record_verdict(index, 'verified', details)                               # after checking
```

`header` holds the static identity (source, executable, inputs, affinity, options, references)
and is written once with the frozen `plan` and `limits`; `open` refuses any difference. Each
`record_exit` stores stdout/stderr as content-addressed gzip blobs and appends one fsynced,
self-digested, hash-chained line carrying `process_wall_ns`, `wall_seconds`, `cpu_seconds`,
`observed_peak_rss_bytes`, `exit`, `stop` and `guard`; missing fields are refused, never inferred.
An attempt without a verdict stays `unverified`. Exits must arrive in plan order, so an accepted
prefix cannot be rewritten. Cumulative child wall and retained bytes survive a reopen, and
`refusal` reports the budget refusal that must be recorded instead of launching. A torn final
line, from an interruption during the append, is refused until `open(..., quarantine_torn=True)`
moves it to `torn-<offset>.partial` and journals that it did.

Outside the measured window, verify and publish:

```bash
python3 tools/external/attempt_journal.py verify DIR
python3 tools/external/attempt_journal.py render DIR COHORT.json.gz
```

`render` is deterministic (sorted keys, gzip `mtime=0`), atomic, and checks its own output; it
records the journal's SHA-256 in the cohort. Existing journals in `comparand-scaling.py`
(`comparand-attempt-journal-v1`) keep their format.

`tools/external/whole-route-study.py` (#751) is the first controller wired to it. It journals each
child with `record_exit` as soon as the supervisor returns, before `responses()` parses anything,
then appends the verdict. Gate, budget, launcher-signal and validation stops become `record_stop`
records, and appends hold SIGTERM/SIGINT until the line is complete. A resumed or amended window
keeps its accepted prefix unchanged in the header and journals only the unattempted tail. The
controller renders its legacy-shaped cohort after the window. If the watchdog ends the run first,
`python3 tools/external/whole-route-study.py render JOURNAL COHORT.json.gz` reproduces the same
bytes offline. See [the #751 README](../../research/m28-current-baseline/README.md#durable-attempt-journal).

## Giac modular grevlex comparand

`GiacSolver` runs `icas` as a separate GPL-3.0 subprocess; it adds no linked
library or Cargo dependency. Set `ZEEBRA_GIAC` to an absolute executable path,
or install `icas` on PATH. Debian/Ubuntu packages normally provide it through
`xcas`; Fedora provides `giac`. The pinned upstream Debian package and its
SHA-256 are recorded in [external comparands](../research/external-comparands.md#giac-200-modular-subprocess).
Other versions are reported by the version probe and need live equivalence checks
before publishing measurements.

The registered route is `gbasis(input % p, variables, revlex)`, with deterministic
`proba_epsilon=0` and explicit `threads=N`. It supports only reduced grevlex
bases over prime fields `2 <= p < 2^31`, at most 15 variables, expanded integer
polynomial input and 16-bit input degrees. These are limits of the registered
modular route, not a claim about every Giac algorithm. Conversion, direct lex,
solutions, wide/extension fields and other orders produce capability refusals.
Giac scripts rename whole variable identifiers, echo parsed modular generators
back over the integers and require a complete basis plus completion marker.

Every completed basis must match Singular's full monic reduced basis, including
every coefficient. Singular must therefore also be installed (`ZEEBRA_SINGULAR`
overrides its path). Missing verification cannot supply a successful timing row.
The verifier reuses the existing Singular script/parser through a direct
supervised process, with the same per-child wall/RSS limits and one worker; its elapsed
time is recorded separately as `independent-verification`, outside Giac's child
wall/CPU/RSS. A timeout is a limit stop, not an unsupported field or a speedup.

For an extracted local installation, `ZEEBRA_GIAC_LIBRARY_PATH` sets
`LD_LIBRARY_PATH` **only in the Giac child**. This avoids changing Singular's
libraries. Leave it unset for a normal system installation.

**Not provisioned on the Linux bench host** (2026-12-14, #2135). There is no provisioning script:
Fedora's `giac` package needs root, and the pinned package is a Debian build. There
`live_giac_bases_agree` fails at its version probe with a message naming `ZEEBRA_GIAC`; it has no
skip-when-absent contract, so exclude it (`-E '... - test(live_giac)'`) or run it where Giac is
installed.

```sh
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-giac
export TMPDIR="$CARGO_TARGET_DIR/tmp"
export RUSTC_WRAPPER=''
mkdir -p "$TMPDIR"
cargo build --profile release-fat --example groebner_comparison --example competitive_sweep
# Exact live checks, including zero/unit ideals and both board primes:
cargo test --lib grobner::external::giac::tests::live_giac_bases_agree -- --ignored
# One bounded, artifact-retaining row; affinity must match the worker cohort:
ZEEBRA_MACHINE=my-machine ZEEBRA_AFFINITY=2 tools/benchlock.sh giac-row \
  taskset -c 2 "$CARGO_TARGET_DIR/release-fat/examples/groebner_comparison" \
  --engine giac --row mq-random-10 --modulus 32003 --workers 1 \
  --wall 30 --rss-mib 1024 --output "$TMPDIR/giac-mq10.json"
```

Use `--workers 4` with four physical cores for a separate cohort. The returned
JSON retains the complete Giac basis, raw output, independent oracle output,
startup observation and board record. The harness's compiler/ISA settings do not
imply that a prebuilt Giac package was compiled the same way; its engine ISA is
explicitly unspecified. No engine-internal `solve` timer is fabricated.

The general `competitive_sweep` also accepts `--engines giac`, `--workers N`
(default 1, range 1–1024) and optional `--rss-mib N` (positive resident-memory
ceiling). Unsupported tasks remain visible in its default task sweep. Use
`--measure --row NAME --task reduced-grobner-basis` for an attributable single
row and `--write` only when intentionally appending to competitive history.

Zeebra runs every cohort: its adapter caps F4's parallel forward elimination at `--workers`
and runs it serially at one, so a default (16-worker) build cannot be recorded as a one-worker
row. Rows before #754 predate parallel F4 and ran serially whatever their recorded count.

The [Giac acceptance study](../research/giac-comparand.md) retains the five-repeat
MQ/Cyclic cohorts and the Katsura-11 60-second wall stops. These limit stops
provide no completed answer or speedup denominator.
