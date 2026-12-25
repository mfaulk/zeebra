//! msolve as an [`ExternalSolver`].
//!
//! msolve is the reference external comparand: it reports its F4 stage timings under Zeebra's own
//! stage names and offers the Gröbner stage and the order-conversion stage as separately invocable
//! modes. It does not enumerate `GF(p)` points, and [`MsolveSolver::supports`] refuses that rather
//! than approximating it.
//!
//! Licence: msolve is GPL-2.0-or-later. It is driven here as a subprocess that reads a text file
//! and writes a text file, and no msolve source is reused. See
//! `docs/research/external-provenance-policy.md`.
//!
//! # What the pinned release takes
//!
//! Every row was read off the binary `tools/external/provision.sh` builds from tag `v0.12.0`
//! (#2256), not off the release notes; `docs/guide/external-engines.md` has the runs.
//!
//! | Field | `-g 2` (grevlex basis) | `-x 2` (lex basis) | default mode (eliminant) |
//! |---|---|---|---|
//! | `GF(2)` | yes | yes | yes, as a lex basis |
//! | prime, 3 ≤ p < 2^15 | yes | yes | yes, as a lex basis |
//! | prime, 2^15 ≤ p < 1515531528 | yes | yes | yes, as a rational parametrization |
//! | prime, 1515531528 ≤ p < 2^31 | yes | yes | exit 1, `Prime <p> is too large.` |
//! | prime, 2^31 ≤ p < 2^62 | yes | exit 255 | exit 255 |
//! | p ≥ 2^62 | exit 1 | exit 1 | exit 1 |
//! | `GF(16)`, `GF(256)` (`2^4`, `2^8` on line 2) | yes, under msolve's moduli | exit 255 | exit 255 |
//! | boolean ring (`boolean` on line 2) | yes, from [`MsolveSolver::in_boolean_ring`] | exit 255 | exit 255 |
//!
//! A `file.c:line` reference further down this file is to the 0.11.0 tarball, where the behaviour
//! it documents was first read; the behaviour itself was re-run on 0.12.0.
//!
//! # The binary field lines (#2259)
//!
//! `GF(16)` and `GF(256)` are read under msolve's own moduli, `t^4+t+1` ([`GF16_MODULUS`]) and
//! `t^8+t^4+t^3+t+1` ([`GF256_MODULUS`], AES's, [`Gf256`](crate::fields::Gf256)). An instance
//! that states one of them is served for the grevlex basis; one that states another modulus
//! (`Gf256Mq`'s `0x11D`, which Singular and M4GB use) is [`Unsupported::Representation`], and
//! any other extension [`Unsupported::ExtensionField`]. There is no isomorphism in the adapter:
//! the two sides compute in the same presentation or the instance is refused.
//!
//! The contract writes an extension coefficient as the decimal of its bit pattern. msolve reads a
//! decimal integer **modulo 2** over these fields (`2*x` is zero, `15*x` is `x`, exit 0), so
//! [`ring_input_file`] writes every coefficient as a hexadecimal byte, and the basis is read back
//! from hexadecimal bytes into the contract's decimal. The header's
//! `coefficient byte encoding via: @^8 + @^4 + @^3 + @ + 1` is checked against the instance's
//! modulus. When every coefficient lies in GF(2), msolve computes over GF(2) and prints over
//! the field named.
//!
//! The boolean ring is not a [`FieldSpec`]. It is a `GF(2)` instance that carries `x^2 + x` for
//! every variable, handed to a solver switched with [`MsolveSolver::in_boolean_ring`]: line 2
//! reads `boolean`, the field equations are left out of the file, and the answer puts back the
//! ones the reduced basis contains. `--boolean` as a tool cap is not a way in: msolve would
//! then report the boolean ring for an instance that was not posed in it, and the header check
//! makes that [`RunFailure::SelfInconsistent`].
//!
//! msolve does not check that the characteristic is prime (`4` and `15` on line 2 both run).
//!
//! # Three silent failure modes, and what each one is routed to
//!
//! Re-read against 0.12.0: the first is unchanged above `2^15`, the second and third now stop
//! with an error. The guards stay, because a refusal before the run is a typed capability gap
//! where msolve's own stop is a failed row.
//!
//! ## 1. msolve substitutes a problem it can solve
//!
//! At its default `-v 0`, msolve is silent: on a system whose staircase is not generic enough it
//! prints nothing, **exits 0**, and writes a perfectly well-formed parametrization — of a
//! *different ideal*. `-c` defaults to `2`, which lets msolve permute the variables and then
//! append a fresh variable carrying a random linear form. The output file's variable list is the
//! only reliable signal, and it is the one `parse_parametrization` checks: the list must equal the
//! instance's variables **as an ordered sequence**. Any permutation or addition means msolve
//! answered a different question, and this adapter reports [`RunFailure::SelfInconsistent`]
//! carrying msolve's own words rather than [`RunStatus::Complete`].
//!
//! Below `2^15` 0.12.0's default mode no longer parametrizes: it writes the reduced lex basis by
//! FGLM in the same envelope, with the input's variables untouched, and the eliminant is that
//! basis's first element. The variable-list check runs there too.
//!
//! The advisory line goes to **stderr**, not stdout (`streams.h` defines `VERBSTREAM stderr`),
//! which makes no difference here because [`Supervisor`] merges both streams into one log.
//!
//! ## 2. msolve's sparse-FGLM refuses a prime
//!
//! At or above `1515531528` the rational parametrization is not implemented. 0.12.0 says so and
//! exits 1 (`Prime <p> is too large.`, then `Error: not implemented yet (rational
//! parametrizations need a characteristic < 1515531528)`). 0.11.0 read the same refusal as a
//! non-generic staircase and retried with a new random linear form without bound — 25 353 retries
//! and 1.37 million lines in eight seconds on katsura-5 over `GF(2^31 - 1)`.
//! [`MsolveSolver::supports`] refuses the eliminant task from that prime up as a **capability**
//! gap, and [`ExternalSolver::run`] recognises msolve's own message so that a run killed at its
//! wall limit is still reported as a refusal. The `-g 2` and `-x 2` paths are unaffected.
//!
//! ## 3. msolve drops a factor it does not recognise
//!
//! 0.11.0 matched each factor of a term against the declared names and **silently dropped** one
//! that matched nothing: `x*z-1` with only `x,y` declared was read as `x-1`, exit 0. It also
//! misread a variable repeated inside one term (`x10*x10`). 0.12.0's parser rejects both and
//! exits 1 (`Error when parsing term x*z (unknown variable or invalid coefficient for finite
//! field: z)`, `... (variable appears multiple times)`). [`MsolveSolver::supports`] still checks
//! every identifier in every generator against the declared variable order before anything runs.
//! Cross-engine agreement cannot catch this class of bug — every engine is handed the same bytes,
//! so a mis-tokenized generator makes all of them agree on the wrong ideal.
//!
//! # Why every header line is asserted
//!
//! `-g` and `-x` output states the characteristic, the variable order, the monomial order and the
//! basis length it actually used. Those are msolve reporting what it did, not an echo of the
//! request, so they are checked against the instance instead of trusted. A mismatch is
//! [`RunFailure::SelfInconsistent`]: msolve's own echo disagreeing with msolve's own input file
//! is not a disagreement about mathematics and nothing may be concluded from the run.
//!
//! Where msolve reports an invariant twice by two routes — basis size in the output file and in
//! the verbose `COMPUTATIONAL DATA` block, quotient dimension in the parametrization and in the
//! sparse-FGLM block — both are parsed and compared, which is what
//! [`RunFailure::SelfInconsistent`] is for. The `-v 1` `INPUT DATA` block's `#variables`,
//! `#equations` and `#invalid equations` are checked the same way.

use std::{path::PathBuf, time::Duration};

use super::{
    binary,
    contract::{
        canonical_generator, order_is_unsupported_externally, Answer, ExternalSolver, FieldSpec,
        Instance, Invariants, LimitStop, Limits, Measurement, RunFailure, RunReport, RunStatus,
        Support, Task, ToolVersion, Unsupported,
    },
    process::{read_output, CpuBasis, Invocation, Supervisor},
};
use crate::MonomialOrder;

/// msolve's prime-field ceiling for a grevlex basis: the characteristic must be below `2^62`.
///
/// Measured on the pinned 0.12.0 with `-g 2`: `2^62 - 57` is accepted, and `2^62` and everything
/// above it exits 1 with `Warning: characteristic must be < 2^62` and a zero-byte output file.
/// The range `2^31 <= p < 2^32`, which an earlier msolve patch refused, is accepted too
/// (`2147483659`, `4294967291`, `4294967311`). 0.11.0 stopped at `2^31`.
///
/// **Basis only.** From `2^31` on msolve computes nothing but `-g`
/// ([`MAX_CHARACTERISTIC_LEX`]), and the eliminant stops lower still
/// ([`MAX_CHARACTERISTIC_ELIMINANT`]).
///
/// Goldilocks, BN254 and BLS12-381 scalar fields are at or above the bound, and an instance over
/// one of those is [`Unsupported::Characteristic`] — a capability gap, never a row in a speedup
/// table.
pub const MAX_CHARACTERISTIC: u64 = 1 << 62;

/// The ceiling on everything msolve computes besides `-g`: `-x` and the default mode.
///
/// Measured on the pinned 0.12.0: `-x 2` returns the lex basis at `2147483647` and exits 255 at
/// `4294967311` with `For field characteristics >= 2^31 msolve only computes Groebner bases
/// (option -g 1 or -g 2).`
pub const MAX_CHARACTERISTIC_LEX: u64 = 1 << 31;

/// 2^31 − 1, the one characteristic at which msolve's `-l 42` depends on the host's `rand()`.
const PARK_MILLER_MODULUS: u64 = 2_147_483_647;

/// Why msolve may not run `limits`' tool caps on `instance`, when the configuration has an answer
/// that was not verified on a host like this one (#1593).
///
/// `-l 42` draws its row multipliers as `rand() % p`. Where `rand()` is the Park–Miller generator
/// r′ = 16807·r mod 2^31 − 1 (macOS, BSD) and p is that same prime, every combination drawn from
/// a block is a multiple of the first, each block yields one pivot, and the output generates a
/// strictly smaller ideal. 0.12.0 masks the multiplier to 15 bits for `-l 44`, but `-l 42`'s
/// `probabilistic_sparse_dense_echelon_form` still draws `rand() % p`, and the pinned build
/// under an interposed Park–Miller `rand()` still returns the smaller ideal's basis (#2256). On
/// glibc it agrees with `-l 2`; `docs/research/msolve-l42-mersenne31.md` §7 and §9 have the
/// checks.
pub(super) fn unverified_configuration(
    instance: &Instance,
    limits: &Limits,
    rand_is_park_miller: bool,
) -> Option<Unsupported> {
    (rand_is_park_miller
        && instance.field.characteristic == PARK_MILLER_MODULUS
        && linear_algebra_option(&limits.tool_caps) == Some(42))
    .then(|| Unsupported::Representation {
        detail: "msolve -l 42 at 2^31 - 1 under a Park-Miller rand() returns a smaller ideal's \
                 basis (#1593); use -l 2 or -l 44"
            .to_owned(),
    })
}

/// The `-l`/`--linear-algebra` value the caps select, the last one given, as getopt reads it.
fn linear_algebra_option(caps: &[String]) -> Option<i64> {
    let words: Vec<&str> = caps.iter().flat_map(|c| c.split_whitespace()).collect();
    let mut chosen = None;
    let mut i = 0;
    while i < words.len() {
        let word = words[i];
        let value = if word == "-l" || word == "--linear-algebra" {
            i += 1;
            words.get(i).copied()
        } else {
            word.strip_prefix("--linear-algebra=")
                .or_else(|| word.strip_prefix("-l"))
        };
        if let Some(v) = value {
            chosen = v.parse().ok();
        }
        i += 1;
    }
    chosen
}

/// Whether consecutive `rand()` draws follow r′ = 16807·r mod 2^31 − 1.
pub(super) fn draws_are_park_miller(draws: &[i64]) -> bool {
    let p = PARK_MILLER_MODULUS as i64;
    draws.len() >= 2 && draws.windows(2).all(|w| w[1] == w[0] * 16807 % p)
}

/// Whether this host's C `rand()`, the one msolve links against, is the Park–Miller generator.
/// Probed once with five draws, as `research/1351-small-prime-panel/panel.py` does; a host where
/// the C library cannot be probed counts as Park–Miller, so `-l 42` there stays refused.
pub(super) fn host_rand_is_park_miller() -> bool {
    static PROBE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *PROBE.get_or_init(|| {
        #[cfg(unix)]
        {
            extern "C" {
                fn rand() -> std::ffi::c_int;
            }
            // SAFETY: C's `rand` takes no arguments and only advances the C library's own
            // generator, which nothing in this crate reads.
            let draws: Vec<i64> = (0..5).map(|_| i64::from(unsafe { rand() })).collect();
            draws_are_park_miller(&draws)
        }
        #[cfg(not(unix))]
        {
            true
        }
    })
}

/// The ceiling on [`Task::UnivariateEliminant`], which is **far below** [`MAX_CHARACTERISTIC`].
///
/// msolve's rational parametrization needs `p < 1515531528`. The pinned 0.12.0 says so itself:
/// at `1515531529`, `1518500213` and `2147483647` the default mode exits 1 with
///
/// ```text
/// Prime 1515531529 is too large.
/// Error: not implemented yet (rational parametrizations need a characteristic < 1515531528)
/// ```
///
/// and at `1515531527` it returns the eliminant. `1515531528` is FLINT's
/// `DOT2_ACC8_MAX_MODULUS`: the sparse-FGLM kernels accumulate **eight** products of magnitude
/// under `p^2` before folding, so they need `8p^2 < 2^64`.
///
/// 0.11.0 guarded at `1518500213` instead, leaving primes in a 2 968 684-wide window with no
/// accumulation guarantee, and above its guard **did not terminate**: the refusal was read as a
/// non-generic staircase and retried with a fresh linear form without bound. This constant was
/// already the documented-safe modulus then; 0.12.0 moved its own guard to it.
///
/// The `-g 2` and `-x 2` paths are **unaffected**: a lex basis, whose first element is the
/// eliminant, is on offer up to [`MAX_CHARACTERISTIC_LEX`].
///
/// Note what this excludes: Zeebra's [`Mersenne31`](crate::fields::Mersenne31) and
/// [`Zp2147483647`](crate::fields::Zp2147483647) are both **above** this bound, so msolve is not
/// an eliminant comparand on Zeebra's most natural 31-bit field. An eliminant comparison needs a
/// prime below it — `1073741827`, the one the smoke corpus uses, is inside.
pub const MAX_CHARACTERISTIC_ELIMINANT: u64 = 1_515_531_528;

/// The stderr line msolve prints when [`MAX_CHARACTERISTIC_ELIMINANT`] is exceeded.
///
/// Matched so that a run killed at its wall limit can still be reported as the refusal it is
/// rather than as a timing lower bound, which is what 0.11.0's retry loop made of it.
const FGLM_PRIME_TOO_LARGE: &str = "is too large";

/// The most stage figures kept from one run.
///
/// A runaway genericity retry loop prints a `TIMINGS` block per attempt — tens of thousands of
/// them — and a `RunReport` carrying all of them is unusable. The cap is far above any legitimate
/// run, which prints at most three blocks.
const MAX_STAGES: usize = 64;

/// The smallest characteristic msolve's input format can carry as a prime field.
///
/// `0` on line 2 of the input file means **Q**, not a field of characteristic zero that Zeebra
/// could compare against (`iofiles.c:556-562`), and `1` is not a field. Both are refused rather
/// than quietly sent to msolve's rational path, where the answer would be a real-root isolation
/// and not a basis over `GF(p)`.
pub const MIN_CHARACTERISTIC: u64 = 2;

/// Minimum characteristic supported by this adapter for msolve's eliminant task.
///
/// `2`, the same as [`MIN_CHARACTERISTIC`]. It was `3` for 0.11.0, whose sparse-FGLM genericity
/// retry looped on Cyclic-5 at characteristic two (434 716 log lines in ten seconds, re-measured
/// for #2256). 0.12.0's default mode below `2^15` is a lex basis by FGLM with no genericity
/// handling: the same input returns its degree-15 eliminant.
pub const MIN_CHARACTERISTIC_ELIMINANT: u64 = 2;

/// msolve's GF(16) modulus as a bit pattern: t^4 + t + 1, which is
/// [`Gf16`](crate::fields::Gf16)'s.
pub const GF16_MODULUS: u64 = 0b1_0011;

/// msolve's GF(256) modulus as a bit pattern: t^8 + t^4 + t^3 + t + 1 (`0x11B`, AES's), which is
/// [`Gf256`](crate::fields::Gf256)'s and **not** [`Gf256Mq`](crate::fields::Gf256Mq)'s `0x11D`,
/// the one Singular and M4GB reduce by.
///
/// The modulus is msolve's, not a parameter: `2^8` on line 2 selects it, and the basis header
/// names it back (`coefficient byte encoding via: @^8 + @^4 + @^3 + @ + 1`), which the parser
/// checks. A basis over one GF(256) modulus compared with one over the other disagrees for no
/// mathematical reason, so an instance stating any other modulus is refused by name.
pub const GF256_MODULUS: u64 = 0x11B;

/// The first msolve release that reads `2^4`, `2^8` and `boolean` on line 2.
///
/// A solver whose [`ExternalSolver::probe_version`] found an older release refuses those three
/// rings. One that was never probed relies on the basis header, which an older msolve cannot
/// write: 0.11.0 has no extension syntax at all (`16` there is ℤ/16).
pub const MIN_VERSION_BINARY_FIELDS: &str = "0.12.0";

/// The ring an instance is handed to msolve in, which is what line 2 of the input file says.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Ring {
    /// A prime field: its characteristic.
    Prime(u64),
    /// GF(16) or GF(256) under msolve's modulus, `2^4` or `2^8`.
    Extension { modulus: u64 },
    /// GF(2)\[x\] / (x^2 + x for every variable x): `boolean`.
    Boolean,
}

impl Ring {
    /// The ring `field` is posed in, or why msolve has no line 2 for it.
    fn of(field: &FieldSpec, boolean: bool) -> Result<Self, Unsupported> {
        if boolean {
            return if field.is_prime_field() && field.characteristic == 2 {
                Ok(Self::Boolean)
            } else {
                Err(Unsupported::Representation {
                    detail: format!(
                        "msolve's boolean ring is GF(2)[x]/(x^2+x), and the instance is over {}",
                        field.name
                    ),
                })
            };
        }
        if field.is_prime_field() {
            return Ok(Self::Prime(field.characteristic));
        }
        if field.characteristic != 2 || !matches!(field.extension_degree, 4 | 8) {
            return Err(Unsupported::ExtensionField {
                characteristic: field.characteristic,
                extension_degree: field.extension_degree,
            });
        }
        let modulus = binary::stated_modulus(field)?;
        if modulus != GF16_MODULUS && modulus != GF256_MODULUS {
            return Err(Unsupported::Representation {
                detail: format!(
                    "the defining polynomial {} ({modulus:#x}) is not the modulus msolve reduces \
                     by: its GF(16) is t^4+t+1 (0x13) and its GF(256) is t^8+t^4+t^3+t+1 (0x11b, \
                     Gf256)",
                    field.defining_polynomial.as_deref().unwrap_or_default()
                ),
            });
        }
        Ok(Self::Extension { modulus })
    }

    /// Line 2 of the input file.
    fn line(self) -> String {
        match self {
            Self::Prime(characteristic) => characteristic.to_string(),
            Self::Extension { modulus } => format!("2^{}", modulus.ilog2()),
            Self::Boolean => "boolean".to_string(),
        }
    }

    /// Whether this ring's line 2 is one only 0.12.0 and later read.
    fn needs_binary_fields(self) -> bool {
        !matches!(self, Self::Prime(_))
    }
}

/// Whether `version` is a dotted release older than [`MIN_VERSION_BINARY_FIELDS`]. A version
/// that does not read as numbers is not called older: the basis header decides then.
fn predates_binary_fields(version: &str) -> bool {
    let numbers = |text: &str| -> Option<Vec<u64>> {
        text.trim()
            .split('.')
            .map(|part| part.parse().ok())
            .collect()
    };
    match (numbers(version), numbers(MIN_VERSION_BINARY_FIELDS)) {
        (Some(found), Some(needed)) => found < needed,
        _ => false,
    }
}

/// The field equation of `variable`, as the boolean route writes and recognises it.
fn field_equation(variable: &str) -> String {
    format!("{variable}^2+{variable}")
}

/// Which of `instance`'s generators are field equations `x^2 + x`, in any spelling of the two
/// terms, or the first variable that has none.
///
/// The boolean ring carries every field equation, so an instance posed there must carry them
/// too: without one, msolve's answer is the basis of a larger ideal than the instance's.
fn field_equation_mask(instance: &Instance) -> Result<Vec<bool>, Unsupported> {
    let canonical: Vec<String> = instance
        .system
        .iter()
        .map(|generator| canonical_generator(generator, 2))
        .collect();
    let mut mask = vec![false; instance.system.len()];
    for variable in &instance.variables {
        let equation = canonical_generator(&field_equation(variable), 2);
        let mut found = false;
        for (index, generator) in canonical.iter().enumerate() {
            if *generator == equation {
                mask[index] = true;
                found = true;
            }
        }
        if !found {
            return Err(Unsupported::Representation {
                detail: format!(
                    "the boolean ring has x^2+x for every variable and the instance carries no \
                     {}, so msolve would answer for another ideal",
                    field_equation(variable)
                ),
            });
        }
    }
    Ok(mask)
}

/// One generator over GF(2)\[t\] / (`modulus`) as msolve reads it: every coefficient a
/// hexadecimal byte.
///
/// msolve takes a **decimal** integer modulo 2 over these fields (`2*x` is zero and `15*x` is
/// `x`), so the contract's decimal bit patterns cannot be passed through. Terms on one monomial
/// are merged and numeric factors multiplied in the field first
/// ([`binary::canonical_generator`]).
fn hexadecimal_generator(generator: &str, modulus: u64) -> Result<String, Unsupported> {
    let order = 1u64 << modulus.ilog2();
    // A digit run that does not follow `^` is a coefficient, and must be a reduced element.
    let bytes = generator.as_bytes();
    let is_word = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    let mut i = 0;
    while i < bytes.len() {
        if !is_word(bytes[i]) {
            i += 1;
            continue;
        }
        let start = i;
        while i < bytes.len() && is_word(bytes[i]) {
            i += 1;
        }
        let token = &generator[start..i];
        let exponent = generator[..start].trim_end().ends_with('^');
        if !exponent && token.as_bytes()[0].is_ascii_digit() {
            match token.parse::<u64>() {
                Ok(value) if value < order => {}
                _ => {
                    return Err(Unsupported::Representation {
                        detail: format!(
                            "the coefficient {token} is not an element of GF({order}): a \
                             coefficient is the decimal of a bit pattern below {order}"
                        ),
                    })
                }
            }
        }
    }
    let canonical = binary::canonical_generator(generator, modulus);
    if canonical.is_empty() {
        return Err(Unsupported::Representation {
            detail: format!("the generator {generator:?} is zero in GF({order})"),
        });
    }
    let terms: Option<Vec<String>> = canonical
        .split('+')
        .map(|term| {
            let (coefficient, monomial) = term.split_once('*')?;
            let coefficient: u64 = coefficient.parse().ok()?;
            Some(if monomial == "1" {
                format!("{coefficient:#x}")
            } else {
                format!("{coefficient:#x}*{monomial}")
            })
        })
        .collect();
    terms
        .map(|terms| terms.join("+"))
        .ok_or_else(|| Unsupported::Representation {
            detail: format!("cannot read the generator {generator:?} over GF({order})"),
        })
}

/// The instance as an msolve input file in the ring it is posed in.
///
/// A prime field is [`input_file`], unchanged. GF(16) and GF(256) under msolve's moduli
/// ([`GF16_MODULUS`], [`GF256_MODULUS`]) get `2^4` or `2^8` on line 2 and hexadecimal
/// coefficients. With `boolean_ring`, a GF(2) instance that carries `x^2 + x` for every variable
/// gets `boolean` on line 2 and its field equations left out, since the ring has them.
///
/// # Errors
/// The reason msolve has no line 2 for the field, or no spelling for a generator.
pub fn ring_input_file(instance: &Instance, boolean_ring: bool) -> Result<String, Unsupported> {
    let ring = Ring::of(&instance.field, boolean_ring)?;
    let generators: Vec<String> = match ring {
        Ring::Prime(_) => return Ok(input_file(instance)),
        Ring::Extension { modulus } => instance
            .system
            .iter()
            .map(|generator| hexadecimal_generator(generator, modulus))
            .collect::<Result<_, _>>()?,
        Ring::Boolean => {
            let mask = field_equation_mask(instance)?;
            let kept: Vec<String> = instance
                .system
                .iter()
                .zip(&mask)
                .filter(|(_, is_field_equation)| !**is_field_equation)
                .map(|(generator, _)| generator.clone())
                .collect();
            if kept.is_empty() {
                return Err(Unsupported::Representation {
                    detail: "the instance has no generator besides field equations, which is \
                             the zero ideal of the boolean ring"
                        .to_string(),
                });
            }
            kept
        }
    };
    Ok(format!(
        "{}\n{}\n{}\n",
        instance.variables.join(","),
        ring.line(),
        generators.join(",\n")
    ))
}

/// One printed element over GF(2)\[t\] / (`modulus`) in the contract's text: each hexadecimal
/// byte as the decimal of its bit pattern.
fn decimal_element(element: &str, modulus: u64) -> Result<String, RunFailure> {
    let order = 1u64 << modulus.ilog2();
    let terms: Result<Vec<String>, RunFailure> = element
        .split('+')
        .map(|term| {
            let term = term.trim();
            let (coefficient, monomial) = match term.split_once('*') {
                Some((coefficient, monomial)) => (coefficient, Some(monomial)),
                None => (term, None),
            };
            let value = coefficient
                .strip_prefix("0x")
                .and_then(|digits| u64::from_str_radix(digits, 16).ok())
                .filter(|value| (1..order).contains(value))
                .ok_or_else(|| RunFailure::SelfInconsistent {
                    detail: format!(
                        "msolve printed the coefficient {coefficient:?} in {term:?}, which is \
                         not a nonzero hexadecimal byte of GF({order})"
                    ),
                })?;
            Ok(match monomial {
                Some(monomial) => format!("{value}*{monomial}"),
                None => value.to_string(),
            })
        })
        .collect();
    Ok(terms?.join("+"))
}

/// The monomial order `-g` computes in.
///
/// `-g` prints a reduced basis under grevlex and prints that order back, so a
/// [`Task::ReducedGrobnerBasis`] instance posed under lex or grlex is [`Unsupported::Order`].
/// `-x` (0.12.0) is the lex basis of a zero-dimensional ideal, reached by FGLM from the grevlex
/// one, and serves the two lex tasks. `-e` is a two-block elimination order whose blocks are each
/// degrevlex, which is neither.
pub const NATIVE_ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// The `#monomial order:` line `-g` prints for [`NATIVE_ORDER`], verbatim.
///
/// Asserted rather than skipped, because `-e` prints "eliminating first N variables, blocks:
/// graded reverse lexicographical" instead — so this one line is what separates a comparable
/// basis from an incomparable one.
const GREVLEX_HEADER: &str = "graded reverse lexicographical";

/// The `#monomial order:` line `-x` prints, verbatim.
const LEX_HEADER: &str = "lexicographical";

/// msolve driven as a competitive solver.
///
/// One per worker with its own `work_dir`: the scratch filenames are numbered per solver, so two
/// solvers sharing a directory would hand the same input path to two processes.
#[derive(Clone, Debug)]
pub struct MsolveSolver {
    binary: String,
    work_dir: PathBuf,
    version: Option<ToolVersion>,
    runs: u64,
    boolean_ring: bool,
}

impl MsolveSolver {
    /// A solver over `binary`, with scratch files under `work_dir`.
    ///
    /// Neither path is touched here and a missing binary is **not** an error at this point:
    /// nothing has been run, so the absent-tool case surfaces from [`Self::probe_version`] or
    /// [`ExternalSolver::run`] as [`RunFailure::Unavailable`], which is the outcome a sweep
    /// records and continues past.
    pub fn new(binary: impl Into<String>, work_dir: impl Into<PathBuf>) -> Self {
        Self {
            binary: binary.into(),
            work_dir: work_dir.into(),
            version: None,
            runs: 0,
            boolean_ring: false,
        }
    }

    /// The same solver computing in the boolean ring GF(2)\[x\] / (x^2 + x), msolve 0.12.0's
    /// `boolean` field line.
    ///
    /// It serves [`Task::ReducedGrobnerBasis`] on a GF(2) instance that carries `x^2 + x` for
    /// every variable, and refuses any other instance: the ring has the field equations whether
    /// or not the instance does. msolve prints the basis without them, so the answer puts back
    /// `x^2 + x` for each variable that is not itself a leading monomial. That is the reduced
    /// basis of the instance's ideal in GF(2)\[x\], the one an unswitched solver returns from
    /// the same instance.
    pub fn in_boolean_ring(mut self) -> Self {
        self.boolean_ring = true;
        self
    }

    /// Whether this solver computes in the boolean ring ([`Self::in_boolean_ring`]).
    pub fn is_in_boolean_ring(&self) -> bool {
        self.boolean_ring
    }

    /// The binary this solver drives.
    pub fn binary(&self) -> &str {
        &self.binary
    }

    /// The three scratch paths for the next run: input, msolve's `-o` file, and the merged log.
    ///
    /// Numbered so that a sweep's runs do not overwrite each other's evidence, which matters
    /// because a parse failure is not diagnosable without the log that produced it.
    fn paths(&mut self) -> (PathBuf, PathBuf, PathBuf) {
        self.runs += 1;
        let stem = format!("msolve-{}-{}", std::process::id(), self.runs);
        (
            self.work_dir.join(format!("{}.ms", stem)),
            self.work_dir.join(format!("{}.out", stem)),
            self.work_dir.join(format!("{}.log", stem)),
        )
    }
}

/// The instance as an msolve input file.
///
/// Three parts, from `main.c:86-92` and the `-h` text: the variables comma-separated on line 1,
/// the characteristic on line 2, then one generator per line separated by commas with **no**
/// trailing comma. The variable order on line 1 is the instance's variable order, greatest first,
/// because for msolve that line *is* the order — see [`msolve`](self) on why a permutation here is
/// the most dangerous mistake available.
pub fn input_file(instance: &Instance) -> String {
    let mut text = String::new();
    text.push_str(&instance.variables.join(","));
    text.push('\n');
    text.push_str(&instance.field.characteristic.to_string());
    text.push('\n');
    text.push_str(&instance.system.join(",\n"));
    text.push('\n');
    text
}

/// The first identifier in `generator` that is not one of `variables`, if there is one.
///
/// An identifier is a maximal run of letters, digits and underscores that **starts** with a letter
/// or underscore; a run that starts with a digit is a coefficient. That is the whole lexical
/// vocabulary of msolve's input format — the only other characters are `*`, `^`, `+` and `-` — so
/// any identifier that is not a declared variable is a factor msolve will drop on the floor.
///
/// Whole-token comparison, not a prefix test: `x1` and `x10` are different identifiers here for
/// the same reason they are different to msolve's `strcmp`, which is what makes a fourteen-variable
/// system safe to hand over.
fn unknown_identifier(generator: &str, variables: &[String]) -> Option<String> {
    let bytes = generator.as_bytes();
    let is_word = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    let mut i = 0;
    while i < bytes.len() {
        if !(bytes[i].is_ascii_alphabetic() || bytes[i] == b'_') {
            // Skip the whole run, so that the `1` of a coefficient `12` never starts a token.
            while i < bytes.len() && is_word(bytes[i]) {
                i += 1;
            }
            i += usize::from(i < bytes.len());
            continue;
        }
        let start = i;
        while i < bytes.len() && is_word(bytes[i]) {
            i += 1;
        }
        let token = &generator[start..i];
        if !variables.iter().any(|name| name == token) {
            return Some(token.to_string());
        }
    }
    None
}

/// A `#key: value` header line from `-g` output, with the value trimmed.
///
/// `iofiles.c:197-221` pads the values into a column, so the separator is a colon and everything
/// after it is whitespace to be trimmed.
fn header(output: &str, key: &str) -> Option<String> {
    let prefix = format!("#{}:", key);
    output
        .lines()
        .find(|line| line.starts_with(&prefix))
        .map(|line| line[prefix.len()..].trim().to_string())
}

/// The polynomials in a bracketed `-g` list, one per line.
///
/// `iofiles.c:268-328` writes `[` glued to the first element, `,\n` between elements and `]:`
/// glued to the last, and never wraps an element across lines. The closing `]:` is the
/// completeness marker: without it the file is a truncated write from a killed process, which must
/// not be parsed as a short basis.
fn parse_list(output: &str) -> Result<Vec<String>, RunFailure> {
    let body = match output.split_once("#---\n[") {
        // Everything after the *second* `#---`, which is the one that closes the header block.
        Some((_, rest)) => rest,
        None => match output.find('[') {
            Some(at) => &output[at + 1..],
            None => {
                return Err(RunFailure::MissingMarker {
                    marker: "the opening [ of the basis list".to_string(),
                })
            }
        },
    };
    let body = match body.split_once("]:") {
        Some((inside, _)) => inside,
        None => {
            return Err(RunFailure::MissingMarker {
                marker: "the closing ]: of the basis list".to_string(),
            })
        }
    };

    let elements: Vec<String> = body
        .lines()
        .map(|line| line.trim().trim_end_matches(',').trim().to_string())
        .filter(|line| !line.is_empty())
        .collect();
    if elements.is_empty() {
        return Err(RunFailure::MissingMarker {
            marker: "at least one basis element".to_string(),
        });
    }
    Ok(elements)
}

/// The leading monomial of a printed basis element, in Zeebra's rendering.
///
/// msolve prints the leading term first and every exponent explicitly: `1*x^1*y^1`
/// (`iofiles.c:277-301`). The leading-ideal mode prints the same monomial from the same
/// `hm[0]` without the coefficient (`iofiles.c:240-266`), which is why dropping the coefficient
/// from the first term is the leading monomial and not an approximation of it — checked against
/// `-g 1` on katsura-6, where all 22 agree.
///
/// The rendering is normalized to [`monomial_to_string`](crate::grobner::differential::text)'s
/// convention — `x*y` rather than `x^1*y^1` — so that
/// [`Invariants::leading_monomials`](super::contract::Invariants::leading_monomials) compares
/// equal to Zeebra's without either side knowing about the other's printer.
fn leading_monomial(element: &str) -> String {
    let first_term = element.split('+').next().unwrap_or(element).trim();
    let mut factors: Vec<String> = Vec::new();
    for factor in first_term.split('*') {
        let factor = factor.trim();
        if factor.is_empty() {
            continue;
        }
        match factor.split_once('^') {
            // `name^exponent`: an exponent of one is implicit in Zeebra's rendering.
            Some((name, exponent)) => {
                if exponent.trim() == "1" {
                    factors.push(name.trim().to_string());
                } else {
                    factors.push(format!("{}^{}", name.trim(), exponent.trim()));
                }
            }
            // No caret: either the leading coefficient or a bare variable name. msolve always
            // prints the coefficient of the leading term and always carets its exponents, so a
            // purely numeric factor here is the coefficient and is dropped.
            None => {
                if !factor.chars().all(|c| c.is_ascii_digit()) {
                    factors.push(factor.to_string());
                }
            }
        }
    }
    if factors.is_empty() {
        // Every exponent was zero: the element is a nonzero constant, so the ideal is the whole
        // ring and the leading monomial is 1 — the same string Zeebra's printer uses.
        return "1".to_string();
    }
    factors.join("*")
}

/// A `COMPUTATIONAL DATA` integer from the verbose log, if the log carried it.
///
/// `neogb/meta_data.c:328-340` and `fglm/fglm_core.c:88-98` pad these into a column, so the value
/// is the last whitespace-separated token. `None` rather than an error: the figure is a
/// cross-check on a value the output file already gave, and a missing cross-check is weaker
/// evidence rather than a failed run.
fn computational_datum(log: &str, label: &str) -> Option<u64> {
    log.lines()
        .find(|line| line.trim_start().starts_with(label))
        .and_then(|line| line.split_whitespace().last()?.parse().ok())
}

/// [`computational_datum`] for a label a run prints once per stage, read from the last block.
///
/// `-x` prints `size of basis` twice: for the grevlex basis F4 computed, then for the lex basis
/// FGLM converted it to, which is the one the output file carries.
fn last_computational_datum(log: &str, label: &str) -> Option<u64> {
    log.lines()
        .rev()
        .find(|line| line.trim_start().starts_with(label))
        .and_then(|line| line.split_whitespace().last()?.parse().ok())
}

/// A tool-reported stage figure from a `TIMINGS` block, as `(label, seconds)`.
///
/// `neogb/meta_data.c:285-327` prints `<label><padding><%.2f> sec[ <%.1f>%]`, so the seconds are
/// the token before `sec`. The resolution is **10 ms**, which is why a stage breakdown means
/// nothing on an instance that finishes in milliseconds.
fn timing_line(line: &str) -> Option<(String, Duration)> {
    let (before, _) = line.split_once(" sec")?;
    let seconds: f64 = before.split_whitespace().last()?.parse().ok()?;
    let label = before[..before.len() - before.split_whitespace().last()?.len()]
        .trim()
        .to_string();
    if label.is_empty() || seconds.is_sign_negative() {
        return None;
    }
    Some((label, Duration::from_secs_f64(seconds)))
}

/// Which of msolve's three `TIMINGS` writers produced a block.
///
/// The blocks have to be told apart because two of them use the *same* label, `overall(elapsed)`,
/// for different quantities — F4's `st->f4_rtime` and sparse-FGLM's `st->fglm_rtime`. The
/// discriminator is grounded in the three source sites rather than in block position, because a
/// genericity retry repeats the first two blocks:
///
/// * `neogb/meta_data.c:285-327` — F4. The only block with named stage lines.
/// * `fglm/fglm_core.c:84-87` — sparse-FGLM. `overall` lines and nothing else.
/// * `msolve/msolve.c:3800-3808` — the rational parametrization. Labels itself.
fn stage_prefix(block: &str) -> &'static str {
    if block.contains("rational param(") {
        return "rational-param";
    }
    // Any named F4 stage. `convert` and `select` are printed unconditionally by that writer,
    // while `tracer`, `reduce gb` and `rht` are conditional, so the unconditional pair is the
    // reliable test.
    if block.contains("\nconvert ") || block.contains("\nselect ") {
        return "f4";
    }
    "sparse-fglm"
}

/// Every stage figure msolve printed, in the order it printed them.
///
/// Prefixed by which computation the block belongs to and suffixed with an occurrence index when
/// the same stage is reported more than once, which happens on every genericity retry. Repeats
/// are kept rather than collapsed: the retries are real work msolve did, and a board that summed
/// one of them would understate the cost of the run.
pub(super) fn parse_stages(log: &str) -> Vec<(String, Duration)> {
    let mut stages: Vec<(String, Duration)> = Vec::new();
    let mut seen: std::collections::HashMap<String, u32> = std::collections::HashMap::new();

    for block in log
        .split("---------------- TIMINGS ----------------")
        .skip(1)
    {
        // The block ends at its own rule; anything after it belongs to another section.
        let block = block
            .split_once("-----------------------------------------")
            .map(|(inside, _)| inside)
            .unwrap_or(block);
        let prefix = stage_prefix(block);
        for line in block.lines() {
            if stages.len() >= MAX_STAGES {
                return stages;
            }
            if let Some((label, elapsed)) = timing_line(line) {
                // msolve's own label, verbatim — `symbolic prep.`, `linear algebra`. The
                // correspondence with Zeebra's stage names is the finding and belongs in the
                // study, so it must not be hidden by renaming here. The prefix is a
                // disambiguator, not a rename: F4 and sparse-FGLM both print `overall(elapsed)`
                // for different quantities.
                let mut name = format!("{}/{}", prefix, label);
                let count = seen.entry(name.clone()).or_insert(0);
                *count += 1;
                if *count > 1 {
                    name = format!("{}#{}", name, count);
                }
                stages.push((name, elapsed));
            }
        }
    }
    // 0.12.0 closes the log with its own split of the run, `msolve computation time`,
    // `msolve output time` and `msolve overall time`, each as `<elapsed> sec (elapsed) / <cpu>
    // sec (cpu)`. The elapsed figure is kept under msolve's label: writing a large basis is
    // output time, which the F4 block's `overall(elapsed)` never included.
    for line in log.lines() {
        if stages.len() >= MAX_STAGES {
            break;
        }
        let Some(rest) = line.strip_prefix("msolve ") else {
            continue;
        };
        if !rest.contains("sec (elapsed)") {
            continue;
        }
        if let Some((label, elapsed)) = timing_line(rest) {
            stages.push((format!("msolve/{}", label), elapsed));
        }
    }
    stages
}

/// `-g` output as an answer, with every header line checked against the instance.
pub(super) fn parse_basis(
    output: &str,
    instance: &Instance,
    log: &str,
) -> Result<Answer, RunFailure> {
    parse_basis_under(
        output,
        instance,
        false,
        GREVLEX_HEADER,
        computational_datum(log, "size of basis"),
        log,
    )
}

/// `-g` output of a run posed in the boolean ring ([`MsolveSolver::in_boolean_ring`]), completed
/// with the field equations the reduced basis of the instance's ideal contains.
pub(super) fn parse_boolean_basis(
    output: &str,
    instance: &Instance,
    log: &str,
) -> Result<Answer, RunFailure> {
    parse_basis_under(
        output,
        instance,
        true,
        GREVLEX_HEADER,
        computational_datum(log, "size of basis"),
        log,
    )
}

/// `-x` output as an answer: the same file layout as `-g`, under the lex order.
pub(super) fn parse_lex_basis(
    output: &str,
    instance: &Instance,
    log: &str,
) -> Result<Answer, RunFailure> {
    parse_basis_under(
        output,
        instance,
        false,
        LEX_HEADER,
        last_computational_datum(log, "size of basis"),
        log,
    )
}

/// A basis file whose `#monomial order:` line must read `order_header`, cross-checked against
/// the basis size the verbose log reported for that basis.
fn parse_basis_under(
    output: &str,
    instance: &Instance,
    boolean_ring: bool,
    order_header: &str,
    logged_size: Option<u64>,
    log: &str,
) -> Result<Answer, RunFailure> {
    let inconsistent = |detail: String| RunFailure::SelfInconsistent { detail };
    let ring = Ring::of(&instance.field, boolean_ring).map_err(|reason| {
        inconsistent(format!(
            "msolve was run on a ring it has no line for: {reason}"
        ))
    })?;

    let characteristic = header(output, "field characteristic").ok_or({
        RunFailure::MissingMarker {
            marker: "#field characteristic".to_string(),
        }
    })?;
    match ring {
        Ring::Prime(_) | Ring::Boolean => {
            if characteristic != instance.field.characteristic.to_string() {
                return Err(inconsistent(format!(
                    "the input file declared characteristic {} and msolve's output reports {}",
                    instance.field.characteristic, characteristic
                )));
            }
        }
        // `2^8 -> GF(256), coefficient byte encoding via: @^8 + @^4 + @^3 + @ + 1`: the field
        // and the modulus msolve reduced by, which is the one thing that makes its bytes the
        // instance's elements.
        Ring::Extension { modulus } => {
            let degree = modulus.ilog2();
            let prefix = format!(
                "2^{degree} -> GF({}), coefficient byte encoding via:",
                1u64 << degree
            );
            let stated = characteristic
                .strip_prefix(&prefix)
                .and_then(|polynomial| binary::defining_bits(&polynomial.replace('@', "t")));
            if stated != Some(modulus) {
                return Err(inconsistent(format!(
                    "the input file declared GF(2^{degree}) modulo {modulus:#x} and msolve's \
                     output reports {characteristic}"
                )));
            }
        }
    }
    // msolve states the boolean ring in its header whichever way it was selected, line 2 or
    // `--boolean`. A basis there is of the ideal with every field equation added, so the line is
    // required of a boolean run and a contradiction on any other.
    let reported_boolean = header(output, "boolean ring").is_some();
    if reported_boolean != (ring == Ring::Boolean) {
        return Err(inconsistent(
            if reported_boolean {
                "msolve reports the boolean ring (x^2 = x) for an instance that was not posed \
                 in it; pose it with MsolveSolver::in_boolean_ring, not a --boolean tool cap"
            } else {
                "the input file declared the boolean ring and msolve's output does not report it"
            }
            .to_string(),
        ));
    }

    // The check the whole workstream turns on. msolve echoes the order it used, comma-space
    // separated (`iofiles.c:202-207`); a basis under any other order is not comparable with
    // Zeebra's and is not comparable with msolve's own previous runs either.
    let variables = header(output, "variable order").ok_or({
        RunFailure::MissingMarker {
            marker: "#variable order".to_string(),
        }
    })?;
    let reported: Vec<&str> = variables.split(',').map(str::trim).collect();
    if reported != instance.variable_refs() {
        return Err(inconsistent(format!(
            "the input file declared the variable order {} and msolve's output reports {}",
            instance.variables.join(", "),
            variables
        )));
    }

    let order = header(output, "monomial order").ok_or({
        RunFailure::MissingMarker {
            marker: "#monomial order".to_string(),
        }
    })?;
    if order != order_header {
        return Err(inconsistent(format!(
            "msolve reports the monomial order as {:?}, not {:?}",
            order, order_header
        )));
    }

    // `iofiles.c:216-220` writes "1 element" without the trailing clause when the basis is a
    // single polynomial, so the count is the first token and the rest of the line is prose.
    let length = header(output, "length of basis").ok_or({
        RunFailure::MissingMarker {
            marker: "#length of basis".to_string(),
        }
    })?;
    let declared: usize = length
        .split_whitespace()
        .next()
        .and_then(|token| token.parse().ok())
        .ok_or(RunFailure::Unparsable {
            marker: "#length of basis".to_string(),
            value: length.clone(),
        })?;

    // msolve's `-v 1` INPUT DATA block echoes what it decided it read (`meta_data.c`'s
    // `print_initial_statistics`). Weaker than the `-g` header but free, and `#invalid equations`
    // is the only place msolve reports having discarded a generator.
    // In the boolean ring the file carries the instance's generators less its field equations.
    let field_equations = match ring {
        Ring::Boolean => field_equation_mask(instance)
            .map_err(|reason| inconsistent(reason.to_string()))?
            .iter()
            .filter(|is_field_equation| **is_field_equation)
            .count(),
        _ => 0,
    };
    for (label, expected) in [
        ("#variables", instance.variables.len() as u64),
        (
            "#equations",
            (instance.system.len() - field_equations) as u64,
        ),
        ("#invalid equations", 0),
    ] {
        if let Some(reported) = computational_datum(log, label) {
            if reported != expected {
                return Err(inconsistent(format!(
                    "msolve reports {} as {} where the input file carries {}",
                    label.trim_start_matches('#'),
                    reported,
                    expected
                )));
            }
        }
    }

    let mut basis = parse_list(output)?;
    if let Ring::Extension { modulus } = ring {
        basis = basis
            .iter()
            .map(|element| decimal_element(element, modulus))
            .collect::<Result<_, _>>()?;
    }
    if basis.len() != declared {
        return Err(inconsistent(format!(
            "msolve's header declares {} basis elements and its list carries {}",
            declared,
            basis.len()
        )));
    }
    // msolve's second, independent route to the same number. `size of basis` is computed from the
    // basis struct in `get_final_statistics`, not from the printer, so a disagreement is msolve
    // contradicting itself and nothing may be concluded from the run.
    if let Some(reported) = logged_size {
        if reported != basis.len() as u64 {
            return Err(inconsistent(format!(
                "msolve's verbose log reports a basis of size {} and its output file carries {}",
                reported,
                basis.len()
            )));
        }
    }

    let mut leading: Vec<String> = basis.iter().map(|e| leading_monomial(e)).collect();
    // msolve's boolean basis is the reduced basis of the ideal with the field equations added,
    // printed without them (msolve #400). Its elements are squarefree, so `x^2 + x` is in the
    // reduced basis over GF(2)[x] exactly when `x` is not a leading monomial, and the basis is
    // not the unit ideal's. They are appended in variable order, after msolve's elements.
    if ring == Ring::Boolean && !leading.iter().any(|monomial| monomial == "1") {
        for variable in &instance.variables {
            if !leading.contains(variable) {
                basis.push(format!("1*{variable}^2+1*{variable}^1"));
                leading.push(format!("{variable}^2"));
            }
        }
    }
    Ok(
        Answer::from_invariants(Invariants::none().with_leading_monomials(leading))
            .with_basis(basis),
    )
}

/// What the parametrization output file said, beyond the fields an [`Answer`] carries.
///
/// Separated from the `Answer` so that the two outcomes msolve expresses *as* a parametrization —
/// an empty variety and a positive-dimensional one — can be told from a parametrization that
/// actually parametrizes something.
#[derive(Clone, Debug, Eq, PartialEq)]
enum Parametrization {
    /// `[-1]:` — no solution in the algebraic closure (`main.c:94`, `msolve.c:3890`).
    NoSolution,

    /// `[1, nvars, -1, []]:` — infinitely many solutions, i.e. the ideal is not
    /// zero-dimensional (`main.c:95`). Not a failure and not a timing to compare: msolve answered
    /// the question it was asked and the answer is that the eliminant does not exist.
    PositiveDimensional,

    /// A rational parametrization.
    Zero {
        /// Variables **as msolve used them**, which is the genericity signal.
        variables: Vec<String>,
        /// The linear form msolve eliminated in, one coefficient per variable.
        linear_form: Vec<i64>,
        /// `dim k[x]/I`, msolve's `dquot` (`msolve.c:158`).
        quotient_dimension: usize,
        /// The eliminant's degree and its coefficients in ascending degree
        /// (`fglm_core.c:105-118`).
        eliminant_degree: usize,
        eliminant_coefficients: Vec<String>,
    },

    /// The reduced lex basis in the parametrization's envelope: what 0.12.0's default mode
    /// writes over a prime field below `2^15`, where it runs FGLM and does not parametrize.
    LexBasis {
        /// Variables **as msolve used them**.
        variables: Vec<String>,
        /// The linear form, `[0, .., 0, 1]` when the basis is of the input ideal.
        linear_form: Vec<i64>,
        /// `dim k[x]/I`.
        quotient_dimension: usize,
        /// The basis by increasing leading monomial, so the eliminant is the first element.
        basis: Vec<String>,
    },
}

/// The bracketed group starting at `from`, and the index just past its closing bracket.
fn bracketed(text: &str, from: usize) -> Option<(&str, usize)> {
    let bytes = text.as_bytes();
    let open = (from..bytes.len()).find(|&i| bytes[i] == b'[')?;
    let mut depth = 0usize;
    for i in open..bytes.len() {
        match bytes[i] {
            b'[' => depth += 1,
            b']' => {
                depth -= 1;
                if depth == 0 {
                    return Some((&text[open + 1..i], i + 1));
                }
            }
            _ => {}
        }
    }
    None
}

/// The comma-separated items of a group, trimmed and with quotes stripped.
fn items(group: &str) -> Vec<String> {
    group
        .split(',')
        .map(|item| item.trim().trim_matches('\'').trim().to_string())
        .filter(|item| !item.is_empty())
        .collect()
}

/// The parametrization output file, as the shape `mpz_param_out_str` writes.
///
/// `msolve.c:154-210` is the writer and fixes the field order: characteristic, variable count,
/// quotient dimension, the variable list, the linear form, then `[1, <eliminant>, <denominator>,
/// <coordinates>]`. Each polynomial is `[<degree>, [<coefficients ascending>]]`
/// (`fglm_core.c:105-118`).
fn parse_parametrization(output: &str) -> Result<Parametrization, RunFailure> {
    let text = output.trim();
    if text.is_empty() {
        return Err(RunFailure::MissingMarker {
            marker: "any parametrization output".to_string(),
        });
    }
    if !text.ends_with("]:") {
        // The `]:` is written last (`msolve.c:3912`), so its absence is a truncated file rather
        // than a short answer.
        return Err(RunFailure::MissingMarker {
            marker: "the closing ]: of the parametrization".to_string(),
        });
    }

    let (outer, _) = bracketed(text, 0).ok_or(RunFailure::Unparsable {
        marker: "parametrization".to_string(),
        value: text.chars().take(80).collect(),
    })?;
    let leading: Vec<&str> = outer.split(',').map(str::trim).collect();
    match leading.first().copied() {
        Some("-1") => return Ok(Parametrization::NoSolution),
        // `[1, nvars, -1, []]`: the third field is the quotient dimension and `-1` is msolve's
        // "infinite" (`main.c:95`).
        Some("1") if leading.get(2).copied() == Some("-1") => {
            return Ok(Parametrization::PositiveDimensional)
        }
        Some("0") => {}
        _ => {
            return Err(RunFailure::Unparsable {
                marker: "the parametrization's leading tag".to_string(),
                value: leading.first().copied().unwrap_or_default().to_string(),
            })
        }
    }

    // Inside the outer group, the parametrization proper is its own bracketed group.
    let (inner, _) = bracketed(outer, 0).ok_or(RunFailure::Unparsable {
        marker: "the parametrization body".to_string(),
        value: outer.chars().take(80).collect(),
    })?;

    // The three scalars precede the variable list, which is the first bracketed group.
    let (variable_group, after_variables) = bracketed(inner, 0).ok_or(RunFailure::Unparsable {
        marker: "the parametrization's variable list".to_string(),
        value: inner.chars().take(80).collect(),
    })?;
    let head_end = inner.find('[').unwrap_or(0);
    let scalars = items(&inner[..head_end]);
    let quotient_dimension: usize =
        scalars
            .get(2)
            .and_then(|value| value.parse().ok())
            .ok_or(RunFailure::Unparsable {
                marker: "the parametrization's quotient dimension".to_string(),
                value: scalars.join(","),
            })?;
    let variables = items(variable_group);

    let (form_group, after_form) =
        bracketed(inner, after_variables).ok_or(RunFailure::Unparsable {
            marker: "the parametrization's linear form".to_string(),
            value: inner.chars().take(80).collect(),
        })?;
    let linear_form: Vec<i64> = items(form_group)
        .iter()
        .filter_map(|value| value.parse().ok())
        .collect();

    // `msolve.c:206` writes `[1,\n[` and lets the inner bracket run to the end of the record, so
    // the shape is `[1, [ <eliminant>, <denominator>, [<coordinates>] ]]` — two levels, not one,
    // and the eliminant is the first group inside the inner one.
    let (parts, _) = bracketed(inner, after_form).ok_or(RunFailure::Unparsable {
        marker: "the parametrization's polynomial block".to_string(),
        value: inner.chars().take(80).collect(),
    })?;
    // Below 2^15 the block is a flat list of polynomials, the lex basis, with no bracket in it.
    if !parts.contains('[') {
        return Ok(Parametrization::LexBasis {
            variables,
            linear_form,
            quotient_dimension,
            basis: items(parts),
        });
    }
    let (polynomials, _) = bracketed(parts, 0).ok_or(RunFailure::Unparsable {
        marker: "the parametrization's polynomial list".to_string(),
        value: parts.chars().take(80).collect(),
    })?;
    let (eliminant, _) = bracketed(polynomials, 0).ok_or(RunFailure::Unparsable {
        marker: "the eliminant".to_string(),
        value: polynomials.chars().take(80).collect(),
    })?;
    let eliminant_degree: usize = eliminant
        .split(',')
        .next()
        .map(str::trim)
        .and_then(|value| value.parse().ok())
        .ok_or(RunFailure::Unparsable {
            marker: "the eliminant's degree".to_string(),
            value: eliminant.chars().take(80).collect(),
        })?;
    let (coefficients, _) = bracketed(eliminant, 0).ok_or(RunFailure::Unparsable {
        marker: "the eliminant's coefficients".to_string(),
        value: eliminant.chars().take(80).collect(),
    })?;

    Ok(Parametrization::Zero {
        variables,
        linear_form,
        quotient_dimension,
        eliminant_degree,
        eliminant_coefficients: items(coefficients),
    })
}

/// The eliminant as a polynomial in `variable`, terms descending.
///
/// msolve gives the coefficients ascending (`fglm_core.c:109-112`); Zeebra's printer renders
/// descending with `+` between terms and coefficients in `[0, p)`, so this renders to match and
/// the two strings can be compared directly.
fn render_eliminant(coefficients: &[String], variable: &str) -> String {
    let mut terms: Vec<String> = Vec::new();
    for (degree, coefficient) in coefficients.iter().enumerate().rev() {
        if coefficient == "0" {
            continue;
        }
        match degree {
            0 => terms.push(coefficient.clone()),
            1 if coefficient == "1" => terms.push(variable.to_string()),
            1 => terms.push(format!("{}*{}", coefficient, variable)),
            _ if coefficient == "1" => terms.push(format!("{}^{}", variable, degree)),
            _ => terms.push(format!("{}*{}^{}", coefficient, variable, degree)),
        }
    }
    if terms.is_empty() {
        return "0".to_string();
    }
    terms.join("+")
}

/// The coefficients, ascending, of a basis element that is a polynomial in `variable` alone, as
/// msolve prints one: `1*y^2+99*y^1+100`. `None` when a term names anything else.
fn univariate_coefficients(element: &str, variable: &str) -> Option<Vec<String>> {
    let mut coefficients: Vec<String> = Vec::new();
    for term in element.split('+') {
        let mut factors = term.trim().split('*').map(str::trim);
        let coefficient = factors.next()?;
        if coefficient.is_empty() || !coefficient.chars().all(|c| c.is_ascii_digit()) {
            return None;
        }
        let degree: usize = match factors.next() {
            None => 0,
            Some(power) => {
                let (name, exponent) = power.split_once('^')?;
                if name.trim() != variable {
                    return None;
                }
                exponent.trim().parse().ok()?
            }
        };
        if factors.next().is_some() {
            return None;
        }
        if coefficients.len() <= degree {
            coefficients.resize(degree + 1, "0".to_string());
        }
        coefficients[degree] = coefficient.to_string();
    }
    (!coefficients.is_empty()).then_some(coefficients)
}

/// A parametrization as an answer, or the reason it is not one of the requested ideal.
fn eliminant_answer(
    parametrization: Parametrization,
    instance: &Instance,
    log: &str,
) -> Result<Answer, RunFailure> {
    let (variables, linear_form, quotient_dimension, eliminant_degree, coefficients) =
        match parametrization {
            Parametrization::NoSolution => {
                // A consistent, well-defined answer that is nonetheless not an eliminant. Nothing
                // in `Invariants` expresses "the variety is empty", so reporting it as an answer
                // with no eliminant would publish a timing against a blank.
                return Err(RunFailure::Reported {
                    message: "msolve reports no solution in the algebraic closure ([-1]), so the \
                              ideal has no univariate eliminant"
                        .to_string(),
                });
            }
            Parametrization::PositiveDimensional => {
                return Err(RunFailure::Reported {
                    message: "msolve reports infinitely many solutions ([1, nvars, -1, []]), so \
                              the ideal is not zero-dimensional and has no univariate eliminant"
                        .to_string(),
                });
            }
            Parametrization::Zero {
                variables,
                linear_form,
                quotient_dimension,
                eliminant_degree,
                eliminant_coefficients,
            } => (
                variables,
                linear_form,
                quotient_dimension,
                eliminant_degree,
                eliminant_coefficients,
            ),
            Parametrization::LexBasis {
                variables,
                linear_form,
                quotient_dimension,
                basis,
            } => {
                // A reduced lex basis of a zero-dimensional ideal, smallest leading monomial
                // first: its first element is the generator of the elimination ideal in the last
                // variable. Read from msolve's variable list, so that an augmented ideal still
                // reaches the genericity check below and is reported as one.
                let last = variables.last().map(String::as_str).unwrap_or("?");
                let first = basis.first().map(String::as_str).unwrap_or("");
                let coefficients = univariate_coefficients(first, last).ok_or_else(|| {
                    RunFailure::SelfInconsistent {
                        detail: format!(
                            "msolve's lex basis starts with {:?}, which is not a polynomial in \
                             {} alone",
                            first, last
                        ),
                    }
                })?;
                (
                    variables,
                    linear_form,
                    quotient_dimension,
                    coefficients.len() - 1,
                    coefficients,
                )
            }
        };

    // The genericity check, and the reason this adapter exists. msolve's own source
    // (`msolve.c:144-148`) names the two ways this list can differ from the input's, and both
    // mean the parametrization describes a different ideal than the one asked about.
    if variables != instance.variables {
        let added: Vec<&String> = variables
            .iter()
            .filter(|name| !instance.variables.contains(name))
            .collect();
        let detail = if added.is_empty() {
            format!(
                "msolve permuted the variables to {} looking for a generic staircase",
                variables.join(", ")
            )
        } else {
            format!(
                "msolve added the variable(s) {} carrying a random linear form, so its eliminant \
                 is of an augmented ideal",
                added
                    .iter()
                    .map(|name| name.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        };
        // msolve's own words where `-v 1` captured them, so the record quotes the tool rather
        // than only this adapter's inference.
        let quoted = log
            .lines()
            .find(|line| line.contains("not in generic position"))
            .map(|line| format!(" msolve said: {:?}.", line.trim()))
            .unwrap_or_default();
        // `SelfInconsistent` rather than `Reported`: msolve ran, produced output, and the output
        // is internally fine — it just describes an ideal msolve substituted for the one it was
        // given. Both variants are `Failed` and so neither is timing evidence, which is the
        // property that matters; this is the variant the runner contract's owner picked for the
        // case, so an aggregator can key on it uniformly across adapters.
        return Err(RunFailure::SelfInconsistent {
            detail: format!(
                "{} (input order {}, msolve's order {}).{} Run with -c 0 to make msolve refuse \
                 instead of substituting a problem.",
                detail,
                instance.variables.join(", "),
                variables.join(", "),
                quoted
            ),
        });
    }

    // With the variable list intact, the remaining way msolve's eliminant can be of something
    // else is a linear form that is not the last variable on its own. `[0, .., 0, 1]` is the
    // identity case; anything else is the minimal polynomial of a linear combination.
    let identity_form: bool = linear_form.len() == instance.variables.len()
        && linear_form.last().copied() == Some(1)
        && linear_form[..linear_form.len() - 1].iter().all(|c| *c == 0);
    if !identity_form {
        return Err(RunFailure::SelfInconsistent {
            detail: format!(
                "msolve parametrized in the linear form [{}] rather than in {} alone, so its \
                 eliminant is the minimal polynomial of a combination and not the eliminant of \
                 the requested variable order",
                linear_form
                    .iter()
                    .map(|c| c.to_string())
                    .collect::<Vec<_>>()
                    .join(", "),
                instance.variables.last().map(String::as_str).unwrap_or("?")
            ),
        });
    }

    if eliminant_degree != coefficients.len().saturating_sub(1) {
        return Err(RunFailure::SelfInconsistent {
            detail: format!(
                "msolve declares an eliminant of degree {} and prints {} coefficients",
                eliminant_degree,
                coefficients.len()
            ),
        });
    }
    // The verbose log's sparse-FGLM block reports both figures again from the FGLM structs
    // (`fglm_core.c:88-98`), independently of the parametrization writer.
    for (label, from_file) in [
        ("degree of ideal", quotient_dimension),
        ("deg. elim. pol.", eliminant_degree),
    ] {
        if let Some(from_log) = computational_datum(log, label) {
            if from_log != from_file as u64 {
                return Err(RunFailure::SelfInconsistent {
                    detail: format!(
                        "msolve's verbose log reports {} as {} and its output file as {}",
                        label, from_log, from_file
                    ),
                });
            }
        }
    }

    let variable = instance.variables.last().map(String::as_str).unwrap_or("x");
    Ok(Answer::from_invariants(
        Invariants::none()
            .with_quotient_dimension(quotient_dimension)
            .with_eliminant_degree(eliminant_degree),
    )
    .with_eliminant(render_eliminant(&coefficients, variable)))
}

/// The failure a non-zero exit stands for, read from what msolve printed.
///
/// msolve's error lines are the evidence; the exit code alone does not distinguish "this
/// characteristic is too large" from "the staircase was not generic and `-c 0` forbade a fix".
fn failure_from_log(log: &str, code: Option<i32>) -> RunFailure {
    for (needle, message) in [
        (
            "characteristic must be < 2^62",
            "msolve refused the characteristic: it must be below 2^62",
        ),
        // 0.11.0's wording, kept for a run against the previous pin.
        (
            "characteristic must be 0 or < 2^31",
            "msolve refused the characteristic: it must be 0 or below 2^31",
        ),
        (
            "msolve only computes Groebner bases",
            "msolve computes only a grevlex basis (-g) over this field: at a characteristic of \
             2^31 or more, over GF(16) and GF(256), and in the boolean ring",
        ),
        (
            "rational parametrizations need a characteristic",
            "msolve has no rational parametrization at this characteristic: it needs one below \
             1515531528",
        ),
        (
            "Error when parsing term",
            "msolve rejected a term of the generated input file: an unknown variable, a variable \
             repeated inside one term, or a coefficient outside the field",
        ),
        (
            "Computation failed",
            "msolve's computation failed: the staircase was not generic enough and -c forbade a \
             change of variables",
        ),
        (
            "Bad file format",
            "msolve rejected the generated input file as malformed",
        ),
    ] {
        if log.contains(needle) {
            return RunFailure::Reported {
                message: message.to_string(),
            };
        }
    }
    // msolve's own I/O, as msolve reported it: the tool ran and failed on a file of its own, which
    // is its row and not the harness's. `RunFailure::Io` is that side of #610's split, and it is
    // deliberately **not** counted by `was_skipped()`.
    if log.contains("Cannot open output file") {
        return RunFailure::Io {
            reason: "msolve could not open its output file".to_string(),
        };
    }
    RunFailure::NonZeroExit { code }
}

impl ExternalSolver for MsolveSolver {
    fn id(&self) -> &str {
        "msolve"
    }

    fn probe_version(&mut self) -> Result<ToolVersion, RunFailure> {
        let (_, _, log) = self.paths();
        let invocation = Invocation::new(&self.binary, &self.work_dir, &log).arg("-V");
        let measurement = Supervisor::new(Duration::from_secs(30)).run(&invocation)?;
        let output = read_output(&log);
        if !measurement.succeeded() {
            return Err(RunFailure::Incomplete {
                detail: format!(
                    "msolve -V exited {:?} rather than cleanly: {:?}",
                    measurement.exit_code,
                    output.trim()
                ),
            });
        }
        // `-V` prints the bare version and nothing else (`main.c`'s `-V` branch), so the first
        // non-empty line is it. Parsed defensively rather than taken whole, because the raw text
        // is kept and a misparse has to stay recoverable.
        let version = output
            .lines()
            .map(str::trim)
            .find(|line| !line.is_empty())
            .ok_or(RunFailure::MissingMarker {
                marker: "a version line from msolve -V".to_string(),
            })?;
        let version = ToolVersion::new("msolve", version).with_raw(output.clone());
        self.version = Some(version.clone());
        Ok(version)
    }

    fn supports(&self, instance: &Instance, task: Task) -> Support {
        // Weighted orders (#306) are refused rather than approximated: no adapter here has a
        // verified spelling for one, and substituting an unweighted order would answer a
        // different question with a basis that looks right.
        if order_is_unsupported_externally(instance.order) {
            return Support::No(Unsupported::Order {
                order: instance.order,
            });
        }
        match task {
            // `-g 2` under the instance's order, which must be the order `-g` computes in.
            Task::ReducedGrobnerBasis => {
                if instance.order != NATIVE_ORDER {
                    return Support::No(Unsupported::Order {
                        order: instance.order,
                    });
                }
            }
            // The default mode: a rational parametrization from 2^15 up and a lex basis below
            // it. The eliminant is a lex-flavoured object that msolve computes from a grevlex
            // basis, so the instance's declared order is not a constraint here the way it is
            // above.
            Task::UnivariateEliminant => {}

            // `-x 2`: the reduced lex basis of a zero-dimensional ideal. An instance that asks
            // for *the* lex basis has to be posed under lex; a positive-dimensional ideal is
            // found by running, and reported then.
            Task::LexBasis => {
                if instance.order != MonomialOrder::Lexicographic {
                    return Support::No(Unsupported::Order {
                        order: instance.order,
                    });
                }
            }
            // The same `-x 2`, which is a conversion: F4 under grevlex, then sparse-FGLM in shape
            // position and classical FGLM otherwise. The source order is msolve's own, so the
            // instance's declared order does not constrain it.
            Task::LexBasisByConversion => {}

            // Over a prime field msolve's answer is the parametrization or a basis; its solution
            // path is for rational input, where it isolates *real* roots. Enumerating `GF(p)`
            // points from the parametrization is root-finding the caller would have to do, and
            // attributing that work to msolve would be measuring the adapter.
            Task::OneFiniteFieldSolution | Task::AllFiniteFieldSolutions => {
                return Support::No(Unsupported::Task { task })
            }
        }

        // msolve 0.12.0 reads GF(16) and GF(256) (`2^4`, `2^8` on line 2) under its own moduli,
        // with coefficients as hexadecimal bytes, and the boolean ring (`boolean`); no other
        // extension. Over all three it computes `-g` and nothing else.
        let ring = match Ring::of(&instance.field, self.boolean_ring) {
            Ok(ring) => ring,
            Err(reason) => return Support::No(reason),
        };
        if ring.needs_binary_fields() {
            if task != Task::ReducedGrobnerBasis {
                return Support::No(Unsupported::Task { task });
            }
            if let Some(version) = self
                .version
                .as_ref()
                .filter(|probed| predates_binary_fields(&probed.version))
            {
                return Support::No(Unsupported::Representation {
                    detail: format!(
                        "msolve {} has no {} field line; it is read from {} on",
                        version.version,
                        ring.line(),
                        MIN_VERSION_BINARY_FIELDS
                    ),
                });
            }
        }
        // Each mode has its own ceiling, and the one named is the one in the way: `-g` to 2^62,
        // `-x` to 2^31, the parametrization to 1515531528. Checked here rather than discovered
        // by running, so the row is a capability gap and not a failed solve.
        let supported_below = match task {
            Task::ReducedGrobnerBasis => MAX_CHARACTERISTIC,
            Task::UnivariateEliminant => MAX_CHARACTERISTIC_ELIMINANT,
            _ => MAX_CHARACTERISTIC_LEX,
        };
        if ring.needs_binary_fields() {
            // Neither ceiling applies: the field is one of three msolve names on line 2.
        } else if instance.field.characteristic >= supported_below {
            return Support::No(Unsupported::Characteristic {
                characteristic: instance.field.characteristic,
                supported_below,
            });
        }
        if instance.field.characteristic < MIN_CHARACTERISTIC {
            return Support::No(Unsupported::Representation {
                detail: format!(
                    "characteristic {} is not a prime field for msolve: 0 on line 2 of its input \
                     file means Q",
                    instance.field.characteristic
                ),
            });
        }

        if instance.variables.is_empty() {
            return Support::No(Unsupported::Representation {
                detail: "msolve needs at least one variable on line 1 of its input file"
                    .to_string(),
            });
        }
        if instance.system.is_empty() {
            return Support::No(Unsupported::Representation {
                detail: "msolve needs at least one generator".to_string(),
            });
        }
        // The input format is line- and comma-delimited with no quoting, so a generator carrying
        // either delimiter would be silently split into two. Refused rather than written out and
        // hoped for.
        for generator in &instance.system {
            if generator.contains('\n') || generator.contains(',') {
                return Support::No(Unsupported::Representation {
                    detail: "msolve's input format separates generators by commas and newlines, \
                             so a generator may contain neither"
                        .to_string(),
                });
            }
        }
        for name in &instance.variables {
            if name.is_empty() || name.contains(',') || name.contains('\n') {
                return Support::No(Unsupported::Representation {
                    detail: format!("{:?} is not a usable msolve variable name", name),
                });
            }
        }
        // msolve catches this itself and exits 1, but an instance with a repeated name is malformed before msolve is involved, and
        // `Unsupported` is the better place to say so than a non-zero exit.
        for (i, name) in instance.variables.iter().enumerate() {
            if instance.variables[i + 1..].contains(name) {
                return Support::No(Unsupported::Representation {
                    detail: format!("{:?} appears twice in the variable order", name),
                });
            }
        }

        // The third failure mode, and the only one of the three that is the *caller's* mistake
        // rather than msolve's. 0.11.0 dropped a factor naming nothing in the declared list and
        // exited 0 with the basis of a different ideal; 0.12.0 exits 1 on it. Every identifier in
        // every generator is checked against the declared names here, before anything runs, so
        // the row is a typed refusal under either release.
        for generator in &instance.system {
            if let Some(unknown) = unknown_identifier(generator, &instance.variables) {
                return Support::No(Unsupported::Representation {
                    detail: format!(
                        "the generator {:?} names {:?}, which is not in the variable order {}; \
                         msolve would refuse the term, and 0.11.0 dropped that factor silently",
                        generator,
                        unknown,
                        instance.variables.join(", ")
                    ),
                });
            }
        }

        // The extension and boolean files are rewritten from the instance's text, and a
        // generator with no spelling there is refused here, before anything runs.
        if ring.needs_binary_fields() {
            if let Err(reason) = ring_input_file(instance, self.boolean_ring) {
                return Support::No(reason);
            }
        }

        Support::Yes
    }

    fn run(&mut self, instance: &Instance, task: Task, limits: &Limits) -> RunReport {
        // Cloned out of `self` before the closure exists, so that `paths` can still take
        // `&mut self` to number this run's scratch files.
        let known_version = self.version.clone();
        let boolean_ring = self.boolean_ring;
        let finish = |status: RunStatus,
                      measurement: Measurement,
                      command: Option<String>,
                      log: Option<PathBuf>| {
            let mut report = RunReport::new("msolve", instance, task, limits, status, measurement);
            if let Some(version) = &known_version {
                report = report.with_version(version.clone());
            }
            if let Some(command) = command {
                report = report.with_command_line(command);
            }
            if let Some(log) = log {
                report = report.with_log_path(log);
            }
            report
        };

        // Repeated inside `run` rather than assumed of the caller: a harness that forgot
        // `supports` must still get `Unsupported` and not a number.
        if let Support::No(reason) = self.supports(instance, task) {
            return finish(
                RunStatus::Unsupported(reason),
                Measurement::unmeasured(),
                None,
                None,
            );
        }
        if let Some(reason) = unverified_configuration(instance, limits, host_rand_is_park_miller())
        {
            return finish(
                RunStatus::Unsupported(reason),
                Measurement::unmeasured(),
                None,
                None,
            );
        }

        let (input_path, output_path, log_path) = self.paths();

        // `-v 1` is mandatory, not optional: at the default `-v 0` msolve prints nothing at all,
        // and the stage timings and the `COMPUTATIONAL DATA` cross-checks only exist above it.
        let mut invocation = Invocation::new(&self.binary, &self.work_dir, &log_path)
            .arg("-f")
            .arg(&input_path)
            .arg("-o")
            .arg(&output_path)
            .arg("-v")
            .arg("1")
            // `-t` defaults to 1 (`main.c:76-78`), so an unflagged msolve is serial. Setting it
            // from the declared limit is what makes the worker count a property of the comparison
            // rather than of each tool's defaults.
            .arg("-t")
            .arg(limits.workers.max(1).to_string());
        match task {
            // `-g 2` prints the full reduced basis **and stops** there, so it times the Gröbner
            // stage alone; `-g 0` goes on to the parametrization.
            Task::ReducedGrobnerBasis => invocation = invocation.arg("-g").arg("2"),
            // `-x 2` goes on from the grevlex basis to the lex one by FGLM and prints that.
            Task::LexBasis | Task::LexBasisByConversion => {
                invocation = invocation.arg("-x").arg("2")
            }
            _ => {}
        }
        // Tool caps are recorded in `Limits` as the flags that set them, so they are passed
        // through verbatim. A cap that changes the output format will fail the header assertions
        // and be reported as a failure, which is the safe direction.
        for cap in &limits.tool_caps {
            invocation = invocation.args(cap.split_whitespace());
        }

        let command = invocation.command_line();
        // The absent-tool path, settled before any scratch work and before the supervisor's clock:
        // an absent msolve is a row that was not attempted, and neither the wall budget nor a
        // failed write may stand between that fact and the report of it (#391). No log file is
        // named, because none was opened.
        if let Some(absent) = invocation.unavailable() {
            return finish(
                RunStatus::Failed(RunFailure::from(absent)),
                Measurement::unmeasured(),
                Some(command),
                None,
            );
        }

        // The two writes below are the harness's own, so a failure of either is a skipped row
        // rather than a failed solve: msolve was never started, and a full disk, an exhausted fd
        // table or an unwell `/tmp` says nothing about it (#610).
        if let Err(e) = std::fs::create_dir_all(&self.work_dir) {
            return finish(
                RunStatus::Failed(RunFailure::Harness {
                    detail: format!("{}: {}", self.work_dir.display(), e),
                }),
                Measurement::unmeasured(),
                None,
                None,
            );
        }
        let input = match ring_input_file(instance, self.boolean_ring) {
            Ok(input) => input,
            // `supports` passed above, so this is unreachable short of a racing mutation.
            Err(reason) => {
                return finish(
                    RunStatus::Unsupported(reason),
                    Measurement::unmeasured(),
                    None,
                    None,
                )
            }
        };
        if let Err(e) = std::fs::write(&input_path, input) {
            return finish(
                RunStatus::Failed(RunFailure::Harness {
                    detail: format!("{}: {}", input_path.display(), e),
                }),
                Measurement::unmeasured(),
                None,
                None,
            );
        }
        // msolve clears `-o` itself at `main.c:581-589`, but only once it has got far enough to
        // parse its arguments. Removing it here means a file from a crashed earlier run can never
        // be parsed as this run's answer.
        let _ = std::fs::remove_file(&output_path);

        let process = match Supervisor::new(limits.wall).run(&invocation) {
            Ok(process) => process,
            Err(e) => {
                // The absent-tool path. A sweep records the row as not attempted and continues;
                // nothing about Zeebra follows from it.
                return finish(
                    RunStatus::Failed(RunFailure::from(e)),
                    Measurement::unmeasured(),
                    Some(command),
                    Some(log_path),
                );
            }
        };

        let log = read_output(&log_path);
        let mut measurement = Measurement::of_process(&process);
        measurement.stages = parse_stages(&log);

        // Checked *before* the limit branch. 0.12.0 exits 1 on this line; 0.11.0 repeated it
        // until killed, and a run killed after msolve said thousands of times that the prime
        // exceeds its FGLM bound is a refusal, not a lower bound on how long msolve needs.
        // `supports` already rejects the characteristics that cause this, so reaching here means
        // either a caller bypassed it or msolve has a bound this adapter has not found yet —
        // which is exactly when the tool's own words are worth more than the adapter's inference.
        if log.contains(FGLM_PRIME_TOO_LARGE) {
            let quoted = log
                .lines()
                .find(|line| line.contains(FGLM_PRIME_TOO_LARGE))
                .unwrap_or(FGLM_PRIME_TOO_LARGE)
                .trim();
            return finish(
                RunStatus::Failed(RunFailure::Reported {
                    message: format!(
                        "msolve's sparse-FGLM refused the prime: {:?}. A rational \
                         parametrization needs a characteristic below {}; 0.11.0 retried here \
                         without bound.",
                        quoted, MAX_CHARACTERISTIC_ELIMINANT
                    ),
                }),
                measurement,
                Some(command),
                Some(log_path),
            );
        }

        if process.timed_out {
            // Not a failure and not a speed result: the wall time is the limit, so the status says
            // so and `is_timing_evidence` keeps it out of every ratio.
            return finish(
                RunStatus::StoppedByLimit(LimitStop::WallClock {
                    limit: limits.wall,
                    elapsed: measurement.wall,
                }),
                Measurement {
                    cpu: None,
                    cpu_basis: CpuBasis::Unavailable,
                    peak_rss_bytes: measurement.peak_rss_bytes,
                    rss_basis: measurement.rss_basis,
                    wall: limits.wall,
                    stages: measurement.stages,
                },
                Some(command),
                Some(log_path),
            );
        }
        if !process.succeeded() {
            return finish(
                RunStatus::Failed(failure_from_log(&log, process.exit_code)),
                measurement,
                Some(command),
                Some(log_path),
            );
        }

        let output = read_output(&output_path);
        let answer = match task {
            Task::ReducedGrobnerBasis if boolean_ring => {
                parse_boolean_basis(&output, instance, &log)
            }
            Task::ReducedGrobnerBasis => parse_basis(&output, instance, &log),
            Task::UnivariateEliminant => match parse_parametrization(&output) {
                Ok(parametrization) => eliminant_answer(parametrization, instance, &log),
                Err(failure) => Err(failure),
            },
            // `-x` answers a positive-dimensional ideal in the parametrization's words,
            // `[1, nvars, -1, []]:`, and everything else as a basis file.
            Task::LexBasis | Task::LexBasisByConversion => match parse_parametrization(&output) {
                Ok(Parametrization::PositiveDimensional) => Err(RunFailure::Reported {
                    message: "msolve reports infinitely many solutions ([1, nvars, -1, []]), so \
                              the ideal is not zero-dimensional and -x has no lex basis for it"
                        .to_string(),
                }),
                _ => parse_lex_basis(&output, instance, &log),
            },
            // `supports` refuses every other task, so arriving here is a harness bug.
            other => Err(RunFailure::Incomplete {
                detail: format!("this adapter has no msolve invocation for {}", other),
            }),
        };

        match answer {
            // `Complete`, never `Verified`: msolve answered and nothing independent has checked
            // it. Promotion is the harness's job against another implementation's `Invariants`,
            // and is deliberately out of an adapter's reach.
            Ok(answer) => finish(
                RunStatus::Complete(answer),
                measurement,
                Some(command),
                Some(log_path),
            ),
            Err(failure) => finish(
                RunStatus::Failed(failure),
                measurement,
                Some(command),
                Some(log_path),
            ),
        }
    }
}

#[cfg(test)]
pub(super) mod tests;
