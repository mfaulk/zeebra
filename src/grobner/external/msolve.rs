//! msolve as an [`ExternalSolver`].
//!
//! msolve is the reference external comparand: it is the only tool in the M25 set that both
//! reports its F4 stage timings under Zeebra's own stage names and offers the Gröbner stage and
//! the order-conversion stage as separately invocable modes. What it does **not** offer is a lex
//! basis or an enumeration of `GF(p)` points, and [`MsolveSolver::supports`] refuses those rather
//! than approximating them.
//!
//! Licence: msolve is GPL-2.0-or-later. It is driven here as a subprocess that reads a text file
//! and writes a text file, and no msolve source is reused. See
//! `docs/research/external-provenance-policy.md`.
//!
//! # Three silent failure modes, and what each one is routed to
//!
//! ## 1. msolve substitutes a problem it can solve
//!
//! At its default `-v 0`, msolve is silent: on a system whose staircase is not generic enough it
//! prints nothing, **exits 0**, and writes a perfectly well-formed parametrization — of a
//! *different ideal*. `-c` defaults to `2`, which lets msolve permute the variables and then
//! append a fresh variable carrying a random linear form (`msolve.c:511-546` for the permutation,
//! `main.c:110-119` for the flag). msolve's own source says so at `msolve.c:144-148`:
//!
//! ```text
//! /* Print all variables:
//!  * 1. may include new variable from added linear form,
//!  * 2. variables may have a different order than in the.
//!  *    input system
//!  * Both of the above points are due to genericity handling. */
//! ```
//!
//! So the output file's variable list is the only reliable signal, and it is the one
//! `parse_parametrization` checks: the list must equal the instance's variables **as an ordered
//! sequence**. Any permutation or addition means msolve answered a different question, and this
//! adapter reports [`RunFailure::SelfInconsistent`] carrying msolve's own words rather than
//! [`RunStatus::Complete`]. A silent success here would be the worst outcome available to the
//! milestone, so the check does not depend on `-v 1` having been passed — though it is, always.
//!
//! One correction to the provisioning record: that advisory line goes to **stderr**, not stdout.
//! `streams.h:24-26` defines `OUTSTREAM stdout`, `VERBSTREAM stderr` and `ERRSTREAM stderr`, and
//! every genericity message is written to `VERBSTREAM`; measured, `-v 1` puts **zero** bytes on
//! stdout. It makes no difference to this adapter, because
//! [`Supervisor`] merges both streams into one log, but it does matter
//! to anyone driving msolve by hand with `2>/dev/null`.
//!
//! ## 2. msolve's sparse-FGLM refuses a prime and then retries forever
//!
//! Worse than the first, and not recorded in the provisioning notes.
//! msolve's own guard is `1518500213`, hard-coded in `fglm_core.c:1385`; at or above it
//! sparse-FGLM returns `NULL` with `Prime <p> is too large.` on stderr.
//! [`MAX_CHARACTERISTIC_ELIMINANT`] is lower — the kernels' *documented-safe* modulus rather than
//! msolve's guard, see its own docs for the 2 968 684-wide window between the two. The genericity handler
//! reads that `NULL` as a non-generic staircase and retries with a new random linear form, without
//! bound — 25 353 retries and 1.37 million lines in eight seconds on katsura-5 over
//! `GF(2^31 - 1)`, never exiting. [`MsolveSolver::supports`] therefore refuses the eliminant task
//! above that prime as a **capability** gap, and [`ExternalSolver::run`] additionally recognises
//! msolve's own message so that a run killed at its wall limit is still reported as a refusal
//! rather than as a lower bound on msolve's speed. The `-g 2` basis path is unaffected.
//!
//! ## 3. msolve drops a factor it does not recognise
//!
//! The caller's mistake rather than msolve's, and the cheapest of the three to prevent.
//! `store_exponent` (`iofiles.c:26-73`) splits each term on `*` and matches every factor's name
//! against the declared list with a full `strcmp`. That exactness is a *good* property — it is
//! exactly why msolve is immune to the `x1`/`x10` prefix collision that a greedy tokenizer would
//! fall into, verified here by handing it 53 distinct degree-2 monomials over fourteen variables
//! and getting the same 53 back as a set. But the matching loop (`iofiles.c:57-62`) has no `else`,
//! so a factor matching nothing is **silently dropped**: `x*z-1` with only `x,y` declared is read
//! as `x-1`, exit 0, `#invalid equations 0`, and the basis is of a different ideal.
//!
//! [`MsolveSolver::supports`] therefore checks every identifier in every generator against the
//! declared variable order before anything runs. Note that cross-engine agreement cannot catch
//! this class of bug — every engine is handed the same bytes, so a mis-tokenized generator makes
//! all of them agree on the wrong ideal.
//!
//! # Why every header line is asserted
//!
//! `-g` output states the characteristic, the variable order, the monomial order and the basis
//! length it actually used (`iofiles.c:195-221`). Those are msolve reporting what it did, not an
//! echo of the request, so they are checked against the instance instead of trusted. A mismatch
//! is [`RunFailure::SelfInconsistent`]: msolve's own echo disagreeing with msolve's own input
//! file is not a disagreement about mathematics and nothing may be concluded from the run.
//!
//! Where msolve reports an invariant twice by two routes — basis size in the output file and in
//! the verbose `COMPUTATIONAL DATA` block, quotient dimension in the parametrization and in the
//! sparse-FGLM block — both are parsed and compared, which is what
//! [`RunFailure::SelfInconsistent`] is for. The `-v 1` `INPUT DATA` block's `#variables`,
//! `#equations` and `#invalid equations` are checked the same way; the last is the only place
//! msolve admits to having discarded a generator.

use std::{path::PathBuf, time::Duration};

use super::{
    contract::{
        order_is_unsupported_externally, Answer, ExternalSolver, Instance, Invariants, LimitStop,
        Limits, Measurement, RunFailure, RunReport, RunStatus, Support, Task, ToolVersion,
        Unsupported,
    },
    process::{read_output, CpuBasis, Invocation, Supervisor},
};
use crate::MonomialOrder;

/// msolve's prime-field ceiling: the characteristic must be **strictly below** `2^31`.
///
/// `get_characteristic` in `src/msolve/iofiles.c:556-570` of the 0.11.0 tarball reads the second
/// line of the input file and rejects it outright:
///
/// ```c
/// if(tmp_mod > 2147483647){
///   fprintf(ERRSTREAM, "Warning: characteristic must be 0 or < 2^31\n");
///   ...
///   exit(1);
/// ```
///
/// Measured as well as read: `p = 2147483647` is accepted and `p = 2147483659` exits 1 with that
/// line on stderr and a zero-byte output file. Note that msolve's message says `< 2^31` while the
/// comparison is `> 2^31 - 1`; both mean `p <= 2147483647`, so this bound is exclusive.
///
/// **Narrower than Zeebra's.** Zeebra's 31-bit fields are inside it; Goldilocks, BN254 and
/// BLS12-381 scalar fields are not, and an instance over one of those is
/// [`Unsupported::Characteristic`] — a capability gap, never a row in a speedup table.
pub const MAX_CHARACTERISTIC: u64 = 1 << 31;

/// 2^31 − 1, the one characteristic at which msolve's `-l 42` depends on the host's `rand()`.
const PARK_MILLER_MODULUS: u64 = 2_147_483_647;

/// Why msolve may not run `limits`' tool caps on `instance`, when the configuration has an answer
/// that was not verified on a host like this one (#1593).
///
/// `-l 42` draws its row multipliers as `rand() % p`. Where `rand()` is the Park–Miller generator
/// r′ = 16807·r mod 2^31 − 1 (macOS, BSD) and p is that same prime, every combination drawn from
/// a block is a multiple of the first, each block yields one pivot, and the output generates a
/// strictly smaller ideal. On glibc the pinned 0.11.0 build agrees with `-l 2`;
/// `docs/research/msolve-l42-mersenne31.md` §7 has the check.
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
/// msolve's sparse-FGLM refuses the prime outright, at `src/fglm/fglm_core.c:1384-1389` of the
/// 0.11.0 tarball — and again verbatim at `:1586` and `:1805`:
///
/// ```c
/// /* 1147878294 */
/// if(prime>=1518500213){
///   fprintf(ERRSTREAM, "Prime %u is too large.\n", prime);
///   fprintf(ERRSTREAM, "One needs to use updated linear algebra fglm functions\n");
///   return NULL;
/// }
/// ```
///
/// `1518500213` is `floor(sqrt(2^61)) + 1`-ish: the sparse-FGLM matrix-vector kernels accumulate
/// **eight** products of magnitude under `p^2` before folding, so they need `8p^2 < 2^64`
/// (`fglm/linalg-fglm.c:464-552` for the AVX2 kernel, with the carry fold at `:547-552`).
///
/// # Why the constant is *tighter* than msolve's own guard
///
/// `linalg-fglm.c:33-39` documents the safe modulus as **`1515531528`**, inherited from FLINT:
///
/// ```c
/// //  -> modulus <= DOT2_ACC8_MAX_MODULUS   (about 2**30.5, slightly less)
/// #define DOT2_ACC8_MAX_MODULUS UWORD(1515531528)
/// ```
///
/// Neither that constant nor its length companion is ever compared against anything in msolve's
/// tree — they are documentation. So the guard admits `p <= 1518500212` while the kernel's stated
/// precondition stops at `1515531528`, and primes in the **2 968 684-wide window** between them run
/// to completion with no accumulation guarantee. A result that may be silently wrong is worse for
/// this milestone than a row marked unsupported, so this bound is the documented-safe one and not
/// msolve's. Nothing is lost in practice: no Zeebra benchmark prime lies in the window.
///
/// # Why it is a capability bound and not a slow path
///
/// **msolve does not terminate above its own guard**, and this is provable from its source rather
/// than merely observed. The `NULL` is laundered into `success = 0` at `msolve/msolve.c:1740-1752`
/// — the *same* encoding used for a non-generic staircase — which becomes return code 1
/// ("not in generic position") at `msolve.c:2446`, which reaches the `goto restart` genericity
/// handler at `msolve.c:4513-4533`. That loop cannot exit, because
/// `add_linear_form_to_input_system` unconditionally `return 1` (`msolve.c:649`) and
/// `undo_variable_order_change` permanently returns 0 once a linear form exists
/// (`msolve.c:482-484`). Each round adds another linear form, so successive attempts get *slower*.
///
/// Measured: katsura-5 over `GF(2^31 - 1)` produced **25 353** retries and 1.37 million lines of
/// `Prime 2147483647 is too large.` in eight seconds, and never exited. `p = 1518500201` returns
/// the correct degree-2 eliminant; `p = 1518500213` loops. Without this constant every eliminant
/// row above the bound would burn its whole wall limit and be recorded as "msolve needed more than
/// the limit", which files a defect as slowness.
///
/// The `-g 2` basis path is **unaffected** and works at every `p < MAX_CHARACTERISTIC`, so the two
/// tasks genuinely have two different ceilings.
///
/// Note what this excludes: Zeebra's [`Mersenne31`](crate::fields::Mersenne31) and
/// [`Zp2147483647`](crate::fields::Zp2147483647) are both **above** this bound, so msolve is not
/// an eliminant comparand on Zeebra's most natural 31-bit field. An eliminant comparison needs a
/// prime below it — `1073741827`, the one the smoke corpus uses, is inside.
pub const MAX_CHARACTERISTIC_ELIMINANT: u64 = 1_515_531_529;

/// The stderr line msolve repeats when [`MAX_CHARACTERISTIC_ELIMINANT`] is exceeded.
///
/// Matched so that a run killed at its wall limit can still be reported as the refusal it is
/// rather than as a timing lower bound.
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
/// At characteristic two, msolve's sparse-FGLM genericity retry looped on Cyclic-5.
/// The Gröbner basis task uses `-g 2` and bypasses that path.
pub const MIN_CHARACTERISTIC_ELIMINANT: u64 = 3;

/// The monomial order `-g` computes in, and the only one msolve offers.
///
/// `main.c:104-109` documents `-g` as printing a reduced basis "for first prime characteristic
/// **w.r.t. grevlex ordering**", and `iofiles.c:210-220` prints that order back. msolve has no lex
/// mode at all: `-e` builds a two-block *elimination* order whose blocks are each degrevlex, which
/// is not lex either, and the parametrization from `-g 0` is a rational parametrization rather
/// than a basis. So an instance posed under lex or grlex is [`Unsupported::Order`].
pub const NATIVE_ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// The `#monomial order:` line `-g` prints for [`NATIVE_ORDER`], verbatim.
///
/// Asserted rather than skipped, because `-e` makes `iofiles.c:212-218` print "eliminating first
/// N variables, blocks: graded reverse lexicographical" instead — so this one line is what
/// separates a comparable basis from an incomparable one.
const GREVLEX_HEADER: &str = "graded reverse lexicographical";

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
        }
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
    stages
}

/// `-g` output as an answer, with every header line checked against the instance.
pub(super) fn parse_basis(
    output: &str,
    instance: &Instance,
    log: &str,
) -> Result<Answer, RunFailure> {
    let inconsistent = |detail: String| RunFailure::SelfInconsistent { detail };

    let characteristic = header(output, "field characteristic").ok_or({
        RunFailure::MissingMarker {
            marker: "#field characteristic".to_string(),
        }
    })?;
    if characteristic != instance.field.characteristic.to_string() {
        return Err(inconsistent(format!(
            "the input file declared characteristic {} and msolve's output reports {}",
            instance.field.characteristic, characteristic
        )));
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
    if order != GREVLEX_HEADER {
        return Err(inconsistent(format!(
            "msolve reports the monomial order as {:?}, not {:?}",
            order, GREVLEX_HEADER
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
    for (label, expected) in [
        ("#variables", instance.variables.len() as u64),
        ("#equations", instance.system.len() as u64),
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

    let basis = parse_list(output)?;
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
    if let Some(reported) = computational_datum(log, "size of basis") {
        if reported != basis.len() as u64 {
            return Err(inconsistent(format!(
                "msolve's verbose log reports a basis of size {} and its output file carries {}",
                reported,
                basis.len()
            )));
        }
    }

    let leading: Vec<String> = basis.iter().map(|e| leading_monomial(e)).collect();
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
            "characteristic must be 0 or < 2^31",
            "msolve refused the characteristic: it must be 0 or below 2^31",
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
            // `-g 2` under the instance's order, which must be the only order msolve has.
            Task::ReducedGrobnerBasis => {
                if instance.order != NATIVE_ORDER {
                    return Support::No(Unsupported::Order {
                        order: instance.order,
                    });
                }
            }
            // The default mode's rational parametrization. Its eliminant is a lex-flavoured
            // object that msolve computes from a grevlex basis, so the instance's declared order
            // is not a constraint here the way it is above.
            Task::UnivariateEliminant => {}

            // msolve has **no lex order**. `-g` is grevlex only (`main.c:104-109`); `-e` builds a
            // two-block elimination order whose blocks are each degrevlex, which is not lex; and
            // the parametrization is a rational parametrization rather than a basis. Refused
            // rather than approximated by the eliminant, because conflating the two is exactly
            // what #257's taxonomy exists to stop.
            Task::LexBasis | Task::LexBasisByConversion => {
                return Support::No(Unsupported::Task { task })
            }

            // Over a prime field msolve's answer is the parametrization; its solution path is for
            // rational input, where it isolates *real* roots ("When input coefficients are
            // rational numbers: real solutions to the input system", `main.c:96-97`). Enumerating
            // `GF(p)` points from the parametrization is root-finding the caller would have to do,
            // and attributing that work to msolve would be measuring the adapter.
            Task::OneFiniteFieldSolution | Task::AllFiniteFieldSolutions => {
                return Support::No(Unsupported::Task { task })
            }
        }

        // msolve's input format carries a single integer characteristic on line 2
        // (`iofiles.c:556-562`); there is no syntax for an extension field at all, so a tool that
        // "accepted" one would be working over the prime subfield and answering a different
        // question.
        if !instance.field.is_prime_field() {
            return Support::No(Unsupported::ExtensionField {
                characteristic: instance.field.characteristic,
                extension_degree: instance.field.extension_degree,
            });
        }
        // The basis path's bound, which applies to every task.
        if instance.field.characteristic >= MAX_CHARACTERISTIC {
            return Support::No(Unsupported::Characteristic {
                characteristic: instance.field.characteristic,
                supported_below: MAX_CHARACTERISTIC,
            });
        }
        // The eliminant path's much lower one. Checked here rather than discovered by running,
        // because what msolve does above it is loop forever — see
        // [`MAX_CHARACTERISTIC_ELIMINANT`].
        if task == Task::UnivariateEliminant
            && instance.field.characteristic >= MAX_CHARACTERISTIC_ELIMINANT
        {
            return Support::No(Unsupported::Characteristic {
                characteristic: instance.field.characteristic,
                supported_below: MAX_CHARACTERISTIC_ELIMINANT,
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
        if task == Task::UnivariateEliminant
            && instance.field.characteristic < MIN_CHARACTERISTIC_ELIMINANT
        {
            return Support::No(Unsupported::Representation {
                detail: format!(
                    "the msolve adapter declines eliminants at characteristic {}: \
                     sparse-FGLM genericity retries can loop indefinitely",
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
        // msolve catches this itself — `iofiles.c:1005` exits 1 with "Duplicate variable name" —
        // but an instance with a repeated name is malformed before msolve is involved, and
        // `Unsupported` is the better place to say so than a non-zero exit.
        for (i, name) in instance.variables.iter().enumerate() {
            if instance.variables[i + 1..].contains(name) {
                return Support::No(Unsupported::Representation {
                    detail: format!("{:?} appears twice in the variable order", name),
                });
            }
        }

        // The third silent failure mode, and the only one of the three that is the *caller's*
        // mistake rather than msolve's. `store_exponent` (`iofiles.c:26-73`) splits a term on `*`
        // and matches each factor's name with a full `strcmp` against the declared list — which is
        // exactly why msolve is immune to the `x1`/`x10` prefix collision. But the matching loop
        // has no else:
        //
        // ```c
        // for (k = 0; k < gens->nvars; ++k) {
        //     if (strcmp(gens->vnames[k], var) == 0) {
        //         ((gens->exps) + pos)[k] = strtol(ev, NULL, 10);
        //         break;
        //     }
        // }
        // ```
        //
        // A factor naming nothing in the list is **silently dropped**. Measured: `x*z-1` with only
        // `x,y` declared is read as `x-1`, exit 0, `#invalid equations 0`, and the basis is of a
        // different ideal with no signal anywhere. So every identifier in every generator is
        // checked against the declared names here, before anything runs.
        for generator in &instance.system {
            if let Some(unknown) = unknown_identifier(generator, &instance.variables) {
                return Support::No(Unsupported::Representation {
                    detail: format!(
                        "the generator {:?} names {:?}, which is not in the variable order {}; \
                         msolve would drop that factor silently",
                        generator,
                        unknown,
                        instance.variables.join(", ")
                    ),
                });
            }
        }

        Support::Yes
    }

    fn run(&mut self, instance: &Instance, task: Task, limits: &Limits) -> RunReport {
        // Cloned out of `self` before the closure exists, so that `paths` can still take
        // `&mut self` to number this run's scratch files.
        let known_version = self.version.clone();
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
        if task == Task::ReducedGrobnerBasis {
            // `-g 2` prints the full reduced basis **and stops** there, so it times the Gröbner
            // stage alone; `-g 0` goes on to the parametrization.
            invocation = invocation.arg("-g").arg("2");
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
        if let Err(e) = std::fs::write(&input_path, input_file(instance)) {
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

        // Checked *before* the limit branch. A run we killed after msolve told us thousands of
        // times that the prime exceeds its FGLM bound is a refusal, not a lower bound on how long
        // msolve needs, and reporting it as a wall-clock stop would file a defect as slowness.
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
                        "msolve's sparse-FGLM refused the prime and its genericity handler retried \
                         without bound: {:?}. msolve's own guard is 1518500213 \
                         (fglm_core.c:1385); this adapter stops at the documented-safe {} \
                         (linalg-fglm.c:38).",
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
            Task::ReducedGrobnerBasis => parse_basis(&output, instance, &log),
            Task::UnivariateEliminant => match parse_parametrization(&output) {
                Ok(parametrization) => eliminant_answer(parametrization, instance, &log),
                Err(failure) => Err(failure),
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
