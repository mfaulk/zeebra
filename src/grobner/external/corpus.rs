//! Frozen corpus digests bind a variable count, coefficient field and transformation to the
//! generated system text. The Cyclic generator uses the affine formulation.

use crate::{
    fields::{PrimeFieldElement64, Zp2, Zp32003},
    grobner::{
        benchmark_systems::{cyclic, katsura, planted},
        differential::{polynomial_to_string, GeneratedSystem, GeneratedTerm, SystemShape},
    },
    FiniteField, MonomialOrder, MultivariatePolynomial,
};

use super::{FieldSpec, Instance};
use rand::{prelude::StdRng, Rng, SeedableRng};

/// The corpus's reference characteristic.
///
/// `2^31 − 1`, chosen because **every engine in the comparison accepts it**: Singular and msolve
/// both stop below `2^31`. The separate wide planted family uses [`WIDE_64_CHARACTERISTIC`]
/// and records live oracle evidence explicitly.
pub const REFERENCE_CHARACTERISTIC: u64 = 2_147_483_647;

/// The corpus's **small-prime** reference characteristic: `GF(32003)`.
///
/// A second corpus identity, not a parameter — see [`PUBLISHED_CHARACTERISTICS`] for why the corpus
/// cannot publish at a characteristic it has not frozen a digest for. Every rung of a family whose
/// field varies therefore carries two frozen digests, and a row taken here is a row about a
/// different ideal from the same rung at [`REFERENCE_CHARACTERISTIC`].
///
/// Three reasons for this prime.
///
/// **It is the field the published record is written in.** Allan Steel's whole modular column —
/// Magma 2.11-8/2.11-1/2.10, Singular 2-0-5, Macaulay 2 — runs over `GF(32003)`, and his own note
/// says why: the comparands "handle small primes only up to 16 bits". msolve's distributed
/// `cyclic5-16.ms` is a 16-bit prime for the same reason.
///
/// **It makes the eliminant a two-engine task where it was one.** msolve's eliminant stops below
/// [`ceilings::MSOLVE_ELIMINANT`] = `1515531529` and the reference prime is **above** it, so at
/// `2^31 − 1` the eliminant has exactly one external engine — Singular — and nothing to triangulate
/// it. `32003` is five orders of magnitude below that bound and msolve joins.
/// `test_the_small_prime_adds_msolve_to_the_eliminant_task` is the assertion. Zeebra's own adapter
/// refused the task until #465, on a premise that was false; it now serves it, so this band is one a
/// Zeebra row can be ranked in rather than only one that corroborates an invariant.
///
/// **It measures a different arithmetic regime.** 15 bits is where a coefficient and its reduction
/// stay in registers, which is what Singular's "highly optimized Buchberger algorithm over small
/// finite fields" was tuned for, and Zeebra reaches it through
/// [`Zp32003`] — a 32-bit Montgomery field rather than the 64-bit one the
/// reference prime uses.
pub const SMALL_PRIME_CHARACTERISTIC: u64 = 32_003;

/// The corpus's **characteristic-two** reference characteristic: `GF(2)`.
///
/// A third corpus identity, for the same reason [`SMALL_PRIME_CHARACTERISTIC`] is a second one —
/// and published for **Cyclic only**, which is the one thing that makes it unlike the other two.
///
/// **It is the one field where Steel's Cyclic rows are Zeebra's ideal.** His `GF(32003)` Cyclic 7
/// and Cyclic 8 carry `(Hom)`, the homogenized system, which is a different ideal; the `GF(2)`
/// block carries no such mark, so `docs/research/classical-benchmarks.md` §4 reads it as the affine
/// formulation [`cyclic`] generates. It is also the
/// field Zeebra most recently gained end-to-end support for, and nothing external measured it.
///
/// **Why Cyclic only, and why that is a finding rather than a shortcut.** A characteristic the
/// corpus publishes at must have invariants that are *true* there, and characteristic two is the
/// first one where they are not simply the generic ones. Measured, four ways (§10 of
/// `classical-benchmarks.md`): `cyclic-6` falls from zero-dimensional with `D = 156` to **Krull
/// dimension 2**, and `cyclic-7`'s quotient dimension falls from the proved 924 to **728**. So
/// Backelin's squarefree criterion — which `test_a_cyclic_rung_is_zero_dimensional_exactly_where_n_is_squarefree`
/// asserts — is a statement about characteristic zero and does not survive the reduction. Katsura
/// and planted MQ are worse off still: Katsura's generators carry coefficient 2, and
/// `planted_point`'s `3 + 2i` collapses to all-ones mod 2, which destroys the distinctness the
/// planted family's oracle depends on. Those families are therefore **generated** at `GF(2)` and
/// not **published** there — the middle tier of [`PUBLISHED_CHARACTERISTICS`]' table, honest
/// instances whose identity is not frozen and from which no figure may be quoted.
///
/// **No row at this characteristic adjoins the field equations.** `x^2 − x` is available over
/// `GF(2)` and changes the ideal — it makes the quotient dimension count `GF(2)`-points rather than
/// points over the closure — and Steel's rows do not have them, so neither do these. A row that did
/// would be a different ideal and carries
/// [`Instance::transformation`](super::Instance::transformation), which is inside the digest.
pub const BINARY_CHARACTERISTIC: u64 = 2;

/// The characteristics with at least one published rung; publication is pinned per rung.
///
/// **A characteristic the corpus publishes at is part of its identity, not an argument to it**, and
/// that is the decision this constant records. Varying the characteristic does not produce another
/// measurement of one problem — it produces another problem, with another digest, which
/// [`RunReport::speedup_over`](super::RunReport::speedup_over) will refuse to compare against the
/// first. What makes a corpus row publishable at all is that its generated system is *pinned*:
/// `test_the_manifest_is_frozen` is the test that catches a generator drifting under the figures. A
/// row at a characteristic with no frozen digest would be a published figure whose identity nothing
/// pins, which is the exact hole the `digest` field exists to close.
///
/// So the corpus has three tiers rather than two, and [`CorpusEntry::digest_at`] is the boundary:
///
/// | tier | list | frozen digest | may a figure be published? |
/// |---|---|---|---|
/// | published | `PUBLISHED_CHARACTERISTICS` | yes, for that rung | **yes** |
/// | generated | [`GENERATED_CHARACTERISTICS`] | no for that rung | no — the instance is honest, its identity is not pinned |
/// | neither | — | n/a | `instance` returns `None` |
///
/// [`ALTERNATE_CHARACTERISTIC`] is the middle tier: `msolve.rs`'s eliminant tests need an instance
/// there, and those tests check msolve's *behaviour* rather than quote a timing, so the instance
/// must be correct but need not be frozen.
/// **Publication is per rung, not per characteristic**, and [`CorpusEntry::digest_at`] is the test:
/// a rung is published at a characteristic exactly when it has a frozen digest there.
/// [`BINARY_CHARACTERISTIC`] is what forced the distinction — it is published for the Cyclic family
/// and generated-only for the rest, because characteristic two is not a generic characteristic and
/// Katsura's and planted MQ's invariants do not survive it. `test_the_publication_matrix_is_frozen`
/// pins which rungs are published where, so a digest cannot be dropped and read as "not published".
/// [`WIDE_64_CHARACTERISTIC`] is published only for `mq-planted-wide`, whose field is fixed.
pub const PUBLISHED_CHARACTERISTICS: [u64; 4] = [
    BINARY_CHARACTERISTIC,
    SMALL_PRIME_CHARACTERISTIC,
    REFERENCE_CHARACTERISTIC,
    WIDE_64_CHARACTERISTIC,
];

/// A second prime the const-generic families are compiled over: `2^30 + 3`.
///
/// **Not a second corpus identity.** The manifest, every frozen digest and every published row
/// remain at [`REFERENCE_CHARACTERISTIC`].
///
/// This prime rather than an arbitrary one for two independent reasons. It is the characteristic
/// msolve's own distributed `input_files/kat6-31.ms` declares, so it is the field the Katsura
/// equivalence evidence was shipped over. And it is **below**
/// [`ceilings::MSOLVE_ELIMINANT`] where the reference prime is above
/// it, which is why `msolve.rs`'s eliminant tests ask the corpus for rungs here — those tests were
/// the live victims of this label-only `characteristic`, having been handed systems reduced mod
/// `2^31 − 1` and declared mod this prime.
pub const ALTERNATE_CHARACTERISTIC: u64 = 1_073_741_827;

/// KoalaBear, `2^31 - 2^24 + 1`: a 31-bit prime with two-adicity 24, below every comparand's
/// ceiling, so a system over it can be checked four ways.
pub const KOALABEAR_CHARACTERISTIC: u64 = 2_130_706_433;

/// `2^64 - 353`: a prime just below `2^64`, supported by Groebner.jl, groebner-rs and grobx.
/// A 64-bit field compiled by the Zeebra adapter for the public wide planted ladder.
pub const WIDE_64_CHARACTERISTIC: u64 = 18_446_744_073_709_551_263;

/// The primes the const-generic families have a compiled field for.
///
/// Katsura, Cyclic and planted MQ are const-generic in the field, so a prime known only at run
/// time cannot be turned into a type and the compiled instantiations **are** the available primes.
/// [`instance`] returns `None` outside this list rather than generating over the reference prime
/// and labelling the result with the prime that was asked for.
///
/// Random MQ is not listed here because it does not need to be: its generator reduces at run time
/// through [`CaseField`](crate::grobner::differential::CaseField), so every prime is available to
/// it.
pub const GENERATED_CHARACTERISTICS: [u64; 4] = [
    BINARY_CHARACTERISTIC,
    SMALL_PRIME_CHARACTERISTIC,
    ALTERNATE_CHARACTERISTIC,
    REFERENCE_CHARACTERISTIC,
];

/// Run `$body` with `$field` bound to the compiled field for `$characteristic`, or yield `None`.
///
/// The families are const-generic in the field, so a prime known only at run time cannot be turned
/// into a type: the match below is what picks the instantiation, and its arms are exactly
/// [`GENERATED_CHARACTERISTICS`] — `test_every_compiled_characteristic_builds_every_rung` pins the
/// two together.
///
/// **Why a dispatch and not a characteristic-independent renderer.** Coefficients could be rendered
/// from signed integers instead, which would make these families' text the same at every prime —
/// and would change every frozen digest in [`ladder`], retroactively making every published figure
/// a figure about a differently-identified problem. Generating over the declared field leaves the
/// reference-prime text byte-identical.
macro_rules! over_prime {
    ($characteristic:expr, |$field:ident| $body:block) => {
        match $characteristic {
            // Characteristic two. Every coefficient renders as 0 or 1, so Cyclic's `−1` closing
            // generator becomes `+1` and the rendered text is *not* a residue-renaming of the
            // reference prime's — it is a different, shorter system with a different digest, which
            // is the whole reason this is a corpus identity and not a parameter.
            BINARY_CHARACTERISTIC => {
                type $field = Zp2;
                Some($body)
            }
            // A 32-bit Montgomery field, so the small-prime rows measure the narrow regime they
            // exist for. The *rendered text* is the same either way — a residue is a residue — so
            // the representation is invisible to the digest and visible only in Zeebra's timing.
            SMALL_PRIME_CHARACTERISTIC => {
                type $field = Zp32003;
                Some($body)
            }
            ALTERNATE_CHARACTERISTIC => {
                type $field = PrimeFieldElement64<ALTERNATE_CHARACTERISTIC>;
                Some($body)
            }
            REFERENCE_CHARACTERISTIC => {
                type $field = PrimeFieldElement64<REFERENCE_CHARACTERISTIC>;
                Some($body)
            }
            _ => None,
        }
    };
}

/// How hard a rung is meant to be.
///
/// A judgement about the rung's role in the ladder, not a measurement. The point of recording it
/// is that a table whose every row is one difficulty says less than its row count suggests.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Rung {
    /// Finishes everywhere in well under a second. Exercises the path, not the engine.
    Easy,

    /// Seconds to a minute somewhere in the comparison. Where the engines separate.
    Intermediate,

    /// Expected to exhaust at least one engine's limits. The interesting end, and the one that
    /// needs `StoppedByLimit` to be a first-class outcome.
    Challenging,
}

impl Rung {
    /// The stable tag used in the manifest.
    pub fn tag(&self) -> &'static str {
        match self {
            Self::Easy => "easy",
            Self::Intermediate => "intermediate",
            Self::Challenging => "challenging",
        }
    }
}

/// One corpus instance: what it is, how hard, and what its identity is.
#[derive(Clone, Debug)]
pub struct CorpusEntry {
    /// The instance name. **Named by variable count**, never by the literature's family index.
    pub name: &'static str,

    /// The family, for grouping.
    pub family: &'static str,

    /// Where it sits on the ladder.
    pub rung: Rung,

    /// Whether the ideal is zero-dimensional.
    ///
    /// `false` is not a defect: `cyclic-4` is genuinely positive-dimensional, and a task that
    /// needs a finite quotient does not apply to it.
    pub zero_dimensional: bool,

    /// `dim_F(R/I)`, the quotient dimension — **the cheapest external-correctness check there is.**
    ///
    /// Machine-independent, library-independent and clock-independent, which is what makes it a
    /// stronger anchor than any timing: `docs/research/classical-benchmarks.md` §5 is the argument,
    /// and §6 recommended asserting it here. Three sources, all external to this crate:
    ///
    /// - **Katsura**: `2^(N-1)`, measured exact at eight consecutive rungs `N = 4 … 11` and
    ///   recorded as *measured* rather than cited — no primary source for the closed form was
    ///   located (`classical-benchmarks.md` §3.2, §9).
    /// - **Cyclic**: the classical solution counts. 70 at `n = 5` and 156 at `n = 6`
    ///   (Björck–Fröberg), **924 at `n = 7`** (Backelin–Fröberg, proved exactly), and **34940 at
    ///   `n = 10`** from Steel's page, which states it verbatim as the dimension of the quotient as
    ///   a vector space.
    /// - **Planted MQ**: `2^N` by construction, two roots per coordinate pair.
    ///
    /// `None` means **absent, not zero**: a positive-dimensional ideal has no finite quotient, and
    /// `Invariants::agree` compares only fields both sides carry, so an engine reporting no
    /// dimension and an engine reporting none agree without either claiming anything. It is also
    /// `None` for a rung no engine has ever completed, where the honest record is that nobody knows.
    pub quotient_dimension: Option<u64>,

    /// How this family's ideal equivalence was established. **The gate on publishing a timing.**
    pub equivalence: Equivalence,

    /// The frozen identity digest at each [published characteristic](PUBLISHED_CHARACTERISTICS),
    /// under grevlex, keyed by the characteristic the built instance **declares**.
    ///
    /// Pinned by `test_the_manifest_is_frozen`. A change here means the generated system changed,
    /// which means every figure taken against the old digest is a figure about a different
    /// problem — so the test failing is the point of the field.
    ///
    /// Two entries for a family whose field varies, and **one** for a family defined over a single
    /// field — a system whose constants are derived from its prime ignores the requested
    /// characteristic and has one identity whatever is asked (§5 of
    /// `docs/research/cross-library-corpus.md`). Keying on the declared rather than the requested
    /// characteristic is what makes that fall out instead of needing a special case.
    pub digests: &'static [(u64, &'static str)],
}

/// A rung's invariants at a characteristic where they are **not** the generic ones.
///
/// Carries a Krull dimension rather than a `zero_dimensional` flag because characteristic two does
/// not merely move rungs across that boundary — it moves them *along* it. `cyclic-8` is
/// positive-dimensional at every characteristic and its Krull dimension is 1 at `2^31 − 1` and
/// **3** at `GF(2)`, which a boolean cannot say.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Degeneracy {
    /// `dim R/I`, the dimension of the variety. `0` is zero-dimensional.
    pub krull_dimension: u64,

    /// `dim_F(R/I)`, present only when [`Self::krull_dimension`] is 0.
    pub quotient_dimension: Option<u64>,

    /// Which engines produced this, so the row says what stands behind it.
    pub corroborated_by: &'static str,
}

/// Where a rung's invariants at a published characteristic are not its generic ones.
///
/// **Sparse by nature, so a flat table rather than a `CorpusEntry` field.** Characteristic two and
/// the Cyclic family are the whole of it, and keeping the exceptions in one readable place leaves
/// the generic invariants as the thing a reader sees beside the rung.
///
/// Every value here is measured on this machine, not cited. `cyclic-4` and `cyclic-5` are absent
/// because they are *not* degenerate — Krull dimension 1 and `D = 70` at `GF(2)` exactly as at the
/// reference prime — which is itself worth knowing: the reduction is not uniformly destructive.
///
/// The pattern these record is that **Backelin's squarefree criterion is a characteristic-zero
/// statement.** It predicts `cyclic-6`, `cyclic-7` and `cyclic-10` zero-dimensional, and at `GF(2)`
/// the first and third are not. See `docs/research/classical-benchmarks.md` §10.
const DEGENERACIES: &[(&str, u64, Degeneracy)] = &[
    (
        "cyclic-6",
        BINARY_CHARACTERISTIC,
        Degeneracy {
            // Zero-dimensional with `D = 156` at every larger prime measured.
            krull_dimension: 2,
            quotient_dimension: None,
            corroborated_by: "Zeebra, msolve 0.11.0, Singular, Groebner.jl",
        },
    ),
    (
        "cyclic-7",
        BINARY_CHARACTERISTIC,
        Degeneracy {
            // Still zero-dimensional, but 728 rather than the 924 Backelin and Fröberg proved.
            krull_dimension: 0,
            quotient_dimension: Some(728),
            corroborated_by: "Zeebra, msolve 0.11.0, Singular, Groebner.jl",
        },
    ),
    (
        "cyclic-8",
        BINARY_CHARACTERISTIC,
        Degeneracy {
            // Positive-dimensional at both, and the dimension differs: 1 at `2^31 − 1`, 3 here.
            krull_dimension: 3,
            quotient_dimension: None,
            corroborated_by: "msolve 0.11.0, Groebner.jl",
        },
    ),
    (
        "cyclic-9",
        BINARY_CHARACTERISTIC,
        Degeneracy {
            krull_dimension: 2,
            quotient_dimension: None,
            corroborated_by: "msolve 0.11.0, Groebner.jl",
        },
    ),
    (
        "cyclic-10",
        BINARY_CHARACTERISTIC,
        Degeneracy {
            // **Steel's published value, checked.** His `GF(2)` note reads "The ideal has dimension
            // 4" — a Krull dimension, where the `GF(32003)` note's 34940 is a vector-space one —
            // and this is 4. The only externally published number on that page about an ideal
            // Zeebra generates, and it agrees. At `2^31 − 1` the same rung is zero-dimensional with
            // `D = 34940`, so the degeneracy is total: a finite point count becomes a fourfold.
            krull_dimension: 4,
            quotient_dimension: None,
            // Two engines computed the basis independently and agree on 2271 elements; three
            // independent dimension computations over it agree on 4.
            corroborated_by: "msolve 0.11.0 and Groebner.jl (2271 elements each); \
                              Groebner.jl dimension, Singular dim, independent-set rule",
        },
    ),
];

/// The recorded degeneracy for `name` at `characteristic`, if its invariants differ there.
pub fn degeneracy(name: &str, characteristic: u64) -> Option<Degeneracy> {
    DEGENERACIES
        .iter()
        .find(|(rung, field, _)| *rung == name && *field == characteristic)
        .map(|(_, _, degeneracy)| *degeneracy)
}

impl CorpusEntry {
    /// Whether the ideal is zero-dimensional **at `characteristic`**.
    ///
    /// [`Self::zero_dimensional`] is the generic answer; this is the one a row may be published
    /// against. They differ at [`BINARY_CHARACTERISTIC`] for two Cyclic rungs.
    pub fn zero_dimensional_at(&self, characteristic: u64) -> bool {
        match degeneracy(self.name, characteristic) {
            Some(degeneracy) => degeneracy.krull_dimension == 0,
            None => self.zero_dimensional,
        }
    }

    /// `dim_F(R/I)` **at `characteristic`**, `None` where there is no finite quotient or nobody
    /// knows.
    pub fn quotient_dimension_at(&self, characteristic: u64) -> Option<u64> {
        match degeneracy(self.name, characteristic) {
            Some(degeneracy) => degeneracy.quotient_dimension,
            None => self.quotient_dimension,
        }
    }

    /// The frozen digest for the instance this rung builds at `characteristic`.
    ///
    /// `characteristic` is the one the built instance **declares**, which for a single-field family
    /// is that family's own prime and not the one that was asked for.
    ///
    /// # Errors
    /// `None` where the corpus does not publish the rung at that field — which is the gate on
    /// quoting a figure there, not an accident.
    pub fn digest_at(&self, characteristic: u64) -> Option<&'static str> {
        self.digests
            .iter()
            .find(|(field, _)| *field == characteristic)
            .map(|(_, digest)| *digest)
    }
}

/// Build one corpus instance by name, at `characteristic`, under `order`.
///
/// # Errors
/// `None` for a name not in [`ladder`], for a name whose variable count has no compiled
/// instantiation, or — for the variable-field const-generic families — for a characteristic outside
/// [`GENERATED_CHARACTERISTICS`]. `mq-planted-wide-*` always builds at [`WIDE_64_CHARACTERISTIC`],
/// independently of the requested characteristic; [`CorpusEntry::digest_at`] gates publication.
/// The families are const-generic in both the size and the field, so
/// the available sizes are exactly those listed here — adding a rung means adding a match arm,
/// which is deliberate: a size nobody wrote down is a size nobody checked the equivalence of.
pub fn instance(name: &str, characteristic: u64, order: MonomialOrder) -> Option<Instance> {
    match name {
        "katsura-4" => katsura_instance::<4>(characteristic, order),
        "katsura-5" => katsura_instance::<5>(characteristic, order),
        "katsura-6" => katsura_instance::<6>(characteristic, order),
        "katsura-7" => katsura_instance::<7>(characteristic, order),
        "katsura-8" => katsura_instance::<8>(characteristic, order),
        "katsura-9" => katsura_instance::<9>(characteristic, order),
        "katsura-10" => katsura_instance::<10>(characteristic, order),
        "katsura-11" => katsura_instance::<11>(characteristic, order),
        "cyclic-4" => cyclic_instance::<4>(characteristic, order),
        "cyclic-5" => cyclic_instance::<5>(characteristic, order),
        "cyclic-6" => cyclic_instance::<6>(characteristic, order),
        "cyclic-7" => cyclic_instance::<7>(characteristic, order),
        "cyclic-8" => cyclic_instance::<8>(characteristic, order),
        "cyclic-9" => cyclic_instance::<9>(characteristic, order),
        "cyclic-10" => cyclic_instance::<10>(characteristic, order),
        // Seeds are part of the name, so a rung is reproducible from the name alone.
        "mq-random-6" => Some(random_mq_instance(6, 6, characteristic, order)),
        "mq-random-10" => Some(random_mq_instance(10, 10, characteristic, order)),
        "mq-random-14" => Some(random_mq_instance(14, 14, characteristic, order)),
        "mq-planted-6" => planted_mq_instance::<6>(characteristic, order),
        "mq-planted-10" => planted_mq_instance::<10>(characteristic, order),
        "mq-planted-14" => planted_mq_instance::<14>(characteristic, order),
        "mq-planted-wide-6" => Some(wide_planted_mq_instance::<6>(order)),
        "mq-planted-wide-10" => Some(wide_planted_mq_instance::<10>(order)),
        "mq-planted-wide-14" => Some(wide_planted_mq_instance::<14>(order)),
        _ => None,
    }
}

/// The Katsura instance in `N` variables — the literature's Katsura-`(N-1)`.
///
/// # Errors
/// `None` for a characteristic outside [`GENERATED_CHARACTERISTICS`]. The system is generated over
/// the declared field, so a prime with no compiled instantiation has no instance rather than a
/// mislabeled one.
pub fn katsura_instance<const N: usize>(
    characteristic: u64,
    order: MonomialOrder,
) -> Option<Instance> {
    over_prime!(characteristic, |F| {
        text_instance(
            format!("katsura-{}", N),
            "katsura",
            &katsura::<N, F>(),
            characteristic,
            order,
        )
    })
}

/// The affine cyclic-`N` roots instance in `N` variables.
///
/// # Errors
/// As [`katsura_instance`].
pub fn cyclic_instance<const N: usize>(
    characteristic: u64,
    order: MonomialOrder,
) -> Option<Instance> {
    over_prime!(characteristic, |F| {
        text_instance(
            format!("cyclic-{}", N),
            "cyclic",
            &cyclic::<N, F>(),
            characteristic,
            order,
        )
    })
}

/// Render a system to the text form every engine parses, and wrap it as an [`Instance`].
///
/// Variables are `x1 … xN`, which is what msolve's and Singular's own files use, and the order they
/// are declared in **is** the monomial order's variable order. `characteristic` must be `F`'s, which
/// is why every caller goes through [`over_prime`] rather than passing the two independently.
fn text_instance<const N: usize, F: FiniteField>(
    name: String,
    family: &str,
    system: &[MultivariatePolynomial<N, F>],
    characteristic: u64,
    order: MonomialOrder,
) -> Instance {
    let names: Vec<String> = (1..=N).map(|i| format!("x{}", i)).collect();
    let refs: Vec<&str> = names.iter().map(String::as_str).collect();
    let generators: Vec<String> = system
        .iter()
        .map(|polynomial| polynomial_to_string(polynomial, &refs, order))
        .collect();
    Instance::new(
        name,
        family,
        FieldSpec::prime(characteristic),
        names,
        generators,
        order,
    )
}

/// How a family's ideal equivalence was established.
///
/// **The gate on publishing a timing.** A family with no evidence here may appear in the corpus —
/// several must, since the gap is itself a result — but no cross-library figure may be quoted for
/// it. Recorded per family rather than per rung because the evidence is about the *construction*,
/// which every rung of a family shares.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Equivalence {
    /// Agrees with a comparand's own distributed input file, generator for generator.
    ///
    /// The strongest form, because it compares against bytes somebody else shipped rather than
    /// against this crate's reading of a paper. Katsura and Cyclic, against msolve 0.11.0's
    /// `input_files/`.
    ComparandFile {
        tool: &'static str,
        file: &'static str,
    },

    /// A **known solution** must satisfy the system as handed to every engine.
    ///
    /// Stronger than it sounds for cross-library purposes, and in one respect stronger than a
    /// digest: an engine whose parser read the text differently will not vanish at the point, and
    /// that is detectable without the engine computing anything. Planted MQ.
    KnownSolution,

    /// Checked against a named live external engine, which needs an installation.
    ///
    /// For a family with neither a distributed file nor a known solution. The weakest of the three
    /// that still licenses a timing.
    LiveOracle { tool: &'static str },

    /// Exactly **one** external engine can represent the field, so nothing corroborates it.
    ///
    /// **The limit is corroboration, not representability**, and the distinction decides what to
    /// do about it: representability needs a *new* tool, corroboration needs a *second* tool at
    /// the same field. Agreement here is two-way, Zeebra against the one engine, and cannot be
    /// triangulated — so a disagreement says one of the two is wrong without saying which, where a
    /// three-way disagreement usually names the odd one out.
    ///
    /// A timing **is** publishable: the ratio is taken on one machine at one task under one limit,
    /// and the invariants can still be checked between the two engines. What is unavailable is
    /// independent confirmation that both are not wrong the same way. [`Self::is_corroborated`]
    /// is the check a renderer should mark the row on.
    SoleComparand {
        tool: &'static str,
        reason: &'static str,
    },

    /// No external engine can represent the field, so no cross-library check is possible at all.
    ///
    /// **Not a gap in the work**, and now a narrower claim than it was: it applies to Zeebra's
    /// 254/255-bit fields, where no surveyed engine reaches. No timing is publishable.
    NoComparand { reason: &'static str },
}

impl Equivalence {
    /// Whether a cross-library timing may be published for a family with this evidence.
    ///
    /// True for [`Self::SoleComparand`]: one engine at one field on one machine still gives a
    /// valid ratio and a checkable invariant. What it does not give is corroboration, which is
    /// [`Self::is_corroborated`]'s question and a separate one.
    pub fn licenses_timing(&self) -> bool {
        !matches!(self, Self::NoComparand { .. })
    }

    /// Whether a **third** opinion exists, so that a disagreement could name the odd one out.
    ///
    /// False for [`Self::SoleComparand`] and [`Self::NoComparand`]. A row that licenses a timing
    /// but is not corroborated is publishable **with the fact stated** — this is the method a
    /// renderer marks it on.
    pub fn is_corroborated(&self) -> bool {
        matches!(
            self,
            Self::ComparandFile { .. } | Self::KnownSolution | Self::LiveOracle { .. }
        )
    }

    /// The stable tag used in the manifest.
    pub fn tag(&self) -> &'static str {
        match self {
            Self::ComparandFile { .. } => "comparand-file",
            Self::KnownSolution => "known-solution",
            Self::LiveOracle { .. } => "live-oracle",
            Self::SoleComparand { .. } => "sole-comparand",
            Self::NoComparand { .. } => "no-comparand",
        }
    }
}

/// The highest characteristic each surveyed engine accepts, each from the engine's own gate.
///
/// Named constants rather than prose because the **capability boundary is a general fact** and
/// every per-family statement about it should be a consequence of these four numbers rather than
/// an independent claim. [`corroboration`] is that consequence.
pub mod ceilings {
    /// msolve's prime-field bound for a basis, `iofiles.c:564`.
    pub use crate::grobner::external::msolve::MAX_CHARACTERISTIC as MSOLVE;

    /// msolve's **much lower** bound on the univariate eliminant, `linalg-fglm.c:38`. Above it the
    /// sparse-FGLM failure is laundered into a retry loop with no exit.
    pub use crate::grobner::external::msolve::MAX_CHARACTERISTIC_ELIMINANT as MSOLVE_ELIMINANT;

    /// Singular's prime-field bound, which is also its `fglm` bound.
    pub use crate::grobner::differential::MAX_CHARACTERISTIC as SINGULAR;

    /// Sagebrush's own gate at `lib.rs:1552`. Its **basis** bound.
    pub use crate::grobner::external::sagebrush::MAX_CHARACTERISTIC as SAGEBRUSH;

    /// Sagebrush's **FGLM** bound, `fglm.rs:329` — an eighth of its basis bound.
    ///
    /// Not moot, as an earlier comment here said: the driver does expose the `fglm` route, and the
    /// board holds fourteen completed Sagebrush conversion rows. Declaring only the basis bound
    /// would let a sweep run a worker to its wall limit above `2^31` and record a limit stop where
    /// the truth is a capability gap — and worse, past the cap `fglm.rs` returns the *same*
    /// `Ok(None)` it returns for an ideal that is not zero-dimensional.
    pub use crate::grobner::external::sagebrush::FGLM_MAX_CHARACTERISTIC as SAGEBRUSH_FGLM;

    /// Groebner.jl accepts `< typemax(UInt64)`, measured computing correctly at `2^31 - 1`,
    /// `2^32 - 5`, Goldilocks, `2^64 - 353` and `2^64 - 59`, with **no** task-specific ceiling.
    pub use crate::grobner::external::groebner_jl::MAX_CHARACTERISTIC as GROEBNER_JL;
}

/// How many **external** engines can check a result at `characteristic`.
///
/// The capability boundary, as a function rather than a table in a document. Derived entirely from
/// [`ceilings`], so a corrected ceiling corrects every statement that depends on it.
///
/// A field such as `2^64 - 353`, which only Groebner.jl reaches, therefore has one engine and no
/// corroborator — while the band below `2^62` has two and the band below `2^31` has four.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Corroboration {
    /// Four engines. Only the basis task below `2^31` reaches this.
    FourWay,

    /// Three engines.
    ThreeWay,

    /// Two engines, **neither checkable against a third**.
    TwoWay,

    /// One engine. A timing is publishable; nothing corroborates it.
    SoleEngine,

    /// No surveyed engine performs this task at this field.
    None,
}

impl Corroboration {
    /// The band for a count of engines.
    pub fn from_engines(engines: usize) -> Self {
        match engines {
            0 => Self::None,
            1 => Self::SoleEngine,
            2 => Self::TwoWay,
            3 => Self::ThreeWay,
            _ => Self::FourWay,
        }
    }

    /// How many external engines perform the task at the field.
    pub fn engines(&self) -> usize {
        match self {
            Self::FourWay => 4,
            Self::ThreeWay => 3,
            Self::TwoWay => 2,
            Self::SoleEngine => 1,
            Self::None => 0,
        }
    }

    /// Whether a third opinion exists, so a disagreement could name the odd engine out.
    ///
    /// Two engines plus Zeebra is three implementations, but **two of them are the comparison**:
    /// a Zeebra-against-Groebner.jl disagreement at `2^40` can be adjudicated by Sagebrush, where
    /// at `2^63` it cannot be adjudicated at all.
    pub fn can_triangulate(&self) -> bool {
        self.engines() >= 2
    }
}

/// The highest characteristic at which `engine` performs `task`, or `None` if it has no route.
///
/// **Ceilings are task-specific, and the differences are large.** msolve's eliminant bound is
/// below a tenth of its basis bound and Sagebrush's FGLM bound is an eighth of its basis bound.
/// Declaring only a basis bound is what lets a sweep run a worker into its wall limit and record a
/// limit stop where the truth is a capability gap.
///
/// **An absent arm means an absent task, not an unlimited one.** Three of the four engines have no
/// route for some task at any field, each refused by name in the engine's own `supports`:
/// msolve has no lex order, Groebner.jl 0.10.11 has no FGLM, and neither Sagebrush nor Groebner.jl
/// has an eliminant. Every arm here was checked against the adapter that implements it; the three
/// that were wrong are recorded in `test_the_conversion_comparands_are_singular_and_sagebrush`.
fn ceiling_for(engine: &str, task: super::Task) -> Option<u64> {
    use super::Task::*;
    match (engine, task) {
        // Basis routes: each engine's own prime-field bound.
        ("msolve", ReducedGrobnerBasis | LexBasis) => Some(ceilings::MSOLVE),
        ("singular", ReducedGrobnerBasis | LexBasis) => Some(ceilings::SINGULAR),
        ("sagebrush", ReducedGrobnerBasis | LexBasis) => Some(ceilings::SAGEBRUSH),
        ("groebner.jl", ReducedGrobnerBasis | LexBasis) => Some(ceilings::GROEBNER_JL),

        // Conversion. **msolve is absent, not merely limited**: it has no lex order at all — `-g`
        // is grevlex only, `-e` is a two-block degrevlex elimination order, and the parametrization
        // is not a basis — so `msolve.rs` refuses the task by name before looking at the field.
        // Sagebrush *does* convert, through `fglm.rs`, and pays a cap an eighth of its basis bound.
        ("singular", LexBasisByConversion) => Some(ceilings::SINGULAR),
        ("sagebrush", LexBasisByConversion) => Some(ceilings::SAGEBRUSH_FGLM),

        // Eliminant: msolve's own far-lower bound, and Singular. **Neither Sagebrush nor
        // Groebner.jl has the task** — `names(Groebner)` at 0.10.11 contains no eliminant and
        // Sagebrush's driver has no entry point, so both refuse it by name. This is the task where
        // the small-prime characteristic earns its place: the reference prime is above msolve's
        // bound, so at `2^31 − 1` the eliminant has **one** engine.
        ("msolve", UnivariateEliminant) => Some(ceilings::MSOLVE_ELIMINANT),
        ("singular", UnivariateEliminant) => Some(ceilings::SINGULAR),

        // Nothing offers the solution tasks or the witness task at any field.
        _ => None,
    }
}

/// The original four-engine survey used by [`corroboration`].
///
/// This historical capability table excludes newer adapters such as groebner-rs and grobx;
/// its `SoleEngine` result is not a claim that those adapters cannot represent the field.
pub const ENGINES: [&str; 4] = ["msolve", "singular", "sagebrush", "groebner.jl"];

/// Minimum characteristic supported by the engine's adapter for this task.
fn floor_for(engine: &str, task: super::Task) -> u64 {
    use super::Task::*;
    match (engine, task) {
        ("msolve", UnivariateEliminant) => {
            crate::grobner::external::msolve::MIN_CHARACTERISTIC_ELIMINANT
        }
        _ => 2,
    }
}

/// Counts the external adapters that support this task at the given prime characteristic.
pub fn corroboration_for(task: super::Task, characteristic: u64) -> Corroboration {
    let engines = ENGINES
        .iter()
        .filter(|engine| {
            ceiling_for(engine, task).is_some_and(|ceiling| characteristic < ceiling)
                && characteristic >= floor_for(engine, task)
        })
        .count();
    Corroboration::from_engines(engines)
}

/// The corroboration available at `characteristic` for a **basis**, the task every engine offers.
///
/// Shorthand for [`corroboration_for`] at [`Task::ReducedGrobnerBasis`](super::Task). Use the
/// task-aware form for anything else: a basis band over-states what is available for conversion.
pub fn corroboration(characteristic: u64) -> Corroboration {
    corroboration_for(super::Task::ReducedGrobnerBasis, characteristic)
}

/// The seeded point the planted family plants.
///
/// Derived from the instance's variable count by a fixed rule rather than drawn from an RNG, so
/// the corpus needs no seed to reproduce it and the digest is stable without one. Values are small
/// and non-zero, and distinct per coordinate so a system that confused two variables does not
/// accidentally still vanish.
fn planted_point<const N: usize, F: FiniteField>() -> [F; N] {
    let mut point = [F::zero(); N];
    for (i, slot) in point.iter_mut().enumerate() {
        *slot = F::new(3 + 2 * i as u64);
    }
    point
}

/// A seeded random multivariate-quadratic instance in `n` variables.
///
/// `GeneratedSystem` is the differential harness's generator: entirely determined by the seed, the
/// shape and the field, and it **round-trips through text**, which is what makes it usable as a
/// cross-library instance at all. `max_degree: 2` is what makes it MQ.
pub fn random_mq_instance(
    n: usize,
    seed: u64,
    characteristic: u64,
    order: MonomialOrder,
) -> Instance {
    let shape = SystemShape {
        variables: n,
        max_degree: 2,
        // Dense enough that the quadratic part matters, bounded so the text stays readable and the
        // generated system does not become an accidental linear system after cancellation.
        max_terms: 4 * n,
    };
    let generated = GeneratedSystem::generate(
        seed,
        shape,
        crate::grobner::differential::CaseField::prime(characteristic),
    );
    Instance::new(
        format!("mq-random-{}", n),
        "mq-random",
        FieldSpec::prime(characteristic),
        generated.variables.clone(),
        generated.render(),
        order,
    )
    .transformed(format!(
        "seeded generation: seed {}, max_degree 2, max_terms {}",
        seed, shape.max_terms
    ))
}

/// The point [`dense_mq_instance`] plants for `seed`: `n` residues drawn uniformly from `[0, p)`.
pub fn dense_mq_point(n: usize, seed: u64, characteristic: u64) -> Vec<u64> {
    let mut rng = StdRng::seed_from_u64(seed);
    (0..n).map(|_| rng.gen_range(0..characteristic)).collect()
}

/// #945's dense MQ family: `2n` quadratics in `n` variables over GF(`characteristic`), each with a
/// uniform nonzero coefficient on every `x_i` and `x_i x_j` (`i <= j`).
///
/// Planted, the constant makes each generator vanish at [`dense_mq_point`]; unplanted, the
/// constant is drawn like any other coefficient, so the system is almost surely inconsistent. The
/// draws follow the point's, in a fixed order that does not depend on the variant, so the two
/// variants of a seed differ only in their constants. This is denser than [`random_mq_instance`],
/// which draws at most `4n` terms per generator. [`dense_mq_shaped`] varies `m` and the density.
///
/// # Panics
/// If `characteristic` is 2: GF(2) has one nonzero coefficient, so every full-density generator
/// is one polynomial. [`dense_mq_shaped`] below full density takes GF(2).
pub fn dense_mq_instance(
    n: usize,
    seed: u64,
    characteristic: u64,
    order: MonomialOrder,
    planted: bool,
) -> Instance {
    dense_mq_shaped(n, 2 * n, 1000, seed, characteristic, order, planted)
}

/// [`dense_mq_instance`] with `m` generators, each nonconstant monomial kept with probability
/// `density_per_mille / 1000` (#1030's overdetermined cohort).
///
/// Generators are drawn in order, so rows that differ only in `m` share their first generators. At
/// full density no keep draw is made, which is what makes `m = 2n` at 1000 exactly #945's row. A
/// thinned generator that keeps no quadratic term keeps its first one, so every row stays
/// quadratic. The planted constant is computed over the kept terms.
///
/// # Panics
/// If `density_per_mille` is 0 or above 1000, or if `characteristic` is 2 at full density.
pub fn dense_mq_shaped(
    n: usize,
    m: usize,
    density_per_mille: u32,
    seed: u64,
    characteristic: u64,
    order: MonomialOrder,
    planted: bool,
) -> Instance {
    assert!((1..=1000).contains(&density_per_mille));
    assert!(characteristic >= 2);
    assert!(
        characteristic > 2 || density_per_mille < 1000,
        "GF(2) has one nonzero coefficient: a full density row repeats one polynomial"
    );
    let p = characteristic as u128;
    let mut rng = StdRng::seed_from_u64(seed);
    let point: Vec<u128> = (0..n)
        .map(|_| rng.gen_range(0..characteristic) as u128)
        .collect();
    let mut monomials: Vec<Vec<u32>> = Vec::new();
    for i in 0..n {
        for j in i..n {
            let mut exponents = vec![0; n];
            exponents[i] += 1;
            exponents[j] += 1;
            monomials.push(exponents);
        }
    }
    let quadratics = monomials.len();
    for i in 0..n {
        let mut exponents = vec![0; n];
        exponents[i] = 1;
        monomials.push(exponents);
    }
    let value = |exponents: &[u32]| {
        exponents
            .iter()
            .zip(&point)
            .fold(1u128, |acc, (&e, &x)| (0..e).fold(acc, |a, _| a * x % p))
    };
    let polynomials = (0..m)
        .map(|_| {
            let mut drawn: Vec<(usize, u64)> = Vec::with_capacity(monomials.len());
            for index in 0..monomials.len() {
                let kept = density_per_mille == 1000 || rng.gen_range(0..1000) < density_per_mille;
                let coefficient = rng.gen_range(1..characteristic);
                if kept {
                    drawn.push((index, coefficient));
                }
            }
            if !drawn.iter().any(|&(index, _)| index < quadratics) {
                drawn.insert(0, (0, rng.gen_range(1..characteristic)));
            }
            let mut sum = 0u128;
            let mut terms: Vec<GeneratedTerm> = drawn
                .into_iter()
                .map(|(index, coefficient)| {
                    let exponents = &monomials[index];
                    sum = (sum + coefficient as u128 * value(exponents)) % p;
                    GeneratedTerm {
                        exponents: exponents.clone(),
                        coefficient,
                    }
                })
                .collect();
            let constant = if planted {
                ((p - sum) % p) as u64
            } else {
                rng.gen_range(1..characteristic)
            };
            if constant != 0 {
                terms.push(GeneratedTerm {
                    exponents: vec![0; n],
                    coefficient: constant,
                });
            }
            terms
        })
        .collect();
    let system = GeneratedSystem {
        seed,
        field: crate::grobner::differential::CaseField::prime(characteristic),
        variables: (1..=n).map(|i| format!("x{i}")).collect(),
        polynomials,
    };
    let family = if planted {
        "mq-dense"
    } else {
        "mq-dense-unplanted"
    };
    let variant = if planted {
        "constant planted at dense_mq_point"
    } else {
        "unplanted"
    };
    let (name, shape) = if m == 2 * n && density_per_mille == 1000 {
        (
            format!("{family}-{n}"),
            "m = 2n, every monomial of degree <= 2".to_string(),
        )
    } else if density_per_mille == 1000 {
        (
            format!("{family}-{n}-m{m}"),
            format!("m = {m}, every monomial of degree <= 2"),
        )
    } else {
        (
            format!("{family}-{n}-m{m}-d{density_per_mille}"),
            format!("m = {m}, each monomial of degree 1 or 2 kept at {density_per_mille}/1000"),
        )
    };
    Instance::new(
        name,
        family,
        FieldSpec::prime(characteristic),
        system.variables.clone(),
        system.render(),
        order,
    )
    .transformed(format!(
        "seeded dense generation (#945): seed {seed}, {shape}, {variant}"
    ))
}

/// A planted multivariate-quadratic instance in `N` variables, with a known solution.
///
/// Zero-dimensional by construction and the planted point is among the solutions, so **every
/// engine must find it** — an oracle no digest provides. See
/// [`planted`] on why the equations are nonlinear: a
/// system of `x_i - a_i` is already a Gröbner basis under every order and measures nothing.
/// # Errors
/// As [`katsura_instance`].
pub fn planted_mq_instance<const N: usize>(
    characteristic: u64,
    order: MonomialOrder,
) -> Option<Instance> {
    over_prime!(characteristic, |F| {
        let point = planted_point::<N, F>();
        text_instance(
            format!("mq-planted-{}", N),
            "mq-planted",
            &planted::<N, F>(&point),
            characteristic,
            order,
        )
        .transformed("planted at (3, 5, 7, ...), one value per variable".to_string())
    })
}

// This family fixes its field in the name; the requested characteristic never relabels it.
fn wide_planted_mq_instance<const N: usize>(order: MonomialOrder) -> Instance {
    type F = PrimeFieldElement64<WIDE_64_CHARACTERISTIC>;
    let point = planted_point::<N, F>();
    text_instance(
        format!("mq-planted-wide-{N}"),
        "mq-planted-wide",
        &planted::<N, F>(&point),
        WIDE_64_CHARACTERISTIC,
        order,
    )
    .transformed("planted at (3, 5, 7, ...), one value per variable".to_string())
}

/// The corpus ladder: every rung, with its frozen digest.
///
/// A constant function rather than a data file: the systems are generated by code, so the
/// authority on what they are is the code, and the digests here are the pin that says the code has
/// not changed under the figures.
///
/// **Katsura, Cyclic and the MQ families.** A caller with systems of its own builds
/// [`CorpusEntry`] values for them and hands them to
/// [`CompetitiveBoard::with_corpus`](super::CompetitiveBoard::with_corpus); this list is the
/// public, reproducible benchmark set. Fukuoka MQ instances are not redistributable and must be
/// referenced from `ZEEBRA_MQ_DIR` rather than generated;
/// characteristic-two workloads need the extension-field convention settled first, since two
/// engines' default `GF(2^8)` need not be the same ring. Each is listed in
/// `docs/research/cross-library-corpus.md` with what remains to do, rather than half-added here.
pub fn ladder() -> Vec<CorpusEntry> {
    vec![
        CorpusEntry {
            name: "katsura-4",
            family: "katsura",
            rung: Rung::Easy,
            zero_dimensional: true,
            quotient_dimension: Some(8),
            equivalence: Equivalence::ComparandFile {
                tool: "msolve 0.11.0",
                file: "input_files/kat6-31.ms",
            },
            digests: &[
                (
                    SMALL_PRIME_CHARACTERISTIC,
                    "c5fb073f5c9aceaab7d83d9c24de42c24eaa083777748dda50104b24347e2682",
                ),
                (
                    REFERENCE_CHARACTERISTIC,
                    "825a3aa54e152da5f2abac4a0b863430addacb4d8920aab3dac571cc681853fd",
                ),
            ],
        },
        CorpusEntry {
            name: "katsura-5",
            family: "katsura",
            rung: Rung::Easy,
            zero_dimensional: true,
            quotient_dimension: Some(16),
            equivalence: Equivalence::ComparandFile {
                tool: "msolve 0.11.0",
                file: "input_files/kat6-31.ms",
            },
            digests: &[
                (
                    SMALL_PRIME_CHARACTERISTIC,
                    "8be0a39d2d8c64ffe73333c312ba3838bc7eef73d714b42c80d8aaec1dfea969",
                ),
                (
                    REFERENCE_CHARACTERISTIC,
                    "6f305e37b2cc4ade59370c27a0bc6ac8e4ebd78030d13795f91f0e345a29ab58",
                ),
            ],
        },
        CorpusEntry {
            name: "katsura-6",
            family: "katsura",
            rung: Rung::Intermediate,
            zero_dimensional: true,
            quotient_dimension: Some(32),
            equivalence: Equivalence::ComparandFile {
                tool: "msolve 0.11.0",
                file: "input_files/kat6-31.ms",
            },
            digests: &[
                (
                    SMALL_PRIME_CHARACTERISTIC,
                    "a7bd9edf654af9e9361f99ffd699974e5f5d9e352c42492097e200662262b33f",
                ),
                (
                    REFERENCE_CHARACTERISTIC,
                    "aa992992dfe29a23237fe2cfbbb83ad2822313dbde1b19363b9476bd92109e8d",
                ),
            ],
        },
        CorpusEntry {
            name: "katsura-7",
            family: "katsura",
            // Was `Challenging`, when it was the top rung. It exhausts no engine's limits — all
            // five complete it, msolve and Sagebrush at their process floors — and `Challenging`
            // has to keep meaning what it says, so #424's upper rungs took the label over.
            rung: Rung::Intermediate,
            zero_dimensional: true,
            quotient_dimension: Some(64),
            equivalence: Equivalence::ComparandFile {
                tool: "msolve 0.11.0",
                file: "input_files/kat6-31.ms",
            },
            digests: &[
                (
                    SMALL_PRIME_CHARACTERISTIC,
                    "c56bf75048b0fbae11fba90e894ad33b8404481f17c49d2cdb482925dcfeca9d",
                ),
                (
                    REFERENCE_CHARACTERISTIC,
                    "545cef6185ed10e413141585464f8f72e8d3a1783d3a66a441f1dcb7d1edb4e6",
                ),
            ],
        },
        CorpusEntry {
            name: "katsura-8",
            family: "katsura",
            rung: Rung::Intermediate,
            zero_dimensional: true,
            quotient_dimension: Some(128),
            equivalence: Equivalence::ComparandFile {
                tool: "msolve 0.11.0",
                file: "input_files/kat6-31.ms",
            },
            digests: &[
                (
                    SMALL_PRIME_CHARACTERISTIC,
                    "94d8b158719bdb10bdaba9d1c8dcece9a00cf8949b3627586e16979741891fb7",
                ),
                (
                    REFERENCE_CHARACTERISTIC,
                    "b389774a0934503b86e4030d4ed00fa668cd789f0a11eee7eb2bca957c03144c",
                ),
            ],
        },
        CorpusEntry {
            name: "katsura-9",
            family: "katsura",
            rung: Rung::Intermediate,
            zero_dimensional: true,
            quotient_dimension: Some(256),
            equivalence: Equivalence::ComparandFile {
                tool: "msolve 0.11.0",
                file: "input_files/kat6-31.ms",
            },
            digests: &[
                (
                    SMALL_PRIME_CHARACTERISTIC,
                    "4010a392ecf953ea7b835cffba98bf9aeebcbe1ec0fc27d2572d25334a278d4f",
                ),
                (
                    REFERENCE_CHARACTERISTIC,
                    "9373c952e86d4a7282348680adaacc2ca1dbe7346c0f268b99c43a5c8e7cb52a",
                ),
            ],
        },
        CorpusEntry {
            name: "katsura-10",
            family: "katsura",
            rung: Rung::Challenging,
            zero_dimensional: true,
            quotient_dimension: Some(512),
            equivalence: Equivalence::ComparandFile {
                tool: "msolve 0.11.0",
                file: "input_files/kat6-31.ms",
            },
            digests: &[
                (
                    SMALL_PRIME_CHARACTERISTIC,
                    "c55e1bb74cf3e35c564555da504edc9f2ea37ff46d0930dc09a9fa75d2400d98",
                ),
                (
                    REFERENCE_CHARACTERISTIC,
                    "67d6a96fadd21cc7a295c7100c93d84d2d7be37d9b7927377e57f973ebbbc8b0",
                ),
            ],
        },
        CorpusEntry {
            name: "katsura-11",
            family: "katsura",
            rung: Rung::Challenging,
            zero_dimensional: true,
            quotient_dimension: Some(1024),
            equivalence: Equivalence::ComparandFile {
                tool: "msolve 0.11.0",
                file: "input_files/kat6-31.ms",
            },
            digests: &[
                (
                    SMALL_PRIME_CHARACTERISTIC,
                    "c6802b0391f8394f38f2d5807f3c0d197cae6a592a875c3b65c38b41f949b378",
                ),
                (
                    REFERENCE_CHARACTERISTIC,
                    "03bf44d5d614a21cc8f56462aa873b7961641a2341892e3b2ef52b6cfec86a13",
                ),
            ],
        },
        CorpusEntry {
            name: "cyclic-4",
            family: "cyclic",
            rung: Rung::Easy,
            // Positive-dimensional, and in the corpus deliberately for that reason.
            zero_dimensional: false,
            quotient_dimension: None,
            equivalence: Equivalence::ComparandFile {
                tool: "msolve 0.11.0",
                file: "input_files/cyclic5-16.ms",
            },
            digests: &[
                (
                    BINARY_CHARACTERISTIC,
                    "77f83e03b9305310932246b02494bde76ed6190f88f1f940df5e23bd8b800cce",
                ),
                (
                    SMALL_PRIME_CHARACTERISTIC,
                    "e5a49df27c74d4d71ef13c67b3681ae76f0af89b8cb96432e05fedda71e0c80f",
                ),
                (
                    REFERENCE_CHARACTERISTIC,
                    "e1d8d59448b3d648fdb8fb730dc4451c59979453749f9e4f11cf47900336770e",
                ),
            ],
        },
        CorpusEntry {
            name: "cyclic-5",
            family: "cyclic",
            rung: Rung::Easy,
            zero_dimensional: true,
            quotient_dimension: Some(70),
            equivalence: Equivalence::ComparandFile {
                tool: "msolve 0.11.0",
                file: "input_files/cyclic5-16.ms",
            },
            digests: &[
                (
                    BINARY_CHARACTERISTIC,
                    "ae8c4aa8ce0ceb59d87494c41ea419a388b8a4a1c224db3bba8fd37f88473c68",
                ),
                (
                    SMALL_PRIME_CHARACTERISTIC,
                    "e80b7d8a6432b7d3f47ae162b60680e6a10d60a9e928ed95afca28aa38edfb3b",
                ),
                (
                    REFERENCE_CHARACTERISTIC,
                    "3274d14b224664ae83dc6fb5381a4e476e7d5aed2368fae4bfa436c4b5eaf037",
                ),
            ],
        },
        CorpusEntry {
            name: "cyclic-6",
            family: "cyclic",
            rung: Rung::Intermediate,
            zero_dimensional: true,
            quotient_dimension: Some(156),
            equivalence: Equivalence::ComparandFile {
                tool: "msolve 0.11.0",
                file: "input_files/cyclic5-16.ms",
            },
            digests: &[
                (
                    BINARY_CHARACTERISTIC,
                    "82d27add6e12d56b95251259c115b6730ec48130c38252bbef872f1337773b45",
                ),
                (
                    SMALL_PRIME_CHARACTERISTIC,
                    "bf3bb57af08fcc94d7f5c8bf01b6f4a90557dad0a41c7ce12464ea90ad93a895",
                ),
                (
                    REFERENCE_CHARACTERISTIC,
                    "ed89afe173d160244138c66448351e7c002bafc27df18981ba09674a6d801354",
                ),
            ],
        },
        CorpusEntry {
            name: "cyclic-7",
            family: "cyclic",
            rung: Rung::Intermediate,
            zero_dimensional: true,
            quotient_dimension: Some(924),
            equivalence: Equivalence::ComparandFile {
                tool: "msolve 0.11.0",
                file: "input_files/cyclic5-16.ms",
            },
            digests: &[
                (
                    BINARY_CHARACTERISTIC,
                    "5bf1687f10275fc807c8d548b0e0bd88f377a5bc8617d62c4746f4f4818b0fd1",
                ),
                (
                    SMALL_PRIME_CHARACTERISTIC,
                    "18746449c45766c3ba73ab0417c2ea1bbe7f7842d88d8a1a55068c71e9aaa736",
                ),
                (
                    REFERENCE_CHARACTERISTIC,
                    "30ce3b4f54c7b30ef818a8750b4e61e51f3f8a1a6e4e49e384fbb5096c6eec17",
                ),
            ],
        },
        CorpusEntry {
            name: "cyclic-8",
            family: "cyclic",
            rung: Rung::Challenging,
            // 8 is divisible by 4, so Backelin's theorem gives infinitely many cyclic 8-roots:
            // positive-dimensional, like cyclic-4 and for the same published reason.
            zero_dimensional: false,
            quotient_dimension: None,
            equivalence: Equivalence::ComparandFile {
                tool: "msolve 0.11.0",
                file: "input_files/cyclic5-16.ms",
            },
            digests: &[
                (
                    BINARY_CHARACTERISTIC,
                    "50d21276dfc6b696d3150f4b21c29d038a4e38c3255fd5f6ce68fdfaea2ed91c",
                ),
                (
                    SMALL_PRIME_CHARACTERISTIC,
                    "e2f6be738bd1f215766d7184e248663e1a03c4ded31db736fe1b57fb03fd8843",
                ),
                (
                    REFERENCE_CHARACTERISTIC,
                    "a5eda0f9e2642ffef042af19ca84e3b1b4997c3e3ce33e994172de3c8fdc0a96",
                ),
            ],
        },
        CorpusEntry {
            name: "cyclic-9",
            family: "cyclic",
            rung: Rung::Challenging,
            // 9 = 3^2, so Backelin's theorem applies again. **Unverified here**: Zeebra's own F4
            // crosses the live-entry budget before producing a basis, so the class is the theorem's
            // and not a measurement. The ceiling rung — see the module header.
            zero_dimensional: false,
            quotient_dimension: None,
            equivalence: Equivalence::ComparandFile {
                tool: "msolve 0.11.0",
                file: "input_files/cyclic5-16.ms",
            },
            digests: &[
                (
                    BINARY_CHARACTERISTIC,
                    "682c5c189e244f84fbe9e6147c6395871335d3d244385860a9643f0662c09d5d",
                ),
                (
                    SMALL_PRIME_CHARACTERISTIC,
                    "ccffb9b3e5ca7b8239026012a16bcd0c8e294f29598881bd4b9b9fcc046c6857",
                ),
                (
                    REFERENCE_CHARACTERISTIC,
                    "ff4c2030a8f74d29de08c0edb94709648cd4108375943cc2dbb7875a85fff72f",
                ),
            ],
        },
        CorpusEntry {
            name: "cyclic-10",
            family: "cyclic",
            rung: Rung::Challenging,
            // Squarefree, and Steel's page states the quotient dimension verbatim. Confirmed by
            // msolve's basis and Singular's `vdim` (#656, `classical-benchmarks.md` §10.6), though
            // still out of Zeebra's own reach at the default budget.
            zero_dimensional: true,
            quotient_dimension: Some(34940),
            equivalence: Equivalence::ComparandFile {
                tool: "msolve 0.11.0",
                file: "input_files/cyclic5-16.ms",
            },
            digests: &[
                (
                    BINARY_CHARACTERISTIC,
                    "c20a7428b05e1e2a86a7b0de3db4b8d1ce7264dfef2875558c7df16ec448c388",
                ),
                (
                    SMALL_PRIME_CHARACTERISTIC,
                    "538964ac3a891da65bb0eaada43b7ed3a6a5aa51f1fa608a6f4119a500ff0d34",
                ),
                (
                    REFERENCE_CHARACTERISTIC,
                    "df450bfc1886aa266a0f5a4ad5e0bef8d53822a079b9b7467e0b73d5a0a6ad75",
                ),
            ],
        },
        CorpusEntry {
            name: "mq-random-6",
            family: "mq-random",
            rung: Rung::Easy,
            // Square and random, so zero-dimensional with high probability but not by
            // construction. Asserted per rung rather than assumed; see
            // `test_every_zero_dimensional_claim_is_checked`.
            zero_dimensional: true,
            quotient_dimension: Some(57),
            equivalence: Equivalence::LiveOracle { tool: "Singular" },
            digests: &[
                (
                    SMALL_PRIME_CHARACTERISTIC,
                    "bbfecd7f5522e203280a71ddf9bbde148de60007a618e26cf4b2892942241fcb",
                ),
                (
                    REFERENCE_CHARACTERISTIC,
                    "d98e5e5bf82b46187967148b54ada7884376faf5c0f88926524b625e9f21987d",
                ),
            ],
        },
        CorpusEntry {
            name: "mq-random-10",
            family: "mq-random",
            rung: Rung::Intermediate,
            zero_dimensional: true,
            quotient_dimension: Some(354),
            equivalence: Equivalence::LiveOracle { tool: "Singular" },
            digests: &[
                (
                    SMALL_PRIME_CHARACTERISTIC,
                    "16422dafcdb6487ea541f976f7754112b811c85af2b3537ed10fe4ef9c8f3d7f",
                ),
                (
                    REFERENCE_CHARACTERISTIC,
                    "72d0ad315fc25409792625465578d18329597d3ee183e75f257774d9215803b2",
                ),
            ],
        },
        CorpusEntry {
            name: "mq-random-14",
            family: "mq-random",
            rung: Rung::Challenging,
            zero_dimensional: true,
            // Zero-dimensional and the dimension is **unmeasured**, which is not an omission: the
            // basis does not finish here, so there is no conversion to read one off. Zeebra stops
            // at 20 006 072 live entries after 34.4 s and Singular at a 60 s wall
            // (`research/competitive/COMPETITIVE.md`), both on the basis alone. Named in
            // `fglm::options`'s `UNDECLARED_ZERO_DIMENSIONAL` so the coverage test stays total.
            quotient_dimension: None,
            equivalence: Equivalence::LiveOracle { tool: "Singular" },
            digests: &[
                (
                    SMALL_PRIME_CHARACTERISTIC,
                    "4e440cfac84262260736a2368f43c7a96181986ca5bc108517299520d56f8795",
                ),
                (
                    REFERENCE_CHARACTERISTIC,
                    "029def705543e29b9f0648d3fa21a87be32358b79c3e64bb6dd222fa432c439d",
                ),
            ],
        },
        CorpusEntry {
            name: "mq-planted-6",
            family: "mq-planted",
            rung: Rung::Easy,
            zero_dimensional: true,
            quotient_dimension: Some(64),
            equivalence: Equivalence::KnownSolution,
            digests: &[
                (
                    SMALL_PRIME_CHARACTERISTIC,
                    "26932613e8ca565c3734be81c465560ed3eb194cba51edc0dee434373a3952f6",
                ),
                (
                    REFERENCE_CHARACTERISTIC,
                    "55fb9b0622b6217a40d9b3918b59caf25b303c19db0d229827ad092ffefa8ccf",
                ),
            ],
        },
        CorpusEntry {
            name: "mq-planted-10",
            family: "mq-planted",
            rung: Rung::Intermediate,
            zero_dimensional: true,
            quotient_dimension: Some(1024),
            equivalence: Equivalence::KnownSolution,
            digests: &[
                (
                    SMALL_PRIME_CHARACTERISTIC,
                    "74fc86970c3e5658f38065768c977561deda4877aa2173b45002611fba4cd814",
                ),
                (
                    REFERENCE_CHARACTERISTIC,
                    "0eef4b55bce6fdc6e909f9bbd211ec5c8074ceadc77b45fea76b9fcff2b6c2cc",
                ),
            ],
        },
        CorpusEntry {
            name: "mq-planted-14",
            family: "mq-planted",
            rung: Rung::Challenging,
            zero_dimensional: true,
            quotient_dimension: Some(16384),
            equivalence: Equivalence::KnownSolution,
            digests: &[
                (
                    SMALL_PRIME_CHARACTERISTIC,
                    "132bc0b85ac22d67b2f6b25e913b901060e7acf53abfafde8747515437574946",
                ),
                (
                    REFERENCE_CHARACTERISTIC,
                    "063f5b1ddbab6ef1651507e069d2796f2db1d3edff6f0ae31b8cdcc210749912",
                ),
            ],
        },
        CorpusEntry {
            name: "mq-planted-wide-6",
            family: "mq-planted-wide",
            rung: Rung::Easy,
            zero_dimensional: true,
            quotient_dimension: Some(64),
            equivalence: Equivalence::LiveOracle {
                tool: "Groebner.jl",
            },
            digests: &[(
                WIDE_64_CHARACTERISTIC,
                "2cb373f2d09cc2457ee21da5b7bcb1481f54388c32abdb3e04aeebafe465845f",
            )],
        },
        CorpusEntry {
            name: "mq-planted-wide-10",
            family: "mq-planted-wide",
            rung: Rung::Intermediate,
            zero_dimensional: true,
            quotient_dimension: Some(1024),
            equivalence: Equivalence::LiveOracle {
                tool: "Groebner.jl",
            },
            digests: &[(
                WIDE_64_CHARACTERISTIC,
                "eba454f0a0b05dd9655b7720d8f2b0bef090b8c610d277eaa79ccc2ddadd2243",
            )],
        },
        CorpusEntry {
            name: "mq-planted-wide-14",
            family: "mq-planted-wide",
            rung: Rung::Challenging,
            zero_dimensional: true,
            quotient_dimension: Some(16384),
            equivalence: Equivalence::LiveOracle {
                tool: "Groebner.jl",
            },
            digests: &[(
                WIDE_64_CHARACTERISTIC,
                "4076833387f44160cb5be92ad941c7ce9b875275903072b49b65be7452a70d9f",
            )],
        },
    ]
}

/// The ladder as a machine-checkable manifest: one line per rung **per published characteristic**.
///
/// `name family rung equivalence dimension variables characteristic digest`, space-separated ASCII,
/// sorted. Line-oriented so that another language's harness can read it, and so that a digest can be
/// reproduced by hand — the same reason
/// [`Instance::canonical`](super::Instance::canonical) is line-oriented.
///
/// The characteristic is a column rather than a document per field. Cyclic rungs have three
/// identities, the narrow families two, and the fixed wide family one.
pub fn manifest() -> String {
    let mut lines: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    for characteristic in PUBLISHED_CHARACTERISTICS {
        for entry in ladder() {
            if entry.digest_at(characteristic).is_none() {
                continue;
            }
            let built = instance(
                entry.name,
                characteristic,
                MonomialOrder::GradedReverseLexicographic,
            )
            .expect("every published identity is buildable");
            lines.insert(format!(
                "{} {} {} {} {} {} {} {}",
                entry.name,
                entry.family,
                entry.rung.tag(),
                entry.equivalence.tag(),
                if entry.zero_dimensional_at(built.field.characteristic) {
                    "zero-dimensional"
                } else {
                    "positive-dimensional"
                },
                built.variable_count(),
                built.field.characteristic,
                built.digest()
            ));
        }
    }
    let mut text = format!(
        "# zeebra cross-library corpus, characteristics {:?} order grevlex\n\
         # name family rung equivalence dimension variables characteristic digest\n",
        PUBLISHED_CHARACTERISTICS
    );
    for line in lines {
        text.push_str(&line);
        text.push('\n');
    }
    text
}

#[cfg(test)]
mod tests {
    use super::{
        ceilings, corroboration, corroboration_for, dense_mq_instance, dense_mq_point,
        dense_mq_shaped, instance, ladder, manifest, CorpusEntry, Corroboration, Rung,
        ALTERNATE_CHARACTERISTIC, KOALABEAR_CHARACTERISTIC, REFERENCE_CHARACTERISTIC,
        SMALL_PRIME_CHARACTERISTIC, WIDE_64_CHARACTERISTIC,
    };
    use crate::{
        fields::Zp2147483647,
        grobner::{
            benchmark_systems::{cyclic, katsura},
            external::Task,
            transform::satisfies,
        },
        MonomialOrder, MultivariatePolynomial, One, Zero,
    };
    use std::collections::BTreeSet;

    type F = Zp2147483647;

    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    /// `["x1", ..., "xN"]`, which is what `parse` wants and what every engine's files use.
    fn names<const N: usize>() -> [&'static str; N] {
        // Sixteen is enough for every rung in the ladder; a wider one must extend this rather
        // than silently truncate, which `copy_from_slice` enforces by panicking.
        const ALL: [&str; 16] = [
            "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13",
            "x14", "x15", "x16",
        ];
        let mut out = [""; N];
        out.copy_from_slice(&ALL[..N]);
        out
    }

    /// Parse a set of generator strings over the reference field, canonicalized by Zeebra's own
    /// renderer so the comparison is between polynomials rather than between two spellings of one.
    fn parse_set<const N: usize>(generators: &[&str]) -> BTreeSet<String> {
        let names = names::<N>();
        generators
            .iter()
            .map(|text| {
                let polynomial: MultivariatePolynomial<N, F> =
                    MultivariatePolynomial::parse(text, names).expect("parses");
                crate::grobner::differential::polynomial_to_string(&polynomial, &names, GREVLEX)
            })
            .collect()
    }

    /// `katsura::<6>` is msolve's distributed `kat6`, generator for generator.
    ///
    /// **Resolves the Katsura indexing hazard empirically.** The literature's "Katsura-n" has
    /// n + 1 variables, so a name can mean either number; msolve's own `input_files/kat6-31.ms`
    /// declares six variables and is this system, which fixes msolve as naming by variable count
    /// and agreeing with Zeebra's const-generic parameter. Generator *order* differs — msolve puts
    /// the linear equation first and Zeebra last — so the comparison is between sets, which is
    /// right: a generating set is a set.
    #[test]
    fn test_katsura_6_is_msolves_kat6() {
        // Verbatim from msolve 0.11.0 `input_files/kat6-31.ms`, variables x1..x6.
        let msolve = [
            "x1+2*x2+2*x3+2*x4+2*x5+2*x6-1",
            "x1^2+2*x2^2+2*x3^2+2*x4^2+2*x5^2+2*x6^2-x1",
            "2*x1*x2+2*x2*x3+2*x3*x4+2*x4*x5+2*x5*x6-x2",
            "x2^2+2*x1*x3+2*x2*x4+2*x3*x5+2*x4*x6-x3",
            "2*x2*x3+2*x1*x4+2*x2*x5+2*x3*x6-x4",
            "x3^2+2*x2*x4+2*x1*x5+2*x2*x6-x5",
        ];
        let theirs = parse_set::<6>(&msolve);

        let built =
            instance("katsura-6", REFERENCE_CHARACTERISTIC, GREVLEX).expect("in the ladder");
        let ours: BTreeSet<String> = built.system.iter().cloned().collect();

        assert_eq!(built.variable_count(), 6, "named by variable count");
        assert_eq!(
            ours, theirs,
            "katsura::<6> is not msolve's kat6, so the indexing conventions differ"
        );
    }

    /// `cyclic::<5>` is msolve's distributed `cyclic5`, and is the **affine** form.
    ///
    /// **Resolves the affine-versus-homogenized hazard empirically.** The homogenized cyclic
    /// system replaces `x1⋯xn − 1` with `x1⋯xn − h^n` in one more variable and is
    /// positive-dimensional, so the two are different problems with different costs and benchmark
    /// tables rarely say which they used. msolve's own file closes with `x1*x2*x3*x4*x5-1`, so the
    /// corpus is affine and says so.
    #[test]
    fn test_cyclic_5_is_msolves_cyclic5_and_is_affine() {
        // Verbatim from msolve 0.11.0 `input_files/cyclic5-16.ms`, variables x1..x5.
        let msolve = [
            "x1+x2+x3+x4+x5",
            "x1*x2+x1*x5+x2*x3+x3*x4+x4*x5",
            "x1*x2*x3+x1*x2*x5+x1*x4*x5+x2*x3*x4+x3*x4*x5",
            "x1*x2*x3*x4+x1*x2*x3*x5+x1*x2*x4*x5+x1*x3*x4*x5+x2*x3*x4*x5",
            "x1*x2*x3*x4*x5-1",
        ];
        let theirs = parse_set::<5>(&msolve);

        let built = instance("cyclic-5", REFERENCE_CHARACTERISTIC, GREVLEX).expect("in the ladder");
        let ours: BTreeSet<String> = built.system.iter().cloned().collect();

        assert_eq!(built.variable_count(), 5);
        assert_eq!(
            ours, theirs,
            "cyclic::<5> is not msolve's cyclic5, so one of them is homogenized"
        );
        // The affine closure is what makes it zero-dimensional, so it is asserted directly rather
        // than left to the set comparison above.
        assert!(
            built
                .system
                .iter()
                .any(|g| g.contains("-1") || g.ends_with("+2147483646")),
            "the affine closing equation is absent: {:?}",
            built.system
        );
    }

    /// Every ladder entry builds, has a distinct digest, and the generated families are named by
    /// their variable count.
    ///
    /// The naming rule is what closes the Katsura hazard, so it is asserted rather than trusted.
    #[test]
    fn test_every_ladder_entry_builds_and_the_generated_families_are_named_by_variable_count() {
        let mut digests: BTreeSet<String> = BTreeSet::new();
        for entry in ladder() {
            let built = instance(entry.name, REFERENCE_CHARACTERISTIC, GREVLEX)
                .unwrap_or_else(|| panic!("{} is in the ladder but not buildable", entry.name));
            assert_eq!(built.family, entry.family);
            assert!(
                digests.insert(built.digest()),
                "{} collides with another entry's digest",
                entry.name
            );

            let expected: usize = entry
                .name
                .rsplit('-')
                .next()
                .expect("a trailing number")
                .parse()
                .expect("a trailing number");
            assert_eq!(
                built.variable_count(),
                expected,
                "{} is not named by its variable count",
                entry.name
            );
        }
    }

    /// Every **coefficient** numeral in `generator`, with exponents and variable indices skipped.
    ///
    /// A digit run is a coefficient only where it does not continue an identifier (`x10`) and is
    /// not an exponent (`x1^2`), so the preceding character decides it.
    fn coefficient_numerals(generator: &str) -> Vec<u64> {
        let bytes: Vec<char> = generator.chars().collect();
        let mut out = Vec::new();
        let mut index = 0;
        while index < bytes.len() {
            if !bytes[index].is_ascii_digit() {
                index += 1;
                continue;
            }
            let start = index;
            while index < bytes.len() && bytes[index].is_ascii_digit() {
                index += 1;
            }
            let continues_identifier =
                start > 0 && (bytes[start - 1].is_ascii_alphanumeric() || bytes[start - 1] == '_');
            let is_exponent = start > 0 && bytes[start - 1] == '^';
            if continues_identifier || is_exponent {
                continue;
            }
            out.push(
                bytes[start..index]
                    .iter()
                    .collect::<String>()
                    .parse()
                    .expect("a digit run"),
            );
        }
        out
    }

    /// Every coefficient an instance renders is a residue of the characteristic it declares.
    ///
    /// The defect #425 names: generation was over the compile-time reference field whatever
    /// `characteristic` said, so `katsura-4` at 32003 rendered `−1` as `2147483646` and handed
    /// every engine a different ideal from the one its `FieldSpec` claimed. Coefficients are
    /// rendered as residues, so "is a residue of the declared prime" is exactly the property the
    /// text must have.
    #[test]
    fn test_every_rendered_coefficient_is_a_residue_of_the_declared_characteristic() {
        for name in ["katsura-4", "cyclic-5", "mq-planted-6", "mq-random-6"] {
            for characteristic in [
                REFERENCE_CHARACTERISTIC,
                ALTERNATE_CHARACTERISTIC,
                32003,
                101,
            ] {
                let Some(built) = instance(name, characteristic, GREVLEX) else {
                    continue;
                };
                assert_eq!(
                    built.field.characteristic, characteristic,
                    "{} declared a characteristic it was not asked for",
                    name
                );
                for generator in &built.system {
                    for numeral in coefficient_numerals(generator) {
                        assert!(
                            numeral < characteristic,
                            "{} at {} renders {} in {:?}, which is not a residue",
                            name,
                            characteristic,
                            numeral,
                            generator
                        );
                    }
                }
            }
        }
    }

    /// The characteristic is a parameter of generation: two compiled primes render differently.
    ///
    /// The observable half of #425. Katsura's `−1` is `p − 1`, so the two renderings cannot
    /// coincide, and a generator that ignored the argument would make them identical.
    #[test]
    fn test_the_characteristic_changes_the_rendered_generators() {
        let reference = instance("katsura-4", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
        let alternate = instance("katsura-4", ALTERNATE_CHARACTERISTIC, GREVLEX).expect("builds");
        assert_ne!(
            reference.system, alternate.system,
            "the generators are identical at two primes, so the field is only a label"
        );
        assert_ne!(reference.digest(), alternate.digest());
    }

    /// A characteristic with no compiled field makes a const-generic family refuse, not mislabel.
    ///
    /// `None` is already [`instance`]'s idiom for a size nobody compiled, and a prime nobody
    /// compiled is the same kind of absence. The dispositions in the corpus differ for
    /// stated reasons, so each is pinned: const-generic families refuse, the runtime-field MQ
    /// generator accepts any prime.
    #[test]
    fn test_an_uncompiled_characteristic_is_refused_rather_than_mislabeled() {
        for name in ["katsura-4", "cyclic-5", "mq-planted-6"] {
            assert!(
                instance(name, 101, GREVLEX).is_none(),
                "{} claims to be buildable over an uncompiled prime",
                name
            );
        }
        assert!(
            instance("mq-random-6", 101, GREVLEX).is_some(),
            "the random MQ generator reduces at run time, so every prime is available to it"
        );
    }

    /// Every compiled characteristic builds every ladder rung.
    ///
    /// Pins [`GENERATED_CHARACTERISTICS`] against the dispatch itself: the list is what a caller
    /// reads and the match is what runs, and a prime in one and not the other is the drift this
    /// catches.
    #[test]
    fn test_every_compiled_characteristic_builds_every_rung() {
        for characteristic in super::GENERATED_CHARACTERISTICS {
            for entry in ladder() {
                assert!(
                    instance(entry.name, characteristic, GREVLEX).is_some(),
                    "{} does not build at {}, which GENERATED_CHARACTERISTICS lists",
                    entry.name,
                    characteristic
                );
            }
        }
    }

    /// The digest changes with the monomial order and with the characteristic.
    ///
    /// Both change the answer, so both must be part of the problem's identity — otherwise a figure
    /// taken under grevlex could be compared with one taken under lex.
    #[test]
    fn test_the_digest_separates_orders_and_characteristics() {
        let grevlex = instance("katsura-5", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
        let lex = instance(
            "katsura-5",
            REFERENCE_CHARACTERISTIC,
            MonomialOrder::Lexicographic,
        )
        .expect("builds");
        assert_ne!(grevlex.digest(), lex.digest());

        // A **compiled** second prime, so the difference is in the generated coefficients and not
        // only in the `FieldSpec` line of the canonical form.
        let other_field = instance("katsura-5", ALTERNATE_CHARACTERISTIC, GREVLEX).expect("builds");
        assert_ne!(grevlex.digest(), other_field.digest());
    }

    /// The ladder spans all three difficulties in each family, rather than one size repeated.
    ///
    /// A family represented only by instances every engine times out on measures nothing, and one
    /// represented only by millisecond instances measures startup cost.
    #[test]
    fn test_the_ladder_spans_its_difficulties() {
        for family in ["katsura", "cyclic", "mq-random", "mq-planted"] {
            let rungs: BTreeSet<Rung> = ladder()
                .into_iter()
                .filter(|entry| entry.family == family)
                .map(|entry| entry.rung)
                .collect();
            assert!(
                rungs.contains(&Rung::Easy) && rungs.contains(&Rung::Intermediate),
                "{} has only {:?}",
                family,
                rungs
            );
        }
        assert!(
            ladder().iter().any(|entry| entry.rung == Rung::Challenging),
            "the ladder has no challenging rung, so nothing exercises StoppedByLimit"
        );
    }

    /// The trailing number of a generated rung's name, which is its variable count.
    fn width(name: &str) -> u64 {
        name.rsplit('-')
            .next()
            .expect("a trailing number")
            .parse()
            .expect("a trailing number")
    }

    /// Katsura's quotient dimension is `2^(N-1)` at every rung on the ladder.
    ///
    /// **The cheapest external-correctness check the crate has, and it was unimplemented until
    /// #424.** `dim_F(R/I)` does not depend on the machine, the library or the clock, so a
    /// generator that drifted — an off-by-one in the window, a sign — would move it where no timing
    /// would notice. Eight consecutive exact powers of two, `N = 4 … 11`, is the evidence; it is
    /// recorded as **measured** and not cited, because `classical-benchmarks.md` §9 located no
    /// primary source for the closed form.
    #[test]
    fn test_katsuras_quotient_dimension_is_two_to_the_n_minus_one() {
        let katsura: Vec<CorpusEntry> = ladder()
            .into_iter()
            .filter(|entry| entry.family == "katsura")
            .collect();
        assert_eq!(katsura.len(), 8, "N = 4 ..= 11");
        for entry in katsura {
            let n = width(entry.name);
            assert_eq!(
                entry.quotient_dimension,
                Some(1u64 << (n - 1)),
                "{} should have D = 2^{}",
                entry.name,
                n - 1
            );
            assert!(entry.zero_dimensional, "{} is zero-dimensional", entry.name);
        }
    }

    /// Cyclic's quotient dimensions are the **published** solution counts, rung for rung.
    ///
    /// 70 at `n = 5` and 156 at `n = 6` (Björck–Fröberg), **924 at `n = 7`** (Backelin–Fröberg,
    /// proved exactly), and **34940 at `n = 10`** from Steel's page, which states it verbatim as
    /// the dimension of the quotient as a vector space. The table is written out rather than
    /// derived, because there is no closed form — which is exactly why it is worth asserting.
    #[test]
    fn test_the_cyclic_quotient_dimensions_are_the_published_counts() {
        let published: &[(&str, Option<u64>)] = &[
            // Positive-dimensional: no finite quotient, so absent rather than zero.
            ("cyclic-4", None),
            ("cyclic-5", Some(70)),
            ("cyclic-6", Some(156)),
            ("cyclic-7", Some(924)),
            ("cyclic-8", None),
            ("cyclic-9", None),
            ("cyclic-10", Some(34940)),
        ];
        let rungs: Vec<CorpusEntry> = ladder()
            .into_iter()
            .filter(|entry| entry.family == "cyclic")
            .collect();
        assert_eq!(rungs.len(), published.len(), "n = 4 ..= 10");
        for (name, expected) in published {
            let entry = rungs
                .iter()
                .find(|entry| entry.name == *name)
                .unwrap_or_else(|| panic!("{} is not in the ladder", name));
            assert_eq!(
                entry.quotient_dimension, *expected,
                "{}'s quotient dimension disagrees with the published count",
                name
            );
        }
    }

    /// A cyclic rung is zero-dimensional exactly where `n` is **squarefree**.
    ///
    /// **Backelin's theorem**, as arithmetic rather than as a per-rung assertion: if `d² | n` for
    /// some `d ≥ 2` there are infinitely many cyclic `n`-roots, so the ideal is positive-dimensional.
    /// That is what makes `cyclic-4`, `cyclic-8` and `cyclic-9` positive-dimensional *for a
    /// published reason* rather than as three local observations — and it is checkable without
    /// computing a basis, which matters because `cyclic-9` is the rung Zeebra cannot reach.
    ///
    /// The converse direction is the published counts of
    /// `test_the_cyclic_quotient_dimensions_are_the_published_counts`, not a theorem quoted here.
    #[test]
    fn test_a_cyclic_rung_is_zero_dimensional_exactly_where_n_is_squarefree() {
        fn squarefree(n: u64) -> bool {
            (2..)
                .take_while(|d| d * d <= n)
                .all(|d| !n.is_multiple_of(d * d))
        }
        // The premise, so a broken predicate cannot make the test vacuous.
        assert_eq!(
            (4..=10).filter(|n| !squarefree(*n)).collect::<Vec<u64>>(),
            vec![4, 8, 9]
        );

        for entry in ladder().into_iter().filter(|e| e.family == "cyclic") {
            let n = width(entry.name);
            assert_eq!(
                entry.zero_dimensional,
                squarefree(n),
                "cyclic-{} is recorded {}-dimensional, against Backelin's theorem",
                n,
                if entry.zero_dimensional {
                    "zero"
                } else {
                    "positive"
                }
            );
            assert_eq!(
                entry.quotient_dimension.is_some(),
                entry.zero_dimensional,
                "{}'s dimension and its class disagree",
                entry.name
            );
        }
    }

    /// Planted MQ's quotient dimension is `2^N`, which is a fact about the construction.
    ///
    /// Two roots per coordinate pair, so the count is exact rather than published — and asserting
    /// it catches a `planted` that stopped planting, which the known-solution check alone would
    /// not: a system with *more* solutions still vanishes at the planted point.
    #[test]
    fn test_planted_mqs_quotient_dimension_is_two_to_the_n() {
        for entry in ladder().into_iter().filter(|e| e.family == "mq-planted") {
            let n = width(entry.name);
            assert_eq!(
                entry.quotient_dimension,
                Some(1u64 << n),
                "{} should have D = 2^{}",
                entry.name,
                n
            );
        }
    }

    /// Every recorded quotient dimension is the one Zeebra computes, on the rungs it can reach.
    ///
    /// The other half of the check: the tests above compare the record against the *literature*,
    /// and this compares it against the *code*, so a transcription error in the table cannot hide
    /// behind a formula that was also written from the table. Restricted to rungs whose basis is
    /// sub-second so the suite stays runnable; the heavier ones are covered by
    /// `test_the_upper_rungs_quotient_dimensions_are_computed`, which is `#[ignore]`d.
    #[test]
    fn test_every_cheap_rungs_recorded_quotient_dimension_is_computed() {
        for name in [
            "katsura-4",
            "katsura-5",
            "katsura-6",
            "cyclic-5",
            "mq-planted-6",
        ] {
            check_recorded_dimension(name);
        }
    }

    /// The upper rungs' recorded quotient dimensions, computed.
    ///
    /// `#[ignore]`d for cost, not for doubt: `katsura-11`'s grevlex basis alone is about 280 s and
    /// `cyclic-8`'s about 21 s on the development machine, which is more than a test suite should
    /// spend. Run with `cargo test --release -- --ignored`. `cyclic-9` and `cyclic-10` are absent
    /// because Zeebra does not reach them at all — that is the ceiling, and the module header
    /// records it.
    #[test]
    #[ignore = "minutes of F4; run with --ignored to check the upper rungs' dimensions"]
    fn test_the_upper_rungs_quotient_dimensions_are_computed() {
        for name in [
            "katsura-7",
            "katsura-8",
            "katsura-9",
            "katsura-10",
            "katsura-11",
            "cyclic-6",
            "cyclic-7",
            "cyclic-8",
        ] {
            check_recorded_dimension(name);
        }
    }

    /// Where Zeebra's own ceiling falls on the Cyclic ladder **over GF(2)**, and the stage that
    /// sets it.
    ///
    /// #427's fourth task. Reported as a printed table as well as asserted, because the point of
    /// the rung is the comparison against Steel's published Krull dimension of 4 at `cyclic-10`,
    /// and a refusal is the result if the rung is out of reach.
    ///
    /// `#[ignore]`d for cost. Run with `cargo test --release -- --ignored`.
    #[test]
    #[ignore = "minutes of F4 over GF(2); run with --ignored"]
    fn test_where_zeebras_cyclic_ladder_stops_over_gf2() {
        use crate::fields::Zp2;
        use crate::grobner::{f4_with_options, fglm::krull_dimension, F4Options, StopKind};

        fn basis<const N: usize>(name: &str) -> Result<(usize, Option<usize>), (StopKind, String)> {
            let built =
                instance(name, super::BINARY_CHARACTERISTIC, GREVLEX).expect("in the ladder");
            let parsed: Vec<MultivariatePolynomial<N, Zp2>> = built
                .system
                .iter()
                .map(|text| MultivariatePolynomial::parse(text, names::<N>()).expect("parses"))
                .collect();
            match f4_with_options(&parsed, GREVLEX, &F4Options::default()) {
                Ok((basis, _)) => {
                    let dimension = krull_dimension(&basis, GREVLEX);
                    Ok((basis.len(), dimension))
                }
                Err(e) => Err((e.stop_kind(), format!("{e:?}"))),
            }
        }

        for (name, outcome) in [
            ("cyclic-5", basis::<5>("cyclic-5")),
            ("cyclic-6", basis::<6>("cyclic-6")),
            ("cyclic-7", basis::<7>("cyclic-7")),
            ("cyclic-8", basis::<8>("cyclic-8")),
            ("cyclic-9", basis::<9>("cyclic-9")),
            ("cyclic-10", basis::<10>("cyclic-10")),
        ] {
            match outcome {
                Ok((elements, dimension)) => {
                    println!(
                        "{name} over GF(2): {elements} elements, Krull dimension {dimension:?}"
                    )
                }
                Err((kind, detail)) => println!("{name} over GF(2): refused, {kind:?}, {detail}"),
            }
        }

        // The rungs the corpus publishes invariants for are reachable here, which is what makes
        // those invariants Zeebra's own rather than only the comparands'.
        assert_eq!(basis::<6>("cyclic-6").expect("reachable").1, Some(2));
        assert_eq!(basis::<7>("cyclic-7").expect("reachable").1, Some(0));
    }

    /// The ceiling is `cyclic-9`, it is set by the **basis** stage, and the stop is a
    /// **resource** one.
    ///
    /// #424's deliverable, as a test rather than as a figure in a document. Three things are
    /// asserted, and the third is what makes it a ceiling rather than an anecdote:
    ///
    /// 1. Every Katsura rung up to `katsura-11` completes at the default budget, so the ladder's
    ///    ceiling is not where the family index is largest.
    /// 2. `cyclic-9` and `cyclic-10` do **not** complete.
    /// 3. They stop at [`StopKind::Resource`], not [`StopKind::Time`]. A wall-clock stop is a fact
    ///    about one machine under one load and would make the ceiling depend on how busy the box
    ///    was; an entry-count stop crosses at the same counter on any machine, which is what lets
    ///    this be written down. `F4Options`' own documentation draws the same distinction, and the
    ///    budget is `F4Options::default()` throughout.
    ///
    /// `#[ignore]`d for cost: `katsura-11`'s basis alone is about 280 s. Run with
    /// `cargo test --release -- --ignored`.
    #[test]
    #[ignore = "minutes of F4; this is the measured ceiling, run with --ignored"]
    fn test_the_ceiling_is_cyclic_9_and_the_basis_stage_sets_it() {
        use crate::grobner::{f4_with_options, F4Options, StopKind};

        fn basis<const N: usize>(name: &str) -> Result<usize, (StopKind, String)> {
            let built = instance(name, REFERENCE_CHARACTERISTIC, GREVLEX).expect("in the ladder");
            let parsed: Vec<MultivariatePolynomial<N, F>> = built
                .system
                .iter()
                .map(|text| MultivariatePolynomial::parse(text, names::<N>()).expect("parses"))
                .collect();
            match f4_with_options(&parsed, GREVLEX, &F4Options::default()) {
                Ok((basis, _)) => Ok(basis.len()),
                Err(e) => Err((e.stop_kind(), format!("{e:?}"))),
            }
        }

        // Reachable, including the rung four above the old ceiling.
        assert!(basis::<8>("katsura-8").is_ok());
        assert!(basis::<9>("katsura-9").is_ok());
        assert!(basis::<10>("katsura-10").is_ok());
        assert!(basis::<11>("katsura-11").is_ok(), "katsura-11 is reachable");
        assert!(basis::<7>("cyclic-7").is_ok());
        assert!(
            basis::<8>("cyclic-8").is_ok(),
            "positive-dimensional, but a basis exists"
        );

        // The ceiling, and the kind of bound that sets it.
        for (name, stop) in [
            ("cyclic-9", basis::<9>("cyclic-9")),
            ("cyclic-10", basis::<10>("cyclic-10")),
        ] {
            match stop {
                Ok(elements) => panic!(
                    "{} now completes with {} elements — the ceiling moved, which is a result and \
                     needs the ladder and the write-up updated, not this assertion relaxed",
                    name, elements
                ),
                Err((kind, detail)) => assert_eq!(
                    kind,
                    StopKind::Resource,
                    "{} stopped on a {:?} bound ({}), so the ceiling would depend on how busy the \
                     machine was",
                    name,
                    kind,
                    detail
                ),
            }
        }
    }

    /// Compute `dim_F(R/I)` for `name` at the reference prime and compare it with the ladder's.
    ///
    /// Parses the rung's **own rendered text**, so what is checked is the problem every engine is
    /// handed rather than this module's in-memory polynomials.
    fn check_recorded_dimension(name: &str) {
        use crate::grobner::{classify_ideal, f4, fglm::QuotientBasis, IdealClass};

        fn computed<const N: usize>(built: &super::Instance) -> (IdealClass, Option<u64>) {
            let parsed: Vec<MultivariatePolynomial<N, F>> = built
                .system
                .iter()
                .map(|text| MultivariatePolynomial::parse(text, names::<N>()).expect("parses"))
                .collect();
            // A crossed limit is a real outcome, but not on these rungs: every caller names a
            // rung Zeebra reaches, so a stop here is a regression and should say so loudly.
            let basis = f4(&parsed, GREVLEX)
                .unwrap_or_else(|e| panic!("F4 stopped on a rung that should be reachable: {e:?}"));
            let class = classify_ideal(&basis, GREVLEX);
            // Generous, and bounded: `cyclic-10`'s 34940 is the largest the ladder records.
            let dimension = QuotientBasis::new(&basis, GREVLEX, 1 << 20)
                .ok()
                .map(|quotient| quotient.dimension() as u64);
            (class, dimension)
        }

        let built = instance(name, REFERENCE_CHARACTERISTIC, GREVLEX).expect("in the ladder");
        let entry = ladder()
            .into_iter()
            .find(|entry| entry.name == name)
            .expect("in the ladder");
        let (class, dimension) = match built.variable_count() {
            4 => computed::<4>(&built),
            5 => computed::<5>(&built),
            6 => computed::<6>(&built),
            7 => computed::<7>(&built),
            8 => computed::<8>(&built),
            9 => computed::<9>(&built),
            10 => computed::<10>(&built),
            11 => computed::<11>(&built),
            other => panic!(
                "{} has width {}, which this check does not compile",
                name, other
            ),
        };
        assert_eq!(
            class.is_finite_dimensional(),
            entry.zero_dimensional,
            "{}'s computed class disagrees with its recorded one",
            name
        );
        assert_eq!(
            dimension, entry.quotient_dimension,
            "{}'s computed quotient dimension disagrees with the ladder's record",
            name
        );
    }

    /// `cyclic-4` is recorded as positive-dimensional, which is a fact about the ideal.
    ///
    /// A square system is not zero-dimensional merely for being square, and a task needing a
    /// finite quotient does not apply here — which is an `Unsupported`-shaped fact, not a failure
    /// of whichever engine was asked.
    #[test]
    fn test_cyclic_4_is_recorded_as_positive_dimensional() {
        let entry = ladder()
            .into_iter()
            .find(|entry| entry.name == "cyclic-4")
            .expect("in the ladder");
        assert!(!entry.zero_dimensional);
        assert!(
            ladder()
                .iter()
                .filter(|entry| entry.family == "cyclic")
                .any(|entry| entry.zero_dimensional),
            "the cyclic family must also carry a zero-dimensional rung"
        );
        // `LexBasisByConversion` is the task this excludes, and the corpus document says so.
        assert_eq!(Task::LexBasisByConversion.tag(), "lex-basis-by-conversion");
    }

    /// Every identifier in every rung's generators is a **declared** variable.
    ///
    /// Not a hypothetical. msolve's reader (`iofiles.c:57-62`) has no `else` branch for an
    /// identifier it does not recognise, so a generator naming an undeclared variable has that
    /// factor **silently dropped**: `x*z-1` with only `x,y` declared reads as `x-1`, msolve exits
    /// 0, and reports `#invalid equations 0`. The result is a well-formed answer to a *different*
    /// ideal, with nothing anywhere to indicate it.
    ///
    /// This corpus renders its variable list from the same `Instance`, so it is not at risk by
    /// construction — which is exactly why the property is worth asserting rather than assuming.
    /// Same family as the `x1`/`x10` collision above: a malformed render that produces a
    /// well-formed different problem.
    #[test]
    fn test_every_identifier_in_every_rung_is_a_declared_variable() {
        for entry in ladder() {
            let built = instance(entry.name, REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
            let declared: BTreeSet<&str> = built.variables.iter().map(String::as_str).collect();
            for generator in &built.system {
                // Identifiers are maximal runs of letters, digits and underscores that start with
                // a letter; everything else in the syntax is an operator or a numeral.
                let mut identifier = String::new();
                for character in generator.chars().chain(std::iter::once('+')) {
                    if character.is_ascii_alphanumeric() || character == '_' {
                        identifier.push(character);
                        continue;
                    }
                    if identifier
                        .chars()
                        .next()
                        .is_some_and(|c| c.is_ascii_alphabetic())
                    {
                        assert!(
                            declared.contains(identifier.as_str()),
                            "{} names undeclared {:?} in {:?}; declared are {:?}",
                            entry.name,
                            identifier,
                            generator,
                            declared
                        );
                    }
                    identifier.clear();
                }
            }
        }
    }

    /// A rung with ten or more variables round-trips, so `x1` and `x10` are not confused.
    ///
    /// A genuine hazard of a text interface rather than a hypothetical one: `x1*x10` contains `x1`
    /// as a prefix twice, and a greedy tokenizer reads it as `x1 * x1 * 0` or drops the `0`. Every
    /// engine in the comparison is handed these bytes, so a prefix collision here would be a
    /// silently different ideal in every one of them. Checked as a set equality against the
    /// library's own generators at the widest rung.
    #[test]
    fn test_a_wide_rung_round_trips_without_confusing_x1_and_x10() {
        let built = instance("mq-planted-14", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
        assert!(
            built.variables.contains(&"x14".to_string()),
            "the premise: this rung has a two-digit variable"
        );
        assert!(
            built.system.iter().any(|g| g.contains("x1")),
            "and generators mentioning x1, whose name is a prefix of x14's"
        );

        let parsed: BTreeSet<String> = built
            .system
            .iter()
            .map(|text| {
                let polynomial: MultivariatePolynomial<14, F> =
                    MultivariatePolynomial::parse(text, names::<14>()).expect("parses");
                crate::grobner::differential::polynomial_to_string(
                    &polynomial,
                    &names::<14>(),
                    GREVLEX,
                )
            })
            .collect();
        let point = super::planted_point::<14, F>();
        let direct: BTreeSet<String> = crate::grobner::benchmark_systems::planted::<14, F>(&point)
            .iter()
            .map(|p| crate::grobner::differential::polynomial_to_string(p, &names::<14>(), GREVLEX))
            .collect();
        assert_eq!(
            parsed, direct,
            "a fourteen-variable rung does not survive the text round trip"
        );
    }

    /// Every planted rung's known solution satisfies the system **as text**, after a round trip.
    ///
    /// The `KnownSolution` evidence, and the reason it is strong for a cross-library corpus: an
    /// engine whose parser read the text differently will not vanish at the point, and that is
    /// detectable without the engine computing a basis. Checking it after re-parsing the rendered
    /// generators is what makes it a statement about the bytes every engine is handed, rather than
    /// about the polynomials this crate holds in memory.
    #[test]
    fn test_every_planted_rungs_known_solution_satisfies_the_rendered_text() {
        fn check<const N: usize>(name: &str) {
            let built = instance(name, REFERENCE_CHARACTERISTIC, GREVLEX).expect("in the ladder");
            let parsed: Vec<MultivariatePolynomial<N, F>> = built
                .system
                .iter()
                .map(|text| MultivariatePolynomial::parse(text, names::<N>()).expect("parses"))
                .collect();
            let point = super::planted_point::<N, F>();
            assert!(
                satisfies(&parsed, &point),
                "{}'s planted point does not satisfy its own rendered system",
                name
            );
        }
        check::<6>("mq-planted-6");
        check::<10>("mq-planted-10");
        check::<14>("mq-planted-14");
    }

    /// A planted rung's point is **not** a solution of a different rung's system.
    ///
    /// Guards the check above being vacuous. A system that vanished everywhere, or a point of all
    /// zeros against a system with no constant term, would satisfy the test without the
    /// construction meaning anything.
    #[test]
    fn test_a_planted_point_is_specific_to_its_own_system() {
        let six = instance("mq-planted-6", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
        let parsed: Vec<MultivariatePolynomial<6, F>> = six
            .system
            .iter()
            .map(|text| MultivariatePolynomial::parse(text, names::<6>()).expect("parses"))
            .collect();

        let mut wrong = super::planted_point::<6, F>();
        wrong[0] += F::one();
        assert!(
            !satisfies(&parsed, &wrong),
            "a perturbed point still satisfies the system, so the check proves nothing"
        );

        let zeros = [F::zero(); 6];
        assert!(
            !satisfies(&parsed, &zeros),
            "the all-zero point satisfies the system, so it has no constant terms"
        );
    }

    /// Every family licenses a timing and records external evidence.
    #[test]
    fn test_every_family_licenses_a_timing_and_records_corroboration() {
        for entry in ladder() {
            assert!(
                entry.equivalence.licenses_timing(),
                "{} should license a timing",
                entry.name
            );
            assert!(
                entry.equivalence.is_corroborated(),
                "{} has a live oracle",
                entry.name
            );
        }

        // The two field facts the table above rests on. `const` assertions rather than runtime
        // ones because both are compile-time constants, so a change to either prime should fail
        // the build rather than wait for this test to be run.
        const {
            assert!(
                KOALABEAR_CHARACTERISTIC < REFERENCE_CHARACTERISTIC,
                "KoalaBear must sit below the comparands' ceiling for a system over it to be \
                 comparable at all"
            )
        };
        const {
            assert!(
                WIDE_64_CHARACTERISTIC > REFERENCE_CHARACTERISTIC,
                "the wide field's weaker corroboration rests on its prime being above the \
                 four-way band"
            )
        };
    }

    /// The corroboration bands follow from the engine ceilings, not from prose.
    ///
    /// The capability boundary as arithmetic, checked at each real field Zeebra uses. A corrected
    /// ceiling then corrects every statement depending on it, which is the point of deriving this
    /// rather than writing it down. The error being guarded is the one that reached a draft of the
    /// report: asserting that *no* engine reaches `2^64 - 353` when Groebner.jl does, which
    /// confuses representability with corroboration.
    #[test]
    fn test_the_corroboration_bands_follow_from_the_engine_ceilings() {
        // Four-way: every engine reaches it.
        assert_eq!(
            corroboration(KOALABEAR_CHARACTERISTIC),
            Corroboration::FourWay
        );
        assert_eq!(
            corroboration(REFERENCE_CHARACTERISTIC),
            Corroboration::FourWay
        );
        assert_eq!(corroboration(ceilings::MSOLVE - 1), Corroboration::FourWay);

        // Two-way: Groebner.jl and Sagebrush, neither checkable against a third.
        assert_eq!(corroboration(ceilings::MSOLVE), Corroboration::TwoWay);
        assert_eq!(corroboration(1 << 40), Corroboration::TwoWay);
        assert_eq!(
            corroboration(ceilings::SAGEBRUSH - 1),
            Corroboration::TwoWay
        );

        // Sole engine: Groebner.jl alone. Goldilocks and 2^64 - 353 are both here.
        assert_eq!(
            corroboration(ceilings::SAGEBRUSH),
            Corroboration::SoleEngine
        );
        assert_eq!(
            corroboration(WIDE_64_CHARACTERISTIC),
            Corroboration::SoleEngine
        );
        assert_eq!(
            corroboration(0xFFFF_FFFF_0000_0001),
            Corroboration::SoleEngine,
            "Goldilocks"
        );

        // Triangulable only where at least two external engines reach the field.
        assert!(corroboration(REFERENCE_CHARACTERISTIC).can_triangulate());
        assert!(corroboration(1 << 40).can_triangulate());
        assert!(!corroboration(WIDE_64_CHARACTERISTIC).can_triangulate());

        assert_eq!(corroboration(REFERENCE_CHARACTERISTIC).engines(), 4);
        assert_eq!(corroboration(WIDE_64_CHARACTERISTIC).engines(), 1);
    }

    /// Corroboration is **task-specific**, and only the basis task is wide.
    ///
    /// The case that matters most for #263: the conversion stage is where Zeebra's only measured
    /// cross-library deficit lies, and it has **two** external engines below `2^31` and **none**
    /// above. Reading a basis band as a conversion band would overstate what can check a future
    /// conversion row at 2^64 - 353 by four engines to zero.
    ///
    /// The roster this pins, each from the engine's own `supports`:
    ///
    /// | task | engines | why the others are out |
    /// |---|---|---|
    /// | basis | all four | — |
    /// | conversion | Singular, Sagebrush | msolve has **no lex order**; Groebner.jl 0.10.11 has **no FGLM** |
    /// | eliminant | msolve, Singular | neither Sagebrush nor Groebner.jl has the task at all |
    #[test]
    fn test_corroboration_is_task_specific_and_only_the_basis_is_wide() {
        // Below 2^31 every engine does a basis; only two do a conversion.
        assert_eq!(
            corroboration_for(Task::ReducedGrobnerBasis, REFERENCE_CHARACTERISTIC),
            Corroboration::FourWay
        );
        assert_eq!(
            corroboration_for(Task::LexBasisByConversion, REFERENCE_CHARACTERISTIC),
            Corroboration::TwoWay,
            "Singular and Sagebrush convert; msolve has no lex order and Groebner.jl no FGLM"
        );

        // Above 2^31 a basis keeps two engines; a conversion has none at all. Sagebrush's FGLM cap
        // is `2^31`, an eighth of its basis bound, and Singular stops there too.
        assert_eq!(
            corroboration_for(Task::ReducedGrobnerBasis, 1 << 40),
            Corroboration::TwoWay
        );
        assert_eq!(
            corroboration_for(Task::LexBasisByConversion, 1 << 40),
            Corroboration::None,
            "no external engine converts above 2^31"
        );
        assert!(!corroboration_for(Task::LexBasisByConversion, 1 << 40).can_triangulate());

        // At 2^64 - 353 the basis is sole-engine and the conversion has nothing — which is a
        // stronger statement than the band alone, and the reason the two are separate functions.
        assert_eq!(
            corroboration_for(Task::ReducedGrobnerBasis, WIDE_64_CHARACTERISTIC),
            Corroboration::SoleEngine
        );
        assert_eq!(
            corroboration_for(Task::LexBasisByConversion, WIDE_64_CHARACTERISTIC),
            Corroboration::None
        );

        // The eliminant collapses earlier still: msolve's bound is below a tenth of its basis one,
        // and the corpus reference prime is already above it — leaving Singular alone.
        const {
            assert!(
                ceilings::MSOLVE_ELIMINANT < ceilings::MSOLVE,
                "the eliminant collapse rests on msolve's two bounds differing"
            )
        };
        assert_eq!(
            corroboration_for(Task::UnivariateEliminant, REFERENCE_CHARACTERISTIC),
            Corroboration::SoleEngine,
            "msolve is out above its eliminant bound and only Singular has the task"
        );

        // Nothing offers the solution tasks at any field — the unanimous gap #263 reports.
        for task in [Task::OneFiniteFieldSolution, Task::AllFiniteFieldSolutions] {
            assert_eq!(
                corroboration_for(task, REFERENCE_CHARACTERISTIC),
                Corroboration::None,
                "{} should have no comparand at any field",
                task.tag()
            );
        }
    }

    /// Wide planted rungs freeze their field, digest, dimension and live oracle provenance.
    #[test]
    fn test_wide_planted_rungs_have_frozen_live_oracle_provenance() {
        let wide: Vec<_> = ladder()
            .into_iter()
            .filter(|entry| entry.family == "mq-planted-wide")
            .collect();
        assert_eq!(wide.len(), 3);
        for (entry, n) in wide.iter().zip([6, 10, 14]) {
            assert_eq!(entry.name, format!("mq-planted-wide-{n}"));
            assert_eq!(entry.quotient_dimension, Some(1 << n));
            assert!(matches!(
                entry.equivalence,
                super::Equivalence::LiveOracle {
                    tool: "Groebner.jl"
                }
            ));
            assert_eq!(entry.digests.len(), 1);
            let built = instance(entry.name, WIDE_64_CHARACTERISTIC, GREVLEX).expect("builds");
            assert_eq!(built.field.characteristic, WIDE_64_CHARACTERISTIC);
            assert_eq!(built.variable_count(), n);
            assert_eq!(
                entry.digest_at(WIDE_64_CHARACTERISTIC),
                Some(built.digest().as_str())
            );
            assert_eq!(entry.digest_at(REFERENCE_CHARACTERISTIC), None);
            use crate::grobner::external::{ExternalSolver, ZeebraSolver};
            assert_eq!(
                ZeebraSolver::new().supports(&built, Task::ReducedGrobnerBasis),
                crate::grobner::external::Support::Yes
            );
        }
        assert!(super::PUBLISHED_CHARACTERISTICS.contains(&WIDE_64_CHARACTERISTIC));
    }

    /// The newer wide-field adapters support these rungs, so Julia is not the sole comparand.
    #[test]
    fn test_wide_planted_rungs_have_multiple_current_external_comparands() {
        use crate::grobner::external::{
            ExternalSolver, GrobxSolver, GroebnerRsSolver, SylvesterSolver,
        };
        let scratch =
            std::env::temp_dir().join(format!("wide-planted-capabilities-{}", std::process::id()));
        let rust = GroebnerRsSolver::new("not-invoked", scratch.join("rust")).expect("scratch");
        let grobx = GrobxSolver::new(
            "not-invoked",
            scratch.join("grobx"),
            super::super::grobx::Mode::Raw,
        )
        .expect("scratch");
        let sylvester = SylvesterSolver::new(
            "not-invoked",
            scratch.join("sylvester"),
            super::super::sylvester::Mode::Raw,
        )
        .expect("scratch");
        for n in [6, 10, 14] {
            let built = instance(
                &format!("mq-planted-wide-{n}"),
                WIDE_64_CHARACTERISTIC,
                GREVLEX,
            )
            .expect("builds");
            assert!(rust
                .supports(&built, Task::ReducedGrobnerBasis)
                .is_supported());
            assert!(grobx
                .supports(&built, Task::ReducedGrobnerBasis)
                .is_supported());
            assert!(!sylvester
                .supports(&built, Task::ReducedGrobnerBasis)
                .is_supported());
        }
        std::fs::remove_dir_all(scratch).expect("remove scratch");
    }

    /// Every wide planted system vanishes at its declared nonzero planted point.
    #[test]
    fn test_wide_planted_systems_contain_the_declared_solution() {
        fn check<const N: usize>() {
            type Wide = crate::fields::PrimeFieldElement64<WIDE_64_CHARACTERISTIC>;
            let built = instance(
                &format!("mq-planted-wide-{N}"),
                WIDE_64_CHARACTERISTIC,
                GREVLEX,
            )
            .expect("builds");
            let parsed: Vec<MultivariatePolynomial<N, Wide>> = built
                .system
                .iter()
                .map(|text| MultivariatePolynomial::parse(text, names::<N>()).expect("parses"))
                .collect();
            assert!(satisfies(&parsed, &super::planted_point::<N, Wide>()));
            assert!(!satisfies(&parsed, &[Wide::zero(); N]));
            let requested_narrow = instance(&built.name, REFERENCE_CHARACTERISTIC, GREVLEX)
                .expect("fixed-field family builds");
            assert_eq!(requested_narrow, built);
        }
        check::<6>();
        check::<10>();
        check::<14>();
    }

    /// All four wide-field engines return identical complete reduced bases on every wide rung.
    #[test]
    #[ignore = "requires provisioned Groebner.jl; run under the benchmark lock"]
    fn test_wide_planted_live_groebner_jl_agrees_on_complete_bases() {
        use crate::{
            grobner::external::{ExternalSolver, GroebnerJlSolver, Limits, ZeebraSolver},
            util::Json,
        };
        let scratch =
            std::env::temp_dir().join(format!("wide-planted-live-{}", std::process::id()));
        let mut julia = GroebnerJlSolver::from_env(&scratch).expect("provisioned Julia");
        let version = julia.probe_version().expect("Julia version");
        let mut rust = crate::grobner::external::GroebnerRsSolver::from_env(scratch.join("rust"))
            .expect("Rust driver");
        let rust_version = rust.probe_version().expect("Rust driver version");
        let mut grobx = crate::grobner::external::GrobxSolver::from_env(
            scratch.join("grobx"),
            super::super::grobx::Mode::Raw,
        )
        .expect("grobx driver");
        let grobx_version = grobx.probe_version().expect("grobx driver version");
        let limits = Limits::wall(std::time::Duration::from_secs(60))
            .with_workers(1)
            .with_max_rss_bytes(2 * 1024 * 1024 * 1024);
        // Very short native children may exit before Supervisor samples RSS; the driver snapshots
        // are retained, but an optional supervisor RSS cap cannot be asserted for those processes.
        let native_limits = Limits::wall(std::time::Duration::from_secs(60)).with_workers(1);
        let mut artifacts = Vec::new();
        for entry in ladder()
            .into_iter()
            .filter(|entry| entry.family == "mq-planted-wide")
        {
            let built = instance(entry.name, WIDE_64_CHARACTERISTIC, GREVLEX).expect("builds");
            let ours = ZeebraSolver::new().run(&built, Task::ReducedGrobnerBasis, &limits);
            let theirs = julia.run(&built, Task::ReducedGrobnerBasis, &limits);
            let ours = ours.status.answer().expect("Zeebra basis completes");
            let theirs = theirs.status.answer().expect("Groebner.jl basis completes");
            let our_basis = ours.basis.as_ref().expect("complete Zeebra basis");
            let their_basis = theirs.basis.as_ref().expect("complete Julia basis");
            super::super::contract::generators_agree(
                our_basis,
                their_basis,
                WIDE_64_CHARACTERISTIC,
            )
            .expect("every coefficient of the complete reduced bases agrees");
            assert_eq!(
                theirs.invariants.quotient_dimension,
                entry.quotient_dimension.map(|d| d as usize)
            );
            assert!(ours.invariants.agree(&theirs.invariants).is_empty());
            let rust_report = rust.run(&built, Task::ReducedGrobnerBasis, &native_limits);
            let grobx_report = grobx.run(&built, Task::ReducedGrobnerBasis, &native_limits);
            let rust_basis = rust_report
                .status
                .answer()
                .expect("Rust driver completes")
                .basis
                .as_ref()
                .expect("complete Rust basis");
            let grobx_basis = grobx_report
                .status
                .answer()
                .expect("grobx completes")
                .basis
                .as_ref()
                .expect("complete grobx basis");
            for basis in [rust_basis, grobx_basis] {
                super::super::contract::generators_agree(our_basis, basis, WIDE_64_CHARACTERISTIC)
                    .expect("complete reduced basis agrees with Zeebra");
            }
            artifacts.push(Json::object([
                ("problem", Json::string(entry.name)),
                (
                    "groebner_rs_basis",
                    Json::Array(rust_basis.iter().map(Json::string).collect()),
                ),
                (
                    "grobx_basis",
                    Json::Array(grobx_basis.iter().map(Json::string).collect()),
                ),
                ("input_digest", Json::string(built.digest())),
                (
                    "input",
                    Json::Array(built.system.iter().map(Json::string).collect()),
                ),
                (
                    "zeebra_basis",
                    Json::Array(our_basis.iter().map(Json::string).collect()),
                ),
                (
                    "groebner_jl_basis",
                    Json::Array(their_basis.iter().map(Json::string).collect()),
                ),
            ]));
        }
        fn retained_outputs(path: &std::path::Path, root: &std::path::Path) -> Vec<Json> {
            let mut entries: Vec<_> = std::fs::read_dir(path)
                .expect("scratch directory")
                .map(|entry| entry.expect("scratch entry").path())
                .collect();
            entries.sort();
            let mut outputs = Vec::new();
            for path in entries {
                if path.is_dir() {
                    outputs.extend(retained_outputs(&path, root));
                } else if matches!(
                    path.extension().and_then(|ext| ext.to_str()),
                    Some("json" | "out")
                ) {
                    outputs.push(Json::object([
                        (
                            "path",
                            Json::string(
                                path.strip_prefix(root)
                                    .expect("relative artifact")
                                    .to_string_lossy(),
                            ),
                        ),
                        (
                            "content",
                            Json::string(std::fs::read_to_string(&path).expect("text artifact")),
                        ),
                    ]));
                }
            }
            outputs
        }
        let driver_artifacts = retained_outputs(&scratch, &scratch);
        println!("{}", Json::object([
            ("driver_artifacts", Json::Array(driver_artifacts)),
            ("limits", Json::string("60 s per child, one worker; Julia 2 GiB RSS cap; native drivers have no optional RSS cap because they can exit before the supervisor's first sample")),
            ("verification", Json::string("complete monic reduced bases agree coefficient for coefficient; separate verification run, no timing claim")),
            ("julia_version", Json::string(format!("{version:?}"))),
            ("groebner_rs_version", Json::string(format!("{rust_version:?}"))),
            ("grobx_version", Json::string(format!("{grobx_version:?}"))),
            ("attempts", Json::Array(artifacts)),
        ]).to_json());
        std::fs::remove_dir_all(scratch).expect("remove scratch");
    }

    /// The five public families each record timing evidence.
    #[test]
    fn test_the_corpus_covers_five_families_each_with_recorded_evidence() {
        let families: BTreeSet<&str> = ladder().iter().map(|entry| entry.family).collect();
        assert_eq!(
            families,
            BTreeSet::from([
                "cyclic",
                "katsura",
                "mq-planted",
                "mq-planted-wide",
                "mq-random"
            ]),
        );
        // Each kind of evidence is actually exercised, so none of the vocabulary is dead.
        let kinds: BTreeSet<&str> = ladder()
            .iter()
            .map(|entry| entry.equivalence.tag())
            .collect();
        for expected in ["comparand-file", "known-solution", "live-oracle"] {
            assert!(kinds.contains(expected), "no family uses {}", expected);
        }
        // `no-comparand` is deliberately unused by the ladder: it is for Zeebra's 254/255-bit
        // fields, where no surveyed engine reaches, and no rung sits at one of those.
        assert!(
            !kinds.contains("no-comparand"),
            "a ladder rung claims no comparand; check it is not really a sole-comparand row"
        );
    }

    /// A dense planted MQ row has 2n generators, each carrying every nonconstant monomial of degree
    /// at most two with a nonzero coefficient, and every generator vanishes at the seed's point.
    #[test]
    fn test_a_dense_planted_mq_row_is_full_and_vanishes_at_its_point() {
        use crate::{fields::Zp31, FiniteField};
        let row = dense_mq_instance(5, 7, 31, GREVLEX, true);
        assert_eq!(row.variable_count(), 5);
        assert_eq!(row.system.len(), 10, "m = 2n");
        let point: [Zp31; 5] = {
            let drawn = dense_mq_point(5, 7, 31);
            std::array::from_fn(|i| Zp31::new(drawn[i]))
        };
        let parsed: Vec<MultivariatePolynomial<5, Zp31>> = row
            .system
            .iter()
            .map(|text| MultivariatePolynomial::parse(text, names::<5>()).expect("parses"))
            .collect();
        for p in &parsed {
            let nonconstant = p
                .terms()
                .keys()
                .filter(|m| m.exponents().iter().sum::<u32>() > 0)
                .count();
            assert_eq!(nonconstant, 20, "every x_i and x_i x_j (i <= j): 5 + 15");
        }
        assert!(satisfies(&parsed, &point), "the planted point is a zero");
        assert!(row
            .transformation
            .as_deref()
            .unwrap_or_default()
            .contains("seed 7"));
    }

    /// A dense MQ row is a function of its seed: the same seed reproduces its digest, a different
    /// seed or the unplanted variant does not, and the unplanted variant misses the planted point.
    #[test]
    fn test_a_dense_mq_row_is_determined_by_its_seed_and_variant() {
        use crate::{fields::Zp31, FiniteField};
        let once = dense_mq_instance(4, 3, 31, GREVLEX, true);
        let twice = dense_mq_instance(4, 3, 31, GREVLEX, true);
        let other = dense_mq_instance(4, 4, 31, GREVLEX, true);
        let unplanted = dense_mq_instance(4, 3, 31, GREVLEX, false);
        assert_eq!(once.digest(), twice.digest());
        assert_ne!(once.digest(), other.digest());
        assert_ne!(once.digest(), unplanted.digest());
        assert_eq!(unplanted.family, "mq-dense-unplanted");
        let point: [Zp31; 4] = {
            let drawn = dense_mq_point(4, 3, 31);
            std::array::from_fn(|i| Zp31::new(drawn[i]))
        };
        let parsed: Vec<MultivariatePolynomial<4, Zp31>> = unplanted
            .system
            .iter()
            .map(|text| MultivariatePolynomial::parse(text, names::<4>()).expect("parses"))
            .collect();
        assert!(!satisfies(&parsed, &point));
    }

    /// #945's rows keep their exact text: these digests were taken before the shaped generator
    /// existed, and every study that names `mq-dense-N-sS` depends on them.
    #[test]
    fn test_dense_mq_digests_are_pinned() {
        assert_eq!(
            dense_mq_instance(5, 7, 31, GREVLEX, true).digest(),
            "2e9c6040aac20726685e933848175a3db80aa8872efe24f912cf19758b0f9076"
        );
        assert_eq!(
            dense_mq_instance(4, 3, 32003, GREVLEX, false).digest(),
            "54bb718396095d5342e8c505cc1a66a1fd5e0d0c20ace033bdb5002bad2fe273"
        );
    }

    /// At `m = 2n` and full density the shaped generator is #945's row, name and provenance
    /// included.
    #[test]
    fn test_the_shaped_generator_at_2n_and_full_density_is_the_dense_row() {
        for planted in [true, false] {
            let dense = dense_mq_instance(6, 11, 31, GREVLEX, planted);
            let shaped = dense_mq_shaped(6, 12, 1000, 11, 31, GREVLEX, planted);
            assert_eq!(shaped.digest(), dense.digest());
            assert_eq!(shaped.name, dense.name);
            assert_eq!(shaped.family, dense.family);
            assert_eq!(shaped.transformation, dense.transformation);
        }
    }

    /// A shaped row has `m` generators, a planted one vanishes at the seed's point, and rows that
    /// differ only in `m` share their leading generators, so an `m/n` sweep is nested.
    #[test]
    fn test_a_shaped_dense_row_has_m_generators_and_nests_in_m() {
        use crate::{fields::Zp31, FiniteField};
        let point: [Zp31; 6] = {
            let drawn = dense_mq_point(6, 5, 31);
            std::array::from_fn(|i| Zp31::new(drawn[i]))
        };
        for density in [1000, 500] {
            let narrow = dense_mq_shaped(6, 9, density, 5, 31, GREVLEX, true);
            let wide = dense_mq_shaped(6, 18, density, 5, 31, GREVLEX, true);
            assert_eq!(narrow.system.len(), 9);
            assert_eq!(wide.system.len(), 18);
            assert_eq!(narrow.system[..], wide.system[..9], "density {density}");
            assert_ne!(narrow.name, wide.name);
            let parsed: Vec<MultivariatePolynomial<6, Zp31>> = wide
                .system
                .iter()
                .map(|text| MultivariatePolynomial::parse(text, names::<6>()).expect("parses"))
                .collect();
            assert!(satisfies(&parsed, &point), "density {density}");
        }
    }

    /// At half density about half the nonconstant monomials survive, every generator stays
    /// quadratic, and the density is part of the row's name.
    #[test]
    fn test_a_half_density_row_keeps_about_half_its_terms() {
        use crate::fields::Zp31;
        let row = dense_mq_shaped(8, 16, 500, 2, 31, GREVLEX, true);
        let parsed: Vec<MultivariatePolynomial<8, Zp31>> = row
            .system
            .iter()
            .map(|text| MultivariatePolynomial::parse(text, names::<8>()).expect("parses"))
            .collect();
        let full = 8 + 8 * 9 / 2;
        let mut kept = 0;
        for p in &parsed {
            let degrees: Vec<u32> = p
                .terms()
                .keys()
                .map(|m| m.exponents().iter().sum::<u32>())
                .collect();
            assert_eq!(degrees.iter().max(), Some(&2), "still quadratic");
            kept += degrees.iter().filter(|&&d| d > 0).count();
        }
        let share = kept as f64 / (16 * full) as f64;
        assert!((0.4..0.6).contains(&share), "kept {share}");
        assert!(row.name.contains("d500"), "{}", row.name);
    }

    /// #1731: a dense planted row over a 64-bit prime vanishes at its seed's point.
    #[test]
    fn test_a_dense_planted_row_over_a_64_bit_prime_vanishes_at_its_point() {
        use crate::{fields::PrimeFieldElement64, FiniteField};
        fn check<const P: u64>() {
            let row = dense_mq_instance(4, 9, P, GREVLEX, true);
            let drawn = dense_mq_point(4, 9, P);
            let point: [PrimeFieldElement64<P>; 4] =
                std::array::from_fn(|i| PrimeFieldElement64::<P>::new(drawn[i]));
            let parsed: Vec<MultivariatePolynomial<4, PrimeFieldElement64<P>>> = row
                .system
                .iter()
                .map(|text| MultivariatePolynomial::parse(text, names::<4>()).expect("parses"))
                .collect();
            assert_eq!(parsed.len(), 8);
            assert!(
                satisfies(&parsed, &point),
                "the planted point is a zero at {P}"
            );
        }
        check::<18446744069414584321>();
        check::<18446744073709551557>();
    }

    /// #1731: over GF(2) a half-density planted row is a uniform random quadratic system through
    /// its point, and it still vanishes there.
    #[test]
    fn test_a_half_density_row_over_gf2_vanishes_at_its_point() {
        use crate::{fields::Zp2, FiniteField};
        let row = dense_mq_shaped(8, 16, 500, 3, 2, GREVLEX, true);
        let drawn = dense_mq_point(8, 3, 2);
        let point: [Zp2; 8] = std::array::from_fn(|i| Zp2::new(drawn[i]));
        let parsed: Vec<MultivariatePolynomial<8, Zp2>> = row
            .system
            .iter()
            .map(|text| MultivariatePolynomial::parse(text, names::<8>()).expect("parses"))
            .collect();
        assert_eq!(parsed.len(), 16);
        assert!(satisfies(&parsed, &point), "the planted point is a zero");
        let distinct: std::collections::BTreeSet<&String> = row.system.iter().collect();
        assert!(
            distinct.len() > 8,
            "the generators are not one repeated polynomial"
        );
    }

    /// #1731: at full density GF(2) has one coefficient choice, so every generator would be the
    /// same polynomial up to its constant; the row is refused.
    #[test]
    #[should_panic(expected = "full density")]
    fn test_a_full_density_row_over_gf2_is_refused() {
        dense_mq_instance(6, 1, 2, GREVLEX, true);
    }

    /// A random MQ rung is reproducible from its name alone, and is genuinely quadratic.
    ///
    /// The seed is part of the dispatcher, so two calls agree; and the generated system has to be
    /// degree two or it is not an MQ instance, which cancellation could in principle undo.
    #[test]
    fn test_a_random_mq_rung_is_reproducible_and_quadratic() {
        let once = instance("mq-random-6", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
        let twice = instance("mq-random-6", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
        assert_eq!(once.digest(), twice.digest(), "the seed is not pinned");
        assert_eq!(once.variable_count(), 6);
        assert_eq!(once.system.len(), 6, "square, which is what MQ means here");

        let parsed: Vec<MultivariatePolynomial<6, F>> = once
            .system
            .iter()
            .map(|text| MultivariatePolynomial::parse(text, names::<6>()).expect("parses"))
            .collect();
        let degree = parsed
            .iter()
            .flat_map(|p| p.terms().keys())
            .map(|m| m.exponents().iter().sum::<u32>())
            .max()
            .expect("a nonzero system");
        assert_eq!(degree, 2, "a random MQ rung must be quadratic, not linear");

        // The transformation records the seed, so a reader can reproduce it outside this module.
        assert!(
            once.transformation
                .as_deref()
                .unwrap_or_default()
                .contains("seed 6"),
            "{:?}",
            once.transformation
        );
    }

    /// Every ladder entry's frozen digest is the digest the generator actually produces.
    ///
    /// The pin. A failure here means the generated system changed, which means every figure ever
    /// taken against the old digest is a figure about a different problem — so this test failing
    /// is the point of the `digest` field, and the fix is to decide whether the change was
    /// intended before updating the constant.
    #[test]
    fn test_the_manifest_is_frozen() {
        let mut drift: Vec<String> = Vec::new();
        for characteristic in super::PUBLISHED_CHARACTERISTICS {
            for entry in ladder() {
                if entry.digest_at(characteristic).is_none() {
                    continue;
                }
                let built = instance(entry.name, characteristic, GREVLEX).expect("builds");
                let frozen = entry.digest_at(built.field.characteristic);
                // A rung the corpus does not publish at this characteristic has nothing to drift
                // from. `test_the_publication_matrix_is_frozen` is what stops a digest being
                // dropped and silently reread as "not published here".
                if frozen.is_none() {
                    continue;
                }
                if frozen != Some(built.digest().as_str()) {
                    // Collected rather than asserted one at a time: a generator change moves every
                    // rung at once, and a reader fixing it needs the whole list.
                    drift.push(format!(
                        "  {} at {}: frozen {:?}, built {}",
                        entry.name,
                        built.field.characteristic,
                        frozen,
                        built.digest()
                    ));
                }
            }
        }
        assert!(
            drift.is_empty(),
            "generated systems no longer match their frozen digests:\n{}",
            drift.join("\n")
        );
    }

    /// Which rungs are published at which characteristic, asserted per family.
    ///
    /// The gate [`PUBLISHED_CHARACTERISTICS`] records, now that publication is per rung: a figure
    /// may be quoted at a characteristic only where that rung's identity is pinned there. Written
    /// as an explicit matrix rather than derived, because the two failures it has to catch are
    /// opposites — a rung with a digest at a field the corpus does not publish is an identity
    /// nothing checks, and a *dropped* digest would otherwise read as the honest statement "not
    /// published here" and silently retire a published row.
    #[test]
    fn test_the_publication_matrix_is_frozen() {
        for entry in ladder() {
            let expected: BTreeSet<u64> = match entry.family {
                // Cyclic alone is published in characteristic two: its invariants there are
                // measured, where Katsura's and planted MQ's are not the generic ones at all.
                "cyclic" => [
                    super::BINARY_CHARACTERISTIC,
                    SMALL_PRIME_CHARACTERISTIC,
                    REFERENCE_CHARACTERISTIC,
                ]
                .into_iter()
                .collect(),
                "mq-planted-wide" => [WIDE_64_CHARACTERISTIC].into_iter().collect(),
                "katsura" | "mq-random" | "mq-planted" => {
                    [SMALL_PRIME_CHARACTERISTIC, REFERENCE_CHARACTERISTIC]
                        .into_iter()
                        .collect()
                }
                other => panic!("{} has no recorded publication policy", other),
            };
            let frozen: BTreeSet<u64> = entry.digests.iter().map(|(field, _)| *field).collect();
            assert_eq!(
                frozen, expected,
                "{} is not published where its family says it is",
                entry.name
            );

            // And every field it is published at is one it genuinely builds over, so a digest
            // cannot pin an instance that does not exist.
            for (field, _) in entry.digests {
                let built = instance(entry.name, *field, GREVLEX)
                    .unwrap_or_else(|| panic!("{} does not build at {}", entry.name, field));
                assert_eq!(
                    built.field.characteristic, *field,
                    "{}'s digest at {} pins an instance declaring another field",
                    entry.name, field
                );
            }
        }
    }

    /// Characteristic two is published for Cyclic and generated-only for every other family.
    #[test]
    fn test_characteristic_two_is_published_for_cyclic_alone() {
        for entry in ladder() {
            let published = entry.digest_at(super::BINARY_CHARACTERISTIC).is_some();
            assert_eq!(
                published,
                entry.family == "cyclic",
                "{} is published at GF(2): {}",
                entry.name,
                published
            );
            // Generated-but-not-published is still a buildable instance for every const-generic
            // family, which is what makes the middle tier honest rather than absent.
            if entry.family != "poseidon" && entry.family != "anemoi" {
                assert!(
                    instance(entry.name, super::BINARY_CHARACTERISTIC, GREVLEX).is_some(),
                    "{} does not build at GF(2)",
                    entry.name
                );
            }
        }
    }

    /// Characteristic two moves Cyclic's invariants, so the corpus records them per characteristic.
    #[test]
    fn test_the_cyclic_invariants_degenerate_in_characteristic_two() {
        let at = |name: &str| {
            ladder()
                .into_iter()
                .find(|entry| entry.name == name)
                .expect("in the ladder")
        };

        // cyclic-6: zero-dimensional with D = 156 generically, Krull dimension 2 at GF(2).
        let six = at("cyclic-6");
        assert!(six.zero_dimensional_at(REFERENCE_CHARACTERISTIC));
        assert_eq!(
            six.quotient_dimension_at(REFERENCE_CHARACTERISTIC),
            Some(156)
        );
        assert!(!six.zero_dimensional_at(super::BINARY_CHARACTERISTIC));
        assert_eq!(
            six.quotient_dimension_at(super::BINARY_CHARACTERISTIC),
            None
        );
        assert_eq!(
            super::degeneracy("cyclic-6", super::BINARY_CHARACTERISTIC)
                .expect("recorded")
                .krull_dimension,
            2
        );

        // cyclic-7: still zero-dimensional, but 728 rather than the proved 924.
        let seven = at("cyclic-7");
        assert_eq!(
            seven.quotient_dimension_at(REFERENCE_CHARACTERISTIC),
            Some(924)
        );
        assert!(seven.zero_dimensional_at(super::BINARY_CHARACTERISTIC));
        assert_eq!(
            seven.quotient_dimension_at(super::BINARY_CHARACTERISTIC),
            Some(728)
        );

        // cyclic-5 is not degenerate, which is why it has no entry.
        assert!(super::degeneracy("cyclic-5", super::BINARY_CHARACTERISTIC).is_none());
        assert_eq!(
            at("cyclic-5").quotient_dimension_at(super::BINARY_CHARACTERISTIC),
            Some(70)
        );
    }

    /// `cyclic-10`'s recorded Krull dimension at GF(2) is **Steel's published 4**, and at the
    /// reference prime the same rung is zero-dimensional with his other published value, 34940.
    ///
    /// The one externally published number on Steel's page about an ideal Zeebra generates, and the
    /// reason #427 existed. Asserted as a *record* here; the measurement that produced it is in
    /// `docs/research/classical-benchmarks.md` §10.5.
    #[test]
    fn test_cyclic_10_carries_steels_published_dimension_at_each_characteristic() {
        let ten = ladder()
            .into_iter()
            .find(|entry| entry.name == "cyclic-10")
            .expect("in the ladder");

        // GF(2): a Krull dimension, and positive — so there is no finite quotient to count.
        assert_eq!(
            super::degeneracy("cyclic-10", super::BINARY_CHARACTERISTIC)
                .expect("recorded")
                .krull_dimension,
            4,
            "Steel's GF(2) note states the ideal has dimension 4"
        );
        assert!(!ten.zero_dimensional_at(super::BINARY_CHARACTERISTIC));
        assert_eq!(
            ten.quotient_dimension_at(super::BINARY_CHARACTERISTIC),
            None,
            "a positive-dimensional ideal has no finite quotient dimension"
        );

        // The reference prime: zero-dimensional, with the vector-space dimension Steel states for
        // GF(32003). The two published numbers are different quantities about the same rung.
        assert!(ten.zero_dimensional_at(REFERENCE_CHARACTERISTIC));
        assert_eq!(
            ten.quotient_dimension_at(REFERENCE_CHARACTERISTIC),
            Some(34940)
        );
    }

    /// Backelin's squarefree criterion predicts the dimension class only away from characteristic
    /// two, where `cyclic-6` is squarefree and positive-dimensional all the same.
    #[test]
    fn test_backelins_criterion_does_not_survive_the_reduction_mod_two() {
        let six = ladder()
            .into_iter()
            .find(|entry| entry.name == "cyclic-6")
            .expect("in the ladder");
        // 6 = 2 * 3 is squarefree, so the theorem predicts zero-dimensional — and does, generically.
        assert!(six.zero_dimensional_at(REFERENCE_CHARACTERISTIC));
        assert!(six.zero_dimensional_at(SMALL_PRIME_CHARACTERISTIC));
        // At GF(2) it is not, so the criterion is a characteristic-zero statement.
        assert!(!six.zero_dimensional_at(super::BINARY_CHARACTERISTIC));
    }

    /// No published row adjoins the field equations, so every row names Steel's ideal.
    #[test]
    fn test_no_published_row_carries_a_field_equation_transformation() {
        for characteristic in super::PUBLISHED_CHARACTERISTICS {
            for entry in ladder() {
                if entry.digest_at(characteristic).is_none() {
                    continue;
                }
                let built = instance(entry.name, characteristic, GREVLEX).expect("builds");
                if entry.digest_at(built.field.characteristic).is_none() {
                    continue;
                }
                let transformation = built.transformation.unwrap_or_default();
                assert!(
                    !transformation.contains("field equation"),
                    "{} at {} adjoins the field equations, which is a different ideal",
                    entry.name,
                    characteristic
                );
            }
        }
    }

    /// `GF(32003)` is a published characteristic, and its rungs are a different ideal.
    ///
    /// The corpus-identity half of #426: a small-prime row is not the same problem measured under
    /// another parameter, it is another problem — which is why it needs its own frozen digest and
    /// why `speedup_over` refuses to compare the two.
    #[test]
    fn test_the_small_prime_is_a_second_published_identity() {
        assert!(super::PUBLISHED_CHARACTERISTICS.contains(&SMALL_PRIME_CHARACTERISTIC));
        for name in ["katsura-6", "cyclic-6", "mq-planted-10", "mq-random-10"] {
            let small = instance(name, SMALL_PRIME_CHARACTERISTIC, GREVLEX).expect("builds");
            let reference = instance(name, REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
            assert_eq!(small.field.characteristic, SMALL_PRIME_CHARACTERISTIC);
            assert_ne!(
                small.digest(),
                reference.digest(),
                "{} has one identity at two fields, so the digest is not field-sensitive",
                name
            );
            let entry = ladder()
                .into_iter()
                .find(|entry| entry.name == name)
                .expect("in the ladder");
            assert_eq!(
                entry.digest_at(SMALL_PRIME_CHARACTERISTIC),
                Some(small.digest().as_str())
            );
        }
    }

    /// A narrower field does **not** narrow a sparse entry, which is why the small-prime rows are
    /// not faster.
    ///
    /// The measured result #426 expected to be a difference and is not: `GF(32003)` and
    /// `GF(2^31 − 1)` are within noise for every engine on the one rung clear of every process floor
    /// (`docs/research/cross-library-corpus.md` §4b-i). This is the mechanism for Zeebra's half of
    /// it. What F4 allocates and streams is a `SparseRow` entry, `(usize, F)`, and the `usize`
    /// forces 8-byte alignment — so a `u32` field is spent entirely on padding and the entry costs
    /// the same bytes either way. The entry budget admits the same count, the elimination moves the
    /// same bytes, and only a multiply got cheaper.
    #[test]
    fn test_a_narrow_field_does_not_narrow_a_sparse_entry() {
        use crate::fields::{PrimeFieldElement64, Zp32003};
        assert_eq!(std::mem::size_of::<Zp32003>(), 4);
        assert_eq!(
            std::mem::size_of::<PrimeFieldElement64<REFERENCE_CHARACTERISTIC>>(),
            8
        );
        assert_eq!(
            std::mem::size_of::<(usize, Zp32003)>(),
            std::mem::size_of::<(usize, PrimeFieldElement64<REFERENCE_CHARACTERISTIC>)>(),
            "a narrow field would make the small-prime rows cheaper only if it narrowed the entry"
        );
        assert_eq!(std::mem::size_of::<(usize, Zp32003)>(), 16);
    }

    /// Characteristic two is four-way for a basis and one-way for the eliminant, msolve having a
    /// floor on that task alone.
    #[test]
    fn test_characteristic_two_keeps_the_basis_roster_and_loses_msolves_eliminant() {
        // Every engine's basis bound is an upper one, so all four reach GF(2) — verified by running
        // each of them on `cyclic-5` over GF(2), where all four agree on a 20-element basis.
        assert_eq!(
            corroboration_for(Task::ReducedGrobnerBasis, super::BINARY_CHARACTERISTIC),
            Corroboration::FourWay,
            "no engine has a lower bound on the basis task"
        );
        // The eliminant loses msolve to its floor, leaving Singular alone and nothing to
        // triangulate against.
        assert_eq!(
            corroboration_for(Task::UnivariateEliminant, super::BINARY_CHARACTERISTIC),
            Corroboration::SoleEngine,
            "msolve's adapter declines eliminants at GF(2)"
        );
        assert!(
            !corroboration_for(Task::UnivariateEliminant, super::BINARY_CHARACTERISTIC)
                .can_triangulate()
        );
        // Conversion is unaffected: Singular and Sagebrush both have upper bounds only.
        assert_eq!(
            corroboration_for(Task::LexBasisByConversion, super::BINARY_CHARACTERISTIC),
            Corroboration::TwoWay
        );
    }

    /// msolve's eliminant floor is declared, and sits below the small prime but above GF(2).
    #[test]
    fn test_msolves_eliminant_has_a_floor_as_well_as_a_ceiling() {
        use crate::grobner::external::msolve::{
            MAX_CHARACTERISTIC_ELIMINANT, MIN_CHARACTERISTIC, MIN_CHARACTERISTIC_ELIMINANT,
        };
        const {
            assert!(
                MIN_CHARACTERISTIC_ELIMINANT > MIN_CHARACTERISTIC
                    && MIN_CHARACTERISTIC_ELIMINANT < MAX_CHARACTERISTIC_ELIMINANT,
                "the eliminant is bounded on both sides, strictly inside the basis path's range"
            )
        };
        const {
            assert!(
                super::BINARY_CHARACTERISTIC < MIN_CHARACTERISTIC_ELIMINANT
                    && SMALL_PRIME_CHARACTERISTIC >= MIN_CHARACTERISTIC_ELIMINANT,
                "GF(2) is below the floor and 32003 above it, which is the whole of the \
                 difference between the two published small characteristics for this task"
            )
        };
    }

    /// `GF(32003)` is what adds msolve to the eliminant task.
    ///
    /// The measurement argument for #426, stated as arithmetic over the engine ceilings rather than
    /// as prose. msolve's eliminant stops below `1515531529` and the reference prime is above it, so
    /// at `2^31 − 1` the eliminant has one external engine and nothing to triangulate it. At `32003`
    /// it has two. Only Singular and msolve have the task at all, so two is its maximum.
    #[test]
    fn test_the_small_prime_adds_msolve_to_the_eliminant_task() {
        const {
            assert!(
                SMALL_PRIME_CHARACTERISTIC < ceilings::MSOLVE_ELIMINANT
                    && REFERENCE_CHARACTERISTIC > ceilings::MSOLVE_ELIMINANT,
                "the whole eliminant argument rests on the two primes straddling msolve's bound"
            )
        };
        assert_eq!(
            corroboration_for(Task::UnivariateEliminant, REFERENCE_CHARACTERISTIC),
            Corroboration::SoleEngine,
            "msolve is out above its eliminant bound, and only Singular else has the task"
        );
        assert_eq!(
            corroboration_for(Task::UnivariateEliminant, SMALL_PRIME_CHARACTERISTIC),
            Corroboration::TwoWay,
            "at 32003 msolve's sparse-FGLM is available, so the eliminant gains a second opinion"
        );
        assert!(
            corroboration_for(Task::UnivariateEliminant, SMALL_PRIME_CHARACTERISTIC)
                .can_triangulate()
        );
        // The basis task is unaffected: it was already four-way at the reference prime.
        assert_eq!(
            corroboration_for(Task::ReducedGrobnerBasis, SMALL_PRIME_CHARACTERISTIC),
            Corroboration::FourWay
        );
    }

    /// The conversion task's **comparands** are Singular and Sagebrush — not msolve, not Groebner.jl.
    ///
    /// A correction with teeth, because #426 was filed believing `GF(32003)` would add msolve here.
    /// It does not: msolve has **no lex order at all** (`-g` is grevlex only, `-e` is a two-block
    /// degrevlex elimination order, and the parametrization is not a basis), so `msolve.rs`
    /// refuses the task by name before any field is looked at. Sagebrush is the opposite error —
    /// `corpus.rs` recorded it as having no FGLM route when `fglm.rs` has one, capped at `2^31`,
    /// and the board holds fourteen completed Sagebrush conversion rows. The two mistakes cancelled
    /// in the *count*, which is why neither was caught by a corroboration assertion.
    #[test]
    fn test_the_conversion_comparands_are_singular_and_sagebrush() {
        let converts = |characteristic: u64| -> Vec<&'static str> {
            super::ENGINES
                .iter()
                .copied()
                .filter(|engine| {
                    super::ceiling_for(engine, Task::LexBasisByConversion)
                        .is_some_and(|ceiling| characteristic < ceiling)
                })
                .collect()
        };
        assert_eq!(
            converts(SMALL_PRIME_CHARACTERISTIC),
            vec!["singular", "sagebrush"]
        );
        assert_eq!(
            converts(REFERENCE_CHARACTERISTIC),
            vec!["singular", "sagebrush"]
        );
        for (engine, why) in [
            ("msolve", "no lex order at any field"),
            ("groebner.jl", "no FGLM in 0.10.11"),
        ] {
            assert!(
                super::ceiling_for(engine, Task::LexBasisByConversion).is_none(),
                "{} has {}; this is a missing task, not a ceiling",
                engine,
                why
            );
        }
        // Above Sagebrush's FGLM cap nothing converts, which is why a conversion row there has
        // no comparand rather than one.
        assert!(
            converts(1 << 40).is_empty(),
            "Sagebrush's FGLM cap is 2^31, an eighth of its basis bound, and Singular stops there"
        );
    }

    /// The manifest is line-oriented ASCII, one line per rung per identity, with its digest.
    ///
    /// The row count is the sum over rungs of how many identities each has — two for a family whose
    /// field varies and one for a single-field row — which is exactly `digests.len()` summed, so the
    /// manifest and the frozen table cannot disagree about how many problems the corpus holds.
    #[test]
    fn test_the_manifest_lists_every_rung_with_its_digest() {
        let text = manifest();
        assert!(text.starts_with("# zeebra cross-library corpus"));
        let rows: Vec<&str> = text
            .lines()
            .filter(|line| !line.starts_with('#'))
            .filter(|line| !line.is_empty())
            .collect();
        let identities: usize = ladder().iter().map(|entry| entry.digests.len()).sum();
        assert_eq!(rows.len(), identities);
        let mut digests: BTreeSet<&str> = BTreeSet::new();
        for row in &rows {
            let columns: Vec<&str> = row.split(' ').collect();
            assert_eq!(columns.len(), 8, "{}", row);
            // The characteristic column, which is what makes a two-identity rung legible.
            assert!(columns[6].parse::<u64>().is_ok(), "{}", row);
            assert_eq!(columns[7].len(), 64, "a full sha256 digest: {}", row);
            assert!(columns[7].chars().all(|c| c.is_ascii_hexdigit()));
            assert!(digests.insert(columns[7]), "a repeated digest: {}", row);
        }
        // Sorted, so the file is diffable across runs.
        let mut sorted = rows.clone();
        sorted.sort();
        assert_eq!(rows, sorted);
    }

    /// The generated systems are the ones `benchmark_systems` defines, not a copy.
    ///
    /// Guards the corpus becoming a second definition that drifts: the text is rendered from the
    /// library's own generators, and this checks the round trip back through the parser.
    #[test]
    fn test_the_corpus_text_round_trips_to_the_library_system() {
        let built = instance("cyclic-5", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
        let parsed: BTreeSet<String> = built
            .system
            .iter()
            .map(|text| {
                let polynomial: MultivariatePolynomial<5, F> =
                    MultivariatePolynomial::parse(text, names::<5>()).expect("parses");
                // The renderer and not `Debug`: a term map's iteration order is not canonical,
                // so two equal polynomials can format differently.
                crate::grobner::differential::polynomial_to_string(
                    &polynomial,
                    &names::<5>(),
                    GREVLEX,
                )
            })
            .collect();
        let direct: BTreeSet<String> = cyclic::<5, F>()
            .iter()
            .map(|p| crate::grobner::differential::polynomial_to_string(p, &names::<5>(), GREVLEX))
            .collect();
        assert_eq!(parsed, direct);

        let built = instance("katsura-5", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
        let parsed: BTreeSet<String> = built
            .system
            .iter()
            .map(|text| {
                let polynomial: MultivariatePolynomial<5, F> =
                    MultivariatePolynomial::parse(text, names::<5>()).expect("parses");
                // The renderer and not `Debug`: a term map's iteration order is not canonical,
                // so two equal polynomials can format differently.
                crate::grobner::differential::polynomial_to_string(
                    &polynomial,
                    &names::<5>(),
                    GREVLEX,
                )
            })
            .collect();
        let direct: BTreeSet<String> = katsura::<5, F>()
            .iter()
            .map(|p| crate::grobner::differential::polynomial_to_string(p, &names::<5>(), GREVLEX))
            .collect();
        assert_eq!(parsed, direct);
    }
}
