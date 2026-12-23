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
/// [`ceilings::MSOLVE_ELIMINANT`] = `1515531528` and the reference prime is **above** it, so at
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
    /// msolve's prime-field bound for a grevlex basis, `2^62` from 0.12.0 on.
    pub use crate::grobner::external::msolve::MAX_CHARACTERISTIC as MSOLVE;

    /// msolve's bound on a lex basis by `-x`, `2^31`.
    pub use crate::grobner::external::msolve::MAX_CHARACTERISTIC_LEX as MSOLVE_LEX;

    /// msolve's **much lower** bound on the univariate eliminant, the `1515531528` its rational
    /// parametrization needs. At or above it 0.12.0 stops with an error and 0.11.0 retried
    /// without exit.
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
/// corroborator — while the band below `2^62` has three and the band below `2^31` has four.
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
/// far below its basis bound, its lex bound sits between them, and Sagebrush's FGLM bound is far
/// below its basis bound too.
/// Declaring only a basis bound is what lets a sweep run a worker into its wall limit and record a
/// limit stop where the truth is a capability gap.
///
/// **An absent arm means an absent task, not an unlimited one.** Two of the four engines have no
/// route for some task at any field, each refused by name in the engine's own `supports`:
/// Groebner.jl 0.10.11 has no FGLM, and neither Sagebrush nor Groebner.jl has an eliminant. msolve
/// had no lex order until 0.12.0's `-x` (#2256). Every arm here was checked against the adapter
/// that implements it, in `test_the_conversion_comparands_are_msolve_singular_and_sagebrush`.
fn ceiling_for(engine: &str, task: super::Task) -> Option<u64> {
    use super::Task::*;
    match (engine, task) {
        // Basis routes: each engine's own prime-field bound.
        ("msolve", ReducedGrobnerBasis) => Some(ceilings::MSOLVE),
        ("msolve", LexBasis) => Some(ceilings::MSOLVE_LEX),
        ("singular", ReducedGrobnerBasis | LexBasis) => Some(ceilings::SINGULAR),
        ("sagebrush", ReducedGrobnerBasis | LexBasis) => Some(ceilings::SAGEBRUSH),
        ("groebner.jl", ReducedGrobnerBasis | LexBasis) => Some(ceilings::GROEBNER_JL),

        // Conversion. msolve 0.12.0 converts with `-x` below `2^31`; Sagebrush converts through
        // `fglm.rs` and pays the same cap, far below its basis bound.
        ("msolve", LexBasisByConversion) => Some(ceilings::MSOLVE_LEX),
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
mod tests;
