//! Limits derived from one memory ceiling (#1730). Every share and per-unit byte cost is in this
//! file, and `docs/guide/f4.md`, *Limits from a memory ceiling*, states the derivation.
//!
//! The derived caps bound what one batch may add; the basis, the pair queue and allocator slack
//! are bounded by no cap, so [`ResourcePolicy::resident_limit`] is checked against the process's
//! resident size between batches.

use super::f4::{F4Error, F4Limits, F4Options};
use super::fglm::{largest_quotient_dimension_within, FglmOptions};
use super::sigf4::SigF4Options;

/// Bytes of a monomial the derivation prices: 32 `u32` exponents. A system over more variables
/// holds more per row and per column than the caps assume, and the resident check covers it.
const MONOMIAL_BYTES: usize = 128;

/// A conventional F4 row outside its charged entries: `PreprocessedRow` (a multiplier, a basis
/// index and a kind) held by the preprocessing result and by the matrix, the row's entry in the
/// leading-monomial set, and its `SparseRow` header.
const CONVENTIONAL_ROW_BYTES: usize = 2 * (MONOMIAL_BYTES + 16) + MONOMIAL_BYTES + 24;

/// A conventional F4 column: its monomial in the interned set, the column vector, the
/// monomial-to-column map and one construction temporary, and the map's index.
const CONVENTIONAL_COLUMN_BYTES: usize = 4 * MONOMIAL_BYTES + 8;

/// A signature-engine row outside its charged entries: a signature, a multiplier and a source,
/// and the header of its handle vector.
const SIGNATURE_ROW_BYTES: usize = 2 * MONOMIAL_BYTES + 16 + 24;

/// A signature-engine column: its monomial in the column vector and in the monomial table, the
/// table's hash and identifier, and its column identifier.
const SIGNATURE_COLUMN_BYTES: usize = 2 * MONOMIAL_BYTES + 16 + 4;

/// The smallest live matrix entry, `(usize, F)` over a field of at most eight bytes.
const ENTRY_BYTES: usize = 16;

/// The resource a typed stop names.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[non_exhaustive]
pub enum ExhaustedResource {
    /// [`F4Limits::max_matrix_rows`], on either engine.
    MatrixRows,
    /// [`F4Limits::max_matrix_columns`], on either engine.
    MatrixColumns,
    /// [`F4Limits::max_live_nonzeros`].
    LiveEntries,
    /// [`F4Limits::max_live_bytes`].
    LiveBytes,
    /// The process's resident size against [`F4Limits::memory_ceiling`].
    ResidentMemory,
    /// [`F4Limits::max_batches`].
    Batches,
    /// [`F4Limits::max_basis_elements`].
    BasisElements,
    /// The total degree a monomial exponent can hold.
    MonomialDegree,
    /// [`FglmOptions::max_quotient_dimension`].
    QuotientDimension,
    /// [`FglmOptions::max_operator_entries`] or [`FglmOptions::max_operator_bytes`].
    OperatorStorage,
    /// [`FglmOptions::max_span_entries`] or [`FglmOptions::max_span_bytes`].
    SpanStorage,
    /// A [`BorderBatch`](super::fglm::BorderBatch) limit.
    BorderBatch,
}

impl ExhaustedResource {
    /// A stable name for a record or a message.
    pub fn name(self) -> &'static str {
        match self {
            Self::MatrixRows => "matrix_rows",
            Self::MatrixColumns => "matrix_columns",
            Self::LiveEntries => "live_entries",
            Self::LiveBytes => "live_bytes",
            Self::ResidentMemory => "resident_memory",
            Self::Batches => "batches",
            Self::BasisElements => "basis_elements",
            Self::MonomialDegree => "monomial_degree",
            Self::QuotientDimension => "quotient_dimension",
            Self::OperatorStorage => "operator_storage",
            Self::SpanStorage => "span_storage",
            Self::BorderBatch => "border_batch",
        }
    }
}

impl std::fmt::Display for ExhaustedResource {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.name())
    }
}

/// The limits a stated memory ceiling pays for.
///
/// One eighth of the ceiling is the live budget, one sixteenth each the per-row and per-column
/// bookkeeping of a batch matrix, and the remaining three quarters are left to what no cap
/// bounds; [`resident_limit`](Self::resident_limit) is that remainder. Conversion runs after
/// the basis, so its operators and dense blocks take an eighth each of the same ceiling.
///
/// ```
/// use zeebra::grobner::{F4Options, ResourcePolicy};
///
/// let policy = ResourcePolicy::from_memory_ceiling(32 << 30);
/// let options = F4Options::default().with_memory_ceiling(32 << 30);
/// assert_eq!(options.limits.max_live_bytes, policy.live_bytes());
/// assert_eq!(options.limits.max_matrix_rows, policy.matrix_rows());
/// assert_eq!(options.limits.memory_ceiling, Some(32 << 30));
/// ```
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ResourcePolicy {
    memory_ceiling: usize,
}

impl ResourcePolicy {
    /// The policy for a process that may hold `bytes` resident.
    pub const fn from_memory_ceiling(bytes: usize) -> Self {
        Self {
            memory_ceiling: bytes,
        }
    }

    /// The ceiling as stated, in bytes.
    pub const fn memory_ceiling(&self) -> usize {
        self.memory_ceiling
    }

    /// [`F4Limits::max_live_bytes`]: an eighth of the ceiling.
    pub const fn live_bytes(&self) -> usize {
        self.memory_ceiling / 8
    }

    /// [`F4Limits::max_live_nonzeros`]: the live bytes over a 16-byte entry, so the bytes bind
    /// at every field width.
    pub const fn live_entries(&self) -> usize {
        self.live_bytes() / ENTRY_BYTES
    }

    /// The bytes one side of a batch matrix may hold outside its entries: a sixteenth.
    const fn matrix_side_bytes(&self) -> usize {
        self.memory_ceiling / 16
    }

    /// [`F4Limits::max_matrix_rows`] for conventional F4.
    pub const fn matrix_rows(&self) -> usize {
        self.matrix_side_bytes() / CONVENTIONAL_ROW_BYTES
    }

    /// [`F4Limits::max_matrix_columns`] for conventional F4.
    pub const fn matrix_columns(&self) -> usize {
        self.matrix_side_bytes() / CONVENTIONAL_COLUMN_BYTES
    }

    /// The signature engine's row cap, from its own row cost.
    pub const fn signature_matrix_rows(&self) -> usize {
        self.matrix_side_bytes() / SIGNATURE_ROW_BYTES
    }

    /// The signature engine's column cap, from its own column cost.
    pub const fn signature_matrix_columns(&self) -> usize {
        self.matrix_side_bytes() / SIGNATURE_COLUMN_BYTES
    }

    /// The resident size a batch may start at: the ceiling less the live budget and both matrix
    /// sides, so that a batch which then fills all three stays under the ceiling.
    pub const fn resident_limit(&self) -> usize {
        self.memory_ceiling - self.live_bytes() - 2 * self.matrix_side_bytes()
    }

    /// [`FglmOptions::max_operator_bytes`]: an eighth of the ceiling.
    pub const fn operator_bytes(&self) -> usize {
        self.memory_ceiling / 8
    }

    /// [`FglmOptions::max_operator_entries`]: the operator bytes over a 16-byte entry.
    pub const fn operator_entries(&self) -> usize {
        self.operator_bytes() / ENTRY_BYTES
    }

    /// [`FglmOptions::max_span_bytes`]: an eighth of the ceiling.
    pub const fn span_bytes(&self) -> usize {
        self.memory_ceiling / 8
    }

    /// [`FglmOptions::max_span_entries`]: the span bytes over an 8-byte cell.
    pub const fn span_entries(&self) -> usize {
        self.span_bytes() / 8
    }

    /// [`FglmOptions::max_quotient_dimension`]: the next power of two at or above the largest
    /// dimension whose dense blocks fit [`span_entries`](Self::span_entries), as
    /// [`RECOMMENDED_MAX_QUOTIENT_DIMENSION`](super::fglm::RECOMMENDED_MAX_QUOTIENT_DIMENSION)
    /// is derived from the recommended span budget.
    pub fn quotient_dimension(&self) -> usize {
        largest_quotient_dimension_within(self.span_entries())
            .checked_next_power_of_two()
            .unwrap_or(usize::MAX)
    }

    /// `limits` with the live budget and the matrix caps derived, and the ceiling recorded. The
    /// batch, wall-time and basis-size limits are kept.
    pub fn f4_limits(&self, limits: F4Limits) -> F4Limits {
        F4Limits {
            max_matrix_rows: self.matrix_rows(),
            max_matrix_columns: self.matrix_columns(),
            max_live_nonzeros: self.live_entries(),
            max_live_bytes: self.live_bytes(),
            memory_ceiling: Some(self.memory_ceiling),
            ..limits
        }
    }

    /// `options` with the quotient-dimension cap and the operator and span budgets derived. The
    /// strategies and the border-batch limits are kept.
    pub fn fglm_options(&self, options: FglmOptions) -> FglmOptions {
        FglmOptions {
            max_quotient_dimension: self.quotient_dimension(),
            max_operator_entries: self.operator_entries(),
            max_operator_bytes: self.operator_bytes(),
            max_span_entries: self.span_entries(),
            max_span_bytes: self.span_bytes(),
            ..options
        }
    }

    /// The signature engine's row and column caps for a caller's `limits`.
    ///
    /// The caller's caps are stated in conventional F4's matrices and scaled by the ratio of the
    /// two engines' caps. With a ceiling stated that ratio is the ratio of their byte costs, so
    /// untouched derived caps give exactly the derived signature caps. With none it is the ratio
    /// of the two defaults, ten (#1186).
    pub(crate) fn signature_matrix_caps(limits: &F4Limits) -> (usize, usize) {
        let (rows, columns) = match limits.memory_ceiling {
            Some(ceiling) => {
                let policy = Self::from_memory_ceiling(ceiling);
                (
                    (policy.signature_matrix_rows(), policy.matrix_rows()),
                    (policy.signature_matrix_columns(), policy.matrix_columns()),
                )
            }
            None => {
                let (conventional, signature) = (F4Options::default(), SigF4Options::default());
                (
                    (
                        signature.max_matrix_rows,
                        conventional.limits.max_matrix_rows,
                    ),
                    (
                        signature.max_matrix_columns,
                        conventional.limits.max_matrix_columns,
                    ),
                )
            }
        };
        (
            scaled(limits.max_matrix_rows, rows.0, rows.1),
            scaled(limits.max_matrix_columns, columns.0, columns.1),
        )
    }

    /// The stop for a batch about to start with the process over
    /// [`resident_limit`](Self::resident_limit), or `None` with no ceiling stated or no resident
    /// size to read.
    pub(crate) fn resident_stop(memory_ceiling: Option<usize>) -> Option<F4Error> {
        let ceiling = memory_ceiling?;
        let limit = Self::from_memory_ceiling(ceiling).resident_limit();
        let resident_bytes = resident_bytes()?;
        (resident_bytes > limit).then_some(F4Error::MemoryCeilingExceeded {
            resident_bytes,
            limit,
            ceiling,
        })
    }
}

/// `limit * numerator / denominator`, saturating at `usize::MAX`.
fn scaled(limit: usize, numerator: usize, denominator: usize) -> usize {
    let wide = limit as u128 * numerator as u128 / denominator.max(1) as u128;
    usize::try_from(wide).unwrap_or(usize::MAX)
}

/// A memory size as a command line states it: bytes, or a number with a binary suffix `K`, `M`,
/// `G` or `T` (`KiB` to `TiB` also). `None` for anything else, zero and an overflow included.
///
/// ```
/// use zeebra::grobner::parse_memory_size;
///
/// assert_eq!(parse_memory_size("64G"), Some(64 << 30));
/// assert_eq!(parse_memory_size("512MiB"), Some(512 << 20));
/// assert_eq!(parse_memory_size("0"), None);
/// ```
pub fn parse_memory_size(text: &str) -> Option<usize> {
    let digits = text
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(text.len());
    let (number, suffix) = text.split_at(digits);
    let shift = match suffix {
        "" => 0,
        "K" | "KiB" => 10,
        "M" | "MiB" => 20,
        "G" | "GiB" => 30,
        "T" | "TiB" => 40,
        _ => return None,
    };
    let number: usize = number.parse().ok()?;
    number.checked_mul(1 << shift).filter(|&bytes| bytes > 0)
}

#[cfg(test)]
thread_local! {
    static PINNED_RESIDENT: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

/// Runs `body` with this thread's resident size read as `bytes`, so a test reaches a derived cap
/// at a ceiling far under the test process's own size.
#[cfg(test)]
pub(crate) fn with_resident<T>(bytes: usize, body: impl FnOnce() -> T) -> T {
    let before = PINNED_RESIDENT.with(|pinned| pinned.replace(Some(bytes)));
    let result = body();
    PINNED_RESIDENT.with(|pinned| pinned.set(before));
    result
}

fn resident_bytes() -> Option<usize> {
    #[cfg(test)]
    if let Some(pinned) = PINNED_RESIDENT.with(|pinned| pinned.get()) {
        return Some(pinned);
    }
    crate::util::resident_bytes().map(|bytes| usize::try_from(bytes).unwrap_or(usize::MAX))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fields::{Bn254Fr, Zp32003};
    use crate::grobner::benchmark_systems::katsura;
    use crate::grobner::fglm::{
        fglm_to_lex_with_options, FglmError, RECOMMENDED_MAX_QUOTIENT_DIMENSION,
    };
    use crate::grobner::{
        f4_reported, f4_signature_reported, ShippingReason, SigF4Error, SignatureRoute,
        SolveOptions, StopKind,
    };
    use crate::poly::MonomialOrder;

    const GIB: usize = 1 << 30;

    /// Each cap is its share of the ceiling over its byte cost.
    #[test]
    fn test_each_cap_is_its_share_over_its_byte_cost() {
        let policy = ResourcePolicy::from_memory_ceiling(32 * GIB);
        assert_eq!(policy.live_bytes(), 4 * GIB);
        assert_eq!(policy.live_entries(), 4 * GIB / 16);
        assert_eq!(policy.matrix_rows(), 2 * GIB / 440);
        assert_eq!(policy.matrix_columns(), 2 * GIB / 520);
        assert_eq!(policy.signature_matrix_rows(), 2 * GIB / 296);
        assert_eq!(policy.signature_matrix_columns(), 2 * GIB / 276);
        assert_eq!(policy.operator_bytes(), 4 * GIB);
        assert_eq!(policy.operator_entries(), 4 * GIB / 16);
        assert_eq!(policy.span_bytes(), 4 * GIB);
        assert_eq!(policy.span_entries(), 4 * GIB / 8);
        assert_eq!(policy.quotient_dimension(), 16_384);
        assert_eq!(policy.resident_limit(), 24 * GIB);
    }

    /// What one batch's caps admit plus the resident limit never passes the ceiling, the
    /// conversion's budgets never pass it, and an entry cap never admits more than its bytes.
    #[test]
    fn test_what_the_caps_admit_fits_under_the_ceiling() {
        for ceiling in [0, 1, 4_096, 65_536, GIB, 3 * GIB + 7, 64 * GIB, 502 * GIB] {
            let policy = ResourcePolicy::from_memory_ceiling(ceiling);
            for (rows, columns, row_bytes, column_bytes) in [
                (
                    policy.matrix_rows(),
                    policy.matrix_columns(),
                    CONVENTIONAL_ROW_BYTES,
                    CONVENTIONAL_COLUMN_BYTES,
                ),
                (
                    policy.signature_matrix_rows(),
                    policy.signature_matrix_columns(),
                    SIGNATURE_ROW_BYTES,
                    SIGNATURE_COLUMN_BYTES,
                ),
            ] {
                let batch = policy.live_bytes() + rows * row_bytes + columns * column_bytes;
                assert!(policy.resident_limit() + batch <= ceiling, "{}", ceiling);
            }
            assert!(policy.live_entries() * ENTRY_BYTES <= policy.live_bytes());
            assert!(policy.operator_entries() * ENTRY_BYTES <= policy.operator_bytes());
            assert!(policy.operator_bytes() + policy.span_bytes() <= ceiling);
            let dense = largest_quotient_dimension_within(policy.span_entries());
            assert!(dense <= policy.quotient_dimension());
        }
    }

    /// The derived limits carry the ceiling and keep the batch, time and basis limits; the
    /// derived conversion options keep the strategies.
    #[test]
    fn test_derived_options_keep_what_the_ceiling_does_not_set() {
        let policy = ResourcePolicy::from_memory_ceiling(GIB);
        let stated = F4Limits {
            max_batches: Some(7),
            max_basis_elements: Some(9),
            ..F4Limits::recommended()
        };
        let limits = policy.f4_limits(stated);
        assert_eq!(limits.memory_ceiling, Some(GIB));
        assert_eq!(limits.max_live_bytes, GIB / 8);
        assert_eq!(limits.max_live_nonzeros, GIB / 8 / 16);
        assert_eq!(limits.max_matrix_rows, policy.matrix_rows());
        assert_eq!(limits.max_matrix_columns, policy.matrix_columns());
        assert_eq!(
            (limits.max_batches, limits.max_basis_elements),
            (Some(7), Some(9))
        );
        assert_eq!(limits.max_wall_time, None);

        let fglm = policy.fglm_options(FglmOptions::recommended());
        assert_eq!(fglm.max_quotient_dimension, policy.quotient_dimension());
        assert_eq!(fglm.max_operator_bytes, GIB / 8);
        assert_eq!(fglm.max_span_bytes, GIB / 8);
        let recommended = FglmOptions::recommended();
        assert_eq!(fglm.conversion_strategy, recommended.conversion_strategy);
        assert_eq!(fglm.border_batch, recommended.border_batch);
    }

    /// With no ceiling the options are the constants: 200,000 and 2,000,000 rows and columns, 3 GB
    /// live, a quotient dimension of 4,096 and 320 MB of operators.
    #[test]
    fn test_no_ceiling_leaves_every_constant() {
        let limits = F4Limits::recommended();
        assert_eq!(limits.memory_ceiling, None);
        assert_eq!(
            (limits.max_matrix_rows, limits.max_matrix_columns),
            (200_000, 200_000)
        );
        assert_eq!(limits.max_live_bytes, 3_000_000_000);
        assert_eq!(limits.max_live_nonzeros, 187_500_000);
        assert_eq!(F4Limits::baseline().memory_ceiling, None);
        assert_eq!(
            ResourcePolicy::signature_matrix_caps(&limits),
            (2_000_000, 2_000_000)
        );
        assert_eq!(SigF4Options::default().memory_ceiling, None);
        let fglm = FglmOptions::recommended();
        assert_eq!(
            fglm.max_quotient_dimension,
            RECOMMENDED_MAX_QUOTIENT_DIMENSION
        );
        assert_eq!(fglm.max_operator_bytes, 320_000_000);
        assert!(ResourcePolicy::resident_stop(None).is_none());
    }

    /// With a ceiling the signature caps come from the signature engine's byte costs, not from
    /// ten times conventional F4's, and a caller's tightened cap still scales.
    #[test]
    fn test_signature_caps_are_derived_and_not_ten_times_the_conventional() {
        let policy = ResourcePolicy::from_memory_ceiling(32 * GIB);
        let limits = policy.f4_limits(F4Limits::recommended());
        let caps = ResourcePolicy::signature_matrix_caps(&limits);
        assert_eq!(
            caps,
            (
                policy.signature_matrix_rows(),
                policy.signature_matrix_columns()
            )
        );
        assert!(caps.0 < 2 * limits.max_matrix_rows);

        let halved = F4Limits {
            max_matrix_rows: limits.max_matrix_rows / 2,
            ..limits
        };
        let (rows, columns) = ResourcePolicy::signature_matrix_caps(&halved);
        assert!(rows.abs_diff(caps.0 / 2) <= 1);
        assert_eq!(columns, caps.1);
    }

    /// The resident check stops only above the resident limit, and names the ceiling.
    #[test]
    fn test_the_resident_stop_fires_above_the_resident_limit() {
        let ceiling = 8 * GIB;
        let limit = ResourcePolicy::from_memory_ceiling(ceiling).resident_limit();
        assert_eq!(limit, 6 * GIB);
        let at = with_resident(limit, || ResourcePolicy::resident_stop(Some(ceiling)));
        assert_eq!(at, None);
        let over = with_resident(limit + 1, || ResourcePolicy::resident_stop(Some(ceiling)));
        assert_eq!(
            over,
            Some(F4Error::MemoryCeilingExceeded {
                resident_bytes: limit + 1,
                limit,
                ceiling,
            })
        );
        assert_eq!(
            over.unwrap().exhausted_resource(),
            Some(ExhaustedResource::ResidentMemory)
        );
    }

    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    /// Conventional F4 under `ceiling`, with every derived limit but those `keep` names lifted.
    fn conventional(ceiling: usize, keep: &[ExhaustedResource]) -> F4Options {
        let mut options = F4Options::conventional().with_memory_ceiling(ceiling);
        let kept = |resource| keep.contains(&resource);
        if !kept(ExhaustedResource::MatrixRows) {
            options.limits.max_matrix_rows = usize::MAX;
        }
        if !kept(ExhaustedResource::MatrixColumns) {
            options.limits.max_matrix_columns = usize::MAX;
        }
        if !kept(ExhaustedResource::LiveBytes) {
            options.limits.max_live_bytes = usize::MAX;
            options.limits.max_live_nonzeros = usize::MAX;
        }
        options
    }

    /// At a 64 KiB ceiling conventional F4 stops on each derived cap in turn, at the derived
    /// value, and the stop names its resource.
    #[test]
    fn test_conventional_f4_stops_on_each_derived_cap() {
        let ceiling = 64 << 10;
        let policy = ResourcePolicy::from_memory_ceiling(ceiling);
        let system = katsura::<6, Zp32003>();
        let stop = |resource| {
            let options = conventional(ceiling, &[resource]);
            with_resident(0, || f4_reported(&system, GREVLEX, &options).0)
                .expect_err("the cap binds")
        };
        let rows = stop(ExhaustedResource::MatrixRows);
        assert_eq!(
            rows,
            F4Error::TooManyRows {
                limit: policy.matrix_rows()
            }
        );
        assert_eq!(
            rows.exhausted_resource(),
            Some(ExhaustedResource::MatrixRows)
        );
        let columns = stop(ExhaustedResource::MatrixColumns);
        assert_eq!(
            columns,
            F4Error::TooManyColumns {
                limit: policy.matrix_columns()
            }
        );
        assert_eq!(
            columns.exhausted_resource(),
            Some(ExhaustedResource::MatrixColumns)
        );
        let live = stop(ExhaustedResource::LiveBytes);
        assert!(
            matches!(live, F4Error::TooManyNonzeros { limit, .. } if limit == policy.live_entries()),
            "{:?}",
            live
        );
        assert_eq!(
            live.exhausted_resource(),
            Some(ExhaustedResource::LiveEntries)
        );
    }

    /// Over a 40-byte entry the derived live budget binds in bytes, and the stop says so.
    #[test]
    fn test_the_live_budget_binds_in_bytes_over_a_wide_field() {
        let ceiling = 64 << 10;
        let options = conventional(ceiling, &[ExhaustedResource::LiveBytes]);
        let system = katsura::<6, Bn254Fr>();
        let stop = with_resident(0, || f4_reported(&system, GREVLEX, &options).0)
            .expect_err("the live budget binds");
        assert!(
            matches!(stop, F4Error::TooManyLiveBytes { limit, .. } if limit == ceiling / 8),
            "{:?}",
            stop
        );
        assert_eq!(
            stop.exhausted_resource(),
            Some(ExhaustedResource::LiveBytes)
        );
    }

    /// Both engines stop before a batch when the process is over the resident limit, the stop is
    /// a memory stop that names the resident size, and the signature route does not fall back.
    #[test]
    fn test_both_engines_stop_on_the_resident_limit() {
        let ceiling = 1 << 30;
        let limit = ResourcePolicy::from_memory_ceiling(ceiling).resident_limit();
        let expected = F4Error::MemoryCeilingExceeded {
            resident_bytes: limit + 1,
            limit,
            ceiling,
        };
        let system = katsura::<6, Zp32003>();
        let options = F4Options::conventional().with_memory_ceiling(ceiling);
        let stop = with_resident(limit + 1, || f4_reported(&system, GREVLEX, &options).0);
        assert_eq!(stop, Err(expected));
        assert_eq!(expected.stop_kind(), StopKind::Memory);
        assert_eq!(expected.limit_name(), "memory_ceiling");

        let options = F4Options::default().with_memory_ceiling(ceiling);
        let (stop, report) = with_resident(limit + 1, || {
            f4_signature_reported(&system, GREVLEX, &options)
        });
        assert!(
            matches!(report.route, SignatureRoute::Signature),
            "{:?}",
            report.route
        );
        assert!(matches!(stop, Err(SigF4Error::Budget(error)) if error == expected));
        let adaptive = with_resident(limit + 1, || f4_reported(&system, GREVLEX, &options).0);
        assert_eq!(adaptive, Err(expected));
    }

    /// The signature engine is held to its own derived row cap, not to ten times conventional
    /// F4's, and the conventional fallback is held to the conventional one.
    #[test]
    fn test_the_signature_engine_stops_on_its_own_derived_row_cap() {
        let ceiling = 64 << 10;
        let policy = ResourcePolicy::from_memory_ceiling(ceiling);
        let mut options = F4Options::default().with_memory_ceiling(ceiling);
        options.limits.max_matrix_columns = usize::MAX;
        options.limits.max_live_bytes = usize::MAX;
        options.limits.max_live_nonzeros = usize::MAX;
        let system = katsura::<6, Zp32003>();
        let (stop, report) = with_resident(0, || f4_signature_reported(&system, GREVLEX, &options));
        let signature = F4Error::TooManyRows {
            limit: policy.signature_matrix_rows(),
        };
        assert_eq!(
            report.route,
            SignatureRoute::Shipping(ShippingReason::Fallback(signature))
        );
        let conventional = F4Error::TooManyRows {
            limit: policy.matrix_rows(),
        };
        assert!(matches!(stop, Err(SigF4Error::Budget(error)) if error == conventional));
    }

    /// A ceiling nothing reaches returns the basis the constants return, on both routes.
    #[test]
    fn test_a_roomy_ceiling_returns_the_same_basis() {
        let system = katsura::<6, Zp32003>();
        for options in [F4Options::default(), F4Options::conventional()] {
            let plain = f4_reported(&system, GREVLEX, &options)
                .0
                .expect("completes");
            let roomy = options.clone().with_memory_ceiling(1 << 40);
            let stated = with_resident(0, || f4_reported(&system, GREVLEX, &roomy).0);
            assert_eq!(stated, Ok(plain));
        }
    }

    /// At a 4 KiB ceiling the classical conversion stops on the derived quotient-dimension cap,
    /// and with that lifted on the derived operator budget; each stop names its resource.
    #[test]
    fn test_conversion_stops_on_the_derived_dimension_and_operator_caps() {
        let policy = ResourcePolicy::from_memory_ceiling(4 << 10);
        assert_eq!(policy.quotient_dimension(), 8);
        let system = katsura::<5, Zp32003>();
        let basis = f4_reported(&system, GREVLEX, &F4Options::default())
            .0
            .expect("completes");
        let derived = FglmOptions::baseline().with_memory_ceiling(4 << 10);
        let dimension = fglm_to_lex_with_options(&basis, GREVLEX, &derived).expect_err("D = 16");
        assert_eq!(dimension, FglmError::QuotientDimensionExceeded { limit: 8 });
        assert_eq!(
            dimension.exhausted_resource(),
            Some(ExhaustedResource::QuotientDimension)
        );

        let lifted = FglmOptions {
            max_quotient_dimension: usize::MAX,
            max_span_entries: usize::MAX,
            max_span_bytes: usize::MAX,
            ..derived
        };
        let operators = fglm_to_lex_with_options(&basis, GREVLEX, &lifted).expect_err("32 entries");
        assert!(
            matches!(
                operators,
                FglmError::OperatorStorageExceeded { limit: 32, .. }
                    | FglmError::OperatorBytesExceeded { limit: 512, .. }
            ),
            "{:?}",
            operators
        );
        assert_eq!(
            operators.exhausted_resource(),
            Some(ExhaustedResource::OperatorStorage)
        );
    }

    /// `SolveOptions::with_memory_ceiling` derives both stages' limits from the one ceiling.
    #[test]
    fn test_solve_options_derive_both_stages_from_one_ceiling() {
        let policy = ResourcePolicy::from_memory_ceiling(GIB);
        let options = SolveOptions::default().with_memory_ceiling(GIB);
        assert_eq!(options.f4.limits, policy.f4_limits(F4Limits::recommended()));
        assert_eq!(
            options.fglm,
            policy.fglm_options(FglmOptions::recommended())
        );
    }

    /// A size is bytes or a number with a binary suffix; zero, an overflow and anything else are
    /// refused.
    #[test]
    fn test_memory_sizes_parse_with_binary_suffixes() {
        assert_eq!(parse_memory_size("4096"), Some(4096));
        assert_eq!(parse_memory_size("8K"), Some(8 << 10));
        assert_eq!(parse_memory_size("512M"), Some(512 << 20));
        assert_eq!(parse_memory_size("64GiB"), Some(64 << 30));
        assert_eq!(parse_memory_size("1T"), Some(1 << 40));
        for bad in [
            "",
            "G",
            "0",
            "0G",
            "-1G",
            "1.5G",
            "64GB",
            "64 G",
            "99999999999999999999T",
        ] {
            assert_eq!(parse_memory_size(bad), None, "{:?}", bad);
        }
    }
}
