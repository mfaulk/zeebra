//! `F4Limits`: the budgets an F4 computation is refused at.

use std::time::Duration;

/// The budgets an F4 computation is refused at.
///
/// Budgets bound matrix payload rather than process RSS. See
/// [`F4Options::recommended`] for how the live budgets were chosen.
///
/// [`F4Options::recommended`]: crate::grobner::F4Options::recommended
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct F4Limits {
    /// The largest Macaulay matrix to build, in rows.
    ///
    /// Stated in conventional F4's matrices. Under [`GradedEngine::Adaptive`] the signature
    /// engine builds matrices of its own and is held to ten times this, the ratio of the two
    /// engines' defaults (#1186): held to it as written, Noon-10 stops at the default where it
    /// completes at 526,074 rows. With a [`memory_ceiling`](Self::memory_ceiling) stated the
    /// ratio is that of the two engines' byte costs a row instead (#1730). A call whose signature matrices cross the scaled limit falls
    /// back to conventional F4 under the limit as written. So the limit refuses nothing
    /// conventional F4 admits, and on the signature route admits up to ten times the rows.
    /// [`max_live_bytes`](Self::max_live_bytes) is charged unscaled on every route and is the
    /// limit to bound memory with; [`GradedEngine::Conventional`] holds this one as written.
    ///
    /// [`GradedEngine::Adaptive`]: crate::grobner::GradedEngine::Adaptive
    /// [`GradedEngine::Conventional`]: crate::grobner::GradedEngine::Conventional
    pub max_matrix_rows: usize,

    /// The largest Macaulay matrix to build, in columns. Scaled on the signature route as
    /// [`max_matrix_rows`](Self::max_matrix_rows) is.
    pub max_matrix_columns: usize,

    /// The most nonzero entries that may be live at once, in construction and in elimination.
    ///
    /// Counted as the matrix is written and again after every row operation, so neither a dense
    /// batch nor fill-in can quietly exhaust memory. An entry is a column index and a field
    /// element, so the byte cost is roughly this times `size_of::<(usize, F)>()`.
    ///
    /// This is a budget on the entries of **one batch's matrix**, not a ceiling on the process, and
    /// the gap between those is measured at 75x rather than being a rounding note. See
    /// [`max_live_bytes`](Self::max_live_bytes) for the full list of what no budget here bounds —
    /// notably the basis term vectors, pair queue, scratch storage and allocator overhead.
    /// Treat it as a recoverability valve, not as a memory limit.
    ///
    /// **Not the effective limit on its own.** That is
    /// [`live_entry_allowance`], the `min` of this and what
    /// [`max_live_bytes`](Self::max_live_bytes) pays for — and at
    /// [`recommended`](Self::recommended) over a 16-byte entry the two are *equal*, so assigning
    /// this field by itself moves nothing (#322). [`with_live_entries`]
    /// sets both.
    ///
    /// [`live_entry_allowance`]: crate::grobner::F4Options::live_entry_allowance
    /// [`with_live_entries`]: crate::grobner::F4Options::with_live_entries
    pub max_live_nonzeros: usize,

    /// The bytes those live entries may occupy at once.
    ///
    /// **A second budget rather than a redefinition of
    /// [`max_live_nonzeros`](Self::max_live_nonzeros),** for the same reason FGLM's
    /// [`max_operator_bytes`] is one: changing what the older limit counted would make every figure
    /// recorded against it ambiguous. Both are enforced, and [`live_entry_allowance`] is the
    /// smaller of the two.
    ///
    /// **At [`recommended`](Self::recommended) they are numerically identical over a 16-byte
    /// entry** — `3_000_000_000 / 16` is exactly `187_500_000`. Assigning
    /// either alone therefore leaves the other binding at precisely the old value;
    /// [`with_live_budget`] sets both from one number (#322).
    ///
    /// An entry is a column index and a field element, so it costs `size_of::<(usize, F)>()`:
    /// **16 bytes over a 64-bit prime field and 40 over a 254-bit one.** An entry budget alone
    /// therefore admits 2.5x the memory over BN254 as over `Zp18446744073709551557` — the budget
    /// means something different at every field width, which is what this limit fixes by being
    /// stated in the unit that is allocated.
    ///
    /// # What it bounds, exactly
    ///
    /// **The `Vec<(usize, F)>` payload of the [`SparseRow`]s of
    /// the one batch currently being reduced, at that batch's peak, and nothing else.** That is the
    /// whole scope. In particular it does **not** bound, and nothing in F4 bounds in bytes:
    ///
    /// - **symbolic preprocessing's pending monomial queue**, which is bounded in *monomials* by
    ///   [`Self::max_matrix_columns`] since #305 — it admits only distinct monomials, and a
    ///   batch's distinct monomials are its columns — but by nothing stated in bytes. At twenty
    ///   variables a monomial is 80 bytes against an entry's 16. See
    ///   [`F4Statistics::max_pending_monomials`].
    /// - the `examined` and `covered` monomial sets, and the preprocessed row vector;
    /// - the column vector, the monomial-to-column map, and the two temporaries construction
    ///   builds them from — four copies of the column monomials, three live at once;
    /// - **the pair queue**, which is `O(|G|²)` in the basis size while every budget here bounds a
    ///   function of one batch, plus two lazy-deletion sets that only grow. See
    ///   [`F4Statistics::peak_pair_queue`].
    /// - **the basis**, held twice for the whole computation and three times during the final
    ///   interreduction, at several times an entry's cost per term. See
    ///   [`F4Statistics::peak_basis_terms`].
    /// - the dense buffer a backend reduces through, which is *reported* instead — see
    ///   [`BatchStatistics::dense_buffer_bytes`] —
    ///   because enforcing it here would make the default refuse computations the entry budget
    ///   admits, and under [`Backend::Dense`] it is a function of the shape alone, which the row
    ///   and column budgets already bound;
    /// - the elimination scratch buffer, which grows to its high-water mark and is never shrunk;
    /// - allocator slack: a `HashMap`'s power-of-two capacity and a `Vec`'s doubling, which the
    ///   payload arithmetic above excludes by construction.
    ///
    /// # How much that is
    ///
    /// **Measured, not estimated.** On `fukuoka-mq-III-n20-seed0` at a 20 000 000-entry cap the
    /// accounted peak is 195 MB and the process peaks at 14 075 MB: this budget sees **1.3%**. The
    /// omission does not scale with the budget either, so it cannot be used as a proxy even
    /// roughly. `docs/research/f4-resource-scaling.md` §9 has the per-site attribution and the
    /// method; `examples/f4_memory.rs` reproduces it.
    ///
    /// **So this is not a ceiling on the process and must not be read as one.** It is the knob that
    /// keeps *matrix* growth recoverable — which is what it was added for, and what it does well:
    /// the quantity is reproducible on any machine, where a resident-size limit is not. For the
    /// process figure use [`crate::util::peak_resident_bytes`].
    ///
    /// The name is deliberately unchanged. `max_entry_bytes` would describe the scope better, and
    /// the cost of renaming it is that every figure recorded against the old name becomes
    /// ambiguous — the same objection that made this a second budget rather than a redefinition of
    /// [`max_live_nonzeros`](Self::max_live_nonzeros). The scope is stated here instead.
    ///
    /// [`Backend::Dense`]: crate::linalg::echelon::Backend::Dense
    /// [`BatchStatistics::dense_buffer_bytes`]: crate::grobner::f4::BatchStatistics::dense_buffer_bytes
    /// [`F4Statistics::max_pending_monomials`]: crate::grobner::f4::F4Statistics::max_pending_monomials
    /// [`F4Statistics::peak_basis_terms`]: crate::grobner::f4::F4Statistics::peak_basis_terms
    /// [`F4Statistics::peak_pair_queue`]: crate::grobner::f4::F4Statistics::peak_pair_queue
    /// [`SparseRow`]: crate::linalg::sparse::SparseRow
    /// [`live_entry_allowance`]: crate::grobner::F4Options::live_entry_allowance
    /// [`max_operator_bytes`]: crate::grobner::FglmOptions::max_operator_bytes
    /// [`with_live_budget`]: crate::grobner::F4Options::with_live_budget
    pub max_live_bytes: usize,

    /// The most batches to process before giving up, or `None` for no limit.
    pub max_batches: Option<usize>,

    /// How long the computation may run before giving up, or `None` — the default — for no limit.
    ///
    /// **Checked once per batch**, beside [`Self::max_batches`], which is what makes the statistics
    /// a crossing leaves behind describe whole batches rather than a matrix caught halfway through
    /// being built. `None` means no clock is read anywhere, so the shipping path contains no timing
    /// whether or not [`F4Diagnostics::measure_stages`] is set.
    ///
    /// **Not a resource bound, and the distinction is in the type**: a crossing is
    /// [`F4Error::TimeBudgetExceeded`], whose [`stop_kind`](crate::grobner::F4Error::stop_kind) is
    /// [`StopKind::Time`] and never [`StopKind::Resource`]. A wall clock is a fact about one
    /// machine under one load, so a run stopped by it must not be compared against a run stopped
    /// by an entry count, which is reproducible anywhere. Ranking the two together would make a
    /// frontier depend on how busy the box was.
    ///
    /// Both engines also read it inside a batch from the second batch on, and abandon that batch
    /// whole. The signature engine, which takes graded batches under the default
    /// [`GradedEngine::Adaptive`](crate::grobner::GradedEngine::Adaptive), polls it every few rows
    /// (#2600). Conventional F4's serial symbolic closure, forward kernels and candidate finishing
    /// read a watchdog's flag between rows, as its passes on workers already did (#2603).
    ///
    /// It does not replace an external supervisor. Matrix construction is not interrupted, nor is
    /// anything between final interreduction's own stop points, so the elapsed time at a crossing
    /// is the budget *plus* whatever of those was in progress; a caller that must bound its own wall clock keeps a
    /// `recv_timeout` or equivalent as a hard backstop. What this adds is that the cooperative
    /// stop **returns**, and a return carries the statistics an abandoned thread cannot.
    ///
    /// [`F4Diagnostics::measure_stages`]: crate::grobner::F4Diagnostics::measure_stages
    /// [`F4Error::TimeBudgetExceeded`]: crate::grobner::F4Error::TimeBudgetExceeded
    /// [`StopKind::Resource`]: crate::grobner::StopKind::Resource
    /// [`StopKind::Time`]: crate::grobner::StopKind::Time
    pub max_wall_time: Option<Duration>,

    /// The most basis elements to accumulate before giving up, or `None` for no limit.
    ///
    /// Counts elements appended during the computation, before interreduction removes the
    /// redundant ones.
    ///
    /// Each engine counts its own working basis. The signature engine's holds one element a
    /// signature and can be several times the reduced basis (883 elements against 209 on
    /// Cyclic-7), or smaller than conventional F4's working basis. Under
    /// [`GradedEngine::Adaptive`] a cap the signature basis crosses falls back to conventional
    /// F4 under the same cap, so the call stops only where conventional F4 stops, and may
    /// complete where conventional F4 would not.
    ///
    /// [`GradedEngine::Adaptive`]: crate::grobner::GradedEngine::Adaptive
    pub max_basis_elements: Option<usize>,

    /// The resident size the process may reach, in bytes, or `None` — the default — for the
    /// constants above.
    ///
    /// Set by [`F4Options::with_memory_ceiling`], which derives the live budgets and the matrix
    /// caps from it ([`ResourcePolicy`]); assigning this field alone derives nothing. While it is
    /// set, both engines read the process's resident size before each batch and at the stop
    /// points of final interreduction (#1744), and stop with
    /// [`F4Error::MemoryCeilingExceeded`] above [`ResourcePolicy::resident_limit`], and the
    /// signature engine's matrix caps are the caller's scaled by the two engines' byte costs
    /// and not by ten.
    ///
    /// [`F4Error::MemoryCeilingExceeded`]: crate::grobner::F4Error::MemoryCeilingExceeded
    /// [`F4Options::with_memory_ceiling`]: crate::grobner::F4Options::with_memory_ceiling
    /// [`ResourcePolicy`]: crate::grobner::ResourcePolicy
    /// [`ResourcePolicy::resident_limit`]: crate::grobner::ResourcePolicy::resident_limit
    pub memory_ceiling: Option<usize>,
}

impl F4Limits {
    /// This group at [`F4Options::baseline`].
    ///
    /// [`F4Options::baseline`]: crate::grobner::F4Options::baseline
    pub fn baseline() -> Self {
        Self {
            max_matrix_rows: 200_000,
            max_matrix_columns: 200_000,
            max_live_nonzeros: 20_000_000,
            max_live_bytes: 320_000_000,
            max_batches: None,
            max_wall_time: None,
            max_basis_elements: None,
            memory_ceiling: None,
        }
    }

    /// This group at [`F4Options::recommended`].
    ///
    /// [`F4Options::recommended`]: crate::grobner::F4Options::recommended
    pub fn recommended() -> Self {
        Self {
            max_live_nonzeros: 187_500_000,
            max_live_bytes: 3_000_000_000,
            ..Self::baseline()
        }
    }
}

impl Default for F4Limits {
    /// [`recommended`](Self::recommended).
    fn default() -> Self {
        Self::recommended()
    }
}
