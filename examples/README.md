# Examples

Start with **[Getting started](#getting-started)**. Almost everything else here is a research
instrument: a program that measures one question, whose method and results are written up under
[`docs/research/`](../docs/research/). The library does not call them.

```bash
cargo run --release --example quickstart
cargo run --release --features external-runners --example f4_profile -- <args>
```

Many examples need a feature flag. `cargo` names the missing one if you leave it out:

| Feature | Used by |
|---|---|
| `external-runners` | comparison drivers, corpus runners and most fresh-process measurements |
| `research-work` | the work-counting and parallel-scheduling studies |
| `research-sigf4` | the signature-F4 studies |
| `research-zdd` | `zdd_normal_forms` |

Use `--release` for everything, published figures and head-to-heads against other engines
included (#1459); see [`docs/guide/benchmarking.md`](../docs/guide/benchmarking.md). Each file's
opening doc comment gives its arguments. `support/` holds modules that examples include with
`#[path]` and is not an example. Use `timing.rs` for shared timing helpers and
`tracking_allocator.rs` for heap peaks or allocation counts.

## Getting started

| Example | What it shows |
|---|---|
| `quickstart` | A tour of the public API, in the order a new user needs it. |
| `solve_one` | From a polynomial system with a known solution to that solution, by both routes. |
| `block_elimination` | A Gröbner basis under a block (elimination) order. |
| `specialize_slices` | Seeded slices of an underdetermined system, each a reproducible experiment. |
| `prime_slices` | Checked arithmetic on prime-field residue slices with caller-owned output. |

## Tools

| Example | What it does |
|---|---|
| `r1cs_import` | Imports an R1CS constraint system as polynomials and reports its size. |
| `f4_matrix_files` | Dumps, replays and exports (SMS) captured F4 matrices; see [`f4-matrix-files.md`](../docs/guide/f4-matrix-files.md). |
| `signature_matrix` | Captures and verifies [signature claim matrices](../docs/guide/f4-matrix-files.md#signature-claim-matrices) on the small and 31-bit lanes. |
| `f4_matrix_corpus` | Inspects, pins and verifies the live F4 matrix capture corpus. |
| `specialization_certificate` | Produces and checks certificates for the Kudo–Yokoyama one-example criterion (Fröberg and Moreno-Socías conjectures for one type), trusting no engine; msolve and F4 as corroboration (#2426). |

## Finite fields

| Example | What it measures |
|---|---|
| `field_reduction` | Which modular reduction each prime-field width should use. |
| `field_square` | Dedicated Montgomery squaring against `mul(a, a)` and `ark-ff`. |
| `field_vs_arkworks` | Zeebra's 4-limb prime fields against `ark-ff` on every shared operation. |
| `poly_vs_arkworks` | Transforms and dense polynomials against ark-poly; `zworkers=K` puts Zeebra's transforms on `K` workers. Use [`mle`](../docs/guide/polynomials.md#comparing-dense-multilinear-operations-1370) for multilinear and sumcheck rows. |
| `field_width` | What the field's storage width is worth, at both widths on the same work. |
| `batch_inversion` | What batch inversion is worth, and where it was and was not wired in. |
| `gpu_kernel_census` | The CPU side of the GPU-suitability question, per field width. |

## Univariate polynomials and the NTT

| Example | What it measures |
|---|---|
| `univariate_scaling` | The univariate layer's cost against degree, per stage, over four fields. |
| `univariate_primitives` | Zeebra's side of the per-primitive comparison with FLINT and NTL. |
| `ntt_access` | Whether the NTT is bound by memory access or by arithmetic. |
| `ntt_layout` | The cache-blocked radix-2 kernel against the reference (#1367), and with `kernel=packed` the packed 31-bit butterflies against either (#1208); `reversal=Q` and `against-reversal=Q` set either arm's bit reversal (#2268); `against-workers=N` reads a team against one thread (#2546). |
| `ntt_workers` | `evaluate_parallel` and `interpolate_parallel` at a team against the serial transforms, through the public routes (#2546). |
| `bluestein_crossover` | Where Bluestein beats the quadratic DFT at a prime-power factor. |
| `karatsuba_crossover` | Where Karatsuba beats schoolbook multiplication, per element width. |
| `multimodular_crossover` | Karatsuba against the multi-modular product over fields with no two-adic root. |
| `multiplication_dispatch` | Where each multiplication route wins, which sets the FFT crossover. |
| `division_crossover` | Where Newton inversion beats long division, per element width. |
| `gcd_crossover` | Monic GCD routes on seeded pairs, outputs checked before timing. |
| `bezout_crossover` | Classical against half-GCD for `xgcd`, `partial_bezout` and Berlekamp–Massey. |
| `resultant_crossover` | Euclidean against half-GCD scalar resultants. |
| `subproduct_crossover` | Where the subproduct tree beats quadratic interpolation. |
| `transform_tree_ab` | What a `KnownOrder` transform buys the subproduct tree. |
| `frobenius_power` | `x^q mod f` on the classical route against the cached-inverse one. |
| `modular_composition` | Brent–Kung modular composition against repeated `pow_mod`. |
| `graeffe_root` | Graeffe root finding against degree, stage by stage. |

## Multivariate polynomials and monomials

| Example | What it measures |
|---|---|
| `multivariate_mul` | Time and live heap of each multivariate multiplication route. |
| `bivariate_kronecker` | Dense bivariate products by Kronecker substitution against the dense triangle. |
| `heap_division` | Monagan–Pearce heap division against the merge route. |
| `gcd_routes` | Multivariate GCD routes, with size profiles kept apart from timing. |
| `determinant_sweep` | The cost of one Sylvester determinant across five matrix orders. |
| `resultant_recost` | The bivariate resultant route's field operations per stage and kernel on corpus-shaped pairs, beside the default route's work counters (#2480). |
| `determinant_width` | Field-width attribution and kernel comparison for the determinant stage. |
| `specialization_batch` | Per-sample specialization against a forward-difference batch. |
| `monomial_packing` | Packing small monomials into one `u64` comparison key. |
| `monomial_order_width` | F4 column sorts replayed with one-byte and two-word order dispatch. |
| `monomial_degree_profile` | Monomial degrees F4 actually meets, on Katsura under several orders. |
| `monomial_trace` | One F4 run's divisor queries, index inserts and term sorts, captured to a file and replayed; Mathic and FLINT read the same file (`research/2001-monomial-replay/`). |
| `zdd_normal_forms` | ZDD normal forms against the expanded-ANF route. |

## Linear algebra and elimination kernels

| Example | What it measures |
|---|---|
| `linalg_comparands` | Zeebra's side of the comparison with FFLAS-FFPACK, SpaSM, M4RI and FLINT. |
| `elimination_density` | How dense an F4 matrix really is, and what a dense representation costs. |
| `block_density` | Whether any real F4 matrix has a block dense enough for a dense tile kernel. |
| `blocked_dense_study` | Blocked dense elimination on the dense residual of a captured batch. |
| `elimination_kernel_study` | Elimination backends, including delayed subtraction, on captured matrices. |
| `accumulator_span` | Whether the shipped backend has a contiguous, vectorizable inner loop. |
| `lane_matrix_gate` | One serial forward pass over a captured matrix, per field, in the accumulator, the lane or #1792's byte lane. |
| `pivot_dependency_map` | Which forward-pass work needs the batch's own new pivots, and exact panel and sweep replays of it. |
| `wide_reduction_count` | Reads and products per cell of forward elimination over BN254 Fr and BLS12-381 Fr, and a 9-limb delayed-reduction lane against the shipped kernel and a shape control (#1801). |
| `signature_promotion_reach` | Per batch the parallel cascade gives up at a promotion: the promotion depth, the rows a promotion reaches as the cascade's outcomes foresee them against the rows the redo shows, and whether an unreached row ends as the cascade left it (#1918). Needs `research-promotion-reach`. |
| `signature_symbolic_rounds` | Symbolic preprocessing of the signature engine by round at 2³¹ − 1: the team's scans against the calling thread's commit, allocation, searches and renumbering, and the rounds under the 16,384-term floor (#1960). Needs `research-symbolic-rounds`. |
| `signature_cell_depth` | Products per cell of the signature engine's field reducer over BN254 Fr and BLS12-381 Fr: the reductions a delayed-reduction lane would keep (#1817). Needs `research-cell-depth`. |
| `shoup_scatter_gate` | Full-solve gate for the Shoup scatter kernel over a 62-bit prime. |
| `forward_kernel_study` | Serial and concurrent forward kernels on the same batch matrices. |
| `parallel_forward_calibration` | Per-batch serial against concurrent forward elimination. |
| `parallel_forward_study` | Whole F4 calls under each forward × backward arm. |
| `row_merge_study` | Frozen matrix replays: kernel timing apart from row-work counting. |
| `sparse_matvec_throughput` | Sparse matvec per field, storage format, block width and thread count. |
| `boolean_density` | What a `GF(2)` entry costs to store and to eliminate. |
| `gf2_packed_elimination` | Bit-packed `GF(2)` elimination against the generic sparse kernel. |
| `gf2_residual_replay` | The packed `GF(2)` route's residual-width reducer sweep. |

## The F4 engine

**Profiles and summaries**

| Example | What it measures |
|---|---|
| `air_chain` | Bound polynomial inputs from a coupled Plonky3 Poseidon2 AIR export, or time `--propagate` against its trace. |
| `propagation_control` | Compare a zero-fork probe with complete solves on dense MQ, Katsura and Poseidon2 (#1983). |
| `first_point_regret` | Time `first_point::solve` against its complete route alone, and how far a stop overruns its wall, on the AIR chain, planted MQ over GF(31) and sparse round-structured rows (#1981). |
| `f4_profile` | Where an F4 computation's time goes, per stage, for a named configuration. |
| `f4_degrees` | Where F4's work goes, degree by degree. |
| `f4_memory` | F4 memory, by tracking allocator and per-structure counters. |
| `f4_live_budget` | One F4 computation's peak RSS against its live-memory budget. |
| `f4_statistics` | F4's matrix and elimination counters beside Buchberger's. |
| `grobner_statistics` | Buchberger's algorithmic counters on the benchmark systems. |
| `f4_milestone` | F4 against classical Buchberger, at matched and default criteria. |
| `buchberger_reach` | Whether Buchberger reaches more instances now that it has the criteria. |
| `mq10_profile` | One digest-pinned MQ10 computation with stage clocks and work counters. |
| `msolve_gap` | Per-batch F4 work on `mq-random-10`, to set beside msolve's log. |

**Pairs, batches and scheduling**

| Example | What it measures |
|---|---|
| `pair_criteria` | What the pair-elimination criteria discard and save, in both engines. |
| `certification_criteria` | What the criteria prune from a certification pass. |
| `f4_schedule` | What reordering one degree's critical pairs is worth. |
| `f4_selection` | What reducer selection and the reducer cache do to the computation. |
| `batch_order_study` | Whole F4 calls under each batch order × forward-worker arm. |
| `batch_splitting_study` | Splitting an F4 batch into smaller matrices. |
| `f4_blocks` | What the row arrangement of a Macaulay matrix costs. |
| `column_sort_routes` | Stable against unstable column sort in matrix construction. |
| `worker_pool_study` | The research worker pool's executors. |
| `f4_trace_study` | How often an F4 trace transfers across instances of one shape. |
| `cold_warm_batch` | Cold solves to a verified point against one learned trace and its applies, over seeds of one shape (#1991). |
| `f4_checkpoint_sizes` | Checkpoint size and cost at quarter points of an F4 run. |
| `weight_detector_study` | The weight-vector detector's hit rate, weighted against grevlex. |
| `weighted_hilbert_study` | Weighted complete intersections under grevlex and their weighted order, against the weighted Hilbert series. |

**Symbolic preprocessing and interreduction**

| Example | What it measures |
|---|---|
| `symbolic_attribution` | Symbolic ablations on frozen batches, with the pair trajectory held fixed. |
| `symbolic_cost_model` | A per-batch cost model of symbolic preprocessing. |
| `reducer_row_reuse_census` | How many reducer rows the previous batch already built, in conventional F4. |
| `symbolic_parallel_price` | The per-batch price of level-parallel symbolic preprocessing. |
| `interreduction_routes` | Both final-interreduction routes over the corpus ladder. |
| `interreduction_repeats` | How much final-interreduction work repeats earlier reductions. |
| `interreduce_working_set` | Where the matrix interreduction route's memory goes. |
| `midrun_interreduction_census` | What reducer rows carry that a mid-run interreduction at a degree-1 element would remove. |

**Strategies, ablations and variants**

| Example | What it measures |
|---|---|
| `f4_ablation` | The M16 ablation: every configuration, every system, one table. |
| `m22_ablation` | M22's strategies, each asserted to return the same basis. |
| `m29_cost_model` | One fresh-process F4 run of a frozen M29 target on the shipping defaults. |
| `hilbert_study` | Whether a semiregularity model predicts what F4 finds. |
| `hilbert_driven` | What a Hilbert-driven degree cap is worth, and what certifying it costs. |
| `decompose_evidence` | Symbolic state with and without exact component decomposition. |
| `gf2_f4_dispatch` | F4 with bit-packed `GF(2)` elimination against the generic route. |
| `monte_carlo_zeros` | Exact F4 against Monte Carlo zero skipping. |
| `zero_acceptance_cost` | What an exact final check costs a randomized zero-skipping F4. |
| `sig_f4_study` | The signature engine against the shipping F4 on a frozen target; `--engine handover-trace` scores where a signature run should hand over to conventional F4 (#2258). |
| `false_zero_study` | Fault injection: each nonzero row of a signature run forced to zero. |
| `reuse_census` | One engine at one worker on a pinned or dense quadratic row, with #1075's adjacent-row buffer. The reuse census itself was retired (#1303). |
| `batch_policy_census` | grobx's round split and fall deferral, counted against the shipped pair loop. |
| `bilinear_census` | Matrix-level counts for the bilinear cohort, by bidegree. |
| `sparse_toric_counts` | F4's largest matrix on overdetermined multihomogeneous shapes. |

## FGLM and the lex basis

| Example | What it measures |
|---|---|
| `fglm_baseline` | What the FGLM pipeline has to beat, and the systems it may run on. |
| `fglm_conversion` | FGLM stage by stage, against computing the lex basis directly. |
| `fglm_profile` | Where a conversion's time and memory go, and how much border work repeats. |
| `fglm_ablation` | The M18 ablation: every strategy combination, every system. |
| `fglm_shape` | Which systems are in shape position, and what the shape route saves. |
| `fglm_border` | What deduplicating the border's normal forms is worth. |
| `fglm_parallel` | Whether the batched border reduction is worth parallelizing. |
| `dependence_stage_count` | What share of the classical walk's dependence stage a team could split (#1779), and the teams it formed a call (#1845). |
| `fglm_operators` | How sparse the multiplication operators are, and what they cost to store. |
| `fglm_operator_probe` | Operator construction at one border-worker count against another. |
| `fglm_border_memory` | What operator construction holds against what it returns, by border-worker count (#1778). |
| `fglm_storage` | Each operator representation's cost to store and to apply. |
| `fglm_control_probe` | What `FglmControl` costs when idle, and how far a deadline overruns. |
| `wiedemann_conversion` | Wiedemann (sparse) FGLM conversion. |
| `block_krylov_study` | Where scalar Wiedemann spends its time, and what block Krylov would remove. |
| `matrix_generator` | What a matrix generator costs for a planted `w x w` sequence: quadratic matrix Berlekamp–Massey against a divide-and-conquer approximant basis (#1964). `--dump FILE` writes the sequence and the generator's determinant at three points for `tools/external/linbox-driver planted` (#2003). |
| `fglm_block_wiedemann` | The block Wiedemann route against the scalar route on a synthetic dense system, stage by stage, with either certificate (#1964). |
| `fglm_operator_export` | The last multiplication operator of a frozen grevlex basis with its projection blocks, in a text format another engine reads, and Zeebra's direct evaluations of the products, sequences and minimal polynomial that engine is to reproduce (#2003; formats in [`tools/external/linbox-driver`](../tools/external/linbox-driver/README.md)). |
| `quotient_spectra` | Eigenvalues of multiplication operators on the quotient algebra. |
| `lex_pipeline` | One fresh-process complete lex-basis computation, for cross-engine tables. |
| `classify_before_lex` | Classifying a system before attempting a direct lex basis. |
| `lazy_roots_ablation` | Eager, lazy and gcd-first root extraction in first-point solving. |

## Solving systems

| Example | What it measures |
|---|---|
| `solve_baseline` | Both solving routes on every corpus system, with resources and outcome. |
| `solve_auto` | Four solving policies against an offline best-of-two. |
| `strategy_selection` | Every route on every system: the route-selection table. |
| `point_solving_screen` | Point solving on dense MQ, with the hybrid branches. |
| `gf2_points` | The opt-in `GF(2)` point-solving route on dense planted instances. |
| `sat_algebra` | What SAT costs and offers against Zeebra's algebra on Boolean systems. |
| `membership_witness` | Certifying a submitted basis, with and without membership witnesses. |
| `m33_qualify` | One fresh-process solve for M33's correctness and regression campaigns. |
| `m34_matrix` | The live matrix harness, not an M34 relic: one fresh-process solve of a corpus record by one portfolio arm. Merge-gate and milestone reads build it ([development guide](../docs/guide/development.md)). M45's adoption reads use its paired switch flags (`--coprime-stop`, `--shared-lane-reducers`, `--dense-quadratic-fewest-fl`, `--promote-first`, `--uncounted-forward`, `--f4-lane64`, each with a `--no-` form) and `--task point --point-route complete\|orchestrated\|orchestrated-unprojected\|projected` ([benchmarking guide](../docs/guide/benchmarking.md#adoption-read-switches-and-the-point-routes-2292-m45)). #1817's reads use `--wide-lane`, `--wide-lane-min-reuse N` and `--f4-wide-lane`, the 9-limb lane over BN254 Fr and BLS12-381 Fr ([benchmarking guide](../docs/guide/benchmarking.md#the-9-limb-lanes-switches-1817)). |
| `feature_costs` | What each cheap input feature costs beside the cheapest solve. |

## External engines and corpora

These drive cross-engine comparisons; see
[`docs/guide/external-engines.md`](../docs/guide/external-engines.md).

| Example | What it does |
|---|---|
| `competitive` | Renders the competitive board's Markdown from accumulated history. |
| `competitive_sweep` | Runs the measured and exploratory sweeps that feed the board. |
| `zeebra_driver` | Fresh-process Zeebra for `tools/external/comparand-scaling.py`. |
| `comparand_arm` | grobx, msolve or msolve's F4-only arm on one campaign record under a tier's wall, ceiling and worker count, with a typed outcome (`tools/campaign_manifest.py comparand-arms`). |
| `groebner_comparison` | Zeebra rows for the Gröbner-basis board, with checked basis artifacts. |
| `grobx_comparison` | The same, against grobx. |
| `sylvester_comparison` | The same, for Sylvester resultant systems. |
| `m4gb_comparison` | One dense overdetermined MQ row against M4GB. |
| `m5gb_paper_reference` | Zeebra's side of the M5GB paper-reference harness. |
| `public_corpus` | One public corpus input per process, checked against its reference basis. |
| `wide_corpus` | The wide corpus, every input reproducing its frozen SHA-256 pin. |
| `linear_generator_count` | Linear generators, led variables and substitutions across the corpora ([note](../docs/research/m37-linear-generator-count.md)). |
