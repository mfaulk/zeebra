//! The live matrix harness: one fresh-process solve of one `corpus-instance-v1` record by one
//! portfolio arm. The name is historical (#1012 Gate H, `research/m34-gate-h/`); the file is not an
//! M34 relic. Merge-gate A/B reads, milestone baselines and the campaign tools all build it
//! (`docs/guide/development.md`), and committed record commands name it, so it keeps the name.
//!
//! cargo run --release --features research-sigf4 --example m34_matrix -- --catalog FILE --id ID
//!     [--engine f4|cap16|adaptive|sig|sig-mc|fallback|mc|handover] [--workers N] [--wall-s S]
//!     [--wall-grace-s S] [--require-pinned] [--heartbeat FILE] [--heartbeat-s S]
//!     [--stages] [--team-idle] [--seed N] [--sketches N] [--sketch-min-reuse N] [--sketch-sample N]
//!     [--lane31|--no-lane31] [--lane64|--no-lane64] [--lane-min-reuse N] [--lane16|--no-lane16]
//!     [--lane-min-entries N] [--lane16-min-reuse N] [--interreduction-min-column-entries N] [--hilbert off|observe|certified-zeros+N] [--research-envelope]
//!     [--no-column-scan] [--pairs-team|--no-pairs-team]
//!     [--carry restart@D|continue@D|restart@fall|continue@fall] [--task gb|lex|point]
//!     [--reference-pairs] [--live-budget-mb N] [--matrix-side N] [--memory-ceiling SIZE]
//!     [--conversion-dimension N] [--conversion-mb N] [--wiedemann-workers N] [--parked-products CELLS|--no-parked-products]
//!     [--no-moment-certificate] [--dependence-workers N|--no-dependence-team|--sized-dependence-team]
//!     [--border-ceiling SIZE] [--conversion adaptive|classical|wiedemann]
//!     [--column-basis] [--digest resident|streamed] [--id-terms|--no-id-terms]
//!     [--frozen-basis] [--write-basis FILE]
//!     [--shared-coefficients|--no-shared-coefficients] [--adjacent-flat]
//!     [--band-cascade|--no-band-cascade] [--keep-cascade|--no-keep-cascade]
//!     [--keep-unreached|--no-keep-unreached]
//!     [--ranked-cascade|--no-ranked-cascade] [--band-width 4|8]
//!     [--coprime-stop|--no-coprime-stop] [--shared-lane-reducers|--no-shared-lane-reducers]
//!     [--dense-quadratic-fewest-fl|--no-dense-quadratic-fewest-fl]
//!     [--promote-first|--no-promote-first] [--uncounted-forward|--no-uncounted-forward]
//!     [--f4-lane64|--no-f4-lane64]
//!     [--wide-lane|--no-wide-lane] [--wide-lane-min-reuse N] [--f4-wide-lane|--no-f4-wide-lane]
//!     [--point-route complete|orchestrated]
//!
//! M45's adoption reads (#2292). `--coprime-stop` (#1538) and `--shared-lane-reducers` (#1595)
//! set the `SignatureTuning` fields of those names on `adaptive`'s signature engine and the `sig`
//! arm. `--dense-quadratic-fewest-fl` (#997), `--promote-first` (#1423) and `--uncounted-forward`
//! (#1818) set the `F4Reduction` fields on the conventional arms. `--f4-lane64` (#1409) sets
//! `F4Lanes::prime64_lane`, conventional F4's 64-bit lane, which `--lane64` does not. Each has a
//! `--no-` form; with neither the library default (off) stands. The reply records each as true,
//! false or null (neither form given), and none changes the basis.
//!
//! The 9-limb lane (#1817), over a 4-limb Montgomery prime field such as BN254 Fr or BLS12-381 Fr.
//! `--wide-lane` sets `crate::grobner::sigf4::SignatureTuning::wide_lane` on `adaptive`'s signature
//! engine and the `sig` arm, and `--wide-lane-min-reuse N` its reuse rule, `wide_lane_min_reuse`
//! (library default 4; `0` forces the lane on every batch). `--f4-wide-lane` sets
//! `F4Lanes::wide_lane`, conventional F4's serial forward pass, which `--wide-lane` does not. Both
//! switches have a `--no-` form and are recorded as the switches above are, `wide_lane_min_reuse`
//! as its number or null. `sig` reports `lane_batches`; over a field with no wide lane the flags
//! do nothing.
//!
//! `--point-route` (#2292) picks the point task's entry point on the `f4`, `cap16` and `adaptive`
//! arms, recorded as `point_route`. `orchestrated`, the default on those arms since #2329 as it
//! is the library's, calls `first_point::solve_with_control` (#1981) under the arm's options and
//! the conversion's control: the propagation probe, then the complete route `solve_one` runs. It
//! returns no basis. It reports `point_outcome` (found / none / unknown), `point_reason` (the
//! certificate or the stop), `point_returned_by` (propagation / complete), `coordinates`,
//! `point_verified` (the harness's own substitution into the equations), `point_attempts` with
//! `probe_limit_ns`, `point_probe` (the probe's stop, work and work limit) and, under
//! `--stages`, `point_stages`. `point` is null for an unknown, which is a `stopped` reply.
//! `complete` is the task as described below, the harness's own pipeline with its basis digest,
//! and the default on the other arms. The fill-gated projection and its two routes left with
//! M45's read (#2329).
//!
//! `--frozen-basis` (#1963, the `lex` and `point` tasks) takes the record's generators as the
//! reduced grevlex basis: no engine runs, `route` is null, `grevlex_ns` is the copy of the
//! generators, and `call_ns` is the conversion (and the search). FGLM trusts its input, so the
//! reply carries `frozen_basis_sha256`, the generators' `reduced-basis-v1` digest, computed after
//! every clock and peak, for a reader to hold against the digest the basis was frozen under, and
//! `pre_call_peak_rss_bytes`, the resident high-water mark before the call: reading a large basis
//! can set the process's peak, and `call_peak_rss_bytes` above this figure is the conversion's.
//! `--write-basis FILE` (the `gb` task) writes the basis to FILE as
//! `{"format":"frozen-basis-v1","basis_sha256":...,"equations":[...]}`, the elements monic and in
//! the digest's order, so the bytes depend on the basis alone; `equations` is a record's.
//!
//! `--column-basis` (#1342) takes the basis as a `ColumnBasis` through `f4_columns_reported`
//! (`f4`, `cap16`, `adaptive`) or `sig_f4_columns_reported` (`sig`), and digests it from its rows:
//! `basis_sha256` is the default route's. Only the `gb` task. `--id-terms` (#1240) sets
//! `crate::grobner::sigf4::SignatureTuning::id_terms` and `SigF4Options::id_terms`, so it reaches `adaptive`'s
//! signature route and the `sig` arm; `--no-id-terms` clears both, and with neither flag each
//! keeps its library default. `--shared-coefficients` and `--no-shared-coefficients` (#1415) do
//! the same for `crate::grobner::sigf4::SignatureTuning::shared_coefficients` and
//! `SigF4Options::shared_coefficients`.
//! `--wall-s` is the engine's own budget, which it checks between batches. `--wall-grace-s`
//! (#1870, default 10) bounds what one batch can add: that long past the wall the harness prints
//! a `status` "stopped" reply with a `TimeBudgetExceeded` error and `stopped_by` "harness", and
//! exits 0. That reply has no statistics; an engine stop inside the grace keeps its own.
//! `--require-pinned` (#1729) fails the launch unless the process's affinity mask holds exactly
//! `--workers` CPUs; the mask is recorded as `affinity` either way (null off Linux).
//! `--adjacent-flat` (#1608; the `sig` arm, one worker, `--features research-adjacent`) sets
//! `SignatureResearch::adjacent` to #1075's flat row buffer at its default budget and adds `adjacent`,
//! the buffer's totals; the basis is unchanged.
//!
//! `--engine mc` (#1321) is the probabilistic route, `f4_monte_carlo` at its default bound. Its
//! reply adds `failure_bound` (a decimal string: the record format has no floats), `seed`,
//! `seed_source`, `failed_blocks` and `screening`: the always-on screening counts (`blocks`,
//! `discarded_blocks`, `rows_ruled_zero`, `strongest_test`, `products`; #1334, #1417). The seed is
//! the operating system's unless `--seed` fixes it.
//!
//! `--task` (#1189) picks what the attempt computes. `gb`, the default, is the reduced grevlex
//! basis. `lex` converts the engine's grevlex basis to the reduced lex basis by FGLM, inside what
//! remains of the wall budget, and `basis_sha256` is then the lex basis' digest with order "lex".
//! With `--stages`, both `lex` and `point` add an `fglm` object with the conversion route,
//! fallback or cooperative stop, quotient dimension, operator counts and stage timings.
//! `--engine sig-mc` (#1184) is the signature engine's Monte Carlo zero test, `sig_f4_monte_carlo`:
//! `sig`'s options with the serial cascade and `SketchZeros` at its defaults, the seed as for
//! `mc`. It is one worker only (#1496): above one, the call fails. `--sketches N` fixes the sketch vectors a
//! test reads in place of the field's own (2 at a 31-bit prime, 1 at a 64-bit one), and
//! `--sketch-min-reuse N` sets the batch gate (`0` sketches every batch). Its reply adds
//! `failure_bound`, `seed`, `seed_source` and `sketch`: `batches`, `tests`, `rows_ruled_zero`,
//! `failures`, `products`, `sampled`, `sampled_products`, `refreshes`, `peak_bytes`, `capped`.
//! `--sketch-sample N` (#1496) sets `SketchZeros`'s `sample`.
//!
//! `point` adds the library's one-point search over that lex basis (`solve_from_lex_basis`, seeded
//! RNG) and reports `point` (found / none / inconsistent) and `coordinates`. `call_ns` charges every
//! stage; `grevlex_ns`, `fglm_ns` and `search_ns` split it. `call_cpu_ns` (#1609) is the process's
//! CPU time over the span `call_ns` clocks, every thread's, in 10 ms ticks.
//!
//! `--features m34-narrow-shapes` (#1574) builds only the shapes of M38's kernel rows
//! (`kernel_shapes!`), for development reads; a record of any other shape the full harness has
//! fails the attempt with a panic naming the feature. Every reply carries `shape_set`.
//!
//! Coefficients and the characteristic are read as decimal of any width, so BN254's and
//! BLS12-381's scalar fields are instantiated too (#1189). grobx needs p < 2^64, so those rows are
//! capability rows: Zeebra completes or does not, and grobx cannot run.
//!
//! `--reference-pairs` (#1185) runs the `sig` arm's pre-#1185 pair loop
//! (`SignatureResearch::reference_pairs`), the control arm of #1185's read. It changes the time,
//! not the basis or the per-criterion rejection counts.
//!
//! `--lane16` (#945, #1123) sets `F4Lanes::small_prime_lane` and `SigF4Options::small_prime_lane`, the
//! `u32` lane for primes at most 46,337, which Adaptive reaches through its signature route, and
//! `--no-lane16` clears both; without either, the library default (on since #1843).
//! `--lane-min-entries N` keeps either lane off any batch with fewer than `N` entries (#1123's rule).
//! `--lane16-min-reuse N` (#1843) sets `crate::grobner::sigf4::SignatureTuning::small_prime_lane_min_reuse`
//! on `adaptive`'s signature engine and the `sig` arm: the small lane's reuse rule, read as
//! `--lane-min-reuse` is; without the flag, the library default (4). `0` forces the lane on every
//! batch.
//!
//! `--lane31` (#1183) sets `F4Lanes::prime31_lane`, `crate::grobner::sigf4::SignatureTuning::prime31_lane` and
//! `SigF4Options::prime31_lane`: the 31-bit lane on F4's serial forward pass and in the signature
//! engine's reduction, for primes between 46,337 and 2^31. `--no-lane31` clears all three, and
//! with neither flag each keeps its library default (#1273: on in the signature engine, off on
//! F4's pass). `--lane-min-reuse N` sets `SigF4Options::prime31_lane_min_reuse` on the `sig` arm;
//! 0 forces the lane on every batch. `sig` reports `lane_batches` beside `batches`.
//! `--lane64` (#1408) sets `crate::grobner::sigf4::SignatureTuning::prime64_lane` and `SigF4Options::prime64_lane`:
//! the 64-bit lane (`u128` cells) in the signature engine's reduction, for the 64-bit primes from
//! 2^32 up. `--no-lane64` clears both; with neither flag each keeps its library default (off).
//! `--lane-min-reuse N` sets `SigF4Options::prime64_lane_min_reuse` too: a field has one lane.
//! `--no-column-scan` (#1407) clears `SigF4Options::column_scan` on the `sig` arm, which reports
//! `scan_batches` too. `--no-lead-index` (#1434) clears `SigF4Options::lead_index` on the `sig`
//! arm: the reducer search scans, so one binary reads the index against the scan.
//! `--band` (#1607) sets `SigF4Options::band` on the `sig` arm and `crate::grobner::sigf4::SignatureTuning::band` on
//! `adaptive`'s signature engine: targets four to a sweep in the 31-bit lane, the basis and the
//! counters unchanged. `--no-band` clears both; with neither the library default (on, #1610)
//! stands. `--band-min-sparse P` (the `sig` arm) sets
//! `SigF4Options::band_min_sparse_percent`. `sig` and the F4 arms report `band_rows`.
//! `--keep-cascade` (#1649) sets `SigF4Options::keep_cascade` on the `sig` arm and
//! `crate::grobner::sigf4::SignatureTuning::keep_cascade` on `adaptive`'s signature engine: above one worker a
//! batch in which a reducer row is promoted keeps the parallel cascade's rows when no promoted
//! row ends as an element. `--no-keep-cascade` clears both; with neither the library default
//! (on) stands. `sig --stages` reports `claim_promotion_kept`, `claim_discarded_products` and
//! `claim_promoted_ns`.
//! `--keep-unreached` (#1918) sets `crate::grobner::sigf4::SignatureTuning::keep_unreached` on
//! both arms: a batch the cascade gives up at a promotion keeps the rows no promotion reaches,
//! and the serial pass redoes only the others. `--no-keep-unreached` clears it; with neither the
//! library default (off) stands. `sig --stages` reports `claim_unreached_kept` and
//! `claim_unreached_redone`.
//!
//! `--ranked-on-bilinear` and `--no-ranked-on-bilinear` (#2277) set and clear
//! `SignatureTuning::ranked_on_bilinear`, on by default since M45: on `adaptive` the dispatcher sets the
//! ranked cascade for a bilinear input it keeps on the signature route, and `--route-only`
//! reports whether it fired as `ranked_on_bilinear`. No effect on the `sig` arm.
//! `--ranked-cascade` (#2156) sets `SigF4Options::ranked_cascade` on the `sig` arm and
//! `crate::grobner::sigf4::SignatureTuning::ranked_cascade` on `adaptive`'s signature engine: a
//! promoted reducer row joins the parallel cascade at its signature and no batch is redone on one
//! thread. `--no-ranked-cascade` clears both; with neither the library default (off) stands.
//!
//! `--band-width 4|8` (#2250) sets `crate::grobner::sigf4::SignatureTuning::band_width` on both arms:
//! the targets in a `--band-cascade` claim, eight taking one 64-byte cell per column. With neither
//! the library default (4) stands.
//!
//! `--band-cascade` (#1641) sets `SigF4Options::band_cascade` on the `sig` arm and
//! `crate::grobner::sigf4::SignatureTuning::band_cascade` on `adaptive`'s signature engine: above one worker the
//! parallel cascade claims four adjacent targets and sweeps them together. `--no-band-cascade`
//! clears both; with neither the library default (off) stands. It needs the band, so `--no-band`
//! turns it off too.
//! `--parallel-symbolic` (#1652) sets `SigF4Options::parallel_symbolic` on the `sig` arm and
//! `crate::grobner::sigf4::SignatureTuning::parallel_symbolic` on `adaptive`'s signature engine: above one worker,
//! symbolic preprocessing's rounds on the team, the basis and the counters unchanged.
//! `--no-parallel-symbolic` clears both; with neither the library default (on, #1652) stands.
//! `--narrow-by-terms`, `--sparse-high-degree` and
//! `--resident-live-share` (#1805) set the dispatcher's row-sized rules of the same names on
//! `crate::grobner::sigf4::SignatureTuning`, each off by default; the last also
//! reaches the `sig` arm, which reports `matrix_entries`.
//! `--sparse-cubic` (#1878) sets `SignatureTuning::sparse_cubic`, which the library has on by
//! default since #1895: the dispatcher sends a sparse input whose nonlinear generators all have
//! degree 3 or more to conventional F4. `--variable-count-rules` clears it with the other three.
//! `--sparse-cubic-linear` and `--no-sparse-cubic-linear` (#1895) set and clear
//! `SignatureTuning::sparse_cubic_linear`; without either, the library default (on since #1878).
//! `--bilinear-conventional` and `--no-bilinear-conventional` (#1850) set and clear
//! `SignatureTuning::bilinear_conventional`; with neither the library default (on since #2277)
//! stands. `--sparse-bilinear-conventional` (#1858) sets the switch of that name, off by default.
//! `--coprime-stop-on-overdetermined`, `--interreduction-lane-by-occupancy`,
//! `--sparse-bilinear-parallel` and `--promote-first-on-quadratic` (#2459) each set the shape
//! rule of that name and `--no-<rule>` clears it; all four are on by default since M46's read.
//! `--no-m46-rules` clears the seven switches that read adopted, those four with
//! `--uncounted-forward`, `--lane31` and `--f4-lane64`, which is the read's `off` arm;
//! `--m46-rules` sets them. A switch's own flag wins over the group's. The reply's `rules` names
//! the flags given, and `--route-only` says where the first and last rules fire.
//! `--route-only` prints the dispatcher's decision under the arm's options
//! (`route`, `team`, a `features` object) with `status` "route" and solves nothing.
//! `sig` reports `symbolic_pieces`, the pieces the team read.
//! `--interreduction-lane` (#1571, #1840) sets `SigF4Options::interreduction_lane` on the `sig`
//! arm and `crate::grobner::sigf4::SignatureTuning::interreduction_lane` on `adaptive`'s signature
//! engine: the final interreduction sweeps in the small lane up to 46,337 and the 31-bit lane
//! above it. With that switch, `--interreduction-min-column-entries N` requires an average
//! of N entries per column for the small lane only (#1949, default zero).
//! `--team-idle` (#1953, feature `research-team-idle`) reports stage thread times for
//! grevlex solves on the f4, cap16, adaptive and sig arms.
//!
//! `--pairs-team` (#1806) sets `SignatureTuning::pairs_team` on the `sig` arm and on `adaptive`'s
//! signature engine: each new element's pair loop reads the syzygy store on the call's workers.
//! `--no-pairs-team` clears it; without either, the library default (on since #1874). The
//! reply's `pairs_team_blocks` counts the blocks that ran on a team. Under
//! `research-sigf4` a positive `ZEEBRA_PAIRS_BLOCK` in the environment replaces the block's
//! 64 elements (#1874's read).
//!
//! `--interreduction-team` (#1655) sets `SigF4Options::interreduction_team` on the `sig` arm and
//! `crate::grobner::sigf4::SignatureTuning::interreduction_team` on `adaptive`'s signature engine: the final
//! interreduction sweeps its minimal elements on the call's workers. `--no-interreduction-team`
//! clears both; with neither the library default (on) stands.
//! Elsewhere the flags change nothing. BabyBear and KoalaBear records are instantiated with the
//! library's `BabyBear` and `KoalaBear` (`u32`-backed); 2^31 - 1 stays `Zp2147483647`.
//!
//! `--stages` (#1162) sets `F4Diagnostics::measure_stages` and adds the stage clocks (`stages`) and
//! always-on counters (`counters`) of the engine that ran, `adaptive`'s signature route in
//! conventional F4's terms (#1680); the point task adds `point_stages` (#1803); `sig` adds its always-on
//! `SigF4Statistics` as `counters`. The stage clocks cost 4–12% (`F4Diagnostics::measure_stages`), so a
//! staged attempt attributes time and is never a timing record. It also adds `remainder_stages`
//! (#1907): the call less its named stages as `remainder_ns`, divided into `selection_ns`,
//! `pairs_ns`, `criteria_ns`, `extraction_ns`, `update_ns`, `setup_ns` and `other_ns`. On
//! conventional F4 (#1935) the named stages are all of `stages`, `setup_ns` is the work before the
//! first batch, and `counters` carries the pair update's counts; `pairs_team_ns`, the part
//! of the pair loop that ran on a team; `elimination_setup_ns` and `elimination_settle_ns`, the
//! calling thread's two parts of `elimination_ns`; and `setup_sort_ns`, the generators' term sorts
//! inside `setup_ns` (#1941). Conventional F4's `stages` also carries two refinements outside
//! `total_ns` (#2753): `interreduction_minimize_ns` and `interreduction_reduce_ns`, which sum to
//! `interreduction_ns` on the division route and read zero when the matrix interreduction runs
//! (it does not fill the split), and `construction_collect_ns`, `_sort_ns`, `_map_ns` and
//! `_scatter_ns`.
//!
//! `--divmask` (#1937) sets `F4Diagnostics::measure_divmask` and adds `divmask` on conventional F4:
//! the divisor queries and scan steps, the negative tests, and how many of those the calibrated
//! mask, an exact support mask and one folded onto 128 bits would have decided. The probe replays
//! every scan, so a `--divmask` attempt is not a timing record. `--no-reducer-support-mask` turns
//! off `F4Reduction::reducer_support_mask` (#1937), for the paired read of the reducer search.
//! `--sparse-pair-leads`, `--ordered-row-insert`, `--indexed-term-sort` and `--sparse-symbolic` set
//! `F4Pairs::sparse_leads` (#1939), `F4Reduction::ordered_row_insert` (#2177),
//! `F4Reduction::indexed_term_sort` (#1941) and `F4Reduction::sparse_symbolic` (#1939) on, and
//! their `--no-` forms set them off; with neither the library default (on since #2244) stands.
//! `--support-term-sort` and `--no-support-term-sort` set and clear
//! `F4Reduction::support_term_sort` (#2262); with neither the library default (on since #2277)
//! stands.
//!
//! `--fit-parallel-workers` (#2155) sets `F4Reduction::fit_parallel_workers` on the conventional
//! arms: a batch too wide for the whole team's workspace runs on the workers that fit instead of
//! one. `--faugere-lachartre` sets `F4Reduction::batch_order` to `FaugereLachartre` there.
//! Conventional F4's `counters` carry `parallel_batches`, `parallel_fallback_batches`,
//! `parallel_fitted_batches` and `parallel_max_workers` from `F4Statistics::parallel_forward`.
//!
//! `--heartbeat FILE` (#1907) starts `zeebra::grobner::stage_heartbeat`: the running basis call's
//! stage clocks, rewritten every `--heartbeat-s` seconds (default 10) by a rename over FILE, so an
//! attempt killed at its wall or its memory ceiling leaves its last split. The harness's own stop
//! carries the last beat as `heartbeat`. Give `--stages` with it: without, the beat holds only the
//! clocks that are always on.
//!
//! `--hilbert` (#1080) sets `F4Pairs::hilbert` on the conventional arms. An active mode adds
//! `hilbert`: the count route's outcome, the degrees it certified, the pairs it dropped as certified
//! zeros and the pairs its sub-batch cap withheld (over-splitting). These are always-on counters,
//! so a `--hilbert` attempt is still a timing record.
//!
//! `--research-envelope` (#1076's limit check, M35 plan §7.3) lifts the forced signature engine's
//! size limits for the `sig` arm: 20 M matrix rows and columns and a 48 GiB live-byte budget, inside
//! the plan's 64 GiB research envelope. A result under it is labelled and never credited as a
//! default-limit completion (plan §8.3).
//!
//! `--live-budget-mb N` (#1186) sets the live budget to `N` MB (10^6 bytes) on every arm:
//! `F4Limits::max_live_bytes` with the entry cap lifted, so the byte budget binds at every field
//! width, and `SigF4Options::max_live_bytes` on `sig`. It is how a candidate shipping default is
//! read before it ships; a result under it is labelled like one under `--research-envelope`. Every
//! attempt reports `peak_live_entries`, `max_matrix_rows` and `max_matrix_columns` (conventional
//! and adaptive arms) or `peak_live_bytes` (`sig`). For conventional F4, `--stages` adds
//! `counters.bytes_per_entry`, `candidate_reserved_entries` and `max_estimated_bytes` (#1759).
//! The candidate reservation can exceed the peak entry count. The byte estimate includes
//! buffers and workspaces. On adaptive signature success the estimate is the exact peak
//! charged bytes and the entry count rounds down. On fallback the counters describe F4
//! and `signature_attempt` reports the separate signature charge.
//! `--matrix-side N` sets `F4Limits::max_matrix_rows` and `max_matrix_columns` on the conventional
//! arms, which Adaptive's signature attempt reads scaled as the dispatcher scales any caller's, and
//! `SigF4Options`' on `sig` (#1442). Either flag replaces `--research-envelope`'s figure for it.
//!
//! `--memory-ceiling SIZE` (#1730) states the resident size the process may reach, in bytes or
//! with a binary suffix (`64G`), and derives every arm's limits from it through
//! `ResourcePolicy`: the live budget, the matrix caps of each engine, and the conversion's
//! dimension, operator and span limits. A more specific flag above or below replaces its own
//! figure.
//!
//! `--conversion-dimension N` and `--conversion-mb N` (#1442, for #1452) set the limits `--task lex`
//! and `point` convert under: `FglmOptions::max_quotient_dimension`, which caps the classical walk,
//! and `N` MB (10^6 bytes) each for the operators and the span, with the entry caps lifted. The
//! border batch's closure takes the same bytes at 16 an entry, in place of its fixed counts.
//! `--wiedemann-workers N` (#1779, M42 package S) sets `FglmOptions::wiedemann_workers`, the
//! team the Wiedemann route's products are shared across; the library's default (16) without it.
//! The Wiedemann team is parked between products at 25,000 cells a member, the library's default
//! since M45 (#1969, #2329); `--parked-products CELLS` sets the gate and `--no-parked-products`
//! spawns the team per product as before. `--no-moment-certificate` certifies the conversion by
//! forward evaluation, as before M45; `--moment-certificate` is accepted and changes nothing.
//! `--dependence-workers N` sets `FglmOptions::dependence_workers`, a fixed team for the classical
//! walk's dependence stage, and `--no-dependence-team` is the serial walk. With neither the
//! library's default stands, the size rule since M46 (#2374, #2459), which
//! `--sized-dependence-team` also names: `FglmOptions::with_sized_dependence_team(16)`, a team of
//! up to sixteen on a walk of the rule's
//! dimension and the calling thread on a smaller one. The last of the three given stands. Under
//! `--stages` the `lex` task's `fglm.dependence_team` is the team the options asked for on a
//! classical walk of the reply's dimension, completed or stopped, and null on another route.
//! `--border-ceiling SIZE` (#1778, opt-in) then replaces the border batch's limits with those
//! `ResourcePolicy::border_batch` derives from `SIZE`: a quarter of it for the closures live at
//! once, each closure's caps, and closures built as `ClosureRows::Multipliers`.
//! `--conversion classical|adaptive|wiedemann` (#1233, M42 package W) sets
//! `FglmOptions::conversion_strategy`, which forces a conversion route; `--dense-operator-rule
//! quarter|operations` sets `FglmOptions::dense_operator_rule`, the test `adaptive` declines a
//! dense last operator by. Without them the library default stands. `--stages` reports
//! `span_row_operations`, `normal_form_calls` and `operator_cells`, the counts that rule is
//! derived from.
//! `--conversion` is refused on the `gb` task; the forced-route arms (#1803,
//! `tools/campaign_manifest.py arms`) read the dispatcher against its alternatives with it.
//!
//! `--carry` (#1076, M35 plan §7.3 arms 4 and 5) sets `SignatureResearch::carry` on the `sig` arm: once
//! signature degree `D` is finished, the run stops and conventional F4 finishes it on the same
//! workers, from the original inputs (`restart`) or from the elements at minimal leads plus the
//! inputs (`continue`). `@fall` instead hands off after the first finished degree at which the
//! minimal-lead count falls below its running maximum. The handoff is reported as `carry`, and
//! `call_ns` charges both legs.
//!
//! `fallback` (#1134, research only) is `adaptive` followed by one rule. When the dispatcher's
//! conventional route stops with a size refusal (`TooManyRows`, `TooManyColumns`,
//! `TooManyNonzeros`, `TooManyLiveBytes`), the forced signature engine (`sig`'s options) runs with
//! the wall budget that remains. The discarded attempt is charged to `call_ns` and reported as
//! `fallback_from`.
//!
//! The engines set exactly the options `examples/m33_qualify.rs` gives the #1011 arms on Z0, so a
//! cell here is the arm #1011 qualified. A typed refusal or budget stop is a normal exit with
//! `status` "refused" or "stopped" and the error's `Debug` text, the shape `tools/bench-job`'s
//! selection-outcome classifier reads. A stop's `stop_class` (#1759) is `internal-limit-refusal`
//! for a limit, derived from `--memory-ceiling` or stated, `memory-stop` for the engine's resident
//! read over the ceiling's limit, and `timeout`. `basis_sha256` is the corpus's
//! `reduced-basis-v1` digest (`tools/m34_public_corpus.py basis_digest`), so it compares directly
//! with the panel's `references.json`.
//!
//! After the call (#2152) the reply clocks the digest (`digest_ns`, with `digest_peak_rss_bytes`
//! read after it) and the basis' drop (`teardown_ns`) on their own, and `post_call_ns` is the wall
//! from the call's return to the reply. `--digest streamed`, the default since #2133, hashes the
//! same bytes in the same order without rendering the whole basis at once: windows of each
//! element's text order it, on `--workers` threads, and `digest_scratch_bytes` is the most it held.
//! `digest_order_renders` counts the partial renders the ordering made (#2266); far above
//! `basis_elements` means deep ties among many elements.
//! `--digest resident` renders every element first, as before #2133.

#[path = "support/streamed_digest.rs"]
mod streamed_digest;

use rand::{rngs::StdRng, SeedableRng};
use std::time::{Duration, Instant};
#[cfg(feature = "research-sigf4")]
use zeebra::grobner::{F4Error, ShippingReason, SignatureRoute};
use zeebra::{
    fields::{
        BabyBear, Bls12_381Fr, Bn254Fr, KnownOrder, KoalaBear, PrimeFieldElement32,
        PrimeFieldElement64, Zp18446744073709551557, Zp2, Zp2147483647, Zp31, Zp32003,
    },
    grobner::{
        f4_columns_reported, f4_monte_carlo, f4_reported, fglm_to_lex_with_control,
        solve_from_lex_basis, BatchOrder, ColumnBasis, ConversionStrategy, DenseOperatorRule,
        F4Diagnostics, F4Lanes, F4Limits, F4Options, F4Pairs, F4Parallel, F4Reduction,
        F4Statistics, F4Verification, FglmControl, FglmOptions, GradedEngine, HilbertSelection,
        MonteCarloZeros, ParallelForward, ParallelSymbolic, SolveOptions, SolveOutcome,
        SolveStages,
    },
    util::{peak_resident_bytes, Json, Sha256},
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const ENGINES: [&str; 8] = [
    "f4", "cap16", "adaptive", "sig", "sig-mc", "fallback", "mc", "handover",
];

#[derive(Debug, PartialEq)]
struct Args {
    catalog: String,
    id: String,
    engine: String,
    workers: usize,
    /// `--require-pinned` (#1729): the affinity mask must hold exactly `workers` CPUs.
    require_pinned: bool,
    wall: Duration,
    /// `--wall-grace-s` (#1870): how far past `wall` the harness waits for the engine's own stop.
    wall_grace: Duration,
    stages: bool,
    /// `--divmask` (#1937): `F4Diagnostics::measure_divmask` and the probe's counts.
    divmask: bool,
    /// `--no-reducer-support-mask` (#1937): `F4Reduction::reducer_support_mask` off.
    no_support_mask: bool,
    /// `--fit-parallel-workers` (#2155): `F4Reduction::fit_parallel_workers` on.
    fit_parallel_workers: bool,
    /// `--faugere-lachartre` (#2155): `F4Reduction::batch_order` is `FaugereLachartre`.
    faugere_lachartre: bool,
    /// `--[no-]sparse-pair-leads` (#1939): `F4Pairs::sparse_leads`; `None` keeps the default.
    sparse_pair_leads: Option<bool>,
    /// `--[no-]ordered-row-insert` (#2177), `--[no-]indexed-term-sort` (#1941) and
    /// `--[no-]sparse-symbolic` (#1939): the `F4Reduction` fields; `None` keeps the default.
    ordered_row_insert: Option<bool>,
    indexed_term_sort: Option<bool>,
    sparse_symbolic: Option<bool>,
    /// `--[no-]support-term-sort` (#2262): `F4Reduction::support_term_sort`; `None` keeps the
    /// default.
    support_term_sort: Option<bool>,
    /// `--heartbeat` and `--heartbeat-s` (#1907): the stage heartbeat's file and interval.
    heartbeat: Option<String>,
    heartbeat_interval: Duration,
    /// `--lane31` or `--no-lane31`; `None` keeps the library defaults.
    lane31: Option<bool>,
    /// `--lane64` or `--no-lane64`; `None` keeps the library defaults.
    lane64: Option<bool>,
    lane_min_reuse: Option<u32>,
    no_column_scan: bool,
    no_lead_index: bool,
    interreduction_lane: bool,
    interreduction_min_column_entries: usize,
    /// `--interreduction-team` or `--no-interreduction-team`: `SigF4Options::interreduction_team`
    /// and `crate::grobner::sigf4::SignatureTuning::interreduction_team`; `None` keeps the library default.
    interreduction_team: Option<bool>,
    /// `--pairs-team` or `--no-pairs-team` (#1806): `SignatureTuning::pairs_team` on both arms;
    /// `None` keeps the library default.
    pairs_team: Option<bool>,
    team_idle: bool,
    /// `--band` or `--no-band`: `SigF4Options::band` and `crate::grobner::sigf4::SignatureTuning::band`; `None` keeps
    /// the library defaults.
    band: Option<bool>,
    /// `--band-cascade` or `--no-band-cascade`: `SigF4Options::band_cascade` and
    /// `crate::grobner::sigf4::SignatureTuning::band_cascade`; `None` keeps the library default.
    band_cascade: Option<bool>,
    /// `--keep-cascade` or `--no-keep-cascade`: `SigF4Options::keep_cascade` and
    /// `crate::grobner::sigf4::SignatureTuning::keep_cascade`; `None` keeps the library default.
    keep_cascade: Option<bool>,
    /// `--keep-unreached` or `--no-keep-unreached` (#1918):
    /// `crate::grobner::sigf4::SignatureTuning::keep_unreached`; `None` keeps the library default.
    keep_unreached: Option<bool>,
    /// `--ranked-cascade` or `--no-ranked-cascade`: `SigF4Options::ranked_cascade` and
    /// `crate::grobner::sigf4::SignatureTuning::ranked_cascade`; `None` keeps the library default.
    ranked_cascade: Option<bool>,
    /// `--ranked-on-bilinear` or `--no-ranked-on-bilinear` (#2277):
    /// `SignatureTuning::ranked_on_bilinear`; `None` keeps the library default, on.
    ranked_on_bilinear: Option<bool>,
    /// `--band-width 4|8`: `crate::grobner::sigf4::SignatureTuning::band_width` on both arms;
    /// `None` keeps the library default.
    band_width: Option<usize>,
    /// `--band-min-sparse`: `SigF4Options::band_min_sparse_percent` on the `sig` arm.
    band_min_sparse: Option<u32>,
    /// `--parallel-symbolic` or `--no-parallel-symbolic`: `SigF4Options::parallel_symbolic` and
    /// its `F4Reduction` mirror; `None` keeps the library defaults.
    parallel_symbolic: Option<bool>,
    /// `--narrow-by-terms`, `--sparse-high-degree`, `--resident-live-share`: #1805's rules.
    narrow_by_terms: bool,
    sparse_high_degree: bool,
    resident_live_share: bool,
    /// `--sparse-cubic`: #1878's `SignatureTuning::sparse_cubic`, on in the library since #1895.
    sparse_cubic: bool,
    /// `--sparse-cubic-linear` or `--no-sparse-cubic-linear` (#1895); `None` keeps the library
    /// default, on since #1878.
    sparse_cubic_linear: Option<bool>,
    /// `--bilinear-conventional`, `--sparse-bilinear-conventional`: #1850's and #1858's
    /// `SignatureTuning` switches, off by default.
    bilinear_conventional: Option<bool>,
    sparse_bilinear_conventional: bool,
    /// `--route-only`: report `signature_route`'s decision and features, and solve nothing.
    route_only: bool,
    /// #2459's rule flags and `--[no-]m46-rules`.
    rules: Rules,
    /// `--variable-count-rules`: clear the four row-sized rules the library turns on.
    variable_count_rules: bool,
    reference_pairs: bool,
    /// `--lane16` or `--no-lane16`; `None` keeps the library default.
    lane16: Option<bool>,
    lane_min_entries: usize,
    /// `--lane16-min-reuse`; `None` keeps the library default.
    lane16_min_reuse: Option<u32>,
    hilbert: HilbertSelection,
    research_envelope: bool,
    /// `--live-budget-mb`, in bytes; `None` keeps the library default.
    live_budget: Option<usize>,
    /// `--matrix-side`; `None` keeps the library default.
    matrix_side: Option<usize>,
    /// `--memory-ceiling`, in bytes; `None` keeps the library's constants.
    memory_ceiling: Option<usize>,
    /// `--conversion-dimension`; `None` keeps the library default.
    conversion_dimension: Option<usize>,
    /// `--conversion-mb`, in bytes; `None` keeps the library default.
    conversion_bytes: Option<usize>,
    /// `--wiedemann-workers`; 1 keeps the scalar sequence on the calling thread.
    wiedemann_workers: usize,
    parked_products: Option<usize>,
    moment_certificate: bool,
    /// `--dependence-workers`; 1 (`--no-dependence-team`) keeps the dependence stage on the
    /// calling thread, and `None` keeps the library default.
    dependence_workers: Option<usize>,
    /// `--sized-dependence-team`: the size rule decides the dependence stage's team (#2374).
    sized_dependence_team: bool,
    /// `--border-ceiling`, in bytes; `None` keeps the border batch as the flags above leave it.
    border_ceiling: Option<usize>,
    /// `--conversion`; `None` keeps the library default.
    conversion: Option<ConversionStrategy>,
    /// `--dense-operator-rule`; `None` keeps the library default.
    dense_operator_rule: Option<DenseOperatorRule>,
    /// `--carry`: continue (true) or restart, and the boundary degree (`None` for `@fall`).
    carry: Option<(bool, Option<u64>)>,
    task: Task,
    /// `--seed`: the probabilistic route's seed, or `None` for the operating system's.
    seed: Option<u64>,
    /// `--sketches` and `--sketch-min-reuse`: the `sig-mc` arm's test strength and batch gate, or
    /// `None` for `SketchZeros`'s own.
    sketches: Option<u32>,
    sketch_min_reuse: Option<u32>,
    sketch_sample: Option<u32>,
    column_basis: bool,
    /// `--frozen-basis` (#1963): the record's generators are taken as the reduced grevlex basis.
    frozen_basis: bool,
    /// `--write-basis` (#1963): the file the gb task writes its basis to.
    write_basis: Option<String>,
    /// `--digest streamed` (#2152, the default since #2133): the digest hashed in byte order from
    /// windows, holding no rendering of the whole basis; `false` is `--digest resident`.
    streamed_digest: bool,
    /// `--id-terms` or `--no-id-terms`; `None` keeps the library defaults.
    id_terms: Option<bool>,
    /// `--shared-coefficients` or `--no-shared-coefficients`; `None` keeps the library defaults.
    shared_coefficients: Option<bool>,
    /// `--adjacent-flat`: `AdjacentMode::Flat` on the `sig` arm.
    adjacent_flat: bool,
    /// `--[no-]coprime-stop` (#1538) and `--[no-]shared-lane-reducers` (#1595): the
    /// `SignatureTuning` fields of those names on both arms; `None` keeps the library default.
    coprime_stop: Option<bool>,
    shared_lane_reducers: Option<bool>,
    /// `--[no-]dense-quadratic-fewest-fl` (#997), `--[no-]promote-first` (#1423) and
    /// `--[no-]uncounted-forward` (#1818): the `F4Reduction` fields; `None` keeps the default.
    dense_quadratic_fewest_fl: Option<bool>,
    promote_first: Option<bool>,
    uncounted_forward: Option<bool>,
    /// `--[no-]f4-lane64` (#1409): conventional F4's `F4Lanes::prime64_lane`, which `--lane64`
    /// does not set; `None` keeps the library default.
    f4_lane64: Option<bool>,
    /// `--[no-]wide-lane` and `--wide-lane-min-reuse` (#1817): `SignatureTuning::wide_lane` and
    /// its threshold on both arms; `None` keeps the library default.
    wide_lane: Option<bool>,
    wide_lane_min_reuse: Option<u32>,
    /// `--[no-]f4-wide-lane` (#1817): conventional F4's `F4Lanes::wide_lane`, which `--wide-lane`
    /// does not set; `None` keeps the library default.
    f4_wide_lane: Option<bool>,
    /// `--point-route` (#2292): the entry point the point task calls.
    point_route: PointRoute,
}

/// `--point-route` (#2292): which library entry point the point task calls.
#[derive(Clone, Copy, Debug, PartialEq)]
enum PointRoute {
    /// The arm's grevlex basis, FGLM, then the search: the task as it was before the flag.
    Complete,
    /// `first_point::solve_with_control` (#1981): propagation, then the complete route. The
    /// default for the point task on the arms that can run it (#2329).
    Orchestrated,
}

impl PointRoute {
    const ALL: [PointRoute; 2] = [PointRoute::Complete, PointRoute::Orchestrated];

    fn name(self) -> &'static str {
        match self {
            PointRoute::Complete => "complete",
            PointRoute::Orchestrated => "orchestrated",
        }
    }
}

/// The basis in the form its entry point returned.
enum Basis<const N: usize, F: FiniteField> {
    Polynomials(Vec<MultivariatePolynomial<N, F>>),
    Columns(ColumnBasis<N, F>),
}

/// `--task` (#1189): what the attempt computes. Every task starts from the engine's grevlex basis.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Task {
    /// `gb`: the reduced grevlex basis.
    GrevlexBasis,
    /// `lex`: the reduced lex basis, by FGLM from the grevlex basis.
    LexBasis,
    /// `point`: one point, by the library's search over that lex basis.
    OnePoint,
}

impl Task {
    fn name(self) -> &'static str {
        match self {
            Task::GrevlexBasis => "gb",
            Task::LexBasis => "lex",
            Task::OnePoint => "point",
        }
    }
}

/// #1798's `team_idle`: one object a stage, in nanoseconds of wall or of thread time.
#[cfg(feature = "research-team-idle")]
fn team_idle_json(report: &zeebra::grobner::team_idle::Report) -> Json {
    use zeebra::grobner::team_idle::Wait;
    let workers = report.workers;
    let stages = report.stages.iter().map(|s| {
        let mut fields = vec![
            ("stage".to_string(), Json::string(s.stage.name())),
            ("wall_ns".to_string(), Json::nanos(s.wall)),
            ("seated_ns".to_string(), Json::nanos(s.seated)),
        ];
        for wait in Wait::ALL {
            fields.push((
                format!("{}_wait_ns", wait.name()),
                Json::nanos(s.wait(wait)),
            ));
        }
        fields.push(("busy_ns".to_string(), Json::int(s.busy_ns())));
        fields.push(("idle_ns".to_string(), Json::int(s.idle_ns(workers))));
        let alone = s.one_thread(workers);
        fields.push(("one_thread_ns".to_string(), Json::nanos(alone)));
        Json::object(fields)
    });
    Json::object([
        ("workers", Json::size(workers)),
        ("wall_ns", Json::nanos(report.wall)),
        ("busy_ns", Json::int(report.busy_ns())),
        ("idle_ns", Json::int(report.idle_ns())),
        ("spinning_ns", Json::nanos(report.spinning())),
        ("stages", Json::Array(stages.collect())),
    ])
}

fn parse_args(raw: &[String]) -> Result<Args, String> {
    let mut point_route_given = false;
    let mut a = Args {
        catalog: String::new(),
        id: String::new(),
        engine: "f4".into(),
        workers: 1,
        require_pinned: false,
        wall: Duration::from_secs(300),
        wall_grace: Duration::from_secs(10),
        stages: false,
        divmask: false,
        no_support_mask: false,
        fit_parallel_workers: false,
        faugere_lachartre: false,
        sparse_pair_leads: None,
        ordered_row_insert: None,
        indexed_term_sort: None,
        sparse_symbolic: None,
        support_term_sort: None,
        heartbeat: None,
        heartbeat_interval: Duration::from_secs(10),
        lane31: None,
        lane64: None,
        lane_min_reuse: None,
        no_column_scan: false,
        no_lead_index: false,
        interreduction_lane: false,
        interreduction_min_column_entries: 0,
        interreduction_team: None,
        pairs_team: None,
        team_idle: false,
        band: None,
        band_cascade: None,
        keep_cascade: None,
        keep_unreached: None,
        ranked_cascade: None,
        ranked_on_bilinear: None,
        band_width: None,
        band_min_sparse: None,
        parallel_symbolic: None,
        narrow_by_terms: false,
        sparse_high_degree: false,
        sparse_cubic: false,
        sparse_cubic_linear: None,
        bilinear_conventional: None,
        sparse_bilinear_conventional: false,
        route_only: false,
        rules: Rules::default(),
        resident_live_share: false,
        variable_count_rules: false,
        reference_pairs: false,
        lane16: None,
        lane_min_entries: 0,
        lane16_min_reuse: None,
        hilbert: HilbertSelection::Off,
        research_envelope: false,
        live_budget: None,
        matrix_side: None,
        memory_ceiling: None,
        conversion_dimension: None,
        conversion_bytes: None,
        parked_products: Some(zeebra::grobner::PARKED_CELLS_PER_WORKER),
        moment_certificate: true,
        wiedemann_workers: FglmOptions::default().wiedemann_workers,
        dependence_workers: None,
        sized_dependence_team: false,
        border_ceiling: None,
        conversion: None,
        dense_operator_rule: None,
        carry: None,
        task: Task::GrevlexBasis,
        seed: None,
        sketches: None,
        sketch_min_reuse: None,
        sketch_sample: None,
        column_basis: false,
        frozen_basis: false,
        write_basis: None,
        streamed_digest: true,
        id_terms: None,
        shared_coefficients: None,
        adjacent_flat: false,
        coprime_stop: None,
        shared_lane_reducers: None,
        dense_quadratic_fewest_fl: None,
        promote_first: None,
        uncounted_forward: None,
        f4_lane64: None,
        wide_lane: None,
        wide_lane_min_reuse: None,
        f4_wide_lane: None,
        point_route: PointRoute::Complete,
    };
    let mut it = raw.iter();
    while let Some(arg) = it.next() {
        let mut value = || it.next().cloned().ok_or(format!("{arg} needs a value"));
        match arg.as_str() {
            "--catalog" => a.catalog = value()?,
            "--id" => a.id = value()?,
            "--engine" => a.engine = value()?,
            "--workers" => a.workers = value()?.parse().map_err(|_| "--workers")?,
            "--wall-s" => a.wall = Duration::from_secs(value()?.parse().map_err(|_| "--wall-s")?),
            "--wall-grace-s" => {
                a.wall_grace = Duration::from_secs(value()?.parse().map_err(|_| "--wall-grace-s")?)
            }
            "--require-pinned" => a.require_pinned = true,
            "--stages" => a.stages = true,
            "--divmask" => a.divmask = true,
            "--no-reducer-support-mask" => a.no_support_mask = true,
            "--fit-parallel-workers" => a.fit_parallel_workers = true,
            "--faugere-lachartre" => a.faugere_lachartre = true,
            "--sparse-pair-leads" => a.sparse_pair_leads = Some(true),
            "--no-sparse-pair-leads" => a.sparse_pair_leads = Some(false),
            "--ordered-row-insert" => a.ordered_row_insert = Some(true),
            "--no-ordered-row-insert" => a.ordered_row_insert = Some(false),
            "--indexed-term-sort" => a.indexed_term_sort = Some(true),
            "--no-indexed-term-sort" => a.indexed_term_sort = Some(false),
            "--support-term-sort" => a.support_term_sort = Some(true),
            "--no-support-term-sort" => a.support_term_sort = Some(false),
            "--sparse-symbolic" => a.sparse_symbolic = Some(true),
            "--no-sparse-symbolic" => a.sparse_symbolic = Some(false),
            "--heartbeat" => a.heartbeat = Some(value()?),
            "--heartbeat-s" => {
                let seconds: u64 = value()?.parse().map_err(|_| "--heartbeat-s")?;
                if seconds == 0 {
                    return Err("--heartbeat-s must be positive".to_string());
                }
                a.heartbeat_interval = Duration::from_secs(seconds);
            }
            "--seed" => a.seed = Some(value()?.parse().map_err(|_| "--seed")?),
            "--sketches" => a.sketches = Some(value()?.parse().map_err(|_| "--sketches")?),
            "--sketch-min-reuse" => {
                a.sketch_min_reuse = Some(value()?.parse().map_err(|_| "--sketch-min-reuse")?)
            }
            "--sketch-sample" => {
                a.sketch_sample = Some(value()?.parse().map_err(|_| "--sketch-sample")?)
            }
            "--lane31" => a.lane31 = Some(true),
            "--no-lane31" => a.lane31 = Some(false),
            "--lane64" => a.lane64 = Some(true),
            "--no-lane64" => a.lane64 = Some(false),
            "--lane-min-reuse" => {
                a.lane_min_reuse = Some(value()?.parse().map_err(|_| "--lane-min-reuse")?)
            }
            "--no-column-scan" => a.no_column_scan = true,
            "--no-lead-index" => a.no_lead_index = true,
            "--interreduction-min-column-entries" => {
                a.interreduction_min_column_entries = value()?
                    .parse()
                    .map_err(|_| "--interreduction-min-column-entries")?;
            }
            "--interreduction-lane" => a.interreduction_lane = true,
            "--interreduction-team" => a.interreduction_team = Some(true),
            "--no-interreduction-team" => a.interreduction_team = Some(false),
            "--team-idle" => a.team_idle = true,
            "--pairs-team" => a.pairs_team = Some(true),
            "--no-pairs-team" => a.pairs_team = Some(false),
            "--band" => a.band = Some(true),
            "--no-band" => a.band = Some(false),
            "--band-cascade" => a.band_cascade = Some(true),
            "--no-band-cascade" => a.band_cascade = Some(false),
            "--keep-cascade" => a.keep_cascade = Some(true),
            "--no-keep-cascade" => a.keep_cascade = Some(false),
            "--keep-unreached" => a.keep_unreached = Some(true),
            "--no-keep-unreached" => a.keep_unreached = Some(false),
            "--ranked-cascade" => a.ranked_cascade = Some(true),
            "--no-ranked-cascade" => a.ranked_cascade = Some(false),
            "--ranked-on-bilinear" => a.ranked_on_bilinear = Some(true),
            "--no-ranked-on-bilinear" => a.ranked_on_bilinear = Some(false),
            "--band-width" => {
                a.band_width = match value()?.as_str() {
                    "4" => Some(4),
                    "8" => Some(8),
                    _ => return Err("--band-width takes 4 or 8".into()),
                }
            }
            "--parallel-symbolic" => a.parallel_symbolic = Some(true),
            "--no-parallel-symbolic" => a.parallel_symbolic = Some(false),
            "--variable-count-rules" => a.variable_count_rules = true,
            "--narrow-by-terms" => a.narrow_by_terms = true,
            "--sparse-high-degree" => a.sparse_high_degree = true,
            "--sparse-cubic" => a.sparse_cubic = true,
            "--sparse-cubic-linear" => a.sparse_cubic_linear = Some(true),
            "--no-sparse-cubic-linear" => a.sparse_cubic_linear = Some(false),
            "--bilinear-conventional" => a.bilinear_conventional = Some(true),
            "--no-bilinear-conventional" => a.bilinear_conventional = Some(false),
            "--sparse-bilinear-conventional" => a.sparse_bilinear_conventional = true,
            "--route-only" => a.route_only = true,
            "--m46-rules" => a.rules.all = Some(true),
            "--no-m46-rules" => a.rules.all = Some(false),
            "--coprime-stop-on-overdetermined" => a.rules.coprime_stop = Some(true),
            "--no-coprime-stop-on-overdetermined" => a.rules.coprime_stop = Some(false),
            "--interreduction-lane-by-occupancy" => a.rules.interreduction_lane = Some(true),
            "--no-interreduction-lane-by-occupancy" => a.rules.interreduction_lane = Some(false),
            "--sparse-bilinear-parallel" => a.rules.sparse_bilinear = Some(true),
            "--no-sparse-bilinear-parallel" => a.rules.sparse_bilinear = Some(false),
            "--promote-first-on-quadratic" => a.rules.promote_first = Some(true),
            "--no-promote-first-on-quadratic" => a.rules.promote_first = Some(false),
            "--resident-live-share" => a.resident_live_share = true,
            "--band-min-sparse" => {
                a.band_min_sparse = Some(value()?.parse().map_err(|_| "--band-min-sparse")?)
            }
            "--reference-pairs" => a.reference_pairs = true,
            "--lane16" => a.lane16 = Some(true),
            "--no-lane16" => a.lane16 = Some(false),
            "--lane-min-entries" => {
                a.lane_min_entries = value()?.parse().map_err(|_| "--lane-min-entries")?
            }
            "--lane16-min-reuse" => {
                a.lane16_min_reuse = Some(value()?.parse().map_err(|_| "--lane16-min-reuse")?)
            }
            "--hilbert" => a.hilbert = hilbert_selection(&value()?)?,
            "--research-envelope" => a.research_envelope = true,
            "--matrix-side" => a.matrix_side = Some(value()?.parse().map_err(|_| "--matrix-side")?),
            "--live-budget-mb" => {
                let mb: usize = value()?.parse().map_err(|_| "--live-budget-mb")?;
                a.live_budget = Some(mb.saturating_mul(1_000_000));
            }
            "--memory-ceiling" => {
                a.memory_ceiling =
                    Some(zeebra::grobner::parse_memory_size(&value()?).ok_or("--memory-ceiling")?)
            }
            "--conversion-dimension" => {
                a.conversion_dimension =
                    Some(value()?.parse().map_err(|_| "--conversion-dimension")?)
            }
            "--dependence-workers" => {
                a.dependence_workers = Some(value()?.parse().map_err(|_| "--dependence-workers")?);
                a.sized_dependence_team = false;
            }
            "--sized-dependence-team" => a.sized_dependence_team = true,
            "--parked-products" => {
                a.parked_products = Some(value()?.parse().map_err(|_| "--parked-products")?)
            }
            "--no-dependence-team" => {
                a.dependence_workers = Some(1);
                a.sized_dependence_team = false;
            }
            "--no-parked-products" => a.parked_products = None,
            "--moment-certificate" => a.moment_certificate = true,
            "--no-moment-certificate" => a.moment_certificate = false,
            "--wiedemann-workers" => {
                a.wiedemann_workers = value()?.parse().map_err(|_| "--wiedemann-workers")?
            }
            "--conversion" => {
                a.conversion = Some(match value()?.as_str() {
                    "classical" => ConversionStrategy::Classical,
                    "adaptive" => ConversionStrategy::Adaptive,
                    "wiedemann" => ConversionStrategy::Wiedemann,
                    _ => return Err("--conversion".into()),
                })
            }
            "--dense-operator-rule" => {
                a.dense_operator_rule = Some(match value()?.as_str() {
                    "quarter" => DenseOperatorRule::QuarterDense,
                    "operations" => DenseOperatorRule::OperationCount,
                    _ => return Err("--dense-operator-rule".into()),
                })
            }
            "--conversion-mb" => {
                let mb: usize = value()?.parse().map_err(|_| "--conversion-mb")?;
                a.conversion_bytes = Some(mb.saturating_mul(1_000_000));
            }
            "--border-ceiling" => {
                a.border_ceiling =
                    Some(zeebra::grobner::parse_memory_size(&value()?).ok_or("--border-ceiling")?)
            }
            "--carry" => a.carry = Some(carry(&value()?)?),
            "--column-basis" => a.column_basis = true,
            "--frozen-basis" => a.frozen_basis = true,
            "--write-basis" => a.write_basis = Some(value()?),
            "--digest" => {
                a.streamed_digest = match value()?.as_str() {
                    "resident" => false,
                    "streamed" => true,
                    other => return Err(format!("--digest {other}: resident or streamed")),
                }
            }
            "--id-terms" => a.id_terms = Some(true),
            "--no-id-terms" => a.id_terms = Some(false),
            "--shared-coefficients" => a.shared_coefficients = Some(true),
            "--no-shared-coefficients" => a.shared_coefficients = Some(false),
            "--adjacent-flat" => a.adjacent_flat = true,
            "--coprime-stop" => a.coprime_stop = Some(true),
            "--no-coprime-stop" => a.coprime_stop = Some(false),
            "--shared-lane-reducers" => a.shared_lane_reducers = Some(true),
            "--no-shared-lane-reducers" => a.shared_lane_reducers = Some(false),
            "--dense-quadratic-fewest-fl" => a.dense_quadratic_fewest_fl = Some(true),
            "--no-dense-quadratic-fewest-fl" => a.dense_quadratic_fewest_fl = Some(false),
            "--promote-first" => a.promote_first = Some(true),
            "--no-promote-first" => a.promote_first = Some(false),
            "--uncounted-forward" => a.uncounted_forward = Some(true),
            "--no-uncounted-forward" => a.uncounted_forward = Some(false),
            "--f4-lane64" => a.f4_lane64 = Some(true),
            "--no-f4-lane64" => a.f4_lane64 = Some(false),
            "--wide-lane" => a.wide_lane = Some(true),
            "--no-wide-lane" => a.wide_lane = Some(false),
            "--wide-lane-min-reuse" => {
                a.wide_lane_min_reuse = Some(value()?.parse().map_err(|_| "--wide-lane-min-reuse")?)
            }
            "--f4-wide-lane" => a.f4_wide_lane = Some(true),
            "--no-f4-wide-lane" => a.f4_wide_lane = Some(false),
            "--point-route" => {
                let name = value()?;
                point_route_given = true;
                a.point_route = PointRoute::ALL
                    .into_iter()
                    .find(|route| route.name() == name)
                    .ok_or(format!("unknown point route {name}"))?;
            }
            "--task" => {
                a.task = match value()?.as_str() {
                    "gb" => Task::GrevlexBasis,
                    "lex" => Task::LexBasis,
                    "point" => Task::OnePoint,
                    t => return Err(format!("unknown task {t}")),
                }
            }
            other => return Err(format!("unknown argument {other}")),
        }
    }
    if a.catalog.is_empty() || a.id.is_empty() {
        return Err("--catalog and --id are required".into());
    }
    if !ENGINES.contains(&a.engine.as_str()) {
        return Err(format!("unknown engine {}", a.engine));
    }
    if a.workers == 0 {
        return Err("--workers must be positive".into());
    }
    if a.conversion.is_some() && a.task == Task::GrevlexBasis {
        return Err("--conversion is for the lex and point tasks".into());
    }
    if a.adjacent_flat
        && !(a.engine == "sig" && a.workers == 1 && cfg!(feature = "research-adjacent"))
    {
        return Err(
            "--adjacent-flat is for the sig arm at one worker, under research-adjacent".into(),
        );
    }
    let columns = ["f4", "cap16", "adaptive", "sig"].contains(&a.engine.as_str());
    if a.column_basis && !(columns && a.task == Task::GrevlexBasis) {
        return Err("--column-basis is for f4, cap16, adaptive and sig on the gb task".into());
    }
    if a.frozen_basis && a.task == Task::GrevlexBasis {
        return Err("--frozen-basis is for the lex and point tasks".into());
    }
    if a.write_basis.is_some() && (a.task != Task::GrevlexBasis || a.column_basis) {
        return Err("--write-basis is for the gb task's polynomial basis".into());
    }
    if a.team_idle
        && (a.route_only
            || !columns
            || a.task != Task::GrevlexBasis
            || !cfg!(feature = "research-team-idle"))
    {
        return Err("--team-idle requires the research-team-idle feature and the gb task on f4, cap16, sig or adaptive".into());
    }
    // #2329: the point task's default entry is the library's, the orchestrator, on the arms
    // whose engine is an `F4Options` the library can be handed. A frozen basis has no engine.
    let orchestrable = a.task == Task::OnePoint
        && !a.frozen_basis
        && ["f4", "cap16", "adaptive"].contains(&a.engine.as_str());
    if !point_route_given && orchestrable && !a.route_only {
        a.point_route = PointRoute::Orchestrated;
    }
    if a.point_route != PointRoute::Complete && !orchestrable {
        return Err(format!(
            "--point-route {} is for the point task on f4, cap16 and adaptive",
            a.point_route.name()
        ));
    }
    Ok(a)
}

fn carry(spec: &str) -> Result<(bool, Option<u64>), String> {
    let bad = || format!("--carry takes restart@D, continue@D or MODE@fall, not {spec}");
    let (mode, degree) = spec.split_once('@').ok_or_else(bad)?;
    let degree = match degree {
        "fall" => None,
        d => Some(d.parse().map_err(|_| bad())?),
    };
    match mode {
        "restart" => Ok((false, degree)),
        "continue" => Ok((true, degree)),
        _ => Err(bad()),
    }
}

fn hilbert_selection(mode: &str) -> Result<HilbertSelection, String> {
    match mode {
        "off" => Ok(HilbertSelection::Off),
        "observe" => Ok(HilbertSelection::Observe),
        m => match m.strip_prefix("certified-zeros+").map(str::parse) {
            Some(Ok(slack)) => Ok(HilbertSelection::CertifiedZeros { slack }),
            _ => Err(format!("unknown Hilbert selection {mode}")),
        },
    }
}

#[derive(Debug)]
struct Record {
    id: String,
    digest: String,
    /// Decimal, so the 254- and 255-bit pairing scalar fields (#1189) are records too.
    characteristic: String,
    variables: Vec<String>,
    /// Coefficients as decimal residues, read into the field by [`from_decimal`], and each
    /// monomial's nonzero exponents as (variable, exponent): a record's dense vectors would be
    /// held twice beside the system, once here and once in it (#2773).
    equations: Vec<Vec<(String, Vec<(u32, u32)>)>>,
}

/// The nonzero entries of a dense exponent vector.
#[cfg(test)]
fn sparse_exponents(dense: &[u32]) -> Vec<(u32, u32)> {
    (0u32..)
        .zip(dense)
        .filter(|&(_, &e)| e != 0)
        .map(|(v, &e)| (v, e))
        .collect()
}

/// A record's `exponents` text, `[e, e, ...]` already checked as JSON, as its nonzero entries.
/// Read byte by byte: it is most of a dense record's text.
fn read_exponents(text: &str, width: usize) -> Result<Vec<(u32, u32)>, &'static str> {
    let inner = text.strip_prefix('[').and_then(|t| t.strip_suffix(']'));
    let inner = inner.ok_or("bad exponent")?.trim_ascii().as_bytes();
    let mut sparse = Vec::new();
    let mut count = 0u32;
    let mut at = 0;
    while at < inner.len() {
        if count > 0 {
            // Checked JSON: whitespace, then the comma, then whitespace.
            at += inner[at..]
                .iter()
                .take_while(|b| b.is_ascii_whitespace())
                .count()
                + 1;
            at += inner[at..]
                .iter()
                .take_while(|b| b.is_ascii_whitespace())
                .count();
        }
        let digits = inner[at..]
            .iter()
            .take_while(|b| b.is_ascii_digit())
            .count();
        let mut e = 0u32;
        for &d in &inner[at..at + digits] {
            e = e
                .checked_mul(10)
                .and_then(|e| e.checked_add(u32::from(d - b'0')))
                .ok_or("bad exponent")?;
        }
        if digits == 0
            || inner
                .get(at + digits)
                .is_some_and(|b| !b",\t\n\r ".contains(b))
        {
            return Err("bad exponent");
        }
        if e != 0 {
            sparse.push((count, e));
        }
        count += 1;
        at += digits;
    }
    if count as usize != width {
        return Err("exponent vector of the wrong length");
    }
    Ok(sparse)
}

/// The element of `F` congruent to the non-negative decimal `digits`, of any width.
fn from_decimal<F: FiniteField>(digits: &str) -> Result<F, String> {
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!("not a decimal residue: {digits:?}"));
    }
    // Horner in base 10^18, the largest power of ten below 2^64.
    let mut value = F::zero();
    for chunk in digits.as_bytes().chunks(18) {
        let text = std::str::from_utf8(chunk).expect("ASCII digits");
        let shift = (0..chunk.len()).fold(F::one(), |s, _| s * F::new(10));
        value = value * shift + F::new(text.parse().expect("at most 18 digits"));
    }
    Ok(value)
}

/// The record `id` in a catalog's text.
///
/// Every record's `equations` is checked and stepped over rather than built as a tree, and only
/// `id`'s is read, term by term, into [`Record::equations`]. A tree of the AIR chain's dense
/// exponent vectors took about 12 bytes per byte of text, 30 GB at height 4 (#2773).
fn find_record(catalog: &str, id: &str) -> Result<Record, String> {
    let mut diverted = Vec::new();
    let records = Json::parse_diverting(catalog, "equations", |text| {
        diverted.push(text);
        Json::size(diverted.len() - 1)
    })
    .map_err(|e| format!("catalog is not JSON: {e:?}"))?;
    let record = records
        .items()
        .iter()
        .find(|r| r.get("id").and_then(Json::as_str) == Some(id))
        .ok_or(format!("no record {id}"))?;
    let text = |j: Option<&Json>, what: &str| {
        j.and_then(Json::as_str)
            .map(str::to_string)
            .ok_or(format!("{id}: missing {what}"))
    };
    if text(record.get("schema"), "schema")? != "corpus-instance-v1" {
        return Err(format!("{id}: not a corpus-instance-v1 record"));
    }
    if text(record.get("order"), "order")? != "grevlex" {
        return Err(format!("{id}: only grevlex records are supported"));
    }
    let field = record.get("field").ok_or(format!("{id}: missing field"))?;
    if field.get("extension_degree").and_then(Json::as_int) != Some(1) {
        return Err(format!("{id}: only prime fields are supported"));
    }
    let characteristic = text(field.get("characteristic"), "characteristic")?;
    if characteristic.is_empty() || !characteristic.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!("{id}: characteristic is not a decimal integer"));
    }
    let variables = record
        .get("variables")
        .map_or(&[][..], Json::items)
        .iter()
        .map(|v| v.as_str().map(str::to_string).ok_or("non-string variable"))
        .collect::<Result<Vec<_>, _>>()?;
    let equations_text = record
        .get("equations")
        .and_then(Json::as_int)
        .map_or("[]", |i| diverted[i as usize]);
    let mut exponent_texts = Vec::new();
    let equations_json = Json::parse_diverting(equations_text, "exponents", |text| {
        exponent_texts.push(text);
        Json::size(exponent_texts.len() - 1)
    })
    .map_err(|e| format!("{id}: equations are not JSON: {e:?}"))?;
    let mut equations = Vec::new();
    for equation in equations_json.items() {
        let mut terms = Vec::new();
        for term in equation.items() {
            let coefficient = match term.get("coefficient").map(Json::items) {
                Some([c]) => {
                    let c = text(Some(c), "coefficient")?;
                    if c.is_empty() || !c.bytes().all(|b| b.is_ascii_digit()) {
                        return Err(format!("{id}: coefficient {c:?} is not a decimal residue"));
                    }
                    c
                }
                _ => return Err(format!("{id}: a prime-field coefficient is one integer")),
            };
            let text = term
                .get("exponents")
                .and_then(Json::as_int)
                .map_or("[]", |i| exponent_texts[i as usize]);
            let exponents =
                read_exponents(text, variables.len()).map_err(|e| format!("{id}: {e}"))?;
            terms.push((coefficient, exponents));
        }
        equations.push(terms);
    }
    Ok(Record {
        id: id.to_string(),
        digest: text(
            record.get("normalized_input_digest"),
            "normalized_input_digest",
        )?,
        characteristic,
        variables,
        equations,
    })
}

fn polynomials<const N: usize, F: FiniteField>(
    record: &Record,
) -> Vec<MultivariatePolynomial<N, F>> {
    let mut dense = vec![0u32; record.variables.len()];
    record
        .equations
        .iter()
        .map(|terms| {
            let terms: Vec<(F, Monomial<N>)> = terms
                .iter()
                .map(|(c, e)| {
                    dense.fill(0);
                    for &(v, x) in e {
                        dense[v as usize] = x;
                    }
                    (from_decimal(c).expect("validated"), Monomial::new(&dense))
                })
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

/// JSON string as Python's `json.dumps(..., ensure_ascii=True)` writes it.
fn json_string(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 || (c as u32) > 0x7e => {
                let mut buf = [0u16; 2];
                for unit in c.encode_utf16(&mut buf) {
                    out.push_str(&format!("\\u{unit:04x}"));
                }
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// `reduced-basis-v1`: the compact, sorted-key JSON of `{basis, field, format, order, variables}`,
/// each element monic at its grevlex leading term with its terms sorted by exponent tuple, and the
/// elements sorted by their encoded bytes; exactly `tools/m34_public_corpus.py basis_digest`.
///
/// `order` is the basis' order as the digest names it, "grevlex" or (#1189) "lex". The scaling is
/// grevlex-monic under either, as `basis_digest` does; it only has to be canonical.
///
/// The elements' text is hashed as a stream rather than joined into one document (#1294), so the
/// harness holds one rendering of the basis beside it, not two.
fn reduced_basis_digest<const N: usize, F: FiniteField>(
    basis: &[MultivariatePolynomial<N, F>],
    record: &Record,
    order: &str,
) -> String {
    let elements = basis
        .iter()
        .filter(|p| !p.is_zero())
        .map(|p| p.terms().iter().collect());
    digest_of_elements(elements, record, order)
}

/// [`reduced_basis_digest`] read from a column basis' rows (#1342), with no polynomial built.
fn column_basis_digest<const N: usize, F: FiniteField>(
    basis: &ColumnBasis<N, F>,
    record: &Record,
    order: &str,
) -> String {
    let elements = (0..basis.len())
        .filter(|&i| !basis.row(i).is_empty())
        .map(|i| basis.terms(i).collect());
    digest_of_elements(elements, record, order)
}

/// Outside `digest_of_elements` so that the sort is compiled once per `N`, not per field (#1546).
fn sort_by_exponents<const N: usize>(terms: &mut [(&Monomial<N>, usize)]) {
    terms.sort_unstable_by(|a, b| a.0.exponents().cmp(b.0.exponents()));
}

/// The digest over nonzero elements, each given as its terms in any order.
fn digest_of_elements<'a, const N: usize, F: FiniteField + 'a>(
    elements: impl Iterator<Item = Vec<(&'a Monomial<N>, &'a F)>>,
    record: &Record,
    order: &str,
) -> String {
    use std::fmt::Write;
    let mut elements: Vec<String> = elements
        .map(|terms| {
            let lead = terms.iter().max_by(|a, b| ORDER.cmp(a.0, b.0)).unwrap();
            let scale = lead.1.inverse();
            let mut sorted: Vec<(&Monomial<N>, usize)> =
                terms.iter().enumerate().map(|(i, t)| (t.0, i)).collect();
            sort_by_exponents(&mut sorted);
            let mut out = String::from("[");
            for (i, &(m, term)) in sorted.iter().enumerate() {
                out.push_str(if i == 0 { "[[" } else { ",[[" });
                for (j, e) in m.exponents().iter().enumerate() {
                    let sep = if j == 0 { "" } else { "," };
                    write!(out, "{sep}{e}").unwrap();
                }
                write!(out, "],[\"{}\"]]", *terms[term].1 * scale).unwrap();
            }
            out.push(']');
            out.shrink_to_fit();
            out
        })
        .collect();
    elements.sort_unstable();
    let mut hash = Sha256::new();
    hash.update(DIGEST_HEAD);
    for (i, element) in elements.iter().enumerate() {
        if i > 0 {
            hash.update(b",");
        }
        hash.update(element.as_bytes());
    }
    hash.update(digest_trailer(record, order).as_bytes());
    hash.hex()
}

const DIGEST_HEAD: &[u8] = b"{\"basis\":[";

/// What `reduced-basis-v1` hashes after the elements.
fn digest_trailer(record: &Record, order: &str) -> String {
    let variables: Vec<String> = record.variables.iter().map(|v| json_string(v)).collect();
    format!(
        "],\"field\":{{\"characteristic\":\"{}\",\"defining_polynomial\":[],\"extension_degree\":1}},\"format\":\"reduced-basis-v1\",\"order\":{},\"variables\":[{}]}}",
        record.characteristic,
        json_string(order),
        variables.join(",")
    )
}

/// One element's `reduced-basis-v1` text, as [`digest_of_elements`] renders it, into `out`;
/// stops after the first term that takes `out` past `limit`.
fn render_element<const N: usize, F: FiniteField>(
    terms: &[(&Monomial<N>, &F)],
    out: &mut Vec<u8>,
    limit: usize,
) {
    use std::io::Write;
    let lead = terms.iter().max_by(|a, b| ORDER.cmp(a.0, b.0)).unwrap();
    let scale = lead.1.inverse();
    let mut sorted: Vec<(&Monomial<N>, usize)> =
        terms.iter().enumerate().map(|(i, t)| (t.0, i)).collect();
    sort_by_exponents(&mut sorted);
    out.push(b'[');
    for (i, &(m, term)) in sorted.iter().enumerate() {
        out.extend_from_slice(if i == 0 { b"[[" } else { b",[[" });
        for (j, e) in m.exponents().iter().enumerate() {
            if j > 0 {
                out.push(b',');
            }
            push_decimal(out, *e);
        }
        write!(out, "],[\"{}\"]]", *terms[term].1 * scale).unwrap();
        if out.len() > limit {
            return;
        }
    }
    out.push(b']');
}

/// `e` in decimal, as `Display` writes it.
fn push_decimal(out: &mut Vec<u8>, mut e: u32) {
    let mut buf = [0u8; 10];
    let mut k = buf.len();
    loop {
        k -= 1;
        buf[k] = b'0' + (e % 10) as u8;
        e /= 10;
        if e == 0 {
            break;
        }
    }
    out.extend_from_slice(&buf[k..]);
}

/// A polynomial basis' nonzero elements as [`streamed_digest::ElementText`].
struct PolynomialTexts<'a, const N: usize, F: FiniteField>(Vec<&'a MultivariatePolynomial<N, F>>);

impl<const N: usize, F: FiniteField + Sync> streamed_digest::ElementText
    for PolynomialTexts<'_, N, F>
{
    fn count(&self) -> usize {
        self.0.len()
    }
    fn render(&self, i: usize, out: &mut Vec<u8>, limit: usize) {
        let terms: Vec<(&Monomial<N>, &F)> = self.0[i].terms().iter().collect();
        render_element(&terms, out, limit);
    }
}

/// A column basis' nonempty rows as [`streamed_digest::ElementText`].
struct ColumnTexts<'a, const N: usize, F>(&'a ColumnBasis<N, F>, Vec<usize>);

impl<const N: usize, F: FiniteField + Sync> streamed_digest::ElementText for ColumnTexts<'_, N, F> {
    fn count(&self) -> usize {
        self.1.len()
    }
    fn render(&self, i: usize, out: &mut Vec<u8>, limit: usize) {
        let terms: Vec<(&Monomial<N>, &F)> = self.0.terms(self.1[i]).collect();
        render_element(&terms, out, limit);
    }
}

/// The reply's `basis_sha256`: resident as before, or (`--digest streamed`, #2152) streamed on
/// `threads` threads, with what the stream held.
fn basis_digest<const N: usize, F: FiniteField + Sync>(
    basis: &Basis<N, F>,
    record: &Record,
    order: &str,
    streamed: Option<usize>,
) -> (String, Option<streamed_digest::StreamStats>) {
    let Some(threads) = streamed else {
        return match basis {
            Basis::Polynomials(b) => (reduced_basis_digest(b, record, order), None),
            Basis::Columns(b) => (column_basis_digest(b, record, order), None),
        };
    };
    let plan = streamed_digest::Streaming::with_threads(threads);
    let trailer = digest_trailer(record, order);
    let (digest, stats) = match basis {
        Basis::Polynomials(b) => {
            let texts = PolynomialTexts(b.iter().filter(|p| !p.is_zero()).collect());
            streamed_digest::streamed_digest(&texts, DIGEST_HEAD, trailer.as_bytes(), plan)
        }
        Basis::Columns(b) => {
            let rows = (0..b.len()).filter(|&i| !b.row(i).is_empty()).collect();
            let texts = ColumnTexts(b, rows);
            streamed_digest::streamed_digest(&texts, DIGEST_HEAD, trailer.as_bytes(), plan)
        }
    };
    (digest, Some(stats))
}

/// The engine name `--frozen-basis` runs under (#1963): none.
const FROZEN_BASIS: &str = "frozen-basis";

/// `--write-basis` (#1963): the basis as a record's `equations`, each element monic at its grevlex
/// leading term with its terms sorted by exponent tuple and the elements sorted by their text, as
/// `reduced-basis-v1` orders them, so the file's bytes depend on the basis alone. `digest` is the
/// reply's `basis_sha256`.
fn write_basis<const N: usize, F: FiniteField>(
    path: &str,
    basis: &[MultivariatePolynomial<N, F>],
    digest: &str,
) -> std::io::Result<()> {
    use std::{fmt::Write as _, io::Write as _};
    let mut elements: Vec<String> = basis
        .iter()
        .filter(|p| !p.is_zero())
        .map(|p| {
            let terms: Vec<(&Monomial<N>, &F)> = p.terms().iter().collect();
            let lead = terms.iter().max_by(|a, b| ORDER.cmp(a.0, b.0)).unwrap();
            let scale = lead.1.inverse();
            let mut sorted: Vec<(&Monomial<N>, usize)> =
                terms.iter().enumerate().map(|(i, t)| (t.0, i)).collect();
            sort_by_exponents(&mut sorted);
            let mut out = String::from("[");
            for (i, &(m, term)) in sorted.iter().enumerate() {
                let sep = if i == 0 { "" } else { "," };
                write!(
                    out,
                    "{sep}{{\"coefficient\":[\"{}\"],\"exponents\":[",
                    *terms[term].1 * scale
                )
                .unwrap();
                for (j, e) in m.exponents().iter().enumerate() {
                    let sep = if j == 0 { "" } else { "," };
                    write!(out, "{sep}{e}").unwrap();
                }
                out.push_str("]}");
            }
            out.push(']');
            out
        })
        .collect();
    elements.sort_unstable();
    let mut file = std::io::BufWriter::new(std::fs::File::create(path)?);
    write!(
        file,
        "{{\"format\":\"frozen-basis-v1\",\"basis_sha256\":\"{digest}\",\"equations\":["
    )?;
    for (i, element) in elements.iter().enumerate() {
        if i > 0 {
            file.write_all(b",")?;
        }
        file.write_all(element.as_bytes())?;
    }
    file.write_all(b"]}\n")?;
    file.flush()
}

/// The options #1011's `m33_qualify` gives every engine: the wall budget and `workers` as both
/// teams' cap, then the one option an arm changes.
fn options(args: &Args) -> F4Options {
    let w = args.workers;
    // #1730: under `--memory-ceiling` the derived limits stand where the constants do.
    let default = match args.memory_ceiling {
        Some(bytes) => F4Options::conventional().with_memory_ceiling(bytes),
        None => F4Options::conventional(),
    };
    let shared = (F4Options::conventional()).configured(|options| {
        options.signature = zeebra::grobner::SignatureTuning {
            prime31_lane: args
                .lane31
                .unwrap_or(F4Options::conventional().signature.prime31_lane),
            prime64_lane: args
                .lane64
                .unwrap_or(F4Options::conventional().signature.prime64_lane),
            band: args
                .band
                .unwrap_or(F4Options::conventional().signature.band),
            band_cascade: args
                .band_cascade
                .unwrap_or(F4Options::conventional().signature.band_cascade),
            interreduction_team: args
                .interreduction_team
                .unwrap_or(F4Options::conventional().signature.interreduction_team),
            pairs_team: args
                .pairs_team
                .unwrap_or(F4Options::conventional().signature.pairs_team),
            interreduction_lane: args.interreduction_lane,
            interreduction_lane_min_column_entries: args.interreduction_min_column_entries,
            id_terms: args.id_terms.unwrap_or(default.signature.id_terms),
            shared_coefficients: args
                .shared_coefficients
                .unwrap_or(default.signature.shared_coefficients),
            keep_cascade: args.keep_cascade.unwrap_or(default.signature.keep_cascade),
            keep_unreached: args
                .keep_unreached
                .unwrap_or(default.signature.keep_unreached),
            ranked_cascade: args
                .ranked_cascade
                .unwrap_or(default.signature.ranked_cascade),
            ranked_on_bilinear: args
                .ranked_on_bilinear
                .unwrap_or(default.signature.ranked_on_bilinear),
            band_width: args.band_width.unwrap_or(default.signature.band_width),
            coprime_stop: args.coprime_stop.unwrap_or(default.signature.coprime_stop),
            shared_lane_reducers: args
                .shared_lane_reducers
                .unwrap_or(default.signature.shared_lane_reducers),
            parallel_symbolic: args
                .parallel_symbolic
                .unwrap_or(default.signature.parallel_symbolic),
            narrow_by_terms: row_sized(
                args,
                args.narrow_by_terms,
                default.signature.narrow_by_terms,
            ),
            sparse_high_degree: row_sized(
                args,
                args.sparse_high_degree,
                default.signature.sparse_high_degree,
            ),
            resident_live_share: row_sized(
                args,
                args.resident_live_share,
                default.signature.resident_live_share,
            ),
            sparse_cubic: row_sized(args, args.sparse_cubic, default.signature.sparse_cubic),
            sparse_cubic_linear: args
                .sparse_cubic_linear
                .unwrap_or(default.signature.sparse_cubic_linear),
            bilinear_conventional: args
                .bilinear_conventional
                .unwrap_or(default.signature.bilinear_conventional),
            sparse_bilinear_conventional: args.sparse_bilinear_conventional,
            small_prime_lane_min_reuse: args
                .lane16_min_reuse
                .unwrap_or(default.signature.small_prime_lane_min_reuse),
            wide_lane: args.wide_lane.unwrap_or(default.signature.wide_lane),
            wide_lane_min_reuse: args
                .wide_lane_min_reuse
                .unwrap_or(default.signature.wide_lane_min_reuse),
            ..(F4Options::conventional()).signature
        };
        options.limits = F4Limits {
            max_wall_time: Some(args.wall),
            max_matrix_rows: args.matrix_side.unwrap_or(default.limits.max_matrix_rows),
            max_matrix_columns: args
                .matrix_side
                .unwrap_or(default.limits.max_matrix_columns),
            max_live_bytes: args.live_budget.unwrap_or(default.limits.max_live_bytes),
            max_live_nonzeros: args
                .live_budget
                .map_or(default.limits.max_live_nonzeros, |_| usize::MAX),
            ..default.limits
        };
        options.diagnostics = F4Diagnostics {
            measure_stages: args.stages,
            measure_divmask: args.divmask,
            ..F4Diagnostics::default()
        };
        options.lanes = F4Lanes {
            prime31_lane: args.lane31.unwrap_or(F4Lanes::default().prime31_lane),
            prime64_lane: args.f4_lane64.unwrap_or(F4Lanes::default().prime64_lane),
            small_prime_lane: args.lane16.unwrap_or(F4Lanes::default().small_prime_lane),
            wide_lane: args.f4_wide_lane.unwrap_or(F4Lanes::default().wide_lane),
            min_entries: args.lane_min_entries,
            ..F4Lanes::default()
        };
        options.reduction = F4Reduction {
            reducer_support_mask: !args.no_support_mask,
            fit_parallel_workers: args.fit_parallel_workers,
            batch_order: if args.faugere_lachartre {
                BatchOrder::FaugereLachartre
            } else {
                BatchOrder::Forward
            },
            ordered_row_insert: args
                .ordered_row_insert
                .unwrap_or(F4Reduction::conventional().ordered_row_insert),
            indexed_term_sort: args
                .indexed_term_sort
                .unwrap_or(F4Reduction::conventional().indexed_term_sort),
            support_term_sort: args
                .support_term_sort
                .unwrap_or(F4Reduction::conventional().support_term_sort),
            dense_quadratic_fewest_fl: args
                .dense_quadratic_fewest_fl
                .unwrap_or(F4Reduction::conventional().dense_quadratic_fewest_fl),
            promote_first: args
                .promote_first
                .unwrap_or(F4Reduction::conventional().promote_first),
            uncounted_forward: args
                .uncounted_forward
                .unwrap_or(F4Reduction::conventional().uncounted_forward),
            sparse_symbolic: args
                .sparse_symbolic
                .unwrap_or(F4Reduction::conventional().sparse_symbolic),
            ..F4Reduction::conventional()
        };
        options.pairs = F4Pairs {
            hilbert: args.hilbert,
            sparse_leads: args
                .sparse_pair_leads
                .unwrap_or(F4Pairs::default().sparse_leads),
            ..F4Pairs::default()
        };
        options.parallel = F4Parallel {
            forward: if w == 1 {
                ParallelForward::Serial
            } else {
                ParallelForward::Auto { max_workers: w }
            },
            symbolic: if w == 1 {
                ParallelSymbolic::Serial
            } else {
                ParallelSymbolic::Auto { max_workers: w }
            },
        };
    });
    let options = match args.engine.as_str() {
        "cap16" => shared.configured(|options| {
            options.pairs = F4Pairs {
                max_pairs_per_batch: Some(16),
                ..options.pairs
            };
        }),
        "adaptive" | "fallback" => shared.configured(|options| {
            options.reduction = F4Reduction {
                graded_engine: GradedEngine::Adaptive,
                ..options.reduction
            };
        }),
        _ => shared,
    };
    args.rules.applied(args, options)
}

/// #2459: the shape rules, on in the library since M46's read. A rule's flag sets it and its
/// `--no-` form clears it. `--no-m46-rules` clears the seven switches that read adopted, the four
/// rules with the uncounted forward pass and the two forward lanes, and `--m46-rules` sets them;
/// a switch's own flag wins over the group's.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Rules {
    all: Option<bool>,
    coprime_stop: Option<bool>,
    interreduction_lane: Option<bool>,
    sparse_bilinear: Option<bool>,
    promote_first: Option<bool>,
}

impl Rules {
    fn applied(self, args: &Args, mut options: F4Options) -> F4Options {
        let set = |field: &mut bool, own: Option<bool>| {
            if let Some(state) = own.or(self.all) {
                *field = state;
            }
        };
        set(
            &mut options.signature.coprime_stop_on_overdetermined,
            self.coprime_stop,
        );
        set(
            &mut options.signature.interreduction_lane_by_occupancy,
            self.interreduction_lane,
        );
        set(
            &mut options.signature.sparse_bilinear_parallel,
            self.sparse_bilinear,
        );
        set(
            &mut options.reduction.promote_first_on_quadratic,
            self.promote_first,
        );
        set(
            &mut options.reduction.uncounted_forward,
            args.uncounted_forward,
        );
        set(&mut options.lanes.prime31_lane, args.lane31);
        set(&mut options.lanes.prime64_lane, args.f4_lane64);
        options
    }

    /// The reply's `rules` field: the flags given, or null.
    fn json(self) -> Json {
        let given: Vec<String> = [
            (self.all, "m46-rules"),
            (self.coprime_stop, "coprime-stop-on-overdetermined"),
            (self.interreduction_lane, "interreduction-lane-by-occupancy"),
            (self.sparse_bilinear, "sparse-bilinear-parallel"),
            (self.promote_first, "promote-first-on-quadratic"),
        ]
        .iter()
        .filter_map(|&(state, name)| {
            state.map(|set| format!("{}{name}", if set { "" } else { "no-" }))
        })
        .collect();
        if given.is_empty() {
            Json::Null
        } else {
            Json::string(given.join(" "))
        }
    }
}

/// #1134's trigger: the conventional engine's size refusals. Time and batch budgets are the
/// caller's and never fall back.
#[cfg(feature = "research-sigf4")]
fn is_size_refusal(error: &F4Error) -> bool {
    matches!(
        error,
        F4Error::TooManyRows { .. }
            | F4Error::TooManyColumns { .. }
            | F4Error::TooManyNonzeros { .. }
            | F4Error::TooManyLiveBytes { .. }
    )
}

/// What [`fallback`] did: the discarded attempt's error and wall, when the rule fired, and the
/// route the answer came from.
#[cfg(feature = "research-sigf4")]
struct Fallback {
    first: Option<(String, Duration)>,
    route: Option<(String, usize)>,
}

/// `adaptive` under `options`, then on a size refusal from its conventional route the signature
/// engine with `sig(remaining wall)`. A refusal the dispatcher already fell back from
/// (`Shipping(Fallback)`) or one from the signature route is returned as it is: the signature
/// engine has run.
#[cfg(feature = "research-sigf4")]
fn fallback<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    options: &F4Options,
    sig: impl Fn(Duration) -> zeebra::grobner::sigf4::SigF4Options,
) -> (Result<Vec<MultivariatePolynomial<N, F>>, String>, Fallback) {
    let clock = Instant::now();
    let (result, statistics) = f4_reported(system, ORDER, options);
    let dispatch = statistics.graded_route;
    let route = dispatch
        .as_ref()
        .map(|d| (format!("{:?}", d.route), d.workers));
    let conventional = matches!(
        dispatch.as_ref().map(|d| &d.route),
        Some(SignatureRoute::Shipping(reason)) if !matches!(reason, ShippingReason::Fallback(_))
    );
    match result {
        Err(error) if conventional && is_size_refusal(&error) => {
            let first = clock.elapsed();
            let remaining = options
                .limits
                .max_wall_time
                .map_or(Duration::MAX, |w| w.saturating_sub(first));
            let (result, _) =
                zeebra::grobner::sigf4::sig_f4_reported(system, ORDER, &sig(remaining));
            let workers = sig(remaining).workers;
            (
                result.map_err(|e| format!("{e:?}")),
                Fallback {
                    first: Some((format!("{error:?}"), first)),
                    route: Some(("Fallback".to_string(), workers)),
                },
            )
        }
        result => (
            result.map_err(|e| format!("{e:?}")),
            Fallback { first: None, route },
        ),
    }
}

#[cfg(feature = "research-sigf4")]
fn sig_options(args: &Args, wall: Duration) -> zeebra::grobner::sigf4::SigF4Options {
    let constants = zeebra::grobner::sigf4::SigF4Options::default();
    // #1730: under `--memory-ceiling` the derived limits stand where the constants do.
    let default = match args
        .memory_ceiling
        .map(zeebra::grobner::ResourcePolicy::from_memory_ceiling)
    {
        Some(policy) => (constants).configured(|options| {
            options.max_matrix_rows = policy.signature_matrix_rows();
            options.max_matrix_columns = policy.signature_matrix_columns();
            options.max_live_bytes = Some(policy.live_bytes());
            options.memory_ceiling = Some(policy.memory_ceiling());
        }),
        None => constants,
    };
    let shipping = (zeebra::grobner::sigf4::SigF4Options::default()).configured(|options| {
        options.tuning = zeebra::grobner::SignatureTuning {
            prime31_lane: args.lane31.unwrap_or(default.prime31_lane),
            prime31_lane_min_reuse: args
                .lane_min_reuse
                .unwrap_or(default.prime31_lane_min_reuse),
            prime64_lane: args.lane64.unwrap_or(default.prime64_lane),
            prime64_lane_min_reuse: args
                .lane_min_reuse
                .unwrap_or(default.prime64_lane_min_reuse),
            small_prime_lane_min_reuse: args
                .lane16_min_reuse
                .unwrap_or(default.small_prime_lane_min_reuse),
            wide_lane: args.wide_lane.unwrap_or(default.wide_lane),
            wide_lane_min_reuse: args
                .wide_lane_min_reuse
                .unwrap_or(default.wide_lane_min_reuse),
            column_scan: !args.no_column_scan,
            lead_index: !args.no_lead_index,
            interreduction_lane: args.interreduction_lane,
            interreduction_lane_min_column_entries: args.interreduction_min_column_entries,
            interreduction_lane_by_occupancy: (args.rules.interreduction_lane)
                .or(args.rules.all)
                .unwrap_or(default.interreduction_lane_by_occupancy),
            interreduction_team: args
                .interreduction_team
                .unwrap_or(default.interreduction_team),
            pairs_team: args.pairs_team.unwrap_or(default.pairs_team),
            band: args.band.unwrap_or(default.band),
            band_cascade: args.band_cascade.unwrap_or(default.band_cascade),
            keep_cascade: args.keep_cascade.unwrap_or(default.keep_cascade),
            keep_unreached: args.keep_unreached.unwrap_or(default.keep_unreached),
            ranked_cascade: args.ranked_cascade.unwrap_or(default.ranked_cascade),
            band_width: args.band_width.unwrap_or(default.band_width),
            coprime_stop: args.coprime_stop.unwrap_or(default.coprime_stop),
            shared_lane_reducers: args
                .shared_lane_reducers
                .unwrap_or(default.shared_lane_reducers),
            parallel_symbolic: args.parallel_symbolic.unwrap_or(default.parallel_symbolic),
            resident_live_share: row_sized(
                args,
                args.resident_live_share,
                default.resident_live_share,
            ),
            band_min_sparse_percent: args
                .band_min_sparse
                .unwrap_or(default.band_min_sparse_percent),
            id_terms: args.id_terms.unwrap_or(default.id_terms),
            shared_coefficients: args
                .shared_coefficients
                .unwrap_or(default.shared_coefficients),
            ..(zeebra::grobner::sigf4::SigF4Options::default()).tuning
        };
        options.max_wall_time = Some(wall);
        options.measure_stages = args.stages;
        options.memory_ceiling = default.memory_ceiling;
        options.workers = args.workers;
        options.parallel_cascade = args.workers > 1;
        options.small_prime_lane = args.lane16.unwrap_or(default.small_prime_lane);
        options.lane_min_entries = args.lane_min_entries;
        options.research.carry = args.carry.map(|(proceed, degree)| {
            use zeebra::grobner::sigf4::carry::{Boundary, Carry, CarryMode};
            Carry {
                boundary: degree.map_or(Boundary::LeadFall, Boundary::Degree),
                mode: if proceed {
                    CarryMode::Continue
                } else {
                    CarryMode::Restart
                },
            }
        });
        options.research.reference_pairs = args.reference_pairs;
        #[cfg(feature = "research-adjacent")]
        {
            options.research.adjacent = if args.adjacent_flat {
                zeebra::grobner::sigf4::adjacent::AdjacentMode::Flat
            } else {
                zeebra::grobner::sigf4::adjacent::AdjacentMode::Off
            };
        }
        options.max_live_bytes = args.live_budget.map_or(default.max_live_bytes, Some);
        options.max_matrix_rows = args.matrix_side.unwrap_or(default.max_matrix_rows);
        options.max_matrix_columns = args.matrix_side.unwrap_or(default.max_matrix_columns);
    });
    if !args.research_envelope {
        return shipping;
    }
    (shipping).configured(|options| {
        options.max_matrix_rows = args.matrix_side.unwrap_or(RESEARCH_MATRIX_SIDE);
        options.max_matrix_columns = args.matrix_side.unwrap_or(RESEARCH_MATRIX_SIDE);
        options.max_live_bytes = Some(args.live_budget.unwrap_or(RESEARCH_LIVE_BYTES));
    })
}

/// The research envelope's signature-engine limits (`--research-envelope`).
#[cfg(feature = "research-sigf4")]
const RESEARCH_MATRIX_SIDE: usize = 20_000_000;
#[cfg(feature = "research-sigf4")]
const RESEARCH_LIVE_BYTES: usize = 48 << 30;

fn run<const N: usize, F: KnownOrder + Sync>(
    record: &Record,
    args: &Args,
) -> Vec<(&'static str, Json)> {
    let system = polynomials::<N, F>(record);
    if args.route_only {
        return route_only(&system, &options(args));
    }
    if args.point_route != PointRoute::Complete {
        return routed_point(&system, args);
    }
    // #1963: the high-water mark before the call, which a frozen basis' parse can set.
    let pre_call_peak = peak_resident_bytes();
    let cpu_before = process_cpu();
    let clock = Instant::now();
    #[cfg_attr(not(feature = "research-sigf4"), allow(unused_mut))]
    let mut fallback_from = Json::Null;
    let mut staged: Vec<(&'static str, Json)> = Vec::new();
    #[cfg(feature = "research-team-idle")]
    if args.team_idle {
        zeebra::grobner::team_idle::start(args.workers);
    }
    let engine = if args.frozen_basis {
        FROZEN_BASIS
    } else {
        args.engine.as_str()
    };
    let (result, route) = match engine {
        // #1963: no engine runs, and `grevlex_ns` is this copy.
        FROZEN_BASIS => (Ok(Basis::Polynomials(system.clone())), None),
        #[cfg(feature = "research-sigf4")]
        "sig" => {
            let options = sig_options(args, args.wall);
            let (result, statistics) = if args.column_basis {
                let (result, statistics) =
                    zeebra::grobner::sigf4::sig_f4_columns_reported(&system, ORDER, &options);
                (result.map(Basis::Columns), statistics)
            } else {
                let (result, statistics) =
                    zeebra::grobner::sigf4::sig_f4_reported(&system, ORDER, &options);
                (result.map(Basis::Polynomials), statistics)
            };
            if args.stages {
                staged.push((
                    "signature_batches",
                    signature_batches(&statistics.batch_series),
                ));
                staged.push(("counters", sig_counters(&statistics)));
                let named =
                    statistics.symbolic + statistics.elimination + statistics.interreduction;
                staged.push((
                    "remainder_stages",
                    remainder_stages(statistics.total, named, &statistics.signature_stages()),
                ));
            }
            staged.push(("batches", Json::size(statistics.batches)));
            staged.push((
                "peak_live_bytes",
                Json::size(statistics.claim_peak_live_bytes),
            ));
            staged.push(("max_matrix_rows", Json::size(statistics.max_matrix_rows)));
            staged.push((
                "max_matrix_columns",
                Json::size(statistics.max_matrix_columns),
            ));
            staged.push(("lane_batches", Json::size(statistics.lane_batches)));
            staged.push(("band_rows", Json::size(statistics.band_rows)));
            staged.push(("symbolic_pieces", Json::size(statistics.symbolic_pieces)));
            staged.push(("scan_batches", Json::size(statistics.scan_batches)));
            #[cfg(feature = "research-adjacent")]
            if args.adjacent_flat {
                let b = &statistics.adjacent;
                let sum = |f: fn(&zeebra::grobner::sigf4::adjacent::AdjacentBatch) -> u64| {
                    Json::int(b.iter().map(f).sum::<u64>())
                };
                staged.push((
                    "adjacent",
                    Json::object([
                        ("rows", sum(|b| (b.targets + b.reducers) as u64)),
                        ("hit_rows", sum(|b| (b.target_hits + b.reducer_hits) as u64)),
                        ("terms", sum(|b| b.terms)),
                        ("saved_probes", sum(|b| b.saved_probes)),
                        ("unbuffered", sum(|b| b.unbuffered as u64)),
                        (
                            "peak_retained_bytes",
                            Json::int(b.iter().map(|b| b.retained_bytes).max().unwrap_or(0)),
                        ),
                    ]),
                ));
            }
            if let Some(report) = &statistics.carry {
                staged.push((
                    "carry",
                    Json::object([
                        ("degree", Json::size(report.degree as usize)),
                        ("seed", Json::size(report.seed)),
                        ("signature_elements", Json::size(report.signature_elements)),
                        ("prefix_ns", Json::nanos(report.prefix)),
                        ("conventional_ns", Json::nanos(report.conventional)),
                        (
                            "conventional_batches",
                            Json::size(report.conventional_batches),
                        ),
                    ]),
                ));
            }
            (
                result.map_err(|e| format!("{e:?}")),
                Some(("Forced".to_string(), args.workers)),
            )
        }
        #[cfg(feature = "research-sigf4")]
        "sig-mc" => {
            use zeebra::grobner::{sig_f4_monte_carlo, SketchZeros};
            let zeros = args
                .seed
                .map_or_else(SketchZeros::from_entropy, SketchZeros::new);
            let options = (sig_options(args, args.wall)).configured(|options| {
                options.parallel_cascade = false;
                options.sketch_zeros = Some(SketchZeros {
                    sketches: args.sketches,
                    min_reuse: args.sketch_min_reuse.unwrap_or(zeros.min_reuse),
                    sample: args.sketch_sample.unwrap_or(zeros.sample),
                    ..zeros
                });
            });
            match sig_f4_monte_carlo(&system, ORDER, &options) {
                Ok(run) => {
                    let (g, statistics) = (run.guarantee, &run.statistics);
                    staged.push((
                        "failure_bound",
                        Json::string(format!("{:e}", g.wrong_output_bound())),
                    ));
                    staged.push(("seed", Json::string(g.seed.to_string())));
                    staged.push(("seed_source", Json::string(format!("{:?}", g.seed_source))));
                    let s = &statistics.sketch;
                    staged.push((
                        "sketch",
                        Json::object([
                            ("batches", Json::size(s.batches)),
                            ("tests", Json::size(s.tests)),
                            ("rows_ruled_zero", Json::size(s.rows_ruled_zero)),
                            ("failures", Json::int(s.failures)),
                            ("products", Json::int(s.products)),
                            ("sampled", Json::size(s.sampled)),
                            ("sampled_products", Json::int(s.sampled_products)),
                            ("refreshes", Json::size(s.refreshes)),
                            ("peak_bytes", Json::size(s.peak_bytes)),
                            ("capped", Json::Bool(s.capped)),
                        ]),
                    ));
                    if args.stages {
                        staged.push(("counters", sig_counters(statistics)));
                    }
                    staged.push(("batches", Json::size(statistics.batches)));
                    staged.push((
                        "peak_live_bytes",
                        Json::size(statistics.claim_peak_live_bytes),
                    ));
                    staged.push(("lane_batches", Json::size(statistics.lane_batches)));
                    staged.push(("scan_batches", Json::size(statistics.scan_batches)));
                    (
                        Ok(Basis::Polynomials(run.basis)),
                        Some(("SignatureMonteCarlo".to_string(), args.workers)),
                    )
                }
                Err(e) => (Err(format!("{e:?}")), None),
            }
        }
        #[cfg(feature = "research-sigf4")]
        "fallback" => {
            let (result, report) =
                fallback(&system, &options(args), |wall| sig_options(args, wall));
            if let Some((error, wall)) = report.first {
                fallback_from = Json::object([
                    ("error", Json::string(error)),
                    ("call_ns", Json::nanos(wall)),
                ]);
            }
            (result.map(Basis::Polynomials), report.route)
        }
        #[cfg(feature = "research-sigf4")]
        "handover" => {
            use zeebra::grobner::sigf4::{
                carry::Boundary,
                handover::{f4_handover, HandoverOptions},
            };
            let options = HandoverOptions {
                boundary: args
                    .carry
                    .and_then(|(_, degree)| degree)
                    .map_or(Boundary::LeadFall, Boundary::Degree),
                monte_carlo: args
                    .seed
                    .map_or_else(MonteCarloZeros::from_entropy, MonteCarloZeros::new),
                signature: sig_options(args, args.wall),
            };
            match f4_handover(&system, ORDER, &options) {
                Ok(run) => {
                    let (g, s) = (run.guarantee, &run.statistics);
                    staged.push((
                        "failure_bound",
                        Json::string(format!("{:e}", g.wrong_output_bound())),
                    ));
                    staged.push(("seed", Json::string(g.seed.to_string())));
                    staged.push(("seed_source", Json::string(format!("{:?}", g.seed_source))));
                    staged.push(("failed_blocks", Json::int(g.failures)));
                    let leg = s.conventional.as_ref();
                    let screen = leg.map(|l| l.monte_carlo);
                    staged.push((
                        "handover",
                        Json::object([
                            (
                                "degree",
                                s.degree.map_or(Json::Null, |d| Json::size(d as usize)),
                            ),
                            ("seed", Json::size(s.seed)),
                            ("prefix_ns", Json::nanos(s.prefix)),
                            ("leg_ns", Json::nanos(s.leg)),
                            (
                                "signature_products",
                                Json::int(s.signature.coefficient_products),
                            ),
                            ("signature_batches", Json::size(s.signature.batches)),
                            ("leg_batches", Json::size(leg.map_or(0, |l| l.batches))),
                            (
                                "screening_products",
                                Json::size(screen.map_or(0, |m| m.products)),
                            ),
                            (
                                "promoted_rows",
                                Json::size(screen.map_or(0, |m| m.promoted_rows)),
                            ),
                        ]),
                    ));
                    if let (true, Some(leg)) = (args.stages, leg) {
                        staged.push(("stages", f4_stages(leg)));
                        staged.push(("counters", f4_counters(leg)));
                    }
                    (
                        Ok(Basis::Polynomials(run.basis)),
                        Some(("Handover".to_string(), args.workers)),
                    )
                }
                Err(e) => (Err(format!("{e:?}")), None),
            }
        }
        #[cfg(not(feature = "research-sigf4"))]
        "sig" | "sig-mc" | "fallback" | "handover" => (
            Err("Unsupported: built without research-sigf4".to_string()),
            None,
        ),
        "mc" => {
            let screened = (options(args)).configured(|options| {
                options.verification = F4Verification {
                    monte_carlo: Some(
                        args.seed
                            .map_or_else(MonteCarloZeros::from_entropy, MonteCarloZeros::new),
                    ),
                    ..options.verification
                };
            });
            match f4_monte_carlo(&system, ORDER, &screened) {
                Ok(run) => {
                    let g = run.guarantee;
                    staged.push((
                        "failure_bound",
                        Json::string(format!("{:e}", g.wrong_output_bound())),
                    ));
                    staged.push(("seed", Json::string(g.seed.to_string())));
                    staged.push(("seed_source", Json::string(format!("{:?}", g.seed_source))));
                    staged.push(("failed_blocks", Json::int(g.failures)));
                    // #1334: always-on, so a timed attempt still shows whether it screened.
                    let s = &run.statistics.monte_carlo;
                    staged.push((
                        "screening",
                        Json::object([
                            ("blocks", Json::size(s.blocks)),
                            ("discarded_blocks", Json::size(s.discarded_blocks)),
                            ("rows_ruled_zero", Json::size(s.rows_ruled_zero)),
                            ("strongest_test", Json::size(s.strongest_test as usize)),
                            ("products", Json::size(s.products)),
                        ]),
                    ));
                    if args.stages {
                        staged.push(("stages", f4_stages(&run.statistics)));
                        staged.push(("counters", f4_counters(&run.statistics)));
                    }
                    (
                        Ok(Basis::Polynomials(run.basis)),
                        Some(("MonteCarlo".to_string(), args.workers)),
                    )
                }
                Err(e) => (Err(format!("{e:?}")), None),
            }
        }
        _ => {
            let (result, statistics) = if args.column_basis {
                let (result, statistics) = f4_columns_reported(&system, ORDER, &options(args));
                (result.map(Basis::Columns), statistics)
            } else {
                let (result, statistics) = f4_reported(&system, ORDER, &options(args));
                (result.map(Basis::Polynomials), statistics)
            };
            staged.push((
                "peak_live_entries",
                Json::size(statistics.max_live_nonzeros),
            ));
            staged.push(("max_matrix_rows", Json::size(statistics.max_matrix_rows)));
            staged.push((
                "max_matrix_columns",
                Json::size(statistics.max_matrix_columns),
            ));
            staged.push(("band_rows", Json::size(statistics.signature_band_rows)));
            if args.divmask {
                staged.push(("divmask", f4_divmask(&statistics)));
            }
            if args.stages {
                staged.push(("stages", f4_stages(&statistics)));
                staged.push(("counters", f4_counters(&statistics)));
                if let Some(attempt) = statistics
                    .graded_route
                    .as_ref()
                    .and_then(|d| d.signature_attempt.as_deref())
                {
                    staged.push(("signature_attempt", signature_attempt(attempt)));
                }
                // The signature route's split (#1907), or conventional F4's (#1935).
                staged.push((
                    "remainder_stages",
                    remainder_stages(
                        statistics.total,
                        statistics.stages.sum(),
                        &statistics.signature_stages,
                    ),
                ));
            }
            if args.hilbert.is_active() {
                staged.push(("hilbert", hilbert_counts(&statistics)));
            }
            let route = statistics
                .graded_route
                .map(|d| (format!("{:?}", d.route), d.workers));
            (result.map_err(|e| format!("{e:?}")), route)
        }
    };
    let grevlex = clock.elapsed();
    #[cfg(feature = "research-team-idle")]
    let idle = args
        .team_idle
        .then(|| zeebra::grobner::team_idle::finish().expect("armed before solve"));
    let (result, order) = match (args.task, result) {
        (Task::GrevlexBasis, result) => (result, "grevlex"),
        (task, Ok(basis)) => {
            staged.push(("grevlex_ns", Json::nanos(grevlex)));
            let basis = match basis {
                Basis::Polynomials(basis) => basis,
                Basis::Columns(basis) => basis.into_polynomials(),
            };
            (
                finish_task(task, &system, &basis, args, grevlex, &mut staged)
                    .map(Basis::Polynomials),
                "lex",
            )
        }
        (_, Err(e)) => (Err(e), "lex"),
    };
    let call = clock.elapsed();
    *CALL_RETURNED.lock().unwrap() = Some(Instant::now());
    let call_cpu = process_cpu()
        .zip(cpu_before)
        .map(|(after, before)| after - before);
    // Read before the digest renders the basis (#1294): `peak_rss_bytes`, taken at exit, includes
    // that text, and this is the library's peak plus the parsed input.
    let call_peak = peak_resident_bytes();
    let status = match &result {
        Ok(_) => "complete",
        Err(e) if e.contains("Unsupported") => "refused",
        Err(_) => "stopped",
    };
    // #2152: the digest and the basis' drop, each on its own clock, so the reply separates the
    // library's call from what the harness does after it.
    let digest_clock = Instant::now();
    let digest = result.as_ref().ok().map(|b| {
        basis_digest(
            b,
            record,
            order,
            args.streamed_digest.then_some(args.workers),
        )
    });
    let digest_ns = digest_clock.elapsed();
    let digest_peak = peak_resident_bytes();
    let elements = result.as_ref().ok().map(|b| match b {
        Basis::Polynomials(b) => b.len(),
        Basis::Columns(b) => b.len(),
    });
    let error = result.as_ref().err().cloned();
    if let (Some(path), Ok(Basis::Polynomials(basis)), Some((digest, _))) =
        (&args.write_basis, &result, &digest)
    {
        write_basis(path, basis, digest).unwrap_or_else(|e| panic!("--write-basis {path}: {e}"));
    }
    let teardown_clock = Instant::now();
    drop(result);
    let teardown_ns = teardown_clock.elapsed();
    staged.push(("frozen_basis", Json::Bool(args.frozen_basis)));
    if args.frozen_basis {
        // After every clock and peak of the reply: the digest a reader holds the input to.
        let texts = PolynomialTexts(system.iter().filter(|p| !p.is_zero()).collect());
        let trailer = digest_trailer(record, "grevlex");
        let plan = streamed_digest::Streaming::with_threads(args.workers);
        let (digest, _) =
            streamed_digest::streamed_digest(&texts, DIGEST_HEAD, trailer.as_bytes(), plan);
        staged.push(("frozen_basis_sha256", Json::string(digest)));
        staged.push((
            "pre_call_peak_rss_bytes",
            pre_call_peak.map_or(Json::Null, Json::int),
        ));
    }
    let mut fields = vec![
        ("status", Json::string(status)),
        (
            "stop_class",
            error
                .as_deref()
                .and_then(stop_class)
                .map_or(Json::Null, Json::string),
        ),
        ("task", Json::string(args.task.name())),
        ("error", error.map_or(Json::Null, Json::string)),
        (
            "route",
            route.as_ref().map_or(Json::Null, |r| Json::string(&r.0)),
        ),
        (
            "team",
            route.as_ref().map_or(Json::Null, |r| Json::size(r.1)),
        ),
        (
            "basis_sha256",
            digest.as_ref().map_or(Json::Null, |(d, _)| Json::string(d)),
        ),
        ("basis_elements", elements.map_or(Json::Null, Json::size)),
        ("call_ns", Json::nanos(call)),
        ("call_cpu_ns", call_cpu.map_or(Json::Null, Json::nanos)),
        (
            "call_peak_rss_bytes",
            call_peak.map_or(Json::Null, Json::int),
        ),
        (
            "digest",
            Json::string(if args.streamed_digest {
                "streamed"
            } else {
                "resident"
            }),
        ),
        ("digest_ns", Json::nanos(digest_ns)),
        (
            "digest_peak_rss_bytes",
            digest_peak.map_or(Json::Null, Json::int),
        ),
        (
            "digest_scratch_bytes",
            digest
                .as_ref()
                .and_then(|(_, s)| s.as_ref())
                .map_or(Json::Null, |s| Json::size(s.peak_scratch_bytes)),
        ),
        (
            "digest_order_renders",
            digest
                .as_ref()
                .and_then(|(_, s)| s.as_ref())
                .map_or(Json::Null, |s| Json::size(s.order_renders)),
        ),
        ("teardown_ns", Json::nanos(teardown_ns)),
    ];
    if args.engine == "fallback" {
        fields.push(("fallback_from", fallback_from));
    }
    #[cfg(feature = "research-team-idle")]
    if let Some(report) = idle {
        staged.push(("team_idle", team_idle_json(&report)));
    }
    fields.extend(staged);
    fields
}

/// The process's user and system CPU time so far, every thread's and every joined thread's
/// (#1609). On Linux from `/proc/self/stat`, whose ticks are `USER_HZ`, fixed at 100 for user
/// space, so a difference resolves 10 ms. On macOS from `getrusage` (#1646), in microseconds.
/// `None` on any other target.
#[cfg(not(target_os = "macos"))]
fn process_cpu() -> Option<Duration> {
    let stat = std::fs::read_to_string("/proc/self/stat").ok()?;
    // Fields 14 and 15 (utime, stime), counted after the parenthesised command name.
    let mut fields = stat[stat.rfind(')')? + 2..].split_whitespace().skip(11);
    let utime: u64 = fields.next()?.parse().ok()?;
    let stime: u64 = fields.next()?.parse().ok()?;
    Some(Duration::from_millis(10 * (utime + stime)))
}

#[cfg(target_os = "macos")]
fn process_cpu() -> Option<Duration> {
    /// Darwin's `struct timeval` on its 64-bit targets.
    #[repr(C)]
    #[derive(Clone, Copy, Default)]
    struct Timeval {
        seconds: i64,
        micros: i32,
    }
    /// Darwin's `struct rusage`: the two times, then fourteen `long` counts this does not read.
    #[repr(C)]
    #[derive(Default)]
    struct Rusage {
        user: Timeval,
        system: Timeval,
        counts: [i64; 14],
    }
    extern "C" {
        fn getrusage(who: i32, usage: *mut Rusage) -> i32;
    }
    const RUSAGE_SELF: i32 = 0;
    let mut usage = Rusage::default();
    // SAFETY: `usage` is a live `struct rusage` of Darwin's layout, which the call fills.
    if unsafe { getrusage(RUSAGE_SELF, &mut usage) } != 0 {
        return None;
    }
    let time = |t: Timeval| {
        Duration::from_secs(t.seconds.max(0) as u64) + Duration::from_micros(t.micros.max(0) as u64)
    };
    Some(time(usage.user) + time(usage.system))
}

/// FGLM's options under `--conversion`, `--conversion-dimension`, `--conversion-mb` and
/// `--border-ceiling`.
fn fglm_options(args: &Args) -> FglmOptions {
    let mut options = FglmOptions {
        measure_stages: args.stages,
        wiedemann_workers: args.wiedemann_workers,
        ..FglmOptions::default()
    };
    if args.sized_dependence_team {
        options = options.with_sized_dependence_team(16);
    } else if let Some(workers) = args.dependence_workers {
        options = options.with_dependence_workers(workers);
    }
    if let Some(bytes) = args.memory_ceiling {
        options = options.with_memory_ceiling(bytes);
    }
    if let Some(strategy) = args.conversion {
        options.conversion_strategy = strategy;
    }
    if let Some(dimension) = args.conversion_dimension {
        options.max_quotient_dimension = dimension;
    }
    if let Some(rule) = args.dense_operator_rule {
        options.dense_operator_rule = rule;
    }
    if let Some(bytes) = args.conversion_bytes {
        options.max_operator_bytes = bytes;
        options.max_span_bytes = bytes;
        options.max_operator_entries = usize::MAX;
        options.max_span_entries = usize::MAX;
        // The border batch's own counts are fixed figures that stop Katsura-13 (#1452); under a
        // stated size its closure is bounded by those bytes, at F4's 16 bytes an entry.
        options.border_batch.max_nonzeros = bytes / 16;
        options.border_batch.max_reducer_rows = usize::MAX;
        options.border_batch.max_columns = usize::MAX;
    }
    if let Some(bytes) = args.border_ceiling {
        options.border_batch = zeebra::grobner::ResourcePolicy::from_memory_ceiling(bytes)
            .border_batch(options.border_batch);
    }
    options
}

/// The conversion's control under `--parked-products`, `--no-parked-products` and
/// `--no-moment-certificate`, with no deadline.
fn conversion_control(args: &Args) -> FglmControl<'static> {
    let control = match args.parked_products {
        Some(cells) => FglmControl::unlimited().with_parked_products(cells),
        None => FglmControl::unlimited().without_parked_products(),
    };
    if args.moment_certificate {
        control
    } else {
        control.without_moment_certificate()
    }
}

/// The lex and point tasks after the engine's grevlex `basis` (#1189), inside what remains of the
/// wall budget: FGLM to the reduced lex basis, then for `point` the library's search over it. The
/// result is the lex basis; the point, its outcome and the stage clocks go to `staged`.
fn finish_task<const N: usize, F: KnownOrder>(
    task: Task,
    system: &[MultivariatePolynomial<N, F>],
    basis: &[MultivariatePolynomial<N, F>],
    args: &Args,
    spent: Duration,
    staged: &mut Vec<(&'static str, Json)>,
) -> Result<Vec<MultivariatePolynomial<N, F>>, String> {
    let clock = Instant::now();
    let control = conversion_control(args).with_time_limit(args.wall.saturating_sub(spent));
    let (lex, stats) = fglm_to_lex_with_control(basis, ORDER, &fglm_options(args), &control);
    staged.push(("fglm_ns", Json::nanos(clock.elapsed())));
    if args.stages {
        let timings = stats.timings;
        staged.push((
            "fglm",
            Json::object([
                (
                    "route",
                    lex.as_ref().map_or(Json::Null, |_| {
                        Json::string(format!("{:?}", stats.conversion_route))
                    }),
                ),
                (
                    "wiedemann_fallback",
                    stats
                        .wiedemann_fallback
                        .map_or(Json::Null, |reason| Json::string(format!("{reason:?}"))),
                ),
                (
                    "stopped_at",
                    stats
                        .stopped_at
                        .map_or(Json::Null, |stage| Json::string(format!("{stage:?}"))),
                ),
                ("quotient_dimension", Json::size(stats.quotient_dimension)),
                (
                    "dependence_team",
                    if (lex.is_ok()
                        && stats.conversion_route == zeebra::grobner::ConversionRoute::Classical)
                        || stats.stopped_at == Some(zeebra::grobner::FglmStage::ClassicalWalk)
                    {
                        Json::size(
                            fglm_options(args).dependence_workers_at::<F>(stats.quotient_dimension),
                        )
                    } else {
                        Json::Null
                    },
                ),
                ("operators_built", Json::size(stats.operators_built)),
                ("operator_entries", Json::size(stats.operator_entries)),
                (
                    "operator_columns",
                    Json::size(stats.border.operator_columns),
                ),
                ("unit_columns", Json::size(stats.border.standard_columns)),
                ("operator_bytes", Json::size(stats.memory.operator_bytes)),
                ("operator_cells", Json::size(stats.memory.operator_cells)),
                (
                    "normal_form_calls",
                    Json::size(stats.border.normal_form_calls),
                ),
                ("span_row_operations", Json::size(stats.span_row_operations)),
                ("wiedemann_attempts", Json::size(stats.wiedemann_attempts)),
                ("wiedemann_products", Json::size(stats.wiedemann_products)),
                (
                    "operator_construction_ns",
                    Json::nanos(timings.operator_construction()),
                ),
                ("dependence_ns", Json::nanos(timings.dependence)),
                ("scalar_sequence_ns", Json::nanos(timings.scalar_sequence)),
                (
                    "scalar_reconstruction_ns",
                    Json::nanos(timings.scalar_reconstruction),
                ),
                (
                    "scalar_certificate_ns",
                    Json::nanos(timings.scalar_certificate),
                ),
            ]),
        ));
    }
    let lex = lex.map_err(|e| format!("{e:?}"))?;
    if task == Task::OnePoint {
        let clock = Instant::now();
        let mut rng = StdRng::seed_from_u64(1189);
        let search = SolveOptions {
            measure_stages: args.stages,
            ..SolveOptions::default()
        };
        let found = solve_from_lex_basis(&lex, system, &search, &mut rng);
        staged.push(("search_ns", Json::nanos(clock.elapsed())));
        let (outcome, statistics) = found.map_err(|e| format!("{e:?}"))?;
        if let Some(searched) = statistics.stages {
            // #1803: the point task's six stages; `spent` is the grevlex basis call.
            let s = SolveStages {
                basis: spent,
                ..searched
            }
            .with_conversion(&stats.timings);
            staged.push((
                "point_stages",
                Json::object([
                    ("basis_ns", Json::nanos(s.basis)),
                    ("operators_ns", Json::nanos(s.operators)),
                    ("sequence_ns", Json::nanos(s.sequence)),
                    ("dependence_ns", Json::nanos(s.dependence)),
                    ("extraction_ns", Json::nanos(s.extraction)),
                    ("check_ns", Json::nanos(s.check)),
                ]),
            ));
        }
        let (name, coordinates) = match outcome {
            SolveOutcome::Point(point) => (
                "found",
                Json::Array(point.iter().map(|c| Json::string(c.to_string())).collect()),
            ),
            SolveOutcome::NoBaseFieldPoint => ("none", Json::Null),
            SolveOutcome::Inconsistent => ("inconsistent", Json::Null),
        };
        staged.push(("point", Json::string(name)));
        staged.push(("coordinates", coordinates));
    }
    Ok(lex)
}

/// The point task on the `orchestrated` route (#2292, the default since #2329): the first-point
/// orchestrator (`first_point::solve_with_control`, #1981) under the arm's F4 options, the
/// conversion's and its control. It returns no basis, so the reply has no digest; its clocks are
/// the call's, each attempt's and, under `--stages`, the pipeline's stages.
fn routed_point<const N: usize, F: KnownOrder>(
    system: &[MultivariatePolynomial<N, F>],
    args: &Args,
) -> Vec<(&'static str, Json)> {
    use zeebra::grobner::{
        first_point::{self, Certificate, Complete, Stop},
        transform::satisfies,
        SolveStrategy,
    };
    let reason = |outcome: &Complete<N, F>| match outcome {
        Complete::Found(_) => Json::Null,
        Complete::NoneCertified(certificate) => Json::string(format!("{certificate:?}")),
        Complete::Unknown(stop) => Json::string(format!("{stop:?}")),
    };
    let class = |outcome: &Complete<N, F>| match outcome {
        Complete::Found(_) => "found",
        Complete::NoneCertified(_) => "none",
        Complete::Unknown(_) => "unknown",
    };
    let cpu_before = process_cpu();
    let clock = Instant::now();
    // The seed of the complete route's search, so a system with one point has one answer.
    let mut rng = StdRng::seed_from_u64(1189);
    let mut staged: Vec<(&'static str, Json)> = Vec::new();
    let mut orchestrator = first_point::Options::new(args.wall);
    orchestrator.solve = SolveOptions {
        strategy: SolveStrategy::GrevlexF4ThenFglm,
        f4: options(args),
        fglm: fglm_options(args),
        measure_stages: args.stages,
        ..SolveOptions::default()
    };
    let control = conversion_control(args);
    let report = first_point::solve_with_control(system, &orchestrator, &control, &mut rng);
    staged.push(("probe_limit_ns", Json::nanos(orchestrator.probe_limit)));
    staged.push((
        "point_probe",
        report.statistics.probe.map_or(Json::Null, |probe| {
            Json::object([
                (
                    "stop",
                    probe
                        .stop
                        .map_or(Json::Null, |stop| Json::string(format!("{stop:?}"))),
                ),
                ("work", Json::int(probe.work)),
                ("work_limit", Json::int(probe.work_limit)),
            ])
        }),
    ));
    if let Some(s) = report.statistics.stages {
        staged.push((
            "point_stages",
            Json::object([
                ("probe_ns", Json::nanos(s.probe)),
                ("basis_ns", Json::nanos(s.basis)),
                ("operators_ns", Json::nanos(s.operators)),
                ("sequence_ns", Json::nanos(s.sequence)),
                ("dependence_ns", Json::nanos(s.dependence)),
                ("extraction_ns", Json::nanos(s.extraction)),
                ("check_ns", Json::nanos(s.check)),
            ]),
        ));
    }
    staged.push((
        "point_attempts",
        Json::Array(
            report
                .attempts
                .iter()
                .map(|attempt| {
                    Json::object([
                        ("route", Json::string(attempt.route)),
                        ("outcome", Json::string(class(&attempt.outcome))),
                        ("reason", reason(&attempt.outcome)),
                        ("wall_ns", Json::nanos(attempt.wall)),
                    ])
                })
                .collect(),
        ),
    ));
    let returned_by = report.attempts.last().map(|attempt| attempt.route);
    let outcome = report.outcome;
    // The complete route's own error, in the words the `complete` route's reply uses.
    let solve_error = report.error.map(|e| match e {
        zeebra::grobner::SolveError::Grobner(e) => format!("{e:?}"),
        zeebra::grobner::SolveError::Fglm(e) => format!("{e:?}"),
        other => format!("{other:?}"),
    });
    let call = clock.elapsed();
    *CALL_RETURNED.lock().unwrap() = Some(Instant::now());
    let call_cpu = process_cpu()
        .zip(cpu_before)
        .map(|(after, before)| after - before);
    let call_peak = peak_resident_bytes();
    // The library checked the point after lifting it; this is the harness's own substitution,
    // clocked outside the call: one evaluation of every generator, which is what the probe's
    // own final check costs.
    let check = Instant::now();
    let verified = match &outcome {
        Complete::Found(point) => Some(satisfies(system, point.point())),
        _ => None,
    };
    if verified.is_some() {
        staged.push(("point_check_ns", Json::nanos(check.elapsed())));
    }
    let error = match &outcome {
        Complete::Found(_) if verified == Some(false) => {
            Some("PointRejected: the returned point fails the original equations".to_string())
        }
        Complete::Found(_) | Complete::NoneCertified(_) => None,
        Complete::Unknown(stop) => Some(if *stop == Stop::Budget && call >= args.wall {
            format!(
                "TimeBudgetExceeded {{ elapsed_millis: {}, budget_millis: {} }}",
                call.as_millis(),
                args.wall.as_millis()
            )
        } else {
            solve_error.unwrap_or_else(|| format!("Unknown({stop:?})"))
        }),
    };
    // `point` keeps the complete route's words, and is null where nothing was established.
    let (point, coordinates) = match &outcome {
        Complete::Found(point) => (
            Json::string("found"),
            Json::Array(
                point
                    .point()
                    .iter()
                    .map(|c| Json::string(c.to_string()))
                    .collect(),
            ),
        ),
        Complete::NoneCertified(Certificate::NoBaseFieldPoint) => {
            (Json::string("none"), Json::Null)
        }
        Complete::NoneCertified(Certificate::Inconsistent) => {
            (Json::string("inconsistent"), Json::Null)
        }
        Complete::Unknown(_) => (Json::Null, Json::Null),
    };
    let mut fields = vec![
        (
            "status",
            Json::string(if error.is_some() {
                "stopped"
            } else {
                "complete"
            }),
        ),
        (
            "stop_class",
            error
                .as_deref()
                .and_then(stop_class)
                .map_or(Json::Null, Json::string),
        ),
        ("task", Json::string(args.task.name())),
        ("error", error.map_or(Json::Null, Json::string)),
        ("route", Json::Null),
        ("team", Json::Null),
        ("basis_sha256", Json::Null),
        ("basis_elements", Json::Null),
        ("call_ns", Json::nanos(call)),
        ("call_cpu_ns", call_cpu.map_or(Json::Null, Json::nanos)),
        (
            "call_peak_rss_bytes",
            call_peak.map_or(Json::Null, Json::int),
        ),
        ("point_outcome", Json::string(class(&outcome))),
        ("point_reason", reason(&outcome)),
        (
            "point_returned_by",
            returned_by.map_or(Json::Null, Json::string),
        ),
        ("point_verified", verified.map_or(Json::Null, Json::Bool)),
        ("point", point),
        ("coordinates", coordinates),
    ];
    fields.extend(staged);
    fields
}

/// #1937: the reducer search's divisor queries and what each mask would have decided of its
/// negative tests, under `F4Diagnostics::measure_divmask`.
fn f4_divmask(s: &F4Statistics) -> Json {
    Json::object([
        ("divisor_queries", Json::size(s.divisor_queries)),
        ("divisor_scan_steps", Json::size(s.divisor_scan_steps)),
        ("tests", Json::size(s.divmask_tests)),
        ("negative", Json::size(s.divmask_negative)),
        ("calibrated_decided", Json::size(s.divmask_decided)),
        ("support_decided", Json::size(s.support_decided)),
        (
            "support_folded_decided",
            Json::size(s.support_folded_decided),
        ),
    ])
}

fn signature_batches(batches: &[zeebra::grobner::SignatureBatch]) -> Json {
    Json::Array(
        batches
            .iter()
            .map(|b| {
                Json::object([
                    ("degree", Json::int(b.degree)),
                    ("matrix_entries", Json::int(b.matrix_entries)),
                    ("entries", Json::size(b.entries)),
                    ("selected", Json::size(b.selected)),
                    ("rows", Json::size(b.rows)),
                    ("columns", Json::size(b.columns)),
                    ("reducer_rows", Json::size(b.reducer_rows)),
                    ("peak_live_bytes", Json::size(b.peak_live_bytes)),
                    ("rejected_product", Json::size(b.rejected_product)),
                    ("rejected_koszul", Json::size(b.rejected_koszul)),
                    ("rejected_zero_row", Json::size(b.rejected_zero_row)),
                    ("rejected_rewrite", Json::size(b.rejected_rewrite)),
                    ("rejected_duplicate", Json::size(b.rejected_duplicate)),
                    ("zero_rows", Json::size(b.zero_rows)),
                    ("pending", Json::size(b.pending)),
                    ("completed", Json::Bool(b.completed)),
                    ("bookkeeping_ns", Json::nanos(b.bookkeeping)),
                    ("symbolic_ns", Json::nanos(b.symbolic)),
                    ("elimination_ns", Json::nanos(b.elimination)),
                    ("wall_ns", Json::nanos(b.wall)),
                ])
            })
            .collect(),
    )
}

fn signature_attempt(a: &zeebra::grobner::SignatureAttempt) -> Json {
    Json::object([
        ("wall_ns", Json::nanos(a.wall)),
        ("peak_live_bytes", Json::size(a.peak_live_bytes)),
        (
            "stop",
            a.stop
                .as_ref()
                .map_or(Json::Null, |e| Json::string(format!("{e:?}"))),
        ),
        ("batches", signature_batches(&a.batches)),
    ])
}

/// The stage clocks `F4Diagnostics::measure_stages` fills (`src/grobner/f4/statistics.rs`).
fn f4_stages(s: &F4Statistics) -> Json {
    let st = &s.stages;
    Json::object([
        ("symbolic_ns", Json::nanos(st.symbolic)),
        ("construction_ns", Json::nanos(st.construction)),
        ("elimination_ns", Json::nanos(st.elimination)),
        ("forward_ns", Json::nanos(st.forward)),
        ("fl_sweep_ns", Json::nanos(st.fl_sweep)),
        ("fl_echelon_ns", Json::nanos(st.fl_echelon)),
        ("backward_ns", Json::nanos(st.backward)),
        ("extraction_ns", Json::nanos(st.extraction)),
        ("interreduction_ns", Json::nanos(st.interreduction)),
        // #2753: refinements, not in `total_ns`. Minimization against the reduction loop (#2769),
        // and construction's collect, sort, map and scatter.
        (
            "interreduction_minimize_ns",
            Json::nanos(st.interreduction_minimize),
        ),
        (
            "interreduction_reduce_ns",
            Json::nanos(st.interreduction_reduce),
        ),
        (
            "construction_collect_ns",
            Json::nanos(st.construction_split.collect),
        ),
        (
            "construction_sort_ns",
            Json::nanos(st.construction_split.sort),
        ),
        (
            "construction_map_ns",
            Json::nanos(st.construction_split.map),
        ),
        (
            "construction_scatter_ns",
            Json::nanos(st.construction_split.scatter),
        ),
        ("total_ns", Json::nanos(s.total)),
    ])
}

/// #1907: a signature call outside its three named stages. `remainder_ns` is `total` less
/// `named`; the five stages after it and `other_ns` add up to it, and the last three keys are
/// parts of the pair loop and of elimination.
fn remainder_stages(
    total: Duration,
    named: Duration,
    stages: &zeebra::grobner::SignatureStages,
) -> Json {
    use zeebra::grobner::{
        stage_heartbeat::{remainder_fields, REMAINDER_SPLIT},
        SignatureStages,
    };
    let remainder = SignatureStages::remainder(total, named);
    let fields = remainder_fields(stages);
    let (split, parts) = fields.split_at(REMAINDER_SPLIT);
    Json::object(
        [("remainder_ns", remainder)]
            .into_iter()
            .chain(split.iter().copied())
            .chain([("other_ns", stages.other(remainder))])
            .chain(parts.iter().copied())
            .map(|(name, d)| (name, Json::nanos(d))),
    )
}

/// What the Hilbert selection did (#1080): always-on, so it costs a timed attempt nothing.
fn hilbert_counts(s: &F4Statistics) -> Json {
    let h = &s.hilbert;
    Json::object([
        ("count_route", Json::string(format!("{:?}", h.count_route))),
        ("degrees_certified", Json::size(h.degrees_certified)),
        ("pairs_certified_zero", Json::size(h.pairs_certified_zero)),
        ("pairs_withheld", Json::size(h.pairs_withheld)),
        (
            "predictions_unavailable",
            Json::size(h.predictions_unavailable),
        ),
        ("batches", Json::size(s.batches)),
        ("zero_rows", Json::size(s.zero_rows)),
    ])
}

/// `--route-only`: what the dispatcher would run under `options`, and the features it read.
fn route_only<const N: usize, F: KnownOrder>(
    system: &[MultivariatePolynomial<N, F>],
    options: &F4Options,
) -> Vec<(&'static str, Json)> {
    let decided = match zeebra::grobner::signature_route(system, ORDER, options) {
        Ok(decided) => decided,
        Err(e) => {
            return vec![
                ("status", Json::string("refused")),
                ("error", Json::string(format!("Unsupported: {e:?}"))),
            ]
        }
    };
    let f = decided.features;
    vec![
        ("status", Json::string("route")),
        ("route", Json::string(format!("{:?}", decided.route))),
        ("team", Json::size(decided.workers)),
        ("ranked_on_bilinear", Json::Bool(decided.ranked_on_bilinear)),
        (
            "coprime_stop_on_overdetermined",
            Json::Bool(decided.coprime_stop_on_overdetermined),
        ),
        (
            "promote_first_on_quadratic",
            Json::Bool(
                matches!(decided.route, zeebra::grobner::SignatureRoute::Shipping(_))
                    && options.reduction.promote_first_on_quadratic
                    && F4Reduction::admits_quadratic(system),
            ),
        ),
        (
            "features",
            Json::object([
                ("variables", Json::size(f.variables)),
                ("generators", Json::size(f.generators)),
                ("linear_generators", Json::size(f.linear_generators)),
                ("min_nonlinear_degree", Json::int(f.min_nonlinear_degree)),
                ("max_degree", Json::int(f.max_degree)),
                ("terms", Json::size(f.terms)),
                ("monomials", Json::int(f.monomials)),
                ("bilinear", Json::Bool(f.bilinear)),
                ("generator_variables", Json::size(f.generator_variables)),
                ("top_variables", Json::size(f.top_variables)),
            ]),
        ),
    ]
}

/// A row-sized rule's setting (#1805): on when its flag asks or the library's default is on,
/// unless `--variable-count-rules` clears it.
fn row_sized(args: &Args, flag: bool, library: bool) -> bool {
    !args.variable_count_rules && (flag || library)
}

/// Conventional F4's always-on counters; none of them needs `measure_stages`.
fn f4_counters(s: &F4Statistics) -> Json {
    Json::object([
        ("batches", Json::size(s.batches)),
        ("pairs_reduced", Json::size(s.pairs_reduced)),
        ("zero_rows", Json::size(s.zero_rows)),
        ("elements_added", Json::size(s.elements_added)),
        ("max_matrix_rows", Json::size(s.max_matrix_rows)),
        ("max_matrix_columns", Json::size(s.max_matrix_columns)),
        ("row_operations", Json::size(s.row_operations)),
        ("pivot_inversions", Json::size(s.pivot_inversions)),
        ("reducer_rows", Json::size(s.reducer_rows)),
        ("initial_nonzeros", Json::size(s.total_initial_nonzeros)),
        ("final_nonzeros", Json::size(s.total_final_nonzeros)),
        ("max_live_nonzeros", Json::size(s.max_live_nonzeros)),
        ("bytes_per_entry", Json::size(s.bytes_per_entry)),
        (
            "candidate_reserved_entries",
            Json::size(s.candidate_reduction.reserved_entries),
        ),
        ("max_estimated_bytes", Json::size(s.max_estimated_bytes)),
        (
            "backward_products",
            Json::size(s.candidate_reduction.coefficient_products),
        ),
        ("pair_updates", Json::size(s.pair_update.updates)),
        ("pairs_inserted", Json::size(s.pair_update.pairs_inserted)),
        ("pair_lcms", Json::size(s.pair_update.lcms)),
        (
            "pair_divisibility_tests",
            Json::size(s.pair_update.divisibility_tests),
        ),
        (
            "pair_coprimality_tests",
            Json::size(s.pair_update.coprimality_tests),
        ),
        ("pair_prefiltered", Json::size(s.pair_update.prefiltered)),
        ("pairs_considered", Json::size(s.pairs_considered)),
        ("inserted_terms", Json::size(s.inserted_terms)),
        // #2749: the per-monomial denominators of the symbolic, pair and construction stages.
        ("total_columns", Json::size(s.total_columns)),
        ("divisor_queries", Json::size(s.divisor_queries)),
        ("divisor_scan_steps", Json::size(s.divisor_scan_steps)),
        ("monomials_enqueued", Json::size(s.monomials_enqueued)),
        ("pair_candidates", Json::size(s.pair_update.candidates)),
        ("gebauer_moller", Json::size(s.criteria.gebauer_moller)),
        (
            "coefficient_products",
            Json::size(s.candidate_reduction.coefficient_products),
        ),
        // #2155: where forward elimination ran on workers, and where the workspace cap cut or
        // refused a team.
        ("parallel_batches", Json::size(s.parallel_forward.batches)),
        (
            "parallel_fallback_batches",
            Json::size(s.parallel_forward.fallback_batches),
        ),
        (
            "parallel_fitted_batches",
            Json::size(s.parallel_forward.fitted_batches),
        ),
        (
            "parallel_max_workers",
            Json::size(s.parallel_forward.max_workers),
        ),
    ])
}

/// The forced signature engine's always-on counters and clocks.
#[cfg(feature = "research-sigf4")]
fn sig_counters(s: &zeebra::grobner::sigf4::SigF4Statistics) -> Json {
    Json::object([
        ("batches", Json::size(s.batches)),
        // #1538: whether `--coprime-stop` ended the run, and what its checks cost.
        ("coprime_stop", Json::Bool(s.coprime_stop)),
        ("coprime_stop_checks", Json::size(s.coprime_stop_checks)),
        ("coprime_stop_products", Json::int(s.coprime_stop_products)),
        ("pairs_created", Json::size(s.pairs_created)),
        ("pairs_singular", Json::size(s.pairs_singular)),
        ("rejected_product", Json::size(s.rejected_product)),
        ("rejected_koszul", Json::size(s.rejected_koszul)),
        ("rejected_zero_row", Json::size(s.rejected_zero_row)),
        ("rejected_rewrite", Json::size(s.rejected_rewrite)),
        ("rejected_duplicate", Json::size(s.rejected_duplicate)),
        ("targets", Json::size(s.targets)),
        ("reducer_rows", Json::size(s.reducer_rows)),
        ("reductions_to_zero", Json::size(s.reductions_to_zero)),
        ("zero_rows", Json::size(s.zero_rows)),
        ("coefficient_products", Json::int(s.coefficient_products)),
        ("matrix_entries", Json::int(s.matrix_entries)),
        ("products_on_zero_rows", Json::int(s.products_on_zero_rows)),
        ("max_matrix_rows", Json::size(s.max_matrix_rows)),
        ("max_matrix_columns", Json::size(s.max_matrix_columns)),
        (
            "signature_basis_elements",
            Json::size(s.signature_basis_elements),
        ),
        ("bookkeeping_ns", Json::nanos(s.bookkeeping)),
        ("element_hashing_ns", Json::nanos(s.element_hashing)),
        ("symbolic_ns", Json::nanos(s.symbolic)),
        ("elimination_ns", Json::nanos(s.elimination)),
        ("elimination_setup_ns", Json::nanos(s.elimination_setup)),
        ("elimination_settle_ns", Json::nanos(s.elimination_settle)),
        (
            "elimination_prereduce_ns",
            Json::nanos(s.elimination_prereduce),
        ),
        ("claim_phase_a_ns", Json::nanos(s.claim_phase_a)),
        ("claim_cascade_ns", Json::nanos(s.claim_cascade)),
        (
            "claim_announcement_waits",
            Json::int(s.claim_announcement_waits),
        ),
        ("claim_final_waits", Json::int(s.claim_final_waits)),
        ("claim_head_pivots", Json::int(s.claim_head_pivots)),
        (
            "claim_promotion_fallbacks",
            Json::size(s.claim_promotion_fallbacks),
        ),
        ("claim_promotion_kept", Json::size(s.claim_promotion_kept)),
        ("claim_unreached_kept", Json::size(s.claim_unreached_kept)),
        (
            "claim_unreached_redone",
            Json::size(s.claim_unreached_redone),
        ),
        (
            "claim_promotion_ranked",
            Json::size(s.claim_promotion_ranked),
        ),
        (
            "claim_discarded_products",
            Json::int(s.claim_discarded_products),
        ),
        ("claim_promoted_ns", Json::nanos(s.claim_promoted)),
        ("bookkeeping_select_ns", Json::nanos(s.bookkeeping_select)),
        ("interreduction_ns", Json::nanos(s.interreduction)),
        ("total_ns", Json::nanos(s.total)),
        ("elements_added", Json::size(s.elements_added)),
        (
            "reduced_basis_elements",
            Json::size(s.reduced_basis_elements),
        ),
        ("interreduction_rows", Json::size(s.interreduction_rows)),
        ("interreduction_team", Json::size(s.interreduction_team)),
        ("pairs_team_blocks", Json::size(s.pairs_team_blocks)),
        (
            "interreduction_columns",
            Json::size(s.interreduction_columns),
        ),
        (
            "interreduction_nonzeros",
            Json::size(s.interreduction_nonzeros),
        ),
        (
            "interreduction_products",
            Json::int(s.interreduction_products),
        ),
    ])
}

/// Every (characteristic, variable count) shape the full harness builds, read through `shapes!`.
///
/// Every field takes 2 to 16 variables. Some add the wider shapes a corpus has at that field: the
/// M34 public and structural corpora at 2^31 - 1 and 2^64 - 59, dense planted MQ over GF(31)
/// (#1442), and Eco-18 at the two other 64-bit primes. Each shape is a whole copy of every engine,
/// about 0.9 MB of machine code and two seconds of a release build (`docs/research/build-time.md`),
/// so a shape no record has is left out. To run one, add it here.
macro_rules! full_shapes {
    ($callback:ident) => {
        $callback! {
            "2" => Zp2: [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16],
            // 23 is #1789's planted MinRank support-minors rows (research/1789-minrank/smoke.jsonl).
            "31" => Zp31: [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
                           18, 20, 22, 23, 24, 26],
            "7681" => PrimeFieldElement32<7681>: [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16],
            "32003" => Zp32003: [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 23],
            "2147483647" => Zp2147483647: [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
                                           18, 20, 21, 22, 23, 24, 25, 34],
            // 18 is #1449's bilinear 9 + 9; 314 to 1506 are the Poseidon2 AIR chain at heights 1 to 5
            // (height 5 is #2751's probe).
            "2013265921" => BabyBear: [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18,
                                       314, 612, 910, 1208, 1506],
            // 18 to 22 are #1731's Poseidon2 rows at t = 16: 18 + R_P unknowns.
            "2130706433" => KoalaBear: [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
                                        18, 20, 21, 22],
            "18446744073709551557" => Zp18446744073709551557:
                [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24, 25, 34],
            "18446744069414584321" => PrimeFieldElement64<18446744069414584321>:
                [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18],
            "18446744073709551263" => PrimeFieldElement64<18446744073709551263>:
                [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18],
            // The pairing scalar fields (#1189) are capability rows: grobx needs p < 2^64.
            "21888242871839275222246405745257275088548364400416034343698204186575808495617" => Bn254Fr:
                [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16],
            "52435875175126190479447740508185965837690552500527637822603658699938581184513" => Bls12_381Fr:
                [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
        }
    };
}

/// The shapes of M38's kernel rows (`docs/MILESTONE-SPARSE-LANE.md` §5), which a build with the
/// `m34-narrow-shapes` feature compiles in place of `full_shapes!` (#1574): Noon-9 (9 variables),
/// dense MQ-11 (11), Katsura-12, Chandrasekhar-H 12 and dense MQ-12 (12), and Eco-13 (13), at the
/// two scored 31-bit fields and the 64-bit guard. Goldilocks at 11 and 12 variables completes the
/// shapes of the nightly seed-agreement set (`research/1334-seed-agreement`), which runs this build
/// (#2386). For development reads only: `tools/bench-job` refuses a narrow binary in publication
/// mode, by its build stamp.
macro_rules! kernel_shapes {
    ($callback:ident) => {
        $callback! {
            "2147483647" => Zp2147483647: [9, 11, 12, 13],
            "2013265921" => BabyBear: [9, 11, 12, 13],
            "18446744073709551557" => Zp18446744073709551557: [9, 11, 12, 13],
            "18446744069414584321" => PrimeFieldElement64<18446744069414584321>: [11, 12]
        }
    };
}

/// The shapes this build compiles: `kernel_shapes!` with the `m34-narrow-shapes` feature, else
/// `full_shapes!`.
#[cfg(not(feature = "m34-narrow-shapes"))]
macro_rules! shapes {
    ($callback:ident) => {
        full_shapes!($callback)
    };
}

#[cfg(feature = "m34-narrow-shapes")]
macro_rules! shapes {
    ($callback:ident) => {
        kernel_shapes!($callback)
    };
}

/// A shape list as a predicate on (characteristic, variable count). Compiles no engine; naming
/// each field type keeps a narrow build's imports in use.
macro_rules! membership {
    ($($p:literal => $f:ty: [$($n:literal),*]),*) => {
        |characteristic: &str, variables: usize| {
            $(let _ = std::marker::PhantomData::<$f>;)*
            matches!((characteristic, variables), $($(($p, $n))|*)|*)
        }
    };
}

/// Whether this build has the narrow shape set (`m34-narrow-shapes`, #1574).
const NARROW_SHAPES: bool = cfg!(feature = "m34-narrow-shapes");

/// The shape set this build compiles, as every reply's `shape_set` reports it.
const SHAPE_SET: &str = if NARROW_SHAPES {
    "m34-narrow-shapes"
} else {
    "full"
};

/// Whether `solve` builds an instantiation for a record of this shape.
fn instantiated(characteristic: &str, variables: usize) -> bool {
    shapes!(membership)(characteristic, variables)
}

/// Why a record of this shape cannot run, or `None` when this build has it. `narrow` is whether
/// the build has the narrow shape set. A shape the full harness has but a narrow build left out
/// names the feature, so the row fails as a build choice and not as a field the harness lacks.
fn shape_problem(characteristic: &str, variables: usize, narrow: bool) -> Option<String> {
    let full = full_shapes!(membership)(characteristic, variables);
    let built = if narrow {
        kernel_shapes!(membership)(characteristic, variables)
    } else {
        full
    };
    match (built, full) {
        (true, _) => None,
        (false, true) => Some(format!(
            "p = {characteristic} with {variables} variables is not compiled into this build: it \
             was built with `--features m34-narrow-shapes`, which keeps only M38's kernel-row \
             shapes (`kernel_shapes!` in examples/m34_matrix.rs). Rebuild without the feature"
        )),
        (false, false) => Some(format!(
            "no instantiation for p = {characteristic} with {variables} variables; add the shape \
             to `full_shapes!` in examples/m34_matrix.rs"
        )),
    }
}

fn solve(record: &Record, args: &Args) -> Result<Vec<(&'static str, Json)>, String> {
    let shape = (record.characteristic.as_str(), record.variables.len());
    if let Some(problem) = shape_problem(shape.0, shape.1, NARROW_SHAPES) {
        return Err(problem);
    }
    macro_rules! dispatch {
        ($($p:literal => $f:ty: [$($n:literal),*]),*) => {
            match shape {
                $($(($p, $n) => run::<$n, $f>(record, args),)*)*
                _ => unreachable!("`instantiated` admits a shape `solve` does not build"),
            }
        };
    }
    Ok(shapes!(dispatch))
}

/// The CPU list of this process's affinity mask, as the kernel prints it; `None` off Linux.
fn affinity_list() -> Option<String> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let line = status
        .lines()
        .find_map(|l| l.strip_prefix("Cpus_allowed_list:"))?;
    Some(line.trim().to_string())
}

/// How many CPUs a kernel CPU list (`0-7,64`) names; `None` when it is malformed.
fn cpu_list_len(list: &str) -> Option<usize> {
    list.split(',').try_fold(0, |n, part| {
        let (lo, hi) = part.split_once('-').unwrap_or((part, part));
        let (lo, hi): (usize, usize) = (lo.trim().parse().ok()?, hi.trim().parse().ok()?);
        (lo <= hi).then(|| n + hi - lo + 1)
    })
}

/// #1729: why a launch whose mask is `affinity` is not `workers` workers on their own CPUs. A
/// 64-worker launch confined to two CCDs holds 16 or 32 CPUs and would time something else.
fn pinning_problem(workers: usize, affinity: Option<&str>) -> Option<String> {
    let Some(list) = affinity else {
        return Some("--require-pinned: this platform reports no affinity mask".into());
    };
    match cpu_list_len(list) {
        Some(n) if n == workers => None,
        Some(n) => Some(format!(
            "--require-pinned: {workers} workers on an affinity mask of {n} CPUs ({list})"
        )),
        None => Some(format!(
            "--require-pinned: unreadable affinity mask {list:?}"
        )),
    }
}

/// #1759: the campaign class of a stop from its error's `Debug` text, as `tools/bench-job`'s
/// `campaign_class` reads it. A limit derived from `--memory-ceiling` or stated on the command
/// line refusing the rung is `internal-limit-refusal`, even when only the ceiling was stated: the
/// rung may complete under that ceiling. The engine reading its resident size over the ceiling's
/// limit is `memory-stop`. `None` for anything else.
fn stop_class(error: &str) -> Option<&'static str> {
    const LIMITS: [&str; 16] = [
        "TooManyRows",
        "TooManyColumns",
        "TooManyNonzeros",
        "TooManyLiveBytes",
        "TooManyBatches",
        "TooManyBasisElements",
        "DegreeTooLarge",
        "QuotientDimensionExceeded",
        "OperatorStorageExceeded",
        "OperatorBytesExceeded",
        "SpanStorageExceeded",
        "SpanBytesExceeded",
        "BorderBatchExceeded",
        "ConversionInfeasible",
        "TooManyBranches",
        "TooManySolutions",
    ];
    const TIME: [&str; 4] = [
        "TimeBudgetExceeded",
        "InterreductionTimeBudgetExceeded",
        "CertificationTimeBudgetExceeded",
        "DeadlineExceeded",
    ];
    let mut name = error;
    while let Some(inner) = ["Budget(", "Grobner(", "Fglm("]
        .iter()
        .find_map(|wrapper| name.strip_prefix(wrapper))
    {
        name = inner;
    }
    let name = &name[..name
        .find(|c: char| !c.is_ascii_alphanumeric())
        .unwrap_or(name.len())];
    if LIMITS.contains(&name) {
        Some("internal-limit-refusal")
    } else if name == "MemoryCeilingExceeded" {
        Some("memory-stop")
    } else if TIME.contains(&name) {
        Some("timeout")
    } else {
        None
    }
}

/// The reply when the engine has not returned `grace` past `wall` (#1870). The error has the
/// engines' `TimeBudgetExceeded` name, which is what `tools/bench-job` classifies a time stop by.
fn overdue_fields(wall: Duration, grace: Duration, elapsed: Duration) -> Vec<(&'static str, Json)> {
    let error = format!(
        "TimeBudgetExceeded {{ elapsed_millis: {}, budget_millis: {}, grace_millis: {} }}",
        elapsed.as_millis(),
        wall.as_millis(),
        grace.as_millis()
    );
    let mut fields = vec![
        ("status", Json::string("stopped")),
        ("stop_class", Json::string("timeout")),
        ("error", Json::string(error)),
        ("stopped_by", Json::string("harness")),
    ];
    // #1907: the engine never returned, so the last beat is the only split this attempt has.
    if let Some(beat) = zeebra::grobner::stage_heartbeat::last() {
        fields.push(("heartbeat", Json::parse(&beat).unwrap_or(Json::Null)));
    }
    fields
}

/// Whether the work signalled, or dropped its sender, inside `limit`.
fn finished_within(finished: &std::sync::mpsc::Receiver<()>, limit: Duration) -> bool {
    !matches!(
        finished.recv_timeout(limit),
        Err(std::sync::mpsc::RecvTimeoutError::Timeout)
    )
}

/// True for the first caller only: the engine's reply and the harness's stop race for one line.
fn claim_reply(replied: &std::sync::atomic::AtomicBool) -> bool {
    !replied.swap(true, std::sync::atomic::Ordering::SeqCst)
}

/// #2292: the state of M45's switch flags and the point route, in every reply, so a report can
/// tell a read's arms apart. A switch is null without its flag: the library default stands.
fn switch_fields(args: &Args) -> Vec<(&'static str, Json)> {
    let switch = |state: Option<bool>| state.map_or(Json::Null, Json::Bool);
    vec![
        ("coprime_stop", switch(args.coprime_stop)),
        ("rules", args.rules.json()),
        ("shared_lane_reducers", switch(args.shared_lane_reducers)),
        (
            "dense_quadratic_fewest_fl",
            switch(args.dense_quadratic_fewest_fl),
        ),
        ("promote_first", switch(args.promote_first)),
        ("uncounted_forward", switch(args.uncounted_forward)),
        ("f4_lane64", switch(args.f4_lane64)),
        ("wide_lane", switch(args.wide_lane)),
        (
            "wide_lane_min_reuse",
            args.wide_lane_min_reuse
                .map_or(Json::Null, |n| Json::size(n as usize)),
        ),
        ("f4_wide_lane", switch(args.f4_wide_lane)),
        ("point_route", Json::string(args.point_route.name())),
    ]
}

fn main() {
    let started = Instant::now();
    let raw: Vec<String> = std::env::args().skip(1).collect();
    let args = parse_args(&raw).unwrap_or_else(|e| panic!("{e}"));
    let affinity = affinity_list();
    // A failed attempt, never a typed refusal: the engine declined nothing.
    if let Some(problem) = args
        .require_pinned
        .then(|| pinning_problem(args.workers, affinity.as_deref()))
        .flatten()
    {
        panic!("{problem}");
    }
    // The catalog's text is dropped before the system is built beside the record (#2773).
    let record = {
        let catalog = std::fs::read_to_string(&args.catalog).unwrap_or_else(|e| panic!("{e}"));
        find_record(&catalog, &args.id).unwrap_or_else(|e| panic!("{e}"))
    };
    if let Some(path) = &args.heartbeat {
        zeebra::grobner::stage_heartbeat::start(path, args.heartbeat_interval)
            .unwrap_or_else(|e| panic!("--heartbeat {path}: {e}"));
    }
    // A shape a narrow build left out is a failed attempt, never a typed refusal: a refusal is a
    // normal exit that a campaign would score as the engine declining the row (#1574).
    let shape = (record.characteristic.as_str(), record.variables.len());
    if NARROW_SHAPES
        && full_shapes!(membership)(shape.0, shape.1)
        && !instantiated(shape.0, shape.1)
    {
        let problem = shape_problem(shape.0, shape.1, true).unwrap_or_default();
        panic!("{}: {problem}", record.id);
    }
    let mut fields = vec![
        ("id", Json::string(&record.id)),
        ("digest", Json::string(&record.digest)),
        ("characteristic", Json::string(&record.characteristic)),
        ("engine", Json::string(&args.engine)),
        ("shape_set", Json::string(SHAPE_SET)),
        ("workers", Json::size(args.workers)),
        (
            "affinity",
            affinity.as_deref().map_or(Json::Null, Json::string),
        ),
        ("lane31", args.lane31.map_or(Json::Null, Json::Bool)),
        ("lane64", args.lane64.map_or(Json::Null, Json::Bool)),
        ("reference_pairs", Json::Bool(args.reference_pairs)),
    ];
    fields.extend(switch_fields(&args));
    // The engines check their wall between batches, and one batch can outlast any grace (#1870,
    // #1841). The bound from outside is this thread: past `wall + wall_grace` it prints a typed
    // stop and ends the process, so the record never has to tell a kill from a late stop.
    let replied = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let (done, finished) = std::sync::mpsc::channel::<()>();
    {
        let (replied, mut fields) = (std::sync::Arc::clone(&replied), fields.clone());
        let (wall, grace, clock) = (args.wall, args.wall_grace, Instant::now());
        std::thread::spawn(move || {
            if finished_within(&finished, wall + grace) || !claim_reply(&replied) {
                return;
            }
            fields.extend(overdue_fields(wall, grace, clock.elapsed()));
            print_reply(fields, started);
            std::process::exit(0);
        });
    }
    match solve(&record, &args) {
        Ok(solved) => fields.extend(solved),
        Err(e) => {
            fields.push(("status", Json::string("refused")));
            fields.push(("error", Json::string(format!("Unsupported: {e}"))));
        }
    }
    if !claim_reply(&replied) {
        // The harness's stop is being printed; its `exit` ends this thread.
        loop {
            std::thread::park();
        }
    }
    drop(done);
    print_reply(fields, started);
}

/// When the last library call returned (#2152), for the reply's `post_call_ns`.
static CALL_RETURNED: std::sync::Mutex<Option<Instant>> = std::sync::Mutex::new(None);

fn print_reply(mut fields: Vec<(&'static str, Json)>, started: Instant) {
    let returned = *CALL_RETURNED.lock().unwrap_or_else(|e| e.into_inner());
    fields.push((
        "post_call_ns",
        returned.map_or(Json::Null, |t| Json::nanos(t.elapsed())),
    ));
    fields.push((
        "peak_rss_bytes",
        peak_resident_bytes().map(Json::int).unwrap_or(Json::Null),
    ));
    fields.push(("main_ns", Json::nanos(started.elapsed())));
    println!("{}", Json::object(fields).to_json().replace('\n', ""));
}

#[cfg(all(
    test,
    any(not(feature = "m34-narrow-shapes"), feature = "research-team-idle")
))]
mod fixtures {
    use super::*;

    pub(super) fn args(extra: &[&str]) -> Result<Args, String> {
        let mut raw: Vec<String> = ["--catalog", "c.json", "--id", "x@p31"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        raw.extend(extra.iter().map(|s| s.to_string()));
        parse_args(&raw)
    }

    pub(super) const CATALOG: &str = r#"[{"schema":"corpus-instance-v1","id":"x@p31","order":"grevlex",
        "field":{"characteristic":"2147483647","extension_degree":1,"defining_polynomial":[]},
        "variables":["x1","x2"],"normalized_input_digest":"d",
        "equations":[[{"exponents":[2,0],"coefficient":["3"]},{"exponents":[0,1],"coefficient":["1"]}],
                     [{"exponents":[0,2],"coefficient":["1"]},{"exponents":[0,0],"coefficient":["2147483646"]}]]}]"#;

    pub(super) fn record_at(p: &str) -> Record {
        find_record(&CATALOG.replace("2147483647", p), "x@p31").unwrap()
    }

    pub(super) fn field_of<'a>(out: &'a [(&'static str, Json)], key: &str) -> Option<&'a Json> {
        out.iter().find(|(k, _)| *k == key).map(|(_, v)| v)
    }
}

#[cfg(all(test, feature = "research-team-idle"))]
#[test]
fn team_idle_preserves_the_digest_and_accounts_for_both_engines() {
    use fixtures::*;
    let system = zeebra::grobner::benchmark_systems::katsura::<7, BabyBear>();
    let mut record = record_at("2013265921");
    record.variables = (0..7).map(|i| format!("x{i}")).collect();
    record.equations = system
        .iter()
        .map(|p| {
            p.terms()
                .iter()
                .map(|(m, c)| (c.to_string(), sparse_exponents(m.exponents())))
                .collect()
        })
        .collect();
    assert!(args(&["--engine", "f4", "--task", "lex", "--team-idle"]).is_err());
    assert!(args(&["--engine", "adaptive", "--route-only", "--team-idle"]).is_err());
    for engine in ["f4", "cap16", "sig", "adaptive"] {
        let base = ["--engine", engine, "--workers", "3"];
        let plain = run::<7, BabyBear>(&record, &args(&base).unwrap());
        assert!(field_of(&plain, "team_idle").is_none());
        let read = [&base[..], &["--team-idle"]].concat();
        let out = run::<7, BabyBear>(&record, &args(&read).unwrap());
        let digest = |r| field_of(r, "basis_sha256").unwrap().to_json();
        assert_ne!(digest(&out), "null");
        assert_eq!(digest(&out), digest(&plain));
        let idle = field_of(&out, "team_idle").unwrap();
        let int = |json: &Json, k: &str| json.get(k).and_then(Json::as_int).expect(k);
        let stages = idle.get("stages").unwrap().items();
        let sum = |k: &str| stages.iter().map(|s| int(s, k)).sum::<i128>();
        assert_eq!(sum("wall_ns"), int(idle, "wall_ns"));
        assert_eq!(sum("busy_ns"), int(idle, "busy_ns"));
        assert_eq!(sum("idle_ns"), int(idle, "idle_ns"));
        for stage in stages {
            assert_eq!(
                int(stage, "busy_ns") + int(stage, "idle_ns"),
                3 * int(stage, "wall_ns")
            );
        }
        let names = idle.to_json();
        match engine {
            "sig" => assert!(names.contains(r#""select""#)),
            "adaptive" => assert!(names.contains("select")),
            _ => assert!(names.contains("f4_symbolic") && names.contains("f4_elimination")),
        }
        assert!(int(idle, "wall_ns") <= field_of(&out, "call_ns").unwrap().as_int().unwrap());
    }
}

#[cfg(all(test, not(feature = "m34-narrow-shapes")))]
mod tests {
    use super::fixtures::*;
    use super::*;

    /// #2329, #2277: the conversion's M45 defaults are the library's (the moment certificate, the
    /// team parked at 25,000 cells a member, the dependence team's size rule), and each has a flag
    /// that sets the other behaviour.
    #[test]
    fn the_conversion_defaults_are_on_and_each_has_an_escape() {
        let default = args(&[]).unwrap();
        assert_eq!(default.parked_products, Some(25000));
        assert!(default.moment_certificate);
        assert_eq!(default.dependence_workers, None);
        assert!(!default.sized_dependence_team);
        assert_eq!(fglm_options(&default).dependence_workers, 1);
        assert_eq!(
            fglm_options(&default).dependence_team,
            FglmOptions::default().dependence_team
        );
        assert_eq!(
            args(&["--parked-products", "50000"])
                .unwrap()
                .parked_products,
            Some(50000)
        );
        assert!(args(&["--parked-products", "bad"]).is_err());
        assert_eq!(
            args(&["--no-parked-products"]).unwrap().parked_products,
            None
        );
        assert!(
            !args(&["--no-moment-certificate"])
                .unwrap()
                .moment_certificate
        );
        assert!(args(&["--moment-certificate"]).unwrap().moment_certificate);
        let serial = args(&["--no-dependence-team"]).unwrap();
        assert_eq!(fglm_options(&serial).dependence_workers, 1);
        let eight = args(&["--dependence-workers", "8"]).unwrap();
        assert_eq!(fglm_options(&eight).dependence_workers, 8);
        // #2374: the size rule is asked for by its flag, and a later worker count replaces it.
        let sized = fglm_options(&args(&["--sized-dependence-team"]).unwrap());
        assert_eq!(sized, FglmOptions::default().with_sized_dependence_team(16));
        for later in [
            &["--dependence-workers", "8"][..],
            &["--no-dependence-team"],
        ] {
            let argv = [&["--sized-dependence-team"][..], later].concat();
            let fixed = fglm_options(&args(&argv).unwrap());
            assert_eq!(
                fixed.dependence_team,
                zeebra::grobner::DependenceTeam::Fixed
            );
        }
        let last = args(&["--dependence-workers", "8", "--sized-dependence-team"]).unwrap();
        assert_eq!(
            fglm_options(&last).dependence_team,
            zeebra::grobner::DependenceTeam::Sized { workers: 16 }
        );
    }

    /// #1937: `--no-reducer-support-mask` reaches the options of every conventional arm, and the
    /// mask is on without it.
    #[test]
    fn the_support_mask_flag_reaches_the_options() {
        for engine in ["f4", "cap16"] {
            let on = options(&args(&["--engine", engine]).unwrap());
            assert!(on.reduction.reducer_support_mask, "{engine}");
            let off = options(&args(&["--engine", engine, "--no-reducer-support-mask"]).unwrap());
            assert!(!off.reduction.reducer_support_mask, "{engine}");
        }
    }

    /// #1939/#2244: the sparse pair update is on by default on every conventional arm, and
    /// `--no-sparse-pair-leads` turns it off.
    #[test]
    fn the_sparse_pair_leads_flag_reaches_the_options() {
        for engine in ["f4", "cap16", "adaptive"] {
            let on = options(&args(&["--engine", engine]).unwrap());
            assert!(on.pairs.sparse_leads, "{engine}");
            let off = options(&args(&["--engine", engine, "--no-sparse-pair-leads"]).unwrap());
            assert!(!off.pairs.sparse_leads, "{engine}");
        }
    }

    /// #2177/#1941/#1939/#2244: the three `F4Reduction` options are on by default, and each
    /// `--no-` flag turns off its own option only.
    #[test]
    fn the_term_order_flags_reach_the_options() {
        let on = options(&args(&["--engine", "adaptive"]).unwrap());
        assert!(on.reduction.ordered_row_insert && on.reduction.indexed_term_sort);
        assert!(on.reduction.sparse_symbolic);
        let flags = [
            "--engine",
            "adaptive",
            "--no-ordered-row-insert",
            "--no-indexed-term-sort",
        ];
        let off = options(&args(&flags).unwrap());
        assert!(!off.reduction.ordered_row_insert && !off.reduction.indexed_term_sort);
        assert!(off.reduction.sparse_symbolic);
        let dense = options(&args(&["--engine", "adaptive", "--no-sparse-symbolic"]).unwrap());
        assert!(!dense.reduction.sparse_symbolic && dense.reduction.ordered_row_insert);
    }

    /// The engine gets ten seconds past its wall unless `--wall-grace-s` states another grace.
    #[test]
    fn the_wall_grace_is_ten_seconds_unless_stated() {
        assert_eq!(args(&[]).unwrap().wall_grace, Duration::from_secs(10));
        let stated = args(&["--wall-grace-s", "3"]).unwrap();
        assert_eq!(stated.wall_grace, Duration::from_secs(3));
        assert!(args(&["--wall-grace-s", "soon"]).is_err());
    }

    /// `--heartbeat` names the file and `--heartbeat-s` a positive interval, ten seconds unless stated.
    #[test]
    fn the_heartbeat_flags_are_parsed() {
        let plain = args(&[]).unwrap();
        assert_eq!(plain.heartbeat, None);
        assert_eq!(plain.heartbeat_interval, Duration::from_secs(10));
        let stated = args(&["--heartbeat", "beat.json", "--heartbeat-s", "2"]).unwrap();
        assert_eq!(stated.heartbeat.as_deref(), Some("beat.json"));
        assert_eq!(stated.heartbeat_interval, Duration::from_secs(2));
        assert!(args(&["--heartbeat-s", "0"]).is_err());
        assert!(args(&["--heartbeat"]).is_err());
    }

    /// The remainder's reply names the call less its named stages, the five stages and what they
    /// leave, then the parts of the pair loop and of elimination.
    #[test]
    fn remainder_stages_add_up_to_the_remainder() {
        let ms = Duration::from_millis;
        let stages = zeebra::grobner::SignatureStages {
            selection: ms(1),
            pairs: ms(2),
            criteria: ms(3),
            extraction: ms(4),
            update: ms(5),
            setup: ms(1),
            setup_sort: ms(1),
            pairs_team: ms(2),
            elimination_setup: ms(30),
            elimination_settle: ms(40),
        };
        let reply = remainder_stages(ms(120), ms(100), &stages);
        let int = |k: &str| reply.get(k).and_then(Json::as_int).expect(k);
        assert_eq!(int("remainder_ns"), 20_000_000);
        let six = [
            "selection_ns",
            "pairs_ns",
            "criteria_ns",
            "extraction_ns",
            "update_ns",
            "setup_ns",
        ];
        let split: i128 = six.iter().map(|k| int(k)).sum();
        assert_eq!(split + int("other_ns"), int("remainder_ns"));
        assert_eq!(int("other_ns"), 4_000_000);
        assert_eq!(int("pairs_team_ns"), 2_000_000);
        assert_eq!(int("elimination_setup_ns"), 30_000_000);
        assert_eq!(int("elimination_settle_ns"), 40_000_000);
        assert_eq!(int("setup_sort_ns"), 1_000_000);
    }

    /// #1907: a forced `sig` attempt's `--stages` reply splits its remainder, at one worker and on
    /// the pair loop's team, and the split fits inside the remainder.
    #[cfg(feature = "research-sigf4")]
    #[test]
    fn sig_stages_split_the_remainder() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        for extra in [
            &["--workers", "1"][..],
            &["--workers", "2", "--pairs-team"][..],
        ] {
            let mut argv = vec!["--engine", "sig", "--stages"];
            argv.extend_from_slice(extra);
            let out = solve(&record, &args(&argv).unwrap()).unwrap();
            let split = field_of(&out, "remainder_stages").expect("remainder_stages");
            let int = |k: &str| split.get(k).and_then(Json::as_int).expect(k);
            let five = [
                "selection_ns",
                "pairs_ns",
                "criteria_ns",
                "extraction_ns",
                "update_ns",
            ];
            let sum: i128 = five.iter().map(|k| int(k)).sum();
            assert!(
                sum > 0 && sum + int("other_ns") == int("remainder_ns"),
                "{extra:?}"
            );
        }
        let unstaged = solve(&record, &args(&["--engine", "sig"]).unwrap()).unwrap();
        assert!(field_of(&unstaged, "remainder_stages").is_none());
    }

    /// The harness's own stop is a typed time stop that names the harness and both budgets.
    #[test]
    fn an_overdue_reply_is_a_typed_time_stop() {
        let out = overdue_fields(
            Duration::from_secs(70),
            Duration::from_secs(10),
            Duration::from_millis(80_250),
        );
        assert_eq!(field_of(&out, "status").unwrap().to_json(), "\"stopped\"");
        assert_eq!(
            field_of(&out, "error").unwrap().to_json(),
            "\"TimeBudgetExceeded { elapsed_millis: 80250, budget_millis: 70000, \
             grace_millis: 10000 }\""
        );
        assert_eq!(
            field_of(&out, "stopped_by").unwrap().to_json(),
            "\"harness\""
        );
    }

    /// Work that signals inside the limit is finished; silence past the limit is overdue.
    #[test]
    fn work_is_overdue_only_when_nothing_arrives_inside_the_limit() {
        let (done, finished) = std::sync::mpsc::channel::<()>();
        assert!(!finished_within(&finished, Duration::from_millis(20)));
        done.send(()).unwrap();
        assert!(finished_within(&finished, Duration::from_secs(60)));
        drop(done);
        assert!(finished_within(&finished, Duration::from_secs(60)));
    }

    /// Only the first of the engine's reply and the harness's stop is printed.
    #[test]
    fn only_the_first_reply_is_claimed() {
        let replied = std::sync::atomic::AtomicBool::new(false);
        assert!(claim_reply(&replied));
        assert!(!claim_reply(&replied));
    }

    /// Arguments are validated: unknown engines, zero workers and missing inputs are refused.
    #[test]
    fn arguments_are_validated() {
        assert_eq!(
            args(&["--engine", "sig", "--workers", "8"])
                .unwrap()
                .workers,
            8
        );
        assert!(args(&["--engine", "entry"]).is_err());
        assert!(args(&["--workers", "0"]).is_err());
        assert!(parse_args(&["--id".into(), "x".into()]).is_err());
    }

    /// #1729: 32, 64 and 128 workers parse, and `--require-pinned` passes only a mask of exactly
    /// that many CPUs, so a 64-worker launch confined to two CCDs is refused.
    #[test]
    fn wide_worker_counts_need_a_mask_of_their_own_size() {
        for workers in ["32", "64", "128"] {
            let parsed = args(&["--workers", workers, "--require-pinned"]).unwrap();
            assert!(parsed.require_pinned);
            assert_eq!(parsed.workers.to_string(), workers);
        }
        assert!(!args(&[]).unwrap().require_pinned);
        assert_eq!(cpu_list_len("0-63"), Some(64));
        assert_eq!(cpu_list_len("8-23,72-87"), Some(32));
        assert_eq!(cpu_list_len("5"), Some(1));
        assert_eq!(cpu_list_len("7-3"), None);
        assert_eq!(cpu_list_len("a"), None);
        assert_eq!(pinning_problem(64, Some("0-63")), None);
        assert_eq!(pinning_problem(128, Some("0-127")), None);
        let confined = pinning_problem(64, Some("8-23")).unwrap();
        assert!(confined.contains("64 workers") && confined.contains("16 CPUs"));
        assert!(pinning_problem(64, Some("8-23,72-87")).is_some());
        assert!(pinning_problem(1, None).is_some());
    }

    /// #1729: a solve on 64 workers returns the one-worker basis.
    #[test]
    fn sixty_four_workers_return_the_one_worker_basis() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let digest = |workers: &str| {
            let solved = solve(&record, &args(&["--workers", workers]).unwrap()).unwrap();
            let (_, value) = solved.iter().find(|(k, _)| *k == "basis_sha256").unwrap();
            value.to_json()
        };
        assert_eq!(digest("64"), digest("1"));
    }

    /// The reduced-basis digest equals `basis_digest` in `tools/m34_public_corpus.py` on a fixed basis.
    #[test]
    fn digest_matches_the_python_reference() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let basis = polynomials::<2, Zp2147483647>(&record);
        // python3 -c 'import sys; sys.path.insert(0,"tools"); import m34_public_corpus as m, json;
        //   r=json.loads(open("c.json").read())[0];
        //   print(m.basis_digest(r,[{(2,0):3,(0,1):1},{(0,2):1,(0,0):-1}]))'
        assert_eq!(
            reduced_basis_digest(&basis, &record, "grevlex"),
            "57758064fdf86dbe294d5d2209357d19fbaa82d4d6833a546e0156d72eff0bb2"
        );
    }

    /// #1342: `--column-basis` gives the default route's digest and element count at a 31-bit and
    /// a 64-bit prime on 1 and 4 workers, is refused off the gb task and the engines that have
    /// the entry point, with and without `--id-terms`.
    #[test]
    fn column_basis_keeps_the_digest() {
        assert!(args(&["--column-basis", "--task", "lex"]).is_err());
        assert!(args(&["--column-basis", "--engine", "mc"]).is_err());
        assert_eq!(args(&[]).unwrap().id_terms, None);
        assert_eq!(args(&["--id-terms"]).unwrap().id_terms, Some(true));
        assert_eq!(args(&["--no-id-terms"]).unwrap().id_terms, Some(false));
        let mut arms = vec![
            vec!["--engine", "f4"],
            vec!["--engine", "adaptive"],
            vec!["--engine", "adaptive", "--id-terms"],
            vec!["--engine", "adaptive", "--no-id-terms"],
        ];
        if cfg!(feature = "research-sigf4") {
            arms.push(vec!["--engine", "sig"]);
            arms.push(vec!["--engine", "sig", "--id-terms"]);
        }
        for p in ["2147483647", "18446744073709551557"] {
            for workers in ["1", "4"] {
                for arm in &arms {
                    let read = |extra: &[&str]| {
                        let mut flags = arm.clone();
                        flags.extend(["--workers", workers]);
                        flags.extend(extra);
                        let out = solve(&record_at(p), &args(&flags).unwrap()).unwrap();
                        assert_eq!(field_of(&out, "status").unwrap().to_json(), "\"complete\"");
                        ["basis_sha256", "basis_elements"]
                            .map(|key| field_of(&out, key).unwrap().to_json())
                    };
                    assert_eq!(
                        read(&["--column-basis"]),
                        read(&[]),
                        "p = {p}, {workers} workers, {arm:?}"
                    );
                }
            }
        }
    }

    /// #1415: `--shared-coefficients` and `--no-shared-coefficients` parse to the switch, reach
    /// the adaptive route and the `sig` arm, and keep the digest at a 31-bit and a 64-bit prime.
    #[test]
    fn shared_coefficients_keep_the_digest() {
        assert_eq!(args(&[]).unwrap().shared_coefficients, None);
        let on = args(&["--engine", "adaptive", "--shared-coefficients"]).unwrap();
        let off = args(&["--engine", "adaptive", "--no-shared-coefficients"]).unwrap();
        assert_eq!(on.shared_coefficients, Some(true));
        assert_eq!(off.shared_coefficients, Some(false));
        assert!(options(&on).signature.shared_coefficients);
        assert!(!options(&off).signature.shared_coefficients);
        #[cfg(feature = "research-sigf4")]
        {
            assert!(sig_options(&on, on.wall).shared_coefficients);
            assert!(!sig_options(&off, off.wall).shared_coefficients);
        }
        let mut engines = vec!["adaptive"];
        if cfg!(feature = "research-sigf4") {
            engines.push("sig");
        }
        for p in ["2147483647", "18446744073709551557"] {
            for engine in &engines {
                let read = |flag: &str| {
                    let flags = ["--engine", engine, "--column-basis", flag];
                    let out = solve(&record_at(p), &args(&flags).unwrap()).unwrap();
                    assert_eq!(field_of(&out, "status").unwrap().to_json(), "\"complete\"");
                    field_of(&out, "basis_sha256").unwrap().to_json()
                };
                assert_eq!(
                    read("--shared-coefficients"),
                    read("--no-shared-coefficients"),
                    "p = {p}, {engine}"
                );
            }
        }
    }

    /// #1608: `--adjacent-flat` is refused off the one-worker `sig` arm or without its feature, and
    /// with it the flat buffer leaves the digest as the default's.
    #[test]
    fn adjacent_flat_keeps_the_digest() {
        assert!(!args(&[]).unwrap().adjacent_flat);
        assert!(args(&["--engine", "adaptive", "--adjacent-flat"]).is_err());
        assert!(args(&["--engine", "sig", "--workers", "2", "--adjacent-flat"]).is_err());
        let on = args(&["--engine", "sig", "--adjacent-flat"]);
        assert_eq!(on.is_ok(), cfg!(feature = "research-adjacent"));
        #[cfg(feature = "research-adjacent")]
        for p in ["2147483647", "18446744073709551557"] {
            let read = |flags: &[&str]| {
                let flags = [&["--engine", "sig"], flags].concat();
                let out = solve(&record_at(p), &args(&flags).unwrap()).unwrap();
                assert_eq!(field_of(&out, "status").unwrap().to_json(), "\"complete\"");
                (
                    field_of(&out, "basis_sha256").unwrap().to_json(),
                    field_of(&out, "adjacent").map(Json::to_json),
                )
            };
            let (off, none) = read(&[]);
            assert!(none.is_none());
            let (digest, adjacent) = read(&["--adjacent-flat"]);
            assert_eq!(digest, off, "p = {p}");
            assert!(adjacent.unwrap().contains("\"saved_probes\""));
        }
    }

    /// The column digest equals the polynomial digest on a fixed basis with a zero element.
    #[test]
    fn column_digest_is_the_polynomial_digest() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let mut basis = polynomials::<2, Zp2147483647>(&record);
        basis.push(MultivariatePolynomial::zero());
        let columns = ColumnBasis::from_polynomials(basis.clone(), ORDER);
        assert_eq!(
            column_basis_digest(&columns, &record, "grevlex"),
            reduced_basis_digest(&basis, &record, "grevlex")
        );
    }

    /// A pseudo-random basis over p = 2^31 - 1 in three variables, with zero elements, elements
    /// that share their first `shared` terms, and duplicates.
    fn generated_basis(
        n: usize,
        shared: usize,
        seed: u64,
    ) -> Vec<MultivariatePolynomial<3, Zp2147483647>> {
        use rand::Rng;
        let mut rng = StdRng::seed_from_u64(seed);
        let common: Vec<(Zp2147483647, Monomial<3>)> = (0..shared)
            .map(|k| {
                (
                    from_decimal(&(k + 2).to_string()).unwrap(),
                    Monomial::new(&[0, 0, k as u32]),
                )
            })
            .collect();
        let mut basis: Vec<_> = (0..n)
            .map(|_| {
                // A common lead, so that the shared terms scale alike and the texts tie.
                let mut terms = common.clone();
                terms.push((from_decimal("1").unwrap(), Monomial::new(&[0, 0, 100])));
                for _ in 0..rng.gen_range(0..12) {
                    let e = [
                        rng.gen_range(0..4),
                        rng.gen_range(0..4),
                        rng.gen_range(0..4) + 40,
                    ];
                    let c: u32 = rng.gen_range(1..2_147_483_647);
                    terms.push((from_decimal(&c.to_string()).unwrap(), Monomial::new(&e)));
                }
                MultivariatePolynomial::new(&terms)
            })
            .collect();
        basis.push(MultivariatePolynomial::zero());
        basis.push(basis[0].clone());
        basis
    }

    /// #2152: on generated bases the streamed digest is the resident digest, byte for byte, as
    /// polynomials and as columns, at windows small enough to force ties through many levels.
    #[test]
    fn streamed_digest_is_the_resident_digest_on_generated_bases() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let trailer = digest_trailer(&record, "grevlex");
        for (seed, shared) in [(1, 0), (2, 1), (3, 6), (4, 20)] {
            let basis = generated_basis(300, shared, seed);
            let resident = reduced_basis_digest(&basis, &record, "grevlex");
            let columns = ColumnBasis::from_polynomials(basis.clone(), ORDER);
            assert_eq!(column_basis_digest(&columns, &record, "grevlex"), resident);
            for (threads, window, batch) in [(1, 1, 1), (4, 16, 7), (8, 256, 32)] {
                let plan = streamed_digest::Streaming {
                    threads,
                    window,
                    batch,
                };
                let texts = PolynomialTexts(basis.iter().filter(|p| !p.is_zero()).collect());
                let (got, _) =
                    streamed_digest::streamed_digest(&texts, DIGEST_HEAD, trailer.as_bytes(), plan);
                assert_eq!(got, resident, "seed {seed}, {threads}/{window}/{batch}");
                let rows = (0..columns.len())
                    .filter(|&i| !columns.row(i).is_empty())
                    .collect();
                let (got, _) = streamed_digest::streamed_digest(
                    &ColumnTexts(&columns, rows),
                    DIGEST_HEAD,
                    trailer.as_bytes(),
                    plan,
                );
                assert_eq!(
                    got, resident,
                    "columns, seed {seed}, {threads}/{window}/{batch}"
                );
            }
        }
    }

    /// #2152: an empty basis and an all-zero basis digest the same streamed as resident.
    #[test]
    fn streamed_digest_of_an_empty_basis_is_the_resident_digest() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        for basis in [
            vec![],
            vec![MultivariatePolynomial::<2, Zp2147483647>::zero()],
        ] {
            let resident = reduced_basis_digest(&basis, &record, "grevlex");
            let (streamed, stats) =
                basis_digest(&Basis::Polynomials(basis), &record, "grevlex", Some(4));
            assert_eq!(streamed, resident);
            assert_eq!(stats.unwrap().text_bytes, 0);
        }
    }

    /// #2152: the streamed digest of the fixed basis is `tools/m34_public_corpus.py`'s.
    #[test]
    fn streamed_digest_matches_the_python_reference() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let basis = polynomials::<2, Zp2147483647>(&record);
        let (digest, _) = basis_digest(&Basis::Polynomials(basis), &record, "grevlex", Some(2));
        assert_eq!(
            digest,
            "57758064fdf86dbe294d5d2209357d19fbaa82d4d6833a546e0156d72eff0bb2"
        );
    }

    /// #2152: on a large synthetic basis the streamed digest holds a small fraction of the text
    /// the resident digest renders at once.
    #[test]
    fn streamed_digest_scratch_is_bounded_on_a_large_basis() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let basis: Vec<MultivariatePolynomial<3, Zp2147483647>> = (0..400u32)
            .map(|k| {
                let terms: Vec<(Zp2147483647, Monomial<3>)> = (0..400u32)
                    .map(|t| {
                        let c = from_decimal(&(1 + (k * 400 + t) % 2_147_483_646).to_string());
                        (c.unwrap(), Monomial::new(&[t, k, 0]))
                    })
                    .collect();
                MultivariatePolynomial::new(&terms)
            })
            .collect();
        let resident = reduced_basis_digest(&basis, &record, "grevlex");
        let (streamed, stats) =
            basis_digest(&Basis::Polynomials(basis), &record, "grevlex", Some(4));
        assert_eq!(streamed, resident);
        let stats = stats.unwrap();
        assert!(stats.text_bytes > 4_000_000, "{stats:?}");
        assert!(
            stats.peak_scratch_bytes * 10 < stats.text_bytes,
            "{stats:?}"
        );
    }

    /// #2152: a solve under `--digest streamed` replies the resident digest, names the mode, and
    /// clocks the digest and the basis' drop apart from the call.
    #[test]
    fn a_streamed_solve_replies_the_resident_digest_and_its_clocks() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        for extra in [&[][..], &["--column-basis"], &["--task", "lex"]] {
            let reply = |digest: &str| {
                let mut argv = vec!["--workers", "2", "--digest", digest];
                argv.extend_from_slice(extra);
                solve(&record, &args(&argv).unwrap()).unwrap()
            };
            let (resident, streamed) = (reply("resident"), reply("streamed"));
            let get = |fields: &[(&str, Json)], key: &str| {
                fields
                    .iter()
                    .find(|(k, _)| *k == key)
                    .map(|(_, v)| v.to_json())
                    .unwrap()
            };
            assert_eq!(
                get(&streamed, "basis_sha256"),
                get(&resident, "basis_sha256"),
                "{extra:?}"
            );
            assert_eq!(get(&streamed, "digest"), "\"streamed\"");
            assert_eq!(get(&resident, "digest"), "\"resident\"");
            assert_eq!(get(&resident, "digest_scratch_bytes"), "null");
            assert_ne!(get(&streamed, "digest_scratch_bytes"), "null");
            assert_eq!(get(&resident, "digest_order_renders"), "null");
            assert_ne!(get(&streamed, "digest_order_renders"), "null");
            for key in ["digest_ns", "teardown_ns", "digest_peak_rss_bytes"] {
                get(&streamed, key);
            }
        }
        assert!(args(&["--digest", "streaming"]).is_err());
    }

    /// #2133: the digest is streamed unless `--digest resident` asks for the resident one.
    #[test]
    fn the_default_digest_is_streamed() {
        assert!(args(&[]).unwrap().streamed_digest);
        assert!(args(&["--digest", "streamed"]).unwrap().streamed_digest);
        assert!(!args(&["--digest", "resident"]).unwrap().streamed_digest);
    }

    /// #1134's trigger is the four size refusals; batch budgets are the caller's and never fall back.
    #[cfg(feature = "research-sigf4")]
    #[test]
    fn fallback_triggers_on_size_refusals_only() {
        assert!(is_size_refusal(&F4Error::TooManyColumns { limit: 1 }));
        assert!(is_size_refusal(&F4Error::TooManyRows { limit: 1 }));
        assert!(is_size_refusal(&F4Error::TooManyNonzeros {
            nonzeros: 2,
            limit: 1
        }));
        assert!(is_size_refusal(&F4Error::TooManyLiveBytes {
            bytes: 2,
            limit: 1
        }));
        assert!(!is_size_refusal(&F4Error::TooManyBatches { limit: 1 }));
        assert!(!is_size_refusal(&F4Error::StoppedByObserver));
    }

    /// A conventional size refusal re-runs the signature engine, which completes with the same
    /// basis; a conventional completion is returned as it is, with no second attempt.
    #[cfg(feature = "research-sigf4")]
    #[test]
    fn fallback_reruns_the_signature_engine_after_a_size_refusal() {
        // Cyclic-4's degrees spread 1..4, so the dispatch keeps it on conventional F4.
        let system = zeebra::grobner::benchmark_systems::cyclic::<4, Zp2147483647>();
        let wall = Duration::from_secs(10);
        let sig = |remaining| {
            let mut options = zeebra::grobner::sigf4::SigF4Options::default();
            options.max_wall_time = Some(remaining);
            options
        };
        let adaptive = (F4Options::conventional()).configured(|options| {
            options.limits = F4Limits {
                max_wall_time: Some(wall),
                ..F4Limits::default()
            };
            options.reduction = F4Reduction {
                graded_engine: GradedEngine::Adaptive,
                ..F4Reduction::conventional()
            };
        });
        let (plain, quiet) = fallback(&system, &adaptive, sig);
        assert!(quiet.first.is_none(), "a completion never falls back");
        let tight = adaptive.clone().configured(|options| {
            options.limits.max_matrix_columns = 1;
        });
        let (rescued, fired) = fallback(&system, &tight, sig);
        let first = fired.first.expect("the size refusal falls back");
        assert!(first.0.contains("TooManyColumns"), "{}", first.0);
        assert_eq!(rescued.unwrap(), plain.unwrap());
    }

    /// `--stages` is off by default and parsed when given.
    #[test]
    fn stages_flag_is_parsed() {
        assert!(!args(&[]).unwrap().stages);
        assert!(args(&["--stages"]).unwrap().stages);
    }

    /// #1609: a forced `sig` attempt reports elimination's serial ends and the parallel cascade's
    /// two passes inside its elimination clock, and the cascade's only above one worker.
    #[cfg(feature = "research-sigf4")]
    #[test]
    fn sig_counters_split_elimination_by_pass() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        for workers in ["1", "2"] {
            let argv = ["--engine", "sig", "--stages", "--workers", workers];
            let out = solve(&record, &args(&argv).unwrap()).unwrap();
            let counters = field_of(&out, "counters").expect("counters");
            let int = |k: &str| counters.get(k).and_then(Json::as_int).expect(k);
            let passes = int("claim_phase_a_ns") + int("claim_cascade_ns");
            let ends = int("elimination_setup_ns") + int("elimination_settle_ns");
            assert!(int("elimination_setup_ns") > 0);
            assert!(ends + passes + int("elimination_prereduce_ns") <= int("elimination_ns"));
            assert_eq!(
                int("elimination_prereduce_ns") > 0,
                int("claim_promotion_fallbacks") > 0
            );
            assert_eq!(passes > 0, workers == "2");
            assert!(int("bookkeeping_select_ns") <= int("bookkeeping_ns"));
            assert!(int("claim_announcement_waits") + int("claim_final_waits") >= 0);
            assert!(int("claim_promotion_fallbacks") >= 0);
            let cpu = field_of(&out, "call_cpu_ns").expect("call_cpu_ns");
            let tick = if cfg!(target_os = "linux") {
                10_000_000
            } else {
                1_000
            };
            assert!(cpu.as_int().is_some_and(|ns| ns >= 0 && ns % tick == 0));
        }
    }

    /// The process CPU clock has a source on Linux and on macOS, and it counts work: a spin of
    /// 50 ms of wall time on this thread moves it by at least 20 ms.
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn process_cpu_counts_this_threads_work() {
        let before = process_cpu().expect("a process CPU clock");
        let wall = Instant::now();
        let mut x = 1u64;
        while wall.elapsed() < Duration::from_millis(50) {
            x = std::hint::black_box(x.wrapping_mul(6364136223846793005).wrapping_add(1));
        }
        let spent = process_cpu().expect("a process CPU clock") - before;
        assert!(spent >= Duration::from_millis(20), "{spent:?}");
        assert!(spent < Duration::from_secs(60), "{spent:?}");
    }

    #[test]
    fn adaptive_stages_keep_the_signature_attempt_on_fallback() {
        let system = zeebra::grobner::benchmark_systems::katsura::<7, BabyBear>();
        let mut record = record_at("2013265921");
        record.variables = (0..7).map(|i| format!("x{i}")).collect();
        record.equations = system
            .iter()
            .map(|p| {
                p.terms()
                    .iter()
                    .map(|(m, c)| (c.to_string(), sparse_exponents(m.exponents())))
                    .collect()
            })
            .collect();
        let mut a = args(&["--engine", "adaptive", "--workers", "1"]).unwrap();
        let plain = run::<7, BabyBear>(&record, &a);
        assert!(field_of(&plain, "signature_attempt").is_none());
        a.stages = true;
        let measured = run::<7, BabyBear>(&record, &a);
        let digest = |r| field_of(r, "basis_sha256").unwrap().to_json();
        assert_eq!(digest(&plain), digest(&measured));
        let attempt = field_of(&measured, "signature_attempt").unwrap();
        let counters = field_of(&measured, "counters").unwrap();
        assert_eq!(
            counters
                .get("max_estimated_bytes")
                .unwrap()
                .as_int()
                .unwrap(),
            attempt.get("peak_live_bytes").unwrap().as_int().unwrap()
        );
        assert_eq!(attempt.get("stop").unwrap().to_json(), "null");
        assert!(!attempt.get("batches").unwrap().items().is_empty());
        a.live_budget = Some(1);
        let refused = run::<7, BabyBear>(&record, &a);
        let attempt = field_of(&refused, "signature_attempt").unwrap();
        assert!(attempt
            .get("stop")
            .unwrap()
            .as_str()
            .unwrap()
            .contains("TooManyLiveBytes"));
        assert!(attempt.get("wall_ns").unwrap().as_int().unwrap() > 0);
    }

    /// `--route-only` reports the dispatcher's route and the features it read, and no basis.
    #[test]
    fn route_only_reports_the_decision_and_solves_nothing() {
        let a = args(&["--engine", "adaptive", "--route-only"]).unwrap();
        let out = solve(&record_at("2147483647"), &a).unwrap();
        let get = |k| field_of(&out, k).map(Json::to_json);
        assert_eq!(get("status").as_deref(), Some("\"route\""));
        assert_eq!(get("route").as_deref(), Some("\"Shipping(Small)\""));
        assert_eq!(get("ranked_on_bilinear").as_deref(), Some("false"));
        let cleared = args(&["--engine", "adaptive", "--no-ranked-on-bilinear"]).unwrap();
        assert!(!options(&cleared).signature.ranked_on_bilinear);
        assert!(options(&a).signature.ranked_on_bilinear);
        let features: String = get("features").unwrap().split_whitespace().collect();
        assert!(features.contains("\"linear_generators\":0"), "{features}");
        assert_eq!(get("basis_sha256"), None);
    }

    /// #2459: with no flag the options are the library's, where the rules are on; a rule's
    /// `--no-` flag clears its one option, and `--no-m46-rules` clears the seven switches M46's
    /// read adopted unless a switch's own flag sets it.
    #[test]
    fn rule_flags_reach_their_options() {
        let base = options(&args(&["--engine", "adaptive"]).unwrap());
        let with =
            |flags: &[&str]| options(&args(&[&["--engine", "adaptive"], flags].concat()).unwrap());
        let coprime = with(&["--no-coprime-stop-on-overdetermined"]);
        assert!(base.signature.coprime_stop_on_overdetermined);
        assert!(!coprime.signature.coprime_stop_on_overdetermined);
        let lane = with(&["--no-interreduction-lane-by-occupancy"]);
        assert!(base.signature.interreduction_lane_by_occupancy);
        assert!(!lane.signature.interreduction_lane_by_occupancy);
        let bilinear = with(&["--no-sparse-bilinear-parallel"]);
        assert!(base.signature.sparse_bilinear_parallel);
        assert!(!bilinear.signature.sparse_bilinear_parallel);
        let promote = with(&["--no-promote-first-on-quadratic"]);
        assert!(base.reduction.promote_first_on_quadratic);
        assert!(!promote.reduction.promote_first_on_quadratic);
        assert_eq!(with(&["--m46-rules"]), base);
        let cleared = with(&["--no-m46-rules"]);
        let seven = |o: &F4Options| {
            [
                o.signature.coprime_stop_on_overdetermined,
                o.signature.interreduction_lane_by_occupancy,
                o.signature.sparse_bilinear_parallel,
                o.reduction.promote_first_on_quadratic,
                o.reduction.uncounted_forward,
                o.lanes.prime31_lane,
                o.lanes.prime64_lane,
            ]
        };
        assert_eq!(seven(&base), [true; 7]);
        assert_eq!(seven(&cleared), [false; 7]);
        let kept = with(&[
            "--no-m46-rules",
            "--uncounted-forward",
            "--promote-first-on-quadratic",
        ]);
        assert_eq!(
            seven(&kept),
            [false, false, false, true, true, false, false]
        );
    }

    /// #2459: `--route-only` says where the coprime-stop and promotion rules fire. The record is
    /// two quadratics in two variables, which the dispatcher ships as small: the promotion
    /// rule fires unless its flag clears it, and the coprime rule, which acts on the signature
    /// route, does not.
    #[test]
    fn route_only_reports_the_rules_that_fire() {
        let fired = |flags: &[&str], key: &str| {
            let argv = [&["--engine", "adaptive", "--route-only"], flags].concat();
            let out = solve(&record_at("2147483647"), &args(&argv).unwrap()).unwrap();
            field_of(&out, key).map(Json::to_json)
        };
        let promote = "promote_first_on_quadratic";
        let coprime = "coprime_stop_on_overdetermined";
        assert_eq!(fired(&[], promote).as_deref(), Some("true"));
        assert_eq!(
            fired(&["--no-m46-rules"], promote).as_deref(),
            Some("false")
        );
        let one = ["--no-promote-first-on-quadratic"];
        assert_eq!(fired(&one, promote).as_deref(), Some("false"));
        assert_eq!(fired(&[], coprime).as_deref(), Some("false"));
        let named = |flags: &[&str]| {
            let fields = switch_fields(&args(flags).unwrap());
            field_of(&fields, "rules").map(Json::to_json)
        };
        assert_eq!(named(&[]).as_deref(), Some("null"));
        assert_eq!(
            named(&["--no-m46-rules", "--sparse-bilinear-parallel"]).as_deref(),
            Some("\"no-m46-rules sparse-bilinear-parallel\"")
        );
    }

    /// M35's characteristic ladder: GF(2) and GF(32003) records solve, not refuse.
    #[test]
    fn small_characteristics_are_instantiated() {
        for p in ["2", "32003"] {
            let out = solve(&record_at(p), &args(&[]).unwrap()).unwrap();
            assert_eq!(
                field_of(&out, "status").unwrap().to_json(),
                "\"complete\"",
                "p = {p}"
            );
        }
    }

    /// #1123, #1843: `--lane16`, `--no-lane16` and `--lane-min-entries` reach F4's options, which
    /// Adaptive passes on, and the forced signature engine's; without a flag the lane is the
    /// library's default, and none changes the basis.
    #[test]
    fn small_prime_lane_and_threshold_are_set_and_keep_the_basis() {
        let a = args(&[
            "--engine",
            "adaptive",
            "--lane16",
            "--lane-min-entries",
            "40",
        ])
        .unwrap();
        assert!(options(&a).lanes.small_prime_lane);
        assert_eq!(options(&a).lanes.min_entries, 40);
        assert!(options(&args(&[]).unwrap()).lanes.small_prime_lane);
        assert!(
            !options(&args(&["--no-lane16"]).unwrap())
                .lanes
                .small_prime_lane
        );
        assert!(args(&["--lane-min-entries", "many"]).is_err());
        #[cfg(feature = "research-sigf4")]
        {
            let s = sig_options(&a, Duration::from_secs(9));
            assert!(s.small_prime_lane);
            assert_eq!(s.lane_min_entries, 40);
        }
        let record = find_record(CATALOG, "x@p31").unwrap();
        let digest = |extra: &[&str]| {
            let out = solve(&record, &args(extra).unwrap()).unwrap();
            field_of(&out, "basis_sha256").unwrap().to_json()
        };
        assert_eq!(
            digest(&["--engine", "adaptive", "--lane16"]),
            digest(&["--engine", "adaptive", "--no-lane16"])
        );
    }

    /// #1806, #1874: `--pairs-team` and `--no-pairs-team` reach both arms' options, and neither
    /// keeps the library default.
    #[test]
    fn pairs_team_reaches_both_arms() {
        let default = args(&["--engine", "adaptive"]).unwrap();
        let on = args(&["--engine", "adaptive", "--pairs-team"]).unwrap();
        let off = args(&["--engine", "adaptive", "--no-pairs-team"]).unwrap();
        assert_eq!(
            options(&default).signature.pairs_team,
            F4Options::conventional().signature.pairs_team
        );
        assert!(options(&on).signature.pairs_team);
        assert!(!options(&off).signature.pairs_team);
        #[cfg(feature = "research-sigf4")]
        {
            assert!(!sig_options(&off, Duration::from_secs(9)).pairs_team);
            assert!(sig_options(&on, Duration::from_secs(9)).pairs_team);
        }
    }

    /// #1655: `--interreduction-team` and `--no-interreduction-team` parse to the switch, reach
    /// the adaptive route and the `sig` arm, and default to the library's (on).
    #[test]
    fn interreduction_team_reaches_both_arms() {
        let default = args(&["--engine", "adaptive"]).unwrap();
        let off = args(&["--engine", "adaptive", "--no-interreduction-team"]).unwrap();
        let on = args(&["--engine", "adaptive", "--interreduction-team"]).unwrap();
        assert!(options(&default).signature.interreduction_team);
        assert!(!options(&off).signature.interreduction_team);
        assert!(options(&on).signature.interreduction_team);
        #[cfg(feature = "research-sigf4")]
        {
            assert!(sig_options(&default, Duration::from_secs(9)).interreduction_team);
            assert!(!sig_options(&off, Duration::from_secs(9)).interreduction_team);
        }
    }

    /// #1840: `--interreduction-lane` reaches the adaptive route as well as the `sig` arm, is off
    /// without it, and keeps the basis at GF(31).
    #[test]
    fn interreduction_lane_reaches_both_arms_and_keeps_the_basis() {
        let default = args(&["--engine", "adaptive"]).unwrap();
        let on = args(&["--engine", "adaptive", "--interreduction-lane"]).unwrap();
        let gated = args(&[
            "--interreduction-lane",
            "--interreduction-min-column-entries",
            "512",
        ])
        .unwrap();
        assert_eq!(
            options(&default)
                .signature
                .interreduction_lane_min_column_entries,
            0
        );
        assert_eq!(
            options(&gated)
                .signature
                .interreduction_lane_min_column_entries,
            512
        );
        #[cfg(feature = "research-sigf4")]
        assert_eq!(
            sig_options(&gated, Duration::from_secs(9)).interreduction_lane_min_column_entries,
            512
        );
        assert!(!options(&default).signature.interreduction_lane);
        assert!(options(&on).signature.interreduction_lane);
        #[cfg(feature = "research-sigf4")]
        {
            assert!(!sig_options(&default, Duration::from_secs(9)).interreduction_lane);
            assert!(sig_options(&on, Duration::from_secs(9)).interreduction_lane);
        }
        let record = find_record(CATALOG, "x@p31").unwrap();
        let digest = |extra: &[&str]| {
            let out = solve(&record, &args(extra).unwrap()).unwrap();
            field_of(&out, "basis_sha256").unwrap().to_json()
        };
        assert_eq!(
            digest(&["--engine", "adaptive", "--interreduction-lane"]),
            digest(&["--engine", "adaptive"])
        );
    }

    /// #1607, #1610: `--band`, `--no-band` and `--band-min-sparse` parse to the switch, reach the
    /// adaptive route and the `sig` arm, default to the library's (on), and keep the digest.
    #[test]
    fn band_reaches_both_arms_and_keeps_the_digest() {
        let default = args(&["--engine", "adaptive"]).unwrap();
        let off = args(&["--engine", "adaptive", "--no-band"]).unwrap();
        let on = args(&["--engine", "adaptive", "--band", "--band-min-sparse", "0"]).unwrap();
        assert_eq!(
            (default.band, off.band, on.band),
            (None, Some(false), Some(true))
        );
        assert_eq!((off.band_min_sparse, on.band_min_sparse), (None, Some(0)));
        assert!(options(&default).signature.band);
        assert!(!options(&off).signature.band);
        assert!(options(&on).signature.band);
        assert!(args(&["--band-min-sparse", "half"]).is_err());
        #[cfg(feature = "research-sigf4")]
        {
            let s = sig_options(&on, Duration::from_secs(9));
            assert!(s.band && s.band_min_sparse_percent == 0);
            let s = sig_options(&off, Duration::from_secs(9));
            assert!(!s.band && s.band_min_sparse_percent == 0);
            let s = sig_options(&default, Duration::from_secs(9));
            assert!(s.band && s.band_min_sparse_percent == 0);
        }
        let record = find_record(CATALOG, "x@p31").unwrap();
        let digest = |extra: &[&str]| {
            let out = solve(&record, &args(extra).unwrap()).unwrap();
            field_of(&out, "basis_sha256").unwrap().to_json()
        };
        // #1639: the adaptive arm says how many rows the band swept, as `sig` does.
        let out = solve(&record, &args(&["--engine", "adaptive"]).unwrap()).unwrap();
        assert_eq!(field_of(&out, "band_rows").unwrap().to_json(), "0");
        let default = digest(&["--engine", "adaptive"]);
        assert_eq!(digest(&["--engine", "adaptive", "--band"]), default);
        assert_eq!(digest(&["--engine", "adaptive", "--no-band"]), default);
    }

    /// #2250: `--band-width` takes 4 or 8, reaches the adaptive route, defaults to the library's
    /// (4), and an eight-row band keeps the digest at 4 workers with the ranked cascade on.
    #[test]
    fn band_width_reaches_the_adaptive_route_and_keeps_the_digest() {
        let default = args(&["--engine", "adaptive"]).unwrap();
        let eight = args(&["--engine", "adaptive", "--band-width", "8"]).unwrap();
        assert_eq!((default.band_width, eight.band_width), (None, Some(8)));
        assert_eq!(options(&default).signature.band_width, 4);
        assert_eq!(options(&eight).signature.band_width, 8);
        assert!(args(&["--band-width", "6"]).is_err());
        #[cfg(feature = "research-sigf4")]
        assert_eq!(sig_options(&eight, Duration::from_secs(9)).band_width, 8);
        let record = find_record(CATALOG, "x@p31").unwrap();
        let digest = |extra: &[&str]| {
            let base = ["--engine", "adaptive", "--workers", "4", "--ranked-cascade"];
            let all: Vec<&str> = base.iter().chain(extra).copied().collect();
            let out = solve(&record, &args(&all).unwrap()).unwrap();
            field_of(&out, "basis_sha256").unwrap().to_json()
        };
        assert_eq!(digest(&["--band-width", "8"]), digest(&[]));
    }

    /// #1649: `--keep-cascade` and `--no-keep-cascade` parse to the switch, reach the adaptive
    /// route and the `sig` arm, default to the library's (on), and keep the digest at 4 workers.
    #[test]
    fn keep_cascade_reaches_both_arms_and_keeps_the_digest() {
        let default = args(&["--engine", "adaptive"]).unwrap();
        let off = args(&["--engine", "adaptive", "--no-keep-cascade"]).unwrap();
        let on = args(&["--engine", "adaptive", "--keep-cascade"]).unwrap();
        assert_eq!(
            (default.keep_cascade, off.keep_cascade, on.keep_cascade),
            (None, Some(false), Some(true))
        );
        assert!(options(&default).signature.keep_cascade);
        assert!(!options(&off).signature.keep_cascade);
        assert!(options(&on).signature.keep_cascade);
        #[cfg(feature = "research-sigf4")]
        {
            assert!(sig_options(&on, Duration::from_secs(9)).keep_cascade);
            assert!(!sig_options(&off, Duration::from_secs(9)).keep_cascade);
            assert!(sig_options(&default, Duration::from_secs(9)).keep_cascade);
        }
        let record = find_record(CATALOG, "x@p31").unwrap();
        let digest = |extra: &[&str]| {
            let out = solve(&record, &args(extra).unwrap()).unwrap();
            field_of(&out, "basis_sha256").unwrap().to_json()
        };
        let team = ["--engine", "adaptive", "--workers", "4"];
        let default = digest(&team);
        assert_eq!(digest(&[&team[..], &["--keep-cascade"]].concat()), default);
        assert_eq!(
            digest(&[&team[..], &["--keep-cascade", "--band-cascade"]].concat()),
            default
        );
        assert_eq!(
            digest(&[&team[..], &["--no-keep-cascade"]].concat()),
            default
        );
    }

    /// #1918: `--keep-unreached` and `--no-keep-unreached` parse to the switch, reach the
    /// adaptive route, default to the library's (off), and keep the digest at 4 workers.
    #[test]
    fn keep_unreached_reaches_the_adaptive_route_and_keeps_the_digest() {
        let default = args(&["--engine", "adaptive"]).unwrap();
        let off = args(&["--engine", "adaptive", "--no-keep-unreached"]).unwrap();
        let on = args(&["--engine", "adaptive", "--keep-unreached"]).unwrap();
        assert_eq!(
            (
                default.keep_unreached,
                off.keep_unreached,
                on.keep_unreached
            ),
            (None, Some(false), Some(true))
        );
        assert_eq!(
            options(&default).signature.keep_unreached,
            F4Options::recommended().signature.keep_unreached
        );
        assert!(!options(&off).signature.keep_unreached);
        assert!(options(&on).signature.keep_unreached);
        let record = find_record(CATALOG, "x@p31").unwrap();
        let digest = |extra: &[&str]| {
            let out = solve(&record, &args(extra).unwrap()).unwrap();
            field_of(&out, "basis_sha256").unwrap().to_json()
        };
        let team = ["--engine", "adaptive", "--workers", "4"];
        let default = digest(&team);
        assert_eq!(
            digest(&[&team[..], &["--keep-unreached"]].concat()),
            default
        );
        assert_eq!(
            digest(&[&team[..], &["--no-keep-unreached"]].concat()),
            default
        );
    }

    /// #1641: `--band-cascade` and `--no-band-cascade` parse to the switch, reach the adaptive
    /// route and the `sig` arm, default to the library's (on), and keep the digest at 4 workers.
    #[test]
    fn band_cascade_reaches_both_arms_and_keeps_the_digest() {
        let default = args(&["--engine", "adaptive"]).unwrap();
        let off = args(&["--engine", "adaptive", "--no-band-cascade"]).unwrap();
        let on = args(&["--engine", "adaptive", "--band-cascade"]).unwrap();
        assert_eq!(
            (default.band_cascade, off.band_cascade, on.band_cascade),
            (None, Some(false), Some(true))
        );
        assert!(options(&default).signature.band_cascade);
        assert!(!options(&off).signature.band_cascade);
        assert!(options(&on).signature.band_cascade);
        #[cfg(feature = "research-sigf4")]
        {
            assert!(sig_options(&on, Duration::from_secs(9)).band_cascade);
            assert!(!sig_options(&off, Duration::from_secs(9)).band_cascade);
            assert!(sig_options(&default, Duration::from_secs(9)).band_cascade);
        }
        let record = find_record(CATALOG, "x@p31").unwrap();
        let digest = |extra: &[&str]| {
            let out = solve(&record, &args(extra).unwrap()).unwrap();
            field_of(&out, "basis_sha256").unwrap().to_json()
        };
        let team = ["--engine", "adaptive", "--workers", "4"];
        let default = digest(&team);
        assert_eq!(digest(&[&team[..], &["--band-cascade"]].concat()), default);
        assert_eq!(
            digest(&[&team[..], &["--no-band-cascade"]].concat()),
            default
        );
    }

    /// #1652: `--parallel-symbolic` and `--no-parallel-symbolic` parse to the switch, reach the
    /// adaptive route and the `sig` arm, default to the library's (on), and keep the digest at
    /// one and at four workers.
    #[test]
    fn parallel_symbolic_reaches_both_arms_and_keeps_the_digest() {
        let default = args(&["--engine", "adaptive"]).unwrap();
        let off = args(&["--engine", "adaptive", "--no-parallel-symbolic"]).unwrap();
        let on = args(&["--engine", "adaptive", "--parallel-symbolic"]).unwrap();
        assert_eq!(
            (
                default.parallel_symbolic,
                off.parallel_symbolic,
                on.parallel_symbolic
            ),
            (None, Some(false), Some(true))
        );
        assert!(options(&default).signature.parallel_symbolic);
        assert!(!options(&off).signature.parallel_symbolic);
        assert!(options(&on).signature.parallel_symbolic);
        #[cfg(feature = "research-sigf4")]
        {
            assert!(sig_options(&default, Duration::from_secs(9)).parallel_symbolic);
            assert!(sig_options(&on, Duration::from_secs(9)).parallel_symbolic);
            assert!(!sig_options(&off, Duration::from_secs(9)).parallel_symbolic);
        }
        let record = find_record(CATALOG, "x@p31").unwrap();
        let digest = |extra: &[&str]| {
            let out = solve(&record, &args(extra).unwrap()).unwrap();
            field_of(&out, "basis_sha256").unwrap().to_json()
        };
        let default = digest(&["--engine", "adaptive", "--no-parallel-symbolic"]);
        for workers in ["1", "4"] {
            let team = ["--engine", "adaptive", "--workers", workers];
            assert_eq!(digest(&team), default, "{workers} workers");
            let on = [&team[..], &["--parallel-symbolic"]].concat();
            assert_eq!(digest(&on), default, "{workers} workers");
        }
    }

    /// #1805: the row-sized rule flags parse to their switches, are off without them, and
    /// keep the digest at one and at four workers.
    #[test]
    fn the_row_sized_rule_flags_reach_the_dispatcher_and_keep_the_digest() {
        let rules = [
            "--narrow-by-terms",
            "--sparse-high-degree",
            "--resident-live-share",
        ];
        // Without a flag the library's defaults stand; `--variable-count-rules` clears them.
        let library = F4Options::default().signature;
        let default = options(&args(&["--engine", "adaptive"]).unwrap()).signature;
        assert_eq!(
            (
                default.narrow_by_terms,
                default.sparse_high_degree,
                default.resident_live_share,
                default.sparse_cubic
            ),
            (
                library.narrow_by_terms,
                library.sparse_high_degree,
                library.resident_live_share,
                library.sparse_cubic
            )
        );
        let cleared =
            options(&args(&["--engine", "adaptive", "--variable-count-rules"]).unwrap()).signature;
        assert!(
            !(cleared.narrow_by_terms
                || cleared.sparse_high_degree
                || cleared.resident_live_share
                || cleared.sparse_cubic)
        );
        let on = options(&args(&[&["--engine", "adaptive"], &rules[..]].concat()).unwrap());
        let on = on.signature;
        assert!(on.narrow_by_terms && on.sparse_high_degree && on.resident_live_share);
        // #1878's rule: on in the library since #1895, and the flag keeps it on.
        assert!(default.sparse_cubic && on.sparse_cubic);
        let cubic = options(&args(&["--engine", "adaptive", "--sparse-cubic"]).unwrap());
        assert!(cubic.signature.sparse_cubic);
        // #1895's switch: on in the library since #1878, and each flag sets it.
        assert!(default.sparse_cubic_linear);
        let unnarrowed =
            options(&args(&["--engine", "adaptive", "--no-sparse-cubic-linear"]).unwrap());
        assert!(!unnarrowed.signature.sparse_cubic_linear && unnarrowed.signature.sparse_cubic);
        // #1850's switch is on in the library since #2277 and `--no-bilinear-conventional`
        // clears it; #1858's is off without its flag.
        assert!(default.bilinear_conventional && !default.sparse_bilinear_conventional);
        let unruled =
            options(&args(&["--engine", "adaptive", "--no-bilinear-conventional"]).unwrap());
        assert!(!unruled.signature.bilinear_conventional);
        let routes = options(
            &args(&[
                "--engine",
                "adaptive",
                "--sparse-cubic-linear",
                "--bilinear-conventional",
                "--sparse-bilinear-conventional",
            ])
            .unwrap(),
        )
        .signature;
        assert!(
            routes.sparse_cubic_linear
                && routes.bilinear_conventional
                && routes.sparse_bilinear_conventional
                && routes.sparse_cubic
        );
        #[cfg(feature = "research-sigf4")]
        {
            let on = args(&["--engine", "sig", "--resident-live-share"]).unwrap();
            assert!(
                sig_options(&on, Duration::from_secs(9))
                    .tuning
                    .resident_live_share
            );
        }
        let record = find_record(CATALOG, "x@p31").unwrap();
        let digest = |extra: &[&str]| {
            let out = solve(&record, &args(extra).unwrap()).unwrap();
            field_of(&out, "basis_sha256").unwrap().to_json()
        };
        let off = digest(&["--engine", "adaptive"]);
        for workers in ["1", "4"] {
            let team = [
                "--engine",
                "adaptive",
                "--workers",
                workers,
                "--memory-ceiling",
                "1G",
            ];
            assert_eq!(digest(&[&team[..], &rules[..]].concat()), off, "{workers}");
        }
    }

    /// #1321: the probabilistic engine returns the exact route's digest, states a bound within the
    /// plan's target, and records its seed; a fixed seed is reported as fixed.
    #[test]
    fn the_probabilistic_engine_states_its_bound_and_keeps_the_basis() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let reply = |extra: &[&str]| solve(&record, &args(extra).unwrap()).unwrap();
        let text = |out: &[(&'static str, Json)], key: &str| {
            field_of(out, key).unwrap().as_str().unwrap().to_string()
        };
        let exact = reply(&["--engine", "f4"]);
        let entropy = reply(&["--engine", "mc"]);
        let fixed = reply(&["--engine", "mc", "--seed", "7"]);
        for out in [&entropy, &fixed] {
            assert_eq!(text(out, "basis_sha256"), text(&exact, "basis_sha256"));
            let bound: f64 = text(out, "failure_bound").parse().unwrap();
            assert!(bound > 0.0 && bound <= 0.5_f64.powi(32));
            assert_eq!(text(out, "route"), "MonteCarlo");
        }
        assert_eq!(text(&entropy, "seed_source"), "Entropy");
        assert_eq!(
            (text(&fixed, "seed"), text(&fixed, "seed_source")),
            ("7".to_string(), "Fixed".to_string())
        );
        assert!(field_of(&exact, "failure_bound").is_none());
        // #1334: the screening counts say whether the route screened at all.
        let screening = field_of(&fixed, "screening").expect("screening");
        for key in [
            "blocks",
            "discarded_blocks",
            "rows_ruled_zero",
            "strongest_test",
            "products",
        ] {
            assert!(screening.get(key).and_then(Json::as_int).is_some(), "{key}");
        }
        assert!(field_of(&exact, "screening").is_none());
        assert!(args(&["--seed", "x"]).is_err());
    }

    /// #1184: the signature Monte Carlo engine returns the exact route's digest, states its bound
    /// and seed, and reports what the sketch did under its flags. #1496: above one worker it is
    /// refused.
    #[cfg(feature = "research-sigf4")]
    #[test]
    fn the_signature_monte_carlo_engine_states_its_bound_and_keeps_the_basis() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let reply = |extra: &[&str]| solve(&record, &args(extra).unwrap()).unwrap();
        let text = |out: &[(&'static str, Json)], key: &str| {
            field_of(out, key).unwrap().as_str().unwrap().to_string()
        };
        let exact = reply(&["--engine", "sig"]);
        let flags = ["--sketches", "3", "--sketch-min-reuse", "0"];
        let fixed = reply(&[&["--engine", "sig-mc", "--seed", "7"], &flags[..]].concat());
        let team = reply(&["--engine", "sig-mc"]);
        let refused = reply(&["--engine", "sig-mc", "--workers", "4"]);
        assert_eq!(text(&refused, "status"), "refused");
        assert!(text(&refused, "error").contains("one worker"));
        for out in [&fixed, &team] {
            assert_eq!(text(out, "basis_sha256"), text(&exact, "basis_sha256"));
            let bound: f64 = text(out, "failure_bound").parse().unwrap();
            assert!(bound > 0.0 && bound <= 0.5_f64.powi(40));
            assert_eq!(text(out, "route"), "SignatureMonteCarlo");
            let sketch = field_of(out, "sketch").expect("sketch");
            for key in [
                "batches",
                "tests",
                "rows_ruled_zero",
                "failures",
                "products",
            ] {
                assert!(sketch.get(key).and_then(Json::as_int).is_some(), "{key}");
            }
        }
        assert_eq!(
            (text(&fixed, "seed"), text(&fixed, "seed_source")),
            ("7".to_string(), "Fixed".to_string())
        );
        assert_eq!(text(&team, "seed_source"), "Entropy");
        let tests = |out: &[(&'static str, Json)]| {
            field_of(out, "sketch")
                .unwrap()
                .get("tests")
                .and_then(Json::as_int)
        };
        assert!(tests(&fixed) > Some(0), "an ungated sketch tests rows");
        assert!(field_of(&exact, "sketch").is_none());
        assert!(args(&["--sketches", "x"]).is_err());
    }

    /// #1324: the handover engine returns the exact route's digest under a stated bound, at a
    /// fixed boundary and at the lead-fall boundary, and reports the prefix it handed over.
    #[cfg(feature = "research-sigf4")]
    #[test]
    fn the_handover_engine_keeps_the_basis_and_reports_its_prefix() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let reply = |extra: &[&str]| solve(&record, &args(extra).unwrap()).unwrap();
        let text = |out: &[(&'static str, Json)], key: &str| {
            field_of(out, key).unwrap().as_str().unwrap().to_string()
        };
        let exact = reply(&["--engine", "f4"]);
        for extra in [&["--carry", "continue@2"][..], &[]] {
            let out = reply(&[&["--engine", "handover", "--seed", "3"], extra].concat());
            assert_eq!(text(&out, "basis_sha256"), text(&exact, "basis_sha256"));
            let bound: f64 = text(&out, "failure_bound").parse().unwrap();
            assert!(bound <= 0.5_f64.powi(32));
            assert_eq!(text(&out, "route"), "Handover");
            assert!(field_of(&out, "handover").is_some());
        }
    }

    /// #1294: the reply carries the peak read when the call returns, before the digest is built,
    /// on every platform that reports one, and `null` (not an absent field) elsewhere.
    #[test]
    fn the_peak_at_the_end_of_the_call_is_reported() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let out = solve(&record, &args(&[]).unwrap()).unwrap();
        let peak = field_of(&out, "call_peak_rss_bytes").expect("the field is always present");
        assert_eq!(
            matches!(peak, Json::Null),
            peak_resident_bytes().is_none(),
            "{}",
            peak.to_json()
        );
    }

    /// #1080: `--hilbert` sets the selection on every conventional arm, refuses an unknown mode, and
    /// an active mode reports the count route's outcome without `--stages`.
    #[test]
    fn hilbert_selection_is_selectable_and_reported() {
        assert_eq!(
            options(&args(&[]).unwrap()).pairs.hilbert,
            HilbertSelection::Off
        );
        for engine in ["f4", "adaptive"] {
            let a = args(&["--engine", engine, "--hilbert", "certified-zeros+2"]).unwrap();
            assert_eq!(
                options(&a).pairs.hilbert,
                HilbertSelection::CertifiedZeros { slack: 2 }
            );
        }
        assert!(args(&["--hilbert", "certified-zeros+x"]).is_err());
        assert!(args(&["--hilbert", "sometimes"]).is_err());
        let record = find_record(CATALOG, "x@p31").unwrap();
        let plain = solve(&record, &args(&[]).unwrap()).unwrap();
        assert!(field_of(&plain, "hilbert").is_none());
        let counted = solve(&record, &args(&["--hilbert", "certified-zeros+0"]).unwrap()).unwrap();
        let hilbert = field_of(&counted, "hilbert").expect("hilbert").to_json();
        assert!(hilbert.contains("\"count_route\""), "{hilbert}");
        assert!(hilbert.contains("\"pairs_certified_zero\""), "{hilbert}");
    }

    /// #1076: `--carry` parses both modes and both boundaries, refuses a malformed spec, and
    /// reaches `SigF4Options`.
    #[cfg(feature = "research-sigf4")]
    #[test]
    fn carry_is_parsed_and_set_on_the_signature_arm() {
        use zeebra::grobner::sigf4::carry::{Boundary, Carry, CarryMode};
        let wall = Duration::from_secs(9);
        let a = args(&["--engine", "sig", "--carry", "continue@4"]).unwrap();
        assert_eq!(
            sig_options(&a, wall).research.carry,
            Some(Carry {
                boundary: Boundary::Degree(4),
                mode: CarryMode::Continue
            })
        );
        let a = args(&["--engine", "sig", "--carry", "continue@fall"]).unwrap();
        assert_eq!(
            sig_options(&a, wall).research.carry.unwrap().boundary,
            Boundary::LeadFall
        );
        let a = args(&["--engine", "sig", "--carry", "restart@7"]).unwrap();
        assert_eq!(
            sig_options(&a, wall).research.carry.unwrap().mode,
            CarryMode::Restart
        );
        assert_eq!(
            sig_options(&args(&["--engine", "sig"]).unwrap(), wall)
                .research
                .carry,
            None
        );
        for bad in ["continue", "carry@3", "restart@x"] {
            assert!(args(&["--carry", bad]).is_err(), "{bad}");
        }
    }

    /// #1076: `--research-envelope` lifts only the signature engine's size limits; without it the
    /// `sig` arm keeps the shipping limits.
    #[cfg(feature = "research-sigf4")]
    #[test]
    fn research_envelope_lifts_only_the_signature_limits() {
        let wall = Duration::from_secs(9);
        let shipping = sig_options(&args(&["--engine", "sig"]).unwrap(), wall);
        let default = zeebra::grobner::sigf4::SigF4Options::default();
        assert_eq!(shipping.max_matrix_rows, default.max_matrix_rows);
        assert_eq!(shipping.max_live_bytes, default.max_live_bytes);
        let a = args(&["--engine", "sig", "--research-envelope"]).unwrap();
        let lifted = sig_options(&a, wall);
        assert_eq!(lifted.max_matrix_rows, RESEARCH_MATRIX_SIDE);
        assert_eq!(lifted.max_matrix_columns, RESEARCH_MATRIX_SIDE);
        assert_eq!(lifted.max_live_bytes, Some(RESEARCH_LIVE_BYTES));
        assert_eq!(lifted.max_wall_time, Some(wall));
        assert_eq!(
            options(&a).limits.max_live_bytes,
            zeebra::grobner::F4Options::conventional()
                .limits
                .max_live_bytes
        );
    }

    /// #1442: explicit limits reach the forced signature arm, with and without the envelope, whose
    /// figures stand only where no flag replaces them.
    #[cfg(feature = "research-sigf4")]
    #[test]
    fn explicit_limits_reach_the_signature_arm() {
        let wall = Duration::from_secs(9);
        let limits = |flags: &[&str]| {
            let o = sig_options(
                &args(&[&["--engine", "sig"], flags].concat()).unwrap(),
                wall,
            );
            (o.max_matrix_rows, o.max_matrix_columns, o.max_live_bytes)
        };
        let default = zeebra::grobner::sigf4::SigF4Options::default();
        let side = ["--matrix-side", "50000000"];
        let live = ["--live-budget-mb", "200000"];
        assert_eq!(
            limits(&side),
            (50_000_000, 50_000_000, default.max_live_bytes)
        );
        let both = [&side[..], &live[..]].concat();
        let expected = (50_000_000, 50_000_000, Some(200_000_000_000));
        assert_eq!(limits(&both), expected);
        assert_eq!(
            limits(&[&["--research-envelope"], &both[..]].concat()),
            expected
        );
    }

    /// #1186: `--live-budget-mb` sets the byte budget on every arm and lifts F4's entry cap, so the
    /// bytes bind at every field width, `--matrix-side` sets F4's row and column limits, and without
    /// either flag every limit keeps the library default.
    #[test]
    fn limit_flags_set_the_live_budget_and_the_matrix_side() {
        let default = F4Options::conventional();
        let shipping = options(&args(&["--engine", "adaptive"]).unwrap());
        assert_eq!(
            shipping.limits.max_live_bytes,
            default.limits.max_live_bytes
        );
        assert_eq!(
            shipping.limits.max_live_nonzeros,
            default.limits.max_live_nonzeros
        );
        let a = args(&["--engine", "adaptive", "--live-budget-mb", "3000"]).unwrap();
        let lifted = options(&a);
        assert_eq!(lifted.limits.max_live_bytes, 3_000_000_000);
        assert_eq!(
            lifted.live_entry_allowance::<Zp18446744073709551557>(),
            3_000_000_000 / 16
        );
        assert_eq!(lifted.live_entry_allowance::<Bn254Fr>(), 3_000_000_000 / 40);
        #[cfg(feature = "research-sigf4")]
        assert_eq!(
            sig_options(&a, Duration::from_secs(9)).max_live_bytes,
            Some(3_000_000_000)
        );
        assert!(args(&["--live-budget-mb", "x"]).is_err());
        assert_eq!(
            shipping.limits.max_matrix_rows,
            default.limits.max_matrix_rows
        );
        let side = options(&args(&["--matrix-side", "700000"]).unwrap());
        assert_eq!(
            (side.limits.max_matrix_rows, side.limits.max_matrix_columns),
            (700_000, 700_000)
        );
        assert_eq!(side.limits.max_live_bytes, default.limits.max_live_bytes);
    }

    /// #1730: `--memory-ceiling` derives every arm's limits from one size, a more specific flag
    /// replaces its own figure, and a malformed size is refused.
    #[test]
    fn memory_ceiling_derives_the_limits_of_every_arm() {
        let policy = zeebra::grobner::ResourcePolicy::from_memory_ceiling(32 << 30);
        let a = args(&["--engine", "adaptive", "--memory-ceiling", "32G"]).unwrap();
        let derived = options(&a);
        assert_eq!(derived.limits.memory_ceiling, Some(32 << 30));
        assert_eq!(derived.limits.max_live_bytes, policy.live_bytes());
        assert_eq!(derived.limits.max_live_nonzeros, policy.live_entries());
        assert_eq!(derived.limits.max_matrix_rows, policy.matrix_rows());
        assert_eq!(derived.limits.max_matrix_columns, policy.matrix_columns());
        assert_eq!(
            fglm_options(&a),
            FglmOptions::default().with_memory_ceiling(32 << 30)
        );
        #[cfg(feature = "research-sigf4")]
        {
            let sig = sig_options(&a, Duration::from_secs(9));
            assert_eq!(sig.memory_ceiling, Some(32 << 30));
            assert_eq!(sig.max_matrix_rows, policy.signature_matrix_rows());
            assert_eq!(sig.max_live_bytes, Some(policy.live_bytes()));
        }
        let a = args(&["--memory-ceiling", "32G", "--matrix-side", "700000"]).unwrap();
        let side = options(&a);
        assert_eq!(side.limits.max_matrix_rows, 700_000);
        assert_eq!(side.limits.max_live_bytes, policy.live_bytes());
        assert_eq!(options(&args(&[]).unwrap()).limits.memory_ceiling, None);
        assert!(args(&["--memory-ceiling", "32GB"]).is_err());
    }

    /// #1442, #1452: the conversion flags set FGLM's limits for `--task lex` and `point`, lifting the
    /// entry caps so the bytes bind; without them each limit keeps the library default.
    #[test]
    fn conversion_flags_set_the_fglm_limits() {
        assert_eq!(fglm_options(&args(&[]).unwrap()), FglmOptions::default());
        let a = args(&[
            "--conversion-dimension",
            "40000",
            "--conversion-mb",
            "64000",
        ])
        .unwrap();
        let set = fglm_options(&a);
        assert_eq!(set.max_quotient_dimension, 40_000);
        assert_eq!(set.max_operator_bytes, 64_000_000_000);
        assert_eq!(set.max_span_bytes, 64_000_000_000);
        assert_eq!(set.max_operator_entries, usize::MAX);
        assert_eq!(set.max_span_entries, usize::MAX);
        // The border batch's closure is bounded by the same bytes, at 16 bytes an entry, and
        // not by the default's entry, row and column counts (Katsura-13 stops on those).
        assert_eq!(set.border_batch.max_nonzeros, 4_000_000_000);
        assert_eq!(set.border_batch.max_reducer_rows, usize::MAX);
        assert_eq!(set.border_batch.max_columns, usize::MAX);
        assert_eq!(
            set.border_batch.size,
            FglmOptions::default().border_batch.size
        );
        assert!(args(&["--conversion-mb", "x"]).is_err());
        // #1778: `--border-ceiling` is opt-in and replaces the border batch's limits with the
        // derived ones; the stated ceiling alone leaves them as they are.
        let policy = zeebra::grobner::ResourcePolicy::from_memory_ceiling(64 << 30);
        let bounded = fglm_options(&args(&["--border-ceiling", "64G"]).unwrap());
        assert_eq!(
            bounded.border_batch,
            policy.border_batch(FglmOptions::default().border_batch)
        );
        let kept = fglm_options(&args(&["--memory-ceiling", "64G"]).unwrap());
        assert_eq!(kept.border_batch, FglmOptions::default().border_batch);
        assert!(args(&["--border-ceiling", "64GB"]).is_err());
        // A limit that binds is a typed stop, and a raised one leaves the basis alone.
        let record = record_at("2147483647");
        let run = |flags: &[&str]| {
            let out = solve(
                &record,
                &args(&[&["--task", "lex"], flags].concat()).unwrap(),
            )
            .unwrap();
            let get = |k| field_of(&out, k).unwrap().to_json();
            (get("status"), get("error"), get("basis_sha256"))
        };
        let stopped = run(&["--conversion-mb", "0"]);
        assert_eq!(stopped.0, "\"stopped\"");
        assert!(stopped.1.contains("Exceeded"), "{}", stopped.1);
        let plain = run(&[]);
        assert_eq!(plain.0, "\"complete\"");
        assert_eq!(
            run(&[
                "--conversion-dimension",
                "40000",
                "--conversion-mb",
                "64000"
            ]),
            plain
        );
    }

    /// #1759: a stop's `stop_class` tells a derived limit's refusal from the resident size
    /// running out, and a completion has none.
    #[test]
    fn a_limit_refusal_is_reported_apart_from_resident_exhaustion() {
        let record = record_at("2147483647");
        let run = |flags: &[&str]| {
            let out = solve(&record, &args(flags).unwrap()).unwrap();
            let get = |k| field_of(&out, k).unwrap().to_json();
            (get("status"), get("error"), get("stop_class"))
        };
        let refused = run(&["--task", "lex", "--conversion-mb", "0"]);
        assert_eq!(refused.0, "\"stopped\"");
        assert!(refused.1.contains("Exceeded"), "{}", refused.1);
        assert_eq!(refused.2, "\"internal-limit-refusal\"");
        // Any process is past three quarters of a 1 MiB ceiling before its first batch.
        let exhausted = run(&["--memory-ceiling", "1M"]);
        assert_eq!(exhausted.0, "\"stopped\"");
        assert!(
            exhausted.1.contains("MemoryCeilingExceeded"),
            "{}",
            exhausted.1
        );
        assert_eq!(exhausted.2, "\"memory-stop\"");
        assert_eq!(run(&[]).2, "null");
        assert_eq!(
            stop_class("Fglm(SpanBytesExceeded { bytes: 9, limit: 8 })"),
            Some("internal-limit-refusal")
        );
        assert_eq!(
            stop_class("Budget(TimeBudgetExceeded { degree: 3 })"),
            Some("timeout")
        );
        assert_eq!(stop_class("CertificationFailed"), None);
    }

    /// #1233: `--conversion` and `--dense-operator-rule` set the conversion strategy and the
    /// dense-operator rule, and without them the library default stands.
    #[test]
    fn conversion_route_flags_set_the_strategy_and_the_rule() {
        for (flag, strategy) in [
            ("classical", ConversionStrategy::Classical),
            ("adaptive", ConversionStrategy::Adaptive),
            ("wiedemann", ConversionStrategy::Wiedemann),
        ] {
            let set = fglm_options(&args(&["--task", "lex", "--conversion", flag]).unwrap());
            assert_eq!(set.conversion_strategy, strategy);
            // The library default since #1835.
            assert_eq!(set.dense_operator_rule, DenseOperatorRule::OperationCount);
        }
        let set = fglm_options(&args(&["--dense-operator-rule", "quarter"]).unwrap());
        assert_eq!(set.dense_operator_rule, DenseOperatorRule::QuarterDense);
        assert_eq!(
            set.with_dense_operator_rule(DenseOperatorRule::OperationCount),
            FglmOptions::default()
        );
        let operations = fglm_options(&args(&["--dense-operator-rule", "operations"]).unwrap());
        assert_eq!(operations, FglmOptions::default());
        assert!(args(&["--conversion", "fast"]).is_err());
        assert!(args(&["--dense-operator-rule", "half"]).is_err());
    }

    /// #1200: BabyBear and KoalaBear records solve, not refuse.
    #[test]
    fn thirty_one_bit_ao_primes_are_instantiated() {
        for p in ["2013265921", "2130706433"] {
            let out = solve(&record_at(p), &args(&[]).unwrap()).unwrap();
            assert_eq!(
                field_of(&out, "status").unwrap().to_json(),
                "\"complete\"",
                "p = {p}"
            );
        }
    }

    /// #1442: a 26-variable record over GF(31), dense planted MQ's n = 26 rung, solves, not
    /// refuses.
    #[test]
    fn twenty_six_variables_over_gf31_are_instantiated() {
        let variables: Vec<String> = (1..=26).map(|i| format!("x{i}")).collect();
        let equations = (0..26)
            .map(|i| {
                let mut exponents = vec![0; 26];
                exponents[i] = 1;
                vec![("1".to_string(), sparse_exponents(&exponents))]
            })
            .collect();
        let record = Record {
            id: "unit-26@p31".into(),
            digest: String::new(),
            characteristic: "31".into(),
            variables,
            equations,
        };
        let out = solve(&record, &args(&[]).unwrap()).unwrap();
        assert_eq!(field_of(&out, "status").unwrap().to_json(), "\"complete\"");
    }

    /// #1080: the wide-corpus dense MQ primes, Goldilocks and 2^64 - 353, solve, not refuse.
    #[test]
    fn wide_corpus_primes_are_instantiated() {
        for p in ["18446744069414584321", "18446744073709551263"] {
            let out = solve(&record_at(p), &args(&[]).unwrap()).unwrap();
            assert_eq!(
                field_of(&out, "status").unwrap().to_json(),
                "\"complete\"",
                "p = {p}"
            );
        }
    }

    /// #1185: `--reference-pairs` keeps the `sig` arm's basis and every per-criterion rejection count.
    #[cfg(feature = "research-sigf4")]
    #[test]
    fn reference_pairs_keep_the_basis_and_the_rejection_counts() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let run = |extra: &[&str]| {
            let mut argv = vec!["--engine", "sig", "--stages"];
            argv.extend_from_slice(extra);
            let a = args(&argv).unwrap();
            assert_eq!(a.reference_pairs, !extra.is_empty());
            let out = solve(&record, &a).unwrap();
            let counters = field_of(&out, "counters").expect("counters");
            let rejected: Vec<String> = [
                "pairs_singular",
                "rejected_product",
                "rejected_koszul",
                "rejected_zero_row",
                "rejected_rewrite",
                "rejected_duplicate",
            ]
            .iter()
            .map(|k| counters.get(k).expect(k).to_json())
            .collect();
            (field_of(&out, "basis_sha256").unwrap().to_json(), rejected)
        };
        assert_eq!(run(&["--reference-pairs"]), run(&[]));
    }

    /// #1123: GF(31) and GF(7681) records are instantiated, and Adaptive with `--lane16` returns
    /// the same basis there as without it.
    #[test]
    fn small_lane_primes_are_instantiated_and_the_lane_keeps_the_basis() {
        for p in ["31", "7681"] {
            let record = record_at(p);
            let digest = |extra: &[&str]| {
                let out = solve(&record, &args(extra).unwrap()).unwrap();
                assert_eq!(
                    field_of(&out, "status").unwrap().to_json(),
                    "\"complete\"",
                    "p = {p}"
                );
                field_of(&out, "basis_sha256").unwrap().to_json()
            };
            assert_eq!(
                digest(&["--engine", "adaptive", "--lane16"]),
                digest(&["--engine", "adaptive"]),
                "p = {p}"
            );
        }
    }

    #[test]
    fn live_counters_keep_reservation_and_byte_estimate_separate() {
        let mut stats = F4Statistics {
            max_live_nonzeros: 588,
            bytes_per_entry: 16,
            max_estimated_bytes: 12000,
            ..F4Statistics::default()
        };
        stats.candidate_reduction.reserved_entries = 612;
        let counters = f4_counters(&stats);
        let count = |key| counters.get(key).unwrap().as_int().unwrap();
        assert_eq!(count("max_live_nonzeros"), 588);
        assert_eq!(count("bytes_per_entry"), 16);
        assert_eq!(count("candidate_reserved_entries"), 612);
        assert_eq!(count("max_estimated_bytes"), 12000);
    }

    /// `--stages` attaches the F4 stage clocks and always-on counters; without it neither appears.
    #[test]
    fn stages_are_reported_only_when_requested() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let plain = solve(&record, &args(&[]).unwrap()).unwrap();
        assert!(field_of(&plain, "stages").is_none());
        assert!(field_of(&plain, "counters").is_none());
        let staged = solve(&record, &args(&["--stages"]).unwrap()).unwrap();
        let stages = field_of(&staged, "stages").expect("stages");
        assert!(stages.get("forward_ns").is_some());
        assert!(stages.get("interreduction_ns").is_some());
        let counters = field_of(&staged, "counters").expect("counters");
        assert!(counters.get("zero_rows").is_some());
    }

    /// #1183, #1273: BabyBear and KoalaBear records solve, and `--lane31`, the default and a forced
    /// lane give every engine the basis digest `--no-lane31` gives at all three 31-bit primes.
    #[test]
    fn lane31_keeps_the_digest_at_31_bit_primes() {
        assert_eq!(args(&[]).unwrap().lane31, None);
        assert_eq!(args(&["--no-lane31"]).unwrap().lane31, Some(false));
        assert_eq!(
            args(&["--lane-min-reuse", "0"]).unwrap().lane_min_reuse,
            Some(0)
        );
        let mut engines = vec!["f4"];
        if cfg!(feature = "research-sigf4") {
            engines.push("sig");
        }
        for p in ["2147483647", "2013265921", "2130706433"] {
            for engine in &engines {
                let digest = |extra: &[&str]| {
                    let mut flags = vec!["--engine", engine];
                    flags.extend(extra);
                    let out = solve(&record_at(p), &args(&flags).unwrap()).unwrap();
                    assert_eq!(field_of(&out, "status").unwrap().to_json(), "\"complete\"");
                    field_of(&out, "basis_sha256").unwrap().to_json()
                };
                let off = digest(&["--no-lane31"]);
                assert_eq!(digest(&["--lane31"]), off, "p = {p}, {engine}");
                assert_eq!(digest(&[]), off, "p = {p}, {engine}");
                let forced = digest(&["--lane31", "--lane-min-reuse", "0"]);
                assert_eq!(forced, off, "p = {p}, {engine}");
            }
        }
    }

    /// #1408: `--lane64`, the default and a forced lane give every engine the basis digest
    /// `--no-lane64` gives at Goldilocks and 2^64 - 59.
    #[test]
    fn lane64_keeps_the_digest_at_64_bit_primes() {
        assert_eq!(args(&[]).unwrap().lane64, None);
        assert_eq!(args(&["--lane64"]).unwrap().lane64, Some(true));
        assert_eq!(args(&["--no-lane64"]).unwrap().lane64, Some(false));
        let mut engines = vec!["adaptive"];
        if cfg!(feature = "research-sigf4") {
            engines.push("sig");
        }
        for p in ["18446744069414584321", "18446744073709551557"] {
            for engine in &engines {
                let digest = |extra: &[&str]| {
                    let mut flags = vec!["--engine", engine];
                    flags.extend(extra);
                    let out = solve(&record_at(p), &args(&flags).unwrap()).unwrap();
                    assert_eq!(field_of(&out, "status").unwrap().to_json(), "\"complete\"");
                    field_of(&out, "basis_sha256").unwrap().to_json()
                };
                let off = digest(&["--no-lane64"]);
                assert_eq!(digest(&["--lane64"]), off, "p = {p}, {engine}");
                assert_eq!(digest(&[]), off, "p = {p}, {engine}");
                let forced = digest(&["--lane64", "--lane-min-reuse", "0"]);
                assert_eq!(forced, off, "p = {p}, {engine}");
            }
        }
    }

    /// Every engine on a small record returns the same reduced basis.
    #[test]
    fn engines_agree_on_a_small_record() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let mut engines = vec!["f4", "cap16", "adaptive"];
        if cfg!(feature = "research-sigf4") {
            engines.push("fallback");
        }
        let digests: Vec<String> = engines
            .iter()
            .map(|engine| {
                let a = Args {
                    catalog: String::new(),
                    id: record.id.clone(),
                    engine: engine.to_string(),
                    workers: 1,
                    require_pinned: false,
                    wall: Duration::from_secs(10),
                    wall_grace: Duration::from_secs(10),
                    stages: false,
                    divmask: false,
                    no_support_mask: false,
                    fit_parallel_workers: false,
                    faugere_lachartre: false,
                    sparse_pair_leads: None,
                    ordered_row_insert: None,
                    indexed_term_sort: None,
                    sparse_symbolic: None,
                    support_term_sort: None,
                    heartbeat: None,
                    heartbeat_interval: Duration::from_secs(10),
                    lane31: None,
                    lane64: None,
                    lane_min_reuse: None,
                    no_column_scan: false,
                    no_lead_index: false,
                    interreduction_lane: false,
                    interreduction_min_column_entries: 0,
                    interreduction_team: None,
                    pairs_team: None,
                    team_idle: false,
                    band: None,
                    band_cascade: None,
                    keep_cascade: None,
                    keep_unreached: None,
                    ranked_cascade: None,
                    ranked_on_bilinear: None,
                    band_width: None,
                    band_min_sparse: None,
                    parallel_symbolic: None,
                    reference_pairs: false,
                    lane16: None,
                    lane_min_entries: 0,
                    lane16_min_reuse: None,
                    hilbert: HilbertSelection::Off,
                    research_envelope: false,
                    live_budget: None,
                    matrix_side: None,
                    memory_ceiling: None,
                    conversion_dimension: None,
                    conversion_bytes: None,
                    parked_products: Some(zeebra::grobner::PARKED_CELLS_PER_WORKER),
                    moment_certificate: true,
                    wiedemann_workers: FglmOptions::default().wiedemann_workers,
                    dependence_workers: None,
                    sized_dependence_team: false,
                    border_ceiling: None,
                    conversion: None,
                    dense_operator_rule: None,
                    carry: None,
                    task: Task::GrevlexBasis,
                    seed: None,
                    sketches: None,
                    sketch_min_reuse: None,
                    sketch_sample: None,
                    column_basis: false,
                    frozen_basis: false,
                    write_basis: None,
                    streamed_digest: false,
                    id_terms: None,
                    shared_coefficients: None,
                    adjacent_flat: false,
                    coprime_stop: None,
                    shared_lane_reducers: None,
                    dense_quadratic_fewest_fl: None,
                    promote_first: None,
                    uncounted_forward: None,
                    f4_lane64: None,
                    wide_lane: None,
                    wide_lane_min_reuse: None,
                    f4_wide_lane: None,
                    point_route: PointRoute::Complete,
                    narrow_by_terms: false,
                    sparse_high_degree: false,
                    resident_live_share: false,
                    sparse_cubic: false,
                    sparse_cubic_linear: None,
                    bilinear_conventional: None,
                    sparse_bilinear_conventional: false,
                    route_only: false,
                    rules: Rules::default(),
                    variable_count_rules: false,
                };
                let out = solve(&record, &a).unwrap();
                let get = |k| out.iter().find(|(key, _)| *key == k).unwrap().1.to_json();
                assert_eq!(get("status"), "\"complete\"");
                get("basis_sha256")
            })
            .collect();
        assert!(digests.windows(2).all(|w| w[0] == w[1]));
    }

    /// #1189: BN254 and BLS12-381 records solve (the capability rows grobx cannot run), and the
    /// 256-bit digest equals `basis_digest` in `tools/m34_public_corpus.py`.
    #[test]
    fn pairing_scalar_fields_are_instantiated() {
        // python3 -c 'import sys; sys.path.insert(0,"tools"); import m34_public_corpus as m;
        //   r={"field":{"characteristic":BN254,"extension_degree":1,"defining_polynomial":[]},
        //      "variables":["x1","x2"],"order":"grevlex"};
        //   print(m.basis_digest(r,[{(2,0):3,(0,1):1},{(0,2):1,(0,0):2147483646}]))'
        let bn254 = record_at(zeebra::fields::BN254_FR_MODULUS_DECIMAL);
        let out = solve(&bn254, &args(&[]).unwrap()).unwrap();
        assert_eq!(field_of(&out, "status").unwrap().to_json(), "\"complete\"");
        assert_eq!(
            field_of(&out, "basis_sha256").unwrap().to_json(),
            "\"56e271e9bb60da0be7b72a80cb9157f073f59c62b274eb55733d387472348b19\""
        );
        let bls = record_at(zeebra::fields::BLS12_381_FR_MODULUS_DECIMAL);
        let out = solve(&bls, &args(&[]).unwrap()).unwrap();
        assert_eq!(field_of(&out, "status").unwrap().to_json(), "\"complete\"");
    }

    /// #1189: a coefficient wider than 64 bits is read exactly, not truncated or refused.
    #[test]
    fn wide_coefficients_are_read_exactly() {
        let p = zeebra::fields::BN254_FR_MODULUS_DECIMAL;
        // p - 1 is -1 in the field.
        let minus_one = format!("{}6", &p[..p.len() - 1]);
        assert_eq!(
            from_decimal::<zeebra::fields::Bn254Fr>(&minus_one).unwrap(),
            -<zeebra::fields::Bn254Fr as zeebra::One>::ONE
        );
        assert_eq!(
            from_decimal::<Zp2147483647>("2147483648").unwrap(),
            <Zp2147483647 as zeebra::One>::ONE
        );
        assert!(from_decimal::<Zp2147483647>("12a").is_err());
        assert!(from_decimal::<Zp2147483647>("").is_err());
    }

    /// #1189: `--task` selects the grevlex basis (default), the lex basis or one point.
    #[test]
    fn task_is_parsed() {
        assert_eq!(args(&[]).unwrap().task, Task::GrevlexBasis);
        assert_eq!(args(&["--task", "lex"]).unwrap().task, Task::LexBasis);
        assert_eq!(args(&["--task", "point"]).unwrap().task, Task::OnePoint);
        assert!(args(&["--task", "all-points"]).is_err());
    }

    /// #1189: the lex task reports the reduced lex basis under `reduced-basis-v1` with order
    /// "lex", matching the Python reference; this record's generators are already that basis.
    #[test]
    fn lex_task_digest_matches_the_python_reference() {
        // As `digest_matches_the_python_reference`, with `dict(r, order="lex")`.
        let record = find_record(CATALOG, "x@p31").unwrap();
        for engine in ["f4", "adaptive"] {
            let a = args(&["--task", "lex", "--engine", engine]).unwrap();
            let out = solve(&record, &a).unwrap();
            assert_eq!(field_of(&out, "status").unwrap().to_json(), "\"complete\"");
            assert_eq!(field_of(&out, "task").unwrap().to_json(), "\"lex\"");
            assert_eq!(
                field_of(&out, "basis_sha256").unwrap().to_json(),
                "\"c73e20a9d3ecc0bd22bdbb266a9eee8d389e62aee281305cecd525bf1e9e4195\"",
                "{engine}"
            );
        }
    }

    #[test]
    fn lex_task_reports_conversion_route_and_dimension_with_stages() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let args = args(&["--task", "lex", "--stages"]).unwrap();
        let out = solve(&record, &args).unwrap();
        let report = field_of(&out, "fglm").unwrap();
        assert_eq!(report.get("quotient_dimension").unwrap().to_json(), "4");
        assert_eq!(report.get("route").unwrap().to_json(), "\"Classical\"");
        assert_eq!(report.get("stopped_at").unwrap().to_json(), "null");
    }

    /// #1963: `--frozen-basis` is for the converting tasks and `--write-basis` for the gb task's
    /// polynomial basis.
    #[test]
    fn the_frozen_basis_flags_are_parsed() {
        assert!(!args(&["--task", "lex"]).unwrap().frozen_basis);
        assert!(
            args(&["--task", "lex", "--frozen-basis"])
                .unwrap()
                .frozen_basis
        );
        assert!(
            args(&["--task", "point", "--frozen-basis"])
                .unwrap()
                .frozen_basis
        );
        assert!(args(&["--frozen-basis"]).is_err());
        assert_eq!(args(&[]).unwrap().write_basis, None);
        let written = args(&["--write-basis", "basis.json"]).unwrap();
        assert_eq!(written.write_basis.as_deref(), Some("basis.json"));
        assert!(args(&["--write-basis"]).is_err());
        assert!(args(&["--task", "lex", "--write-basis", "b.json"]).is_err());
        assert!(args(&["--column-basis", "--write-basis", "b.json"]).is_err());
    }

    /// #1963: with `--frozen-basis` the record's generators are the grevlex basis, so no engine
    /// runs and the lex basis is the full task's. This record's generators are a grevlex basis.
    #[test]
    fn a_frozen_basis_converts_without_an_engine() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let text = |out: &[(&'static str, Json)], key: &str| field_of(out, key).unwrap().to_json();
        let grevlex = solve(&record, &args(&[]).unwrap()).unwrap();
        let full = solve(&record, &args(&["--task", "lex", "--stages"]).unwrap()).unwrap();
        let frozen = args(&["--task", "lex", "--stages", "--frozen-basis"]).unwrap();
        let out = solve(&record, &frozen).unwrap();
        assert_eq!(text(&out, "status"), "\"complete\"");
        assert_eq!(text(&out, "basis_sha256"), text(&full, "basis_sha256"));
        assert_eq!(text(&out, "route"), "null");
        assert_eq!(text(&out, "frozen_basis"), "true");
        assert_eq!(
            text(&out, "frozen_basis_sha256"),
            text(&grevlex, "basis_sha256")
        );
        assert!(field_of(&out, "grevlex_ns").is_some());
        assert!(field_of(&out, "pre_call_peak_rss_bytes").is_some());
        let report = field_of(&out, "fglm").unwrap();
        assert_eq!(report.get("quotient_dimension").unwrap().to_json(), "4");
        assert_eq!(text(&full, "frozen_basis"), "false");
        assert!(field_of(&full, "frozen_basis_sha256").is_none());
        let point = args(&["--task", "point", "--frozen-basis"]).unwrap();
        let found = solve(&record, &point).unwrap();
        let whole = ["--task", "point", "--point-route", "complete"];
        let whole = solve(&record, &args(&whole).unwrap()).unwrap();
        assert_eq!(text(&found, "coordinates"), text(&whole, "coordinates"));
    }

    /// #1963: `--write-basis` writes the reduced grevlex basis as a record's `equations`, monic and
    /// in the digest's order, so the file is the same bytes whichever engine made the basis; a
    /// record holding them has the same basis.
    #[test]
    fn a_written_basis_is_the_basis_and_reads_back() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let digest =
            |out: &[(&'static str, Json)]| field_of(out, "basis_sha256").unwrap().to_json();
        let mut files = Vec::new();
        for engine in ["f4", "adaptive"] {
            let path = std::env::temp_dir().join(format!(
                "m34-matrix-basis-{}-{engine}.json",
                std::process::id()
            ));
            let path = path.to_str().unwrap().to_string();
            let a = args(&["--engine", engine, "--write-basis", &path]).unwrap();
            let out = solve(&record, &a).unwrap();
            let file = std::fs::read_to_string(&path).unwrap();
            std::fs::remove_file(&path).unwrap();
            let written = Json::parse(&file).unwrap();
            assert_eq!(
                written.get("format").unwrap().to_json(),
                "\"frozen-basis-v1\""
            );
            assert_eq!(written.get("basis_sha256").unwrap().to_json(), digest(&out));
            // 3 x1^2 + x2 is written monic: x1^2 + (1/3) x2.
            let equations = written.get("equations").unwrap();
            assert_eq!(equations.items().len(), 2);
            assert!(file.contains(r#"{"coefficient":["1"],"exponents":[2,0]}"#));
            let catalog = format!(
                r#"[{{"schema":"corpus-instance-v1","id":"x@p31","order":"grevlex",
                "field":{{"characteristic":"2147483647","extension_degree":1,"defining_polynomial":[]}},
                "variables":["x1","x2"],"normalized_input_digest":"d","equations":{}}}]"#,
                equations.to_json()
            );
            let back = find_record(&catalog, "x@p31").unwrap();
            let again = solve(&back, &args(&["--engine", engine]).unwrap()).unwrap();
            assert_eq!(digest(&again), digest(&out));
            files.push(file);
        }
        assert_eq!(files[0], files[1]);
    }

    /// #1803: `--conversion` forces FGLM's conversion route, so the dispatcher's choice can be read
    /// against both alternatives. At D = 4 the adaptive strategy declines Wiedemann as a small
    /// quotient, `classical` never considers it, and `wiedemann` attempts it whatever the size.
    #[test]
    fn conversion_flag_forces_the_conversion_route() {
        use zeebra::grobner::fglm::ConversionStrategy;
        assert_eq!(args(&[]).unwrap().conversion, None);
        assert_eq!(
            fglm_options(&args(&["--task", "lex"]).unwrap()).conversion_strategy,
            ConversionStrategy::Adaptive
        );
        for (flag, strategy) in [
            ("adaptive", ConversionStrategy::Adaptive),
            ("classical", ConversionStrategy::Classical),
            ("wiedemann", ConversionStrategy::Wiedemann),
        ] {
            for task in ["lex", "point"] {
                let a = args(&["--task", task, "--conversion", flag]).unwrap();
                assert_eq!(
                    fglm_options(&a).conversion_strategy,
                    strategy,
                    "{flag} {task}"
                );
            }
        }
        assert!(args(&["--task", "lex", "--conversion", "dense"]).is_err());
        assert!(
            args(&["--conversion", "classical"]).is_err(),
            "gb converts nothing"
        );
        let record = find_record(CATALOG, "x@p31").unwrap();
        let read = |conversion: &str| {
            let a = args(&["--task", "lex", "--stages", "--conversion", conversion]).unwrap();
            let out = solve(&record, &a).unwrap();
            let report = field_of(&out, "fglm").unwrap();
            (
                field_of(&out, "basis_sha256").unwrap().to_json(),
                report.get("wiedemann_fallback").unwrap().to_json(),
                report.get("wiedemann_attempts").unwrap().to_json(),
            )
        };
        let (adaptive, classical, wiedemann) =
            (read("adaptive"), read("classical"), read("wiedemann"));
        assert_eq!(adaptive.1, "\"SmallQuotient\"");
        assert_eq!((classical.1.as_str(), classical.2.as_str()), ("null", "0"));
        assert_ne!(wiedemann.2, "0", "the forced route attempts Wiedemann");
        assert_eq!(
            adaptive.0, classical.0,
            "every route returns the same lex basis"
        );
        assert_eq!(
            adaptive.0, wiedemann.0,
            "every route returns the same lex basis"
        );
    }

    /// #1189: the point task returns a point of the system. Over 2^31 - 1, 3 x1^2 + x2 = 0 and
    /// x2^2 = 1 have a point only at x2 = 1, since -1/3 is a square there and 1/3 is not.
    #[test]
    fn point_task_returns_a_point_of_the_system() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let out = solve(&record, &args(&["--task", "point"]).unwrap()).unwrap();
        assert_eq!(field_of(&out, "status").unwrap().to_json(), "\"complete\"");
        assert_eq!(field_of(&out, "point").unwrap().to_json(), "\"found\"");
        let coordinates: Vec<u128> = field_of(&out, "coordinates")
            .unwrap()
            .items()
            .iter()
            .map(|c| c.as_str().unwrap().parse().unwrap())
            .collect();
        let p = 2147483647u128;
        assert_eq!(coordinates[1], 1);
        assert_eq!(
            (3 * coordinates[0] * coordinates[0] + coordinates[1]) % p,
            0
        );
    }

    /// #1803: under `--stages` the point task's reply carries its six stages.
    #[test]
    fn point_task_reports_its_stages_under_stages() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let out = solve(&record, &args(&["--task", "point", "--stages"]).unwrap()).unwrap();
        let stages = field_of(&out, "point_stages").unwrap();
        for name in [
            "basis_ns",
            "operators_ns",
            "sequence_ns",
            "dependence_ns",
            "extraction_ns",
            "check_ns",
        ] {
            assert!(stages.get(name).is_some(), "{name}");
        }
        let unstaged = solve(&record, &args(&["--task", "point"]).unwrap()).unwrap();
        assert!(field_of(&unstaged, "point_stages").is_none());
        // #2329: the default route adds the probe's stage; the complete route keeps its six.
        assert!(stages.get("probe_ns").is_some());
        let complete = ["--task", "point", "--stages", "--point-route", "complete"];
        let out = solve(&record, &args(&complete).unwrap()).unwrap();
        let stages = field_of(&out, "point_stages").unwrap();
        assert!(stages.get("basis_ns").is_some() && stages.get("probe_ns").is_none());
    }

    const PRIMES: [&str; 12] = [
        "2",
        "31",
        "7681",
        "32003",
        "2147483647",
        "2013265921",
        "2130706433",
        "18446744073709551557",
        "18446744069414584321",
        "18446744073709551263",
        zeebra::fields::BN254_FR_MODULUS_DECIMAL,
        zeebra::fields::BLS12_381_FR_MODULUS_DECIMAL,
    ];

    /// #1462: every field takes 2 to 16 variables, and a wider shape is built only at a field
    /// whose corpus has it.
    #[test]
    fn wide_shapes_are_instantiated_only_where_a_corpus_has_them() {
        for p in PRIMES {
            for n in 2..=16 {
                assert!(instantiated(p, n), "{p} {n}");
            }
            assert!(!instantiated(p, 1) && !instantiated(p, 17), "{p}");
        }
        for p in ["2147483647", "18446744073709551557"] {
            for n in [18, 20, 21, 22, 24, 25, 34] {
                assert!(instantiated(p, n), "{p} {n}");
            }
        }
        for n in [18, 20, 22, 24, 26] {
            assert!(instantiated("31", n), "{n}");
        }
        assert!(instantiated("18446744069414584321", 18));
        assert!(instantiated("18446744073709551263", 18));
        // #1731: Poseidon2 at t = 16 has 18 + R_P unknowns.
        for n in [18, 20, 21, 22] {
            assert!(instantiated("2130706433", n), "{n}");
        }
        assert!(!instantiated("2130706433", 19));
        // #1789: the planted MinRank support-minors rows have 23 unknowns.
        for p in ["31", "32003", "2147483647"] {
            assert!(instantiated(p, 23), "{p}");
        }
        let built = PRIMES
            .iter()
            .flat_map(|p| (0..64).map(move |n| instantiated(p, n)))
            .filter(|&b| b)
            .count();
        // #1449: bilinear 9 + 9 at BabyBear.
        assert!(instantiated("2013265921", 18));
        assert_eq!(built, 12 * 15 + 2 * 7 + 5 + 2 + 4 + 3 + 1);
        assert!(!instantiated("65537", 4));
    }

    /// #1462: a record whose shape is not built is refused with the shape and where to add it.
    #[test]
    fn an_uninstantiated_shape_is_refused_by_name() {
        let record = find_record(&CATALOG.replace("2147483647", "65537"), "x@p31").unwrap();
        let error = solve(&record, &args(&[]).unwrap()).unwrap_err();
        assert!(error.contains("p = 65537 with 2 variables"), "{error}");
        assert!(error.contains("`full_shapes!`"), "{error}");
    }

    /// #1574: the narrow set is M38's kernel rows (Noon-9, dense MQ-11 and MQ-12, Katsura-12,
    /// Chandrasekhar-H 12, Eco-13) at 2^31 - 1, BabyBear and 2^64 - 59, and nothing the full
    /// harness lacks.
    #[test]
    fn the_narrow_set_is_the_kernel_rows_inside_the_full_set() {
        let kernel = kernel_shapes!(membership);
        let full = full_shapes!(membership);
        let mut narrow = Vec::new();
        for p in PRIMES {
            for n in 0..64 {
                if kernel(p, n) {
                    assert!(full(p, n), "{p} {n}");
                    narrow.push((p, n));
                }
            }
        }
        let mut expected = Vec::new();
        for p in ["2147483647", "2013265921", "18446744073709551557"] {
            for n in [9, 11, 12, 13] {
                expected.push((p, n));
            }
        }
        narrow.sort();
        expected.sort();
        assert_eq!(narrow, expected);
        assert_eq!((NARROW_SHAPES, SHAPE_SET), (false, "full"));
    }

    /// #1574: in a narrow build, a shape only the full harness has names the feature to drop; one
    /// neither has still says where to add it; a kernel shape runs.
    #[test]
    fn a_shape_the_narrow_build_left_out_names_the_feature() {
        let left_out = shape_problem("2147483647", 2, true).unwrap();
        assert!(
            left_out.contains("--features m34-narrow-shapes"),
            "{left_out}"
        );
        assert!(
            left_out.contains("p = 2147483647 with 2 variables"),
            "{left_out}"
        );
        let absent = shape_problem("65537", 12, true).unwrap();
        assert!(absent.contains("`full_shapes!`"), "{absent}");
        assert!(!absent.contains("m34-narrow-shapes"), "{absent}");
        assert_eq!(shape_problem("2013265921", 13, true), None);
        assert_eq!(shape_problem("2147483647", 2, false), None);
    }

    /// The (characteristic, variable count) of every object under `value` that states both.
    fn shapes_in(value: &Json, found: &mut Vec<(String, usize)>) {
        match value {
            Json::Object(fields) => {
                let characteristic = value
                    .get("characteristic")
                    .or_else(|| value.get("field").and_then(|f| f.get("characteristic")))
                    .and_then(Json::as_str);
                let variables = match value.get("variables") {
                    Some(Json::Int(n)) => usize::try_from(*n).ok(),
                    Some(Json::Array(names)) => Some(names.len()),
                    _ => None,
                };
                if let (Some(p), Some(n)) = (characteristic, variables) {
                    found.push((p.to_string(), n));
                }
                fields.iter().for_each(|(_, v)| shapes_in(v, found));
            }
            Json::Array(items) => items.iter().for_each(|v| shapes_in(v, found)),
            _ => {}
        }
    }

    /// #1462: every record checked in under `research/` that states a characteristic and its
    /// variables has an instantiation, so narrowing the shape list strands no committed row.
    #[test]
    fn every_checked_in_record_has_an_instantiation() {
        let mut pending = vec![std::path::PathBuf::from(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/research"
        ))];
        let mut found = Vec::new();
        while let Some(directory) = pending.pop() {
            for entry in std::fs::read_dir(&directory).unwrap() {
                let path = entry.unwrap().path();
                if path.is_dir() {
                    pending.push(path);
                    continue;
                }
                let lines = match path.extension().and_then(|e| e.to_str()) {
                    Some("json") => false,
                    Some("jsonl") => true,
                    _ => continue,
                };
                let Ok(text) = std::fs::read_to_string(&path) else {
                    continue;
                };
                if !text.contains("\"characteristic\"") {
                    continue;
                }
                let before = found.len();
                if lines {
                    for line in text.lines() {
                        if let Ok(value) = Json::parse(line) {
                            shapes_in(&value, &mut found);
                        }
                    }
                } else if let Ok(value) = Json::parse(&text) {
                    shapes_in(&value, &mut found);
                }
                for (p, n) in &found[before..] {
                    assert!(
                        instantiated(p, *n),
                        "{}: p = {p} with {n} variables",
                        path.display()
                    );
                }
            }
        }
        assert!(
            found.iter().any(|(p, n)| p == "31" && *n == 26),
            "the walk did not reach research/1442-campaign/manifest.json"
        );
    }

    /// One of #2292's switches on `engine` at characteristic `p`: both forms parse, the flag
    /// reaches the option `read` names, the reply records it, and the basis digest does not move.
    fn m45_switch(engine: &str, p: &str, flag: &str, key: &str, read: fn(&F4Options) -> bool) {
        let (on, off) = (format!("--{flag}"), format!("--no-{flag}"));
        let parsed = |extra: &[&str]| {
            let all: Vec<&str> = ["--engine", engine].iter().chain(extra).copied().collect();
            args(&all).unwrap()
        };
        let (default, on, off) = (parsed(&[]), parsed(&[&on]), parsed(&[&off]));
        assert_eq!(
            read(&options(&default)),
            read(&F4Options::conventional()),
            "{flag}: no flag keeps the library default"
        );
        assert!(read(&options(&on)) && !read(&options(&off)), "{flag}");
        let recorded = |a: &Args| field_of(&switch_fields(a), key).expect(key).to_json();
        assert_eq!(
            [recorded(&default), recorded(&on), recorded(&off)],
            ["null", "true", "false"],
            "{flag}"
        );
        let record = record_at(p);
        let digest = |a: &Args| {
            let out = solve(&record, a).unwrap();
            field_of(&out, "basis_sha256").unwrap().to_json()
        };
        assert_ne!(digest(&off), "null", "{flag}");
        assert_eq!(digest(&on), digest(&off), "{flag}");
        assert_eq!(digest(&default), digest(&off), "{flag}");
    }

    /// #2292: `--coprime-stop` sets `SignatureTuning::coprime_stop` on `adaptive` and on `sig`.
    #[test]
    fn coprime_stop_flag_reaches_the_signature_tuning() {
        m45_switch(
            "adaptive",
            "2147483647",
            "coprime-stop",
            "coprime_stop",
            |o| o.signature.coprime_stop,
        );
        #[cfg(feature = "research-sigf4")]
        {
            let wall = Duration::from_secs(9);
            let on = args(&["--engine", "sig", "--coprime-stop"]).unwrap();
            let off = args(&["--engine", "sig", "--no-coprime-stop"]).unwrap();
            assert!(sig_options(&on, wall).coprime_stop && !sig_options(&off, wall).coprime_stop);
        }
    }

    /// #2292: `--shared-lane-reducers` sets `SignatureTuning::shared_lane_reducers` on `adaptive`
    /// and on `sig`.
    #[test]
    fn shared_lane_reducers_flag_reaches_the_signature_tuning() {
        m45_switch(
            "adaptive",
            "2147483647",
            "shared-lane-reducers",
            "shared_lane_reducers",
            |o| o.signature.shared_lane_reducers,
        );
        #[cfg(feature = "research-sigf4")]
        {
            let wall = Duration::from_secs(9);
            let on = args(&["--engine", "sig", "--shared-lane-reducers"]).unwrap();
            let off = args(&["--engine", "sig", "--no-shared-lane-reducers"]).unwrap();
            assert!(sig_options(&on, wall).shared_lane_reducers);
            assert!(!sig_options(&off, wall).shared_lane_reducers);
        }
    }

    /// #2292: `--dense-quadratic-fewest-fl` sets `F4Reduction::dense_quadratic_fewest_fl`.
    #[test]
    fn dense_quadratic_fewest_fl_flag_reaches_the_reduction_options() {
        m45_switch(
            "f4",
            "2147483647",
            "dense-quadratic-fewest-fl",
            "dense_quadratic_fewest_fl",
            |o| o.reduction.dense_quadratic_fewest_fl,
        );
    }

    /// #2292: `--promote-first` sets `F4Reduction::promote_first`.
    #[test]
    fn promote_first_flag_reaches_the_reduction_options() {
        m45_switch("f4", "2147483647", "promote-first", "promote_first", |o| {
            o.reduction.promote_first
        });
    }

    /// #2292: `--uncounted-forward` sets `F4Reduction::uncounted_forward`.
    #[test]
    fn uncounted_forward_flag_reaches_the_reduction_options() {
        m45_switch(
            "f4",
            "2147483647",
            "uncounted-forward",
            "uncounted_forward",
            |o| o.reduction.uncounted_forward,
        );
    }

    /// #2292: `--f4-lane64` sets conventional F4's `F4Lanes::prime64_lane` and leaves the
    /// signature engine's lane, which `--lane64` sets, alone.
    #[test]
    fn f4_lane64_flag_reaches_the_conventional_lane_only() {
        m45_switch(
            "f4",
            "18446744069414584321",
            "f4-lane64",
            "f4_lane64",
            |o| o.lanes.prime64_lane,
        );
        let on = options(&args(&["--f4-lane64"]).unwrap());
        assert!(!on.signature.prime64_lane);
        let signature = options(&args(&["--lane64", "--no-f4-lane64"]).unwrap());
        assert!(signature.signature.prime64_lane && !signature.lanes.prime64_lane);
    }

    /// #1817: `--wide-lane` sets `SignatureTuning::wide_lane` on `adaptive` and on `sig`, and
    /// `--wide-lane-min-reuse` its threshold; neither sets conventional F4's lane, and the reply
    /// records both.
    #[test]
    fn wide_lane_flag_reaches_the_signature_tuning() {
        let bn254 = zeebra::fields::BN254_FR_MODULUS_DECIMAL;
        m45_switch("adaptive", bn254, "wide-lane", "wide_lane", |o| {
            o.signature.wide_lane
        });
        let library = F4Options::conventional().signature.wide_lane_min_reuse;
        let default = args(&[]).unwrap();
        assert_eq!(options(&default).signature.wide_lane_min_reuse, library);
        let forced = args(&["--wide-lane", "--wide-lane-min-reuse", "0"]).unwrap();
        assert_eq!(options(&forced).signature.wide_lane_min_reuse, 0);
        assert!(!options(&forced).lanes.wide_lane);
        assert!(args(&["--wide-lane-min-reuse", "many"]).is_err());
        let recorded = |a: &Args| {
            let fields = switch_fields(a);
            field_of(&fields, "wide_lane_min_reuse").unwrap().to_json()
        };
        assert_eq!([recorded(&default), recorded(&forced)], ["null", "0"]);
        #[cfg(feature = "research-sigf4")]
        {
            let wall = Duration::from_secs(9);
            let off = args(&["--engine", "sig", "--no-wide-lane"]).unwrap();
            assert!(!sig_options(&default, wall).wide_lane && !sig_options(&off, wall).wide_lane);
            assert_eq!(sig_options(&default, wall).wide_lane_min_reuse, library);
            let forced = sig_options(&forced, wall);
            assert!(forced.wide_lane);
            assert_eq!(forced.wide_lane_min_reuse, 0);
        }
    }

    /// #1817: `--f4-wide-lane` sets conventional F4's `F4Lanes::wide_lane` and leaves the
    /// signature engine's lane, which `--wide-lane` sets, alone.
    #[test]
    fn f4_wide_lane_flag_reaches_the_conventional_lane_only() {
        for p in [
            zeebra::fields::BN254_FR_MODULUS_DECIMAL,
            zeebra::fields::BLS12_381_FR_MODULUS_DECIMAL,
        ] {
            m45_switch("f4", p, "f4-wide-lane", "f4_wide_lane", |o| {
                o.lanes.wide_lane
            });
        }
        let on = options(&args(&["--f4-wide-lane"]).unwrap());
        assert!(!on.signature.wide_lane);
        let signature = options(&args(&["--wide-lane"]).unwrap());
        assert!(signature.signature.wide_lane && !signature.lanes.wide_lane);
    }

    /// Three dense quadratics in three variables at characteristic `p`.
    #[cfg(feature = "research-sigf4")]
    fn dense_cubic_record(p: &str) -> Record {
        record_of(
            p,
            3,
            &[
                &[
                    (&[2, 0, 0], "1"),
                    (&[1, 1, 0], "2"),
                    (&[0, 1, 1], "3"),
                    (&[0, 0, 2], "5"),
                    (&[1, 0, 0], "7"),
                    (&[0, 0, 0], "11"),
                ],
                &[
                    (&[0, 2, 0], "1"),
                    (&[1, 0, 1], "13"),
                    (&[0, 0, 2], "17"),
                    (&[0, 1, 0], "19"),
                    (&[0, 0, 0], "23"),
                ],
                &[
                    (&[1, 1, 0], "29"),
                    (&[0, 0, 2], "1"),
                    (&[2, 0, 0], "31"),
                    (&[0, 0, 1], "37"),
                    (&[0, 0, 0], "41"),
                ],
            ],
        )
    }

    /// #1817: on the `sig` arm at BN254 Fr and BLS12-381 Fr, `--wide-lane` under its rule and
    /// forced gives the digest `--no-wide-lane` and no flag give; forced, every batch takes the
    /// lane and `lane_batches` says so, and without the flag none does. Over a field with no
    /// wide lane the flag changes neither the digest nor `lane_batches`.
    #[cfg(feature = "research-sigf4")]
    #[test]
    fn wide_lane_keeps_the_digest_and_reports_its_batches() {
        let reply = |record: &Record, extra: &[&str]| {
            let all: Vec<&str> = ["--engine", "sig"].iter().chain(extra).copied().collect();
            let out = solve(record, &args(&all).unwrap()).unwrap();
            assert_eq!(field_of(&out, "status").unwrap().to_json(), "\"complete\"");
            let read = |key: &str| field_of(&out, key).unwrap().to_json();
            (read("basis_sha256"), read("lane_batches"), read("batches"))
        };
        const FORCED: [&str; 3] = ["--wide-lane", "--wide-lane-min-reuse", "0"];
        for p in [
            zeebra::fields::BN254_FR_MODULUS_DECIMAL,
            zeebra::fields::BLS12_381_FR_MODULUS_DECIMAL,
        ] {
            let record = dense_cubic_record(p);
            let off = reply(&record, &["--no-wide-lane"]);
            assert_ne!(off.2, "0", "p = {p}: the record has batches");
            assert_eq!(off.1, "0", "p = {p}");
            assert_eq!(reply(&record, &[]), off, "p = {p}");
            assert_eq!(reply(&record, &["--wide-lane"]).0, off.0, "p = {p}");
            let forced = reply(&record, &FORCED);
            assert_eq!(forced.0, off.0, "p = {p}");
            assert_eq!(forced.1, forced.2, "p = {p}: every batch took the lane");
            let team: Vec<&str> = FORCED.iter().copied().chain(["--workers", "2"]).collect();
            let team = reply(&record, &team);
            assert_eq!((team.0, team.1 != "0"), (off.0, true), "p = {p}, team");
        }
        let word = dense_cubic_record("2147483647");
        assert_eq!(reply(&word, &FORCED), reply(&word, &[]));
    }

    /// A one-record catalog at characteristic `p`: each equation a list of (exponents, decimal
    /// coefficient) terms.
    fn record_of(p: &str, variables: usize, equations: &[&[(&[u32], &str)]]) -> Record {
        let names: Vec<String> = (1..=variables).map(|i| format!("\"x{i}\"")).collect();
        let equations: Vec<String> = equations
            .iter()
            .map(|terms| {
                let terms: Vec<String> = terms
                    .iter()
                    .map(|(e, c)| format!(r#"{{"exponents":{e:?},"coefficient":["{c}"]}}"#))
                    .collect();
                format!("[{}]", terms.join(","))
            })
            .collect();
        let catalog = format!(
            r#"[{{"schema":"corpus-instance-v1","id":"point@{p}","order":"grevlex",
            "field":{{"characteristic":"{p}","extension_degree":1,"defining_polynomial":[]}},
            "variables":[{}],"normalized_input_digest":"d","equations":[{}]}}]"#,
            names.join(","),
            equations.join(",")
        );
        find_record(&catalog, &format!("point@{p}")).unwrap()
    }

    /// The AIR chain's shape in miniature at BabyBear: a bound input, then each cell a polynomial
    /// in the cells before it. Its one point is (2, 8, 16).
    fn chain_record() -> Record {
        record_of(
            "2013265921",
            3,
            &[
                &[(&[1, 0, 0], "1"), (&[0, 0, 0], "2013265919")],
                &[(&[0, 1, 0], "1"), (&[3, 0, 0], "2013265920")],
                &[(&[0, 0, 1], "1"), (&[1, 1, 0], "2013265920")],
            ],
        )
    }

    /// Three dense quadratics at 2^31 - 1 through the one point (2, 3), with no affine generator.
    fn dense_record() -> Record {
        record_of(
            "2147483647",
            2,
            &[
                &[(&[2, 0], "1"), (&[1, 1], "1"), (&[0, 0], "2147483637")],
                &[(&[0, 2], "1"), (&[1, 0], "1"), (&[0, 0], "2147483636")],
                &[(&[1, 1], "1"), (&[0, 2], "1"), (&[0, 0], "2147483632")],
            ],
        )
    }

    /// `x1 + x2 = 3`, `x1 x2 = 2` at 2^31 - 1: no generator in one variable, one affine generator.
    fn affine_record() -> Record {
        record_of(
            "2147483647",
            2,
            &[
                &[(&[1, 0], "1"), (&[0, 1], "1"), (&[0, 0], "2147483644")],
                &[(&[1, 1], "1"), (&[0, 0], "2147483645")],
            ],
        )
    }

    /// The point task's reply for `record` on the `adaptive` arm under `extra`.
    fn point_reply(record: &Record, extra: &[&str]) -> Vec<(&'static str, Json)> {
        let base = ["--engine", "adaptive", "--task", "point"];
        let all: Vec<&str> = base.iter().chain(extra).copied().collect();
        solve(record, &args(&all).unwrap()).unwrap()
    }

    /// A reply's field as JSON text on one line, as the reply prints it.
    fn text(out: &[(&'static str, Json)], key: &str) -> String {
        let field = field_of(out, key).unwrap_or_else(|| panic!("no {key}"));
        field.to_json().split_whitespace().collect()
    }

    /// #2292, #2329: `--point-route` parses its two routes, is recorded, and is refused off the
    /// point task and on an arm the orchestrator cannot run. Without the flag the point task
    /// takes the library's default entry, the orchestrator, on the arms that can run it and the
    /// harness's complete pipeline on the others; every other task is `complete`.
    #[test]
    fn point_route_parses_and_is_refused_where_it_cannot_run() {
        let route = |extra: &[&str]| args(extra).map(|a| a.point_route);
        assert_eq!(route(&["--task", "point"]), Ok(PointRoute::Orchestrated));
        for engine in ["f4", "cap16", "adaptive"] {
            assert_eq!(
                route(&["--task", "point", "--engine", engine]),
                Ok(PointRoute::Orchestrated),
                "{engine}"
            );
        }
        for task in ["gb", "lex"] {
            assert_eq!(route(&["--task", task]), Ok(PointRoute::Complete), "{task}");
        }
        assert_eq!(
            route(&["--task", "point", "--frozen-basis"]),
            Ok(PointRoute::Complete)
        );
        assert!(route(&[
            "--task",
            "point",
            "--frozen-basis",
            "--point-route",
            "orchestrated"
        ])
        .is_err());
        for (name, parsed) in [
            ("complete", PointRoute::Complete),
            ("orchestrated", PointRoute::Orchestrated),
        ] {
            let a = args(&["--task", "point", "--point-route", name]).unwrap();
            assert_eq!(a.point_route, parsed);
            assert_eq!(
                text(&switch_fields(&a), "point_route"),
                format!("\"{name}\"")
            );
        }
        assert!(route(&["--task", "point", "--point-route", "fastest"]).is_err());
        assert!(route(&["--point-route", "orchestrated"]).is_err());
        assert!(route(&["--task", "lex", "--point-route", "orchestrated"]).is_err());
        // #2329: the projection's routes were deleted with the fill gate.
        for removed in ["projected", "orchestrated-unprojected"] {
            assert!(route(&["--task", "point", "--point-route", removed]).is_err());
        }
        assert_eq!(
            route(&["--point-route", "complete"]),
            Ok(PointRoute::Complete)
        );
        let orchestrated = ["--task", "point", "--point-route", "orchestrated"];
        for refused in [&["--engine", "sig"][..], &["--engine", "mc"][..]] {
            let all = [&orchestrated[..], refused].concat();
            assert!(args(&all).is_err(), "{refused:?}");
        }
        // #2329: the conversion's control reaches the orchestrated route.
        for taken in [
            &["--no-moment-certificate"][..],
            &["--no-parked-products"][..],
            &["--parked-products", "50000"][..],
        ] {
            let all = [&orchestrated[..], taken].concat();
            assert!(args(&all).is_ok(), "{taken:?}");
        }
        for engine in ["f4", "cap16", "adaptive"] {
            let all = [&orchestrated[..], &["--engine", engine]].concat();
            assert!(args(&all).is_ok(), "{engine}");
        }
    }

    /// #2292: on a chain in the AIR chain's shape the orchestrated route returns the point by
    /// propagation alone, checked against the equations, and it is the complete route's point.
    #[test]
    fn orchestrated_route_returns_a_verified_point_by_propagation() {
        let record = chain_record();
        let out = point_reply(&record, &["--point-route", "orchestrated"]);
        assert_eq!(text(&out, "status"), "\"complete\"");
        assert_eq!(text(&out, "task"), "\"point\"");
        assert_eq!(text(&out, "point"), "\"found\"");
        assert_eq!(text(&out, "point_outcome"), "\"found\"");
        assert_eq!(text(&out, "point_reason"), "null");
        assert_eq!(text(&out, "point_returned_by"), "\"propagation\"");
        assert_eq!(text(&out, "point_verified"), "true");
        assert_eq!(text(&out, "coordinates"), r#"["2","8","16"]"#);
        assert_eq!(text(&out, "basis_sha256"), "null");
        let attempts = field_of(&out, "point_attempts").unwrap().items();
        let [attempt] = attempts else {
            panic!("{attempts:?}")
        };
        assert_eq!(
            attempt.get("route").and_then(Json::as_str),
            Some("propagation")
        );
        assert_eq!(attempt.get("outcome").and_then(Json::as_str), Some("found"));
        assert!(attempt.get("wall_ns").and_then(Json::as_int).is_some());
        assert!(field_of(&out, "call_ns").and_then(Json::as_int).unwrap() > 0);
        assert!(field_of(&out, "probe_limit_ns").is_some());
        let probe = field_of(&out, "point_probe").expect("point_probe");
        assert_eq!(probe.get("stop"), Some(&Json::Null));
        let work = |k: &str| probe.get(k).and_then(Json::as_int).expect(k);
        assert!(work("work") > 0 && work("work") <= work("work_limit"));
        // #2329: with no flag the point task takes the same route and returns the same reply.
        let default = point_reply(&record, &[]);
        assert_eq!(text(&default, "point_returned_by"), "\"propagation\"");
        assert_eq!(text(&default, "coordinates"), text(&out, "coordinates"));
        let complete = point_reply(&record, &["--point-route", "complete"]);
        assert_eq!(text(&complete, "coordinates"), text(&out, "coordinates"));
        assert!(field_of(&complete, "point_returned_by").is_none());
        assert!(text(&complete, "basis_sha256").starts_with('"'));
    }

    /// #2292: on a dense control the probe does not apply, so the orchestrated route returns
    /// the complete route's point, verified, and says the complete route did.
    #[test]
    fn a_dense_control_gets_the_complete_routes_point_on_every_route() {
        let record = dense_record();
        let complete = point_reply(&record, &["--point-route", "complete"]);
        assert_eq!(text(&complete, "point"), "\"found\"");
        assert_eq!(text(&complete, "coordinates"), r#"["2","3"]"#);
        for route in ["orchestrated"] {
            let out = point_reply(&record, &["--point-route", route]);
            assert_eq!(text(&out, "status"), "\"complete\"", "{route}");
            assert_eq!(text(&out, "point_outcome"), "\"found\"", "{route}");
            assert_eq!(text(&out, "point_returned_by"), "\"complete\"", "{route}");
            assert_eq!(text(&out, "point_verified"), "true", "{route}");
            assert_eq!(
                text(&out, "coordinates"),
                text(&complete, "coordinates"),
                "{route}"
            );
        }
        let out = point_reply(&record, &["--point-route", "orchestrated"]);
        let routes: Vec<_> = field_of(&out, "point_attempts")
            .unwrap()
            .items()
            .iter()
            .map(|a| {
                (
                    a.get("route").and_then(Json::as_str).unwrap().to_string(),
                    a.get("reason").and_then(Json::as_str).map(str::to_string),
                )
            })
            .collect();
        let inapplicable = Some("Inapplicable".to_string());
        assert_eq!(
            routes,
            [
                ("propagation".to_string(), inapplicable),
                ("complete".to_string(), None),
            ]
        );
    }

    /// #2329: with one affine generator and no univariate one, propagation does not apply and
    /// the orchestrated route returns the complete route's point, verified.
    #[test]
    fn an_affine_generator_is_left_to_the_complete_route() {
        let record = affine_record();
        let points = [r#"["1","2"]"#, r#"["2","1"]"#];
        let out = point_reply(&record, &["--point-route", "orchestrated"]);
        assert_eq!(text(&out, "point_outcome"), "\"found\"");
        assert_eq!(text(&out, "point_returned_by"), "\"complete\"");
        assert_eq!(text(&out, "point_verified"), "true");
        assert!(points.contains(&text(&out, "coordinates").as_str()));
        assert!(field_of(&out, "projection").is_none());
    }

    /// #2292: only the complete route certifies absence, and a spent budget is an unknown with
    /// its reason and a typed time stop, never a "none".
    #[test]
    fn point_routes_report_none_and_unknown_with_a_reason() {
        let inconsistent = record_of(
            "2147483647",
            2,
            &[
                &[(&[1, 0], "1")],
                &[(&[1, 0], "1"), (&[0, 0], "2147483646")],
                &[(&[0, 1], "1")],
            ],
        );
        for route in ["orchestrated"] {
            let out = point_reply(&inconsistent, &["--point-route", route]);
            assert_eq!(text(&out, "status"), "\"complete\"", "{route}");
            assert_eq!(text(&out, "point"), "\"inconsistent\"", "{route}");
            assert_eq!(text(&out, "point_outcome"), "\"none\"", "{route}");
            assert_eq!(text(&out, "point_reason"), "\"Inconsistent\"", "{route}");
            assert_eq!(text(&out, "coordinates"), "null", "{route}");
            assert_eq!(text(&out, "point_verified"), "null", "{route}");
        }
        let out = point_reply(
            &dense_record(),
            &["--point-route", "orchestrated", "--wall-s", "0"],
        );
        assert_eq!(text(&out, "status"), "\"stopped\"");
        assert_eq!(text(&out, "stop_class"), "\"timeout\"");
        assert_eq!(text(&out, "point"), "null");
        assert_eq!(text(&out, "point_outcome"), "\"unknown\"");
        assert_eq!(text(&out, "point_reason"), "\"Budget\"");
        assert!(text(&out, "error").starts_with("\"TimeBudgetExceeded"));
    }
}

/// What a `--features m34-narrow-shapes` build runs (#1574). The module above needs shapes this
/// build leaves out, so it is compiled only without the feature.
#[cfg(all(test, feature = "m34-narrow-shapes"))]
mod narrow_tests {
    use super::*;

    /// The build compiles the kernel shapes and nothing else, and says so.
    #[test]
    fn only_the_kernel_shapes_are_built() {
        assert_eq!(SHAPE_SET, "m34-narrow-shapes");
        for n in 0..64 {
            for p in ["2147483647", "2013265921", "18446744073709551557", "31"] {
                assert_eq!(
                    instantiated(p, n),
                    kernel_shapes!(membership)(p, n),
                    "{p} {n}"
                );
            }
        }
        assert!(instantiated("2013265921", 13) && !instantiated("2147483647", 2));
    }

    /// A record whose shape this build left out is an error naming the feature.
    #[test]
    fn a_left_out_shape_names_the_feature() {
        let catalog = r#"[{"schema":"corpus-instance-v1","id":"x@p31","order":"grevlex",
            "field":{"characteristic":"2147483647","extension_degree":1,"defining_polynomial":[]},
            "variables":["x1","x2"],"normalized_input_digest":"d",
            "equations":[[{"exponents":[1,0],"coefficient":["1"]}]]}]"#;
        let record = find_record(catalog, "x@p31").unwrap();
        let raw: Vec<String> = ["--catalog", "c.json", "--id", "x@p31"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        let error = solve(&record, &parse_args(&raw).unwrap()).unwrap_err();
        assert!(error.contains("--features m34-narrow-shapes"), "{error}");
    }
}

/// #2773: the streamed catalog read against the whole-tree read it replaced.
#[cfg(test)]
mod catalog_read_tests {
    use super::*;

    /// The read before #2773: the whole catalog as one `Json` tree, every exponent a value.
    fn tree_read(catalog: &str, id: &str) -> (String, Vec<Vec<(String, Vec<u32>)>>) {
        let records = Json::parse(catalog).unwrap();
        let record = records
            .items()
            .iter()
            .find(|r| r.get("id").and_then(Json::as_str) == Some(id))
            .unwrap();
        let equations = record
            .get("equations")
            .unwrap()
            .items()
            .iter()
            .map(|equation| {
                equation
                    .items()
                    .iter()
                    .map(|term| {
                        let c = term.get("coefficient").unwrap().items()[0]
                            .as_str()
                            .unwrap();
                        let e = term.get("exponents").unwrap().items();
                        let e = e.iter().map(|e| e.as_int().unwrap() as u32).collect();
                        (c.to_string(), e)
                    })
                    .collect()
            })
            .collect();
        let digest = record
            .get("normalized_input_digest")
            .unwrap()
            .as_str()
            .unwrap();
        (digest.to_string(), equations)
    }

    fn system(equations: &[Vec<(String, Vec<u32>)>]) -> Vec<MultivariatePolynomial<3, BabyBear>> {
        equations
            .iter()
            .map(|terms| {
                let terms: Vec<_> = terms
                    .iter()
                    .map(|(c, e)| (from_decimal(c).unwrap(), Monomial::new(e)))
                    .collect();
                MultivariatePolynomial::new(&terms)
            })
            .collect()
    }

    /// Python's `json.dump` spacing, a neighbour record first, and the two term keys in either
    /// order: the same system and digest as the tree read.
    const CATALOG: &str = r#"[{"schema": "corpus-instance-v1", "id": "other@babybear",
        "order": "grevlex", "variables": ["y"], "normalized_input_digest": "ffff",
        "field": {"characteristic": "2013265921", "extension_degree": 1},
        "equations": [[{"exponents": [9], "coefficient": ["5"]}]]},
      {"schema": "corpus-instance-v1", "id": "chain@babybear",
        "field": {"characteristic": "2013265921", "extension_degree": 1, "defining_polynomial": []},
        "variables": ["x_0", "x_1", "x_2"], "order": "grevlex", "task": "T-GB",
        "equations": [[{"exponents": [2, 0, 0], "coefficient": ["3"]},
                       {"coefficient": ["2013265920"], "exponents": [ 0 , 1 , 0 ]}],
                      [{"exponents": [0, 7, 1], "coefficient": ["1"]},
                       {"exponents": [0, 0, 0], "coefficient": ["123456789012345678901234567890"]}],
                      []],
        "normalized_input_digest": "a41378d9a1cba6ac"}]"#;

    #[test]
    fn the_streamed_read_gives_the_tree_reads_system_and_digest() {
        let record = find_record(CATALOG, "chain@babybear").unwrap();
        let (digest, equations) = tree_read(CATALOG, "chain@babybear");
        assert_eq!(record.digest, digest);
        assert_eq!(record.variables, ["x_0", "x_1", "x_2"]);
        assert_eq!(record.characteristic, "2013265921");
        assert_eq!(polynomials::<3, BabyBear>(&record), system(&equations));
        assert_eq!(polynomials::<3, BabyBear>(&record).len(), 3);
    }

    #[test]
    fn the_streamed_read_refuses_what_the_tree_read_refused() {
        let wrong = |from: &str, to: &str| {
            let catalog = CATALOG.replacen(from, to, 1);
            find_record(&catalog, "chain@babybear").unwrap_err()
        };
        assert!(wrong("[2, 0, 0]", "[2, 0]").contains("wrong length"));
        assert!(wrong("[2, 0, 0]", "[2, 0, -1]").contains("bad exponent"));
        assert!(wrong("[2, 0, 0]", "[2, 0, 4294967296]").contains("bad exponent"));
        assert!(wrong("[2, 0, 0]", "[2, 0, \"0\"]").contains("bad exponent"));
        assert!(wrong("[2, 0, 0]", "[2, 0, 0.5]").contains("not JSON"));
        assert!(wrong(r#"["3"]"#, r#"["3", "1"]"#).contains("one integer"));
        assert!(wrong(r#"["3"]"#, r#"["-3"]"#).contains("decimal residue"));
        assert!(wrong("[[{", "[[,{").contains("not JSON"));
        assert!(find_record(CATALOG, "absent@babybear")
            .unwrap_err()
            .contains("no record"));
    }
}
