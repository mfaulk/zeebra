# Monomial tables and divisibility masks in F4 (#1717)

**Verdict:** adopted shared tagged lookup and divmask logic. Each engine keeps its table layout and symbolic routes.

| Piece | Layout and invariant | Verdict |
| --- | --- | --- |
| Conventional F4 symbolic interning | The serial and shard merge maps store a monomial, its precomputed polynomial hash and its handle. Shards use the middle hash bits to leave bucket and tag bits available to the map. Each worker’s local index stores an eight-byte tagged candidate ID per occupied slot and checks equality against the candidates. The local index grows within caller-reserved capacity, with an overflow returned for budgeted allocation and retry. Handles are assigned in slice order or by shard prefix. | Share the local index’s tagged linear probe with sigf4. Keep capacity, handle assignment and the merge maps in conventional F4. |
| sigf4 monomial table | Run-wide IDs survive batch boundaries and table growth. Entries carry additive hashes, batch stamps and first-occurrence column IDs, with reducer history alongside them. The hashed index uses Fibonacci placement and the low hash half as its tag. The packed index uses exact exponent keys, supports addition with carry detection, and falls back to the hashed index when a key exceeds the packing limit. | Share the hashed lookup with conventional F4. Keep packed keys, additive multiplication, prefetch and run-wide metadata in sigf4. |
| Polynomial monomial map and set | Standard hash map and set over inline exponent keys with a rotate/XOR/multiply hasher. Polynomial arithmetic inserts and removes coefficients by key. It has no stable IDs, batch stamps or additive-hash requirement. Conventional F4 already uses the same hasher. | Keep the general map and set. Adopting either interner would introduce an ID store and different mutation semantics for polynomial arithmetic. |
| Conventional F4 divmask | A 32-bit mask uses per-variable thresholds calibrated from the input. Above 32 variables it assigns no bits. It counts potential rejections for diagnostics while the exact reducer search determines the answer. | Share the one-sided predicate and module, preserving the calibration and counters. |
| sigf4 divmask | A 64-bit mask uses fixed bands of exponent levels and covers the first 64 variables at high arity. It skips candidates in lead, signature and syzygy searches, with exact comparison for any candidate the mask admits. Equal signature indices are handled separately. | Share the one-sided predicate and module, preserving the fixed bands and active filtering. Unifying the bit layouts would change which rejections and work counts each engine records. |
| Symbolic preprocessing and dense workspace | Conventional symbolic closure chooses ordinary basis reducers and supports serial, level, team and interned routes. The signature closure also checks reducer admissibility and maintains per-run column IDs and reducer history. The signature dense workspace owns row reset and nonzero tracking for its pivot paths, and already delegates lane accumulation to the shared lane workspace. | Keep the closures and dense workspace separate. Keep conventional symbolic preprocessing for non-graded orders, adaptive fallback, and conventional options and budgets that require it. Any retirement of individual parallel routes needs its own dispatch and workload review. |

The shared probe accepts the caller’s home slot and tag, returns the existing ID on an exact
match, and returns the first vacant slot on a miss. Both indexes reserve zero for vacancy and
encode IDs as ID plus one. Each caller still controls insertion and growth.

The existing A/B pins cover this extraction. `test_batch_traces_are_pinned_across_families`
compares sigf4 batch traces and reduced bases against 12 committed digests, including a
parallel cascade row. `test_rejection_counts_by_mechanism_are_pinned` checks the Eco-7 and
Katsura-7 counts. `test_parallel_interning_matches_the_serial_closure` compares conventional
serial and interned rows. `test_adaptive_option_equals_conventional_f4_on_every_route` compares
reduced bases across the shipping dispatch routes. The mask unit tests separately cover
threshold calibration, sound rejection and the fixed mask’s per-level definition.
