# #2750: grobx's monomial, reducer and pair structures against Zeebra's on the AIR route

**Verdict:** reference; nothing is built here. Monomial width is not what separates the engines. On the AIR chain Zeebra's sparse key (8 × `u32`, 32 bytes) is smaller than grobx's `Dense8` monomial (one byte per variable, 314–1,208 bytes). The difference is how many times each batch touches a monomial, and what it keeps monomials in. grobx keeps one run-wide table of `u32` ids. It stamps each id with the round and the column on the table entry, so a column is never hashed, copied or rebuilt at full width. Pairs live in flat arrays with a free list. Every scan is of `G_min` alone (the elements that no other element makes redundant), through support-bit indexes. Zeebra, as it ships on `Shipping(SparseCubic)`, still has four such differences. (1) The pair update and the reducer search visit every element ever inserted, not the 314–612 that stay minimal. Criterion B walks the whole pending heap, with a SipHash probe and a pointer dereference per pair. (2) Each batch writes every column at full width twice and reads it at full width three more times, between the sparse closure and extraction. (3) The reducer is the first applicable element in index order, not the sparsest member of `G_min`, and no tail is reduced between rounds. #1909 measured 1.39× grobx's matrix nonzeros. (4) No reducer row is reused from the previous round. Four builds are ranked for M49 in §3. The first three act on the stages that were 15%, about 25% and (as work) 40% of the last clocked AIR call.

**Status:** laptop stage, 2026-12-31: source reading only, no timing claims. Every stage share and count below is quoted from the note it cites; the 727 and 1,494 scan steps per query in §2.2 are division on #2148's kept counters.

**Measured at:** not measured here — source read at Zeebra `1370c32f43aea1344d62aba9e68013cca2d20358` (`main`) and grobx 0.202.2 `4062aef6` (the pinned comparand, `~/.cargo/git/checkouts/grobx-7a19cad9561ea7fd/4062aef/`). grobx references are `src/…:LINE` at `4062aef6`; Zeebra references are at `1370c32f`. `src/grobner/f4` has not changed on `main` since M48's final tree `f68e790b` except for test-only commits.

**Issue:** #2750. Follows [`1909-air-chain-attribution.md`](1909-air-chain-attribution.md), [`2148-air-gap.md`](2148-air-gap.md), [`2157-air-options.md`](2157-air-options.md), [`m48-w-air-small-heights.md`](m48-w-air-small-heights.md), [`2522-sparse-basis-terms.md`](2522-sparse-basis-terms.md) and [`m48-i-integration.md`](m48-i-integration.md) §4 (Zeebra 1.61–2.41× behind grobx at heights 1–4, 8 workers).

## 1. What was read

- **grobx:** the plain F4 run over GF(p) (`Options::signatures` off, `src/lib.rs:694-719`), which is grobx's fastest arm on this family (#1909 §2). `exact_reduction` only sets `draws = None` (`src/f4.rs:44-55`, `147-156`) and changes none of the bookkeeping below. The round loop is `rounds`, `src/f4.rs:126` (loop `165-258`).
- **Zeebra:** conventional F4 as `Shipping(SparseCubic)` runs it (`src/grobner/sigf4/dispatch.rs:446-450`). That is `F4Options::recommended` (`src/grobner/f4/options.rs:168`), with `PairCriteria::ALL`, `sparse_leads` (`options/pairs.rs:104-112`), `ReducerSelection::FirstApplicable` (`options/reduction.rs:678`; the AIR rows are cubic, so `dense_quadratic_fewest_fl` does not switch it, `:803-807`), and above 32 variables `sparse_symbolic`, `ordered_row_insert`, `indexed_term_sort` and `sparse_basis_terms`.

## 2. Side by side

### 2.1 Monomials

| | grobx | Zeebra |
|---|---|---|
| Storage | `Dense8` exponents packed into `u64` words, total degree ≤ 127; restarts in `Dense16`/`Dense32` on overflow (`src/monomial.rs:261-304`, `331`) | `Monomial<N>` = `[u32; N]` (`src/poly/multivariate/monomial.rs:14-18`). Above 32 variables the closure, the basis terms and the new rows use `SparseKey`, ≤ 8 `variable << 16 \| exponent` entries (`src/grobner/f4/sparse_symbolic.rs:28-32`) |
| Where a monomial lives | One table per run, struct of arrays by `u32` `MonoId`: words, `degree`, `hash`, 32-bit `mask`, `support`, and `Seen { stamp, column }` (`src/table.rs:221-257`, `2247-2257`). Compacted at a round's end after growth (`src/f4.rs:255-257`, `src/table.rs:1710`) | No run-wide table. Each batch builds its own `HashMap<SparseKey, handle>` (`sparse_symbolic.rs:365`). Leads are kept full width (`src/grobner/f4/mod.rs:1229`), and so are pair lcms (`src/grobner/pairs.rs:45-71`) and batch columns (§2.4) |
| Hash | Σ r_v·e_v over a random multiplier per variable (`src/table.rs:2170-2191`), so a product's hash is a sum (`:589`, `:1018`) and a quotient's a difference (`:1266-1271`). Slots are `tag << 32 \| id`, linear probing over a 3-slot window (`:24-47`, `:2431-2530`) | Rotate–xor–multiply over every byte (`monomial_hash.rs`: `MonomialHasher`). 4N bytes for a full-width key and 32 bytes for a `SparseKey`. Nothing is carried from a factor to its product |
| Order | `grevlex_key`: degree, then the complemented lanes, in a `u128`, built for a sort and then dropped (`src/monomial.rs:791-810`, `src/sort.rs:139-197`) | `SparseKey::cmp_in` on the entries (`sparse_symbolic.rs:151-165`). The column sort rebuilds support keys from the full-width columns (`src/sorting.rs:38-54`, `220-260`) |
| Round-local marks | `enter_seen`: a stamp compare gives "new to this round", and the local column is written on the table entry (`src/table.rs:2274-2291`). `Table::open` increments the round and clears nothing (`:389`) | A fresh hash map per batch, plus the full-width `covered` set (`src/grobner/f4/symbolic.rs:1690`) |

### 2.2 The reducer search in symbolic preprocessing

| | grobx | Zeebra |
|---|---|---|
| Candidates | `G_min` only. `Divisors` is rebuilt each round, sorted by term count with ties to the oldest (`src/divisors.rs:44-106`; built at `src/waves.rs:510`). An element leaves `G_min` when a new lead divides its lead (`src/poly.rs:370-442`, `478-557`) | Every element ever inserted, in index order (`sparse_symbolic.rs:309-330`). Nothing is ever removed: `undivided_leads` runs only after the loop (`mod.rs:1671-1689`) |
| Filter | 32-bit masks tested 8 at a time into a candidate bitset, then a SWAR borrow test (`src/table.rs:2202-2245`, `src/monomial.rs:674-682`). Past 64 variables the members are filed by support bit (`src/divisors.rs:30-32`, `133-149`) | A 128-bit folded support mask, one element at a time, then `SparseKey::checked_div` (`sparse_symbolic.rs:317-327`) |
| Rule | Fewest terms, so the first hit in the sorted list is the rule's answer (`src/divisors.rs:108-129`) | First applicable. The sparse closure serves no other rule (`symbolic.rs:1139-1143`) |
| Scan length | ≤ \|G_min\| | 17,148,562 steps over 23,594 queries on chain 1, and 72,345,703 over 48,412 on chain 2: **727 and 1,494 per query**, about half of the 1,412 and 2,822 elements (#2148's `staged.jsonl.gz`, `divmask` counters; the sparse closure counts identically) |
| Walk | `m.monomials` from a head index, with leads entered first so they are never searched (`src/waves.rs:1749-1793`, `src/matrix.rs:1151`) | The same FIFO over the arena (`sparse_symbolic.rs:396-425`) |
| Row products | `row_products_in`, compiled per word count: one word add and one hash add per term, then a probe. Each product is written as a **local column index**, and a miss alone writes a monomial (`src/table.rs:914-1040`, `src/matrix.rs:1625-1672`) | `SparseKey::mul` and a 32-byte hash insert per term (`sparse_symbolic.rs:404-411`) |
| Reuse | A reducer row with the same (element, multiplier) in the previous round's matrix is taken as built (`src/matrix.rs:145`, `475-504`, `1042`) | None on this route: the sparse closure runs only with `CacheMode::Off` (`symbolic.rs:1886-1890`) |

### 2.3 Pairs

| | grobx | Zeebra |
|---|---|---|
| Record | `Pair { i, j, lcm: MonoId, degree, sugar }` in a `PairSet` of parallel arrays. The lcm's words sit inline, the complemented lcm mask is kept per place, and a `holes` free list recycles dead places (`src/pairs.rs:36-42`, `176-219`). The lcm is interned only when a selection takes the pair (`:175`) | `CriticalPair` with `lcm`, `larger_multiplier` and `smaller_multiplier` at full width (3 × 4N bytes), boxed inside a `BinaryHeap` entry (`pairs.rs:45-71`, `571-600`, `1565-1577`). Lazy deletion through `removed: HashSet<(usize, usize)>`, on std's SipHash (`:869`, `1609-1621`) |
| Which elements a new lead pairs with | `G_min`. Past 32 variables only the members that share a support bit with the lead, found through a bitmap index, so coprime members are never visited (`src/pairs.rs:2143-2150`; the unindexed scan is `2071-2100`) | Every older element, `0..added`. Each visit costs a mask test and four scratch pushes (`pairs.rs:1432-1448`): 996,166 and 3,980,431 visits on chains 1 and 2 (#2148 §3) |
| Criterion B | A scan of the dense `u32` complement array, 8 at a time, or past 32 variables the intersection of the index's sets for the lead's support bits (`src/pairs.rs:1580-1626`, `1628+`) | A walk of every heap entry. Each one costs a SipHash probe of `removed`, and, unless the lead's degree exceeds the pair's, a dereference of the box into a full-width lcm (`pairs.rs:1452-1486`) |
| Criteria M and F | Over P1 after a counting sort by degree, with kept single-variable colons held as masks (`src/pairs.rs:2285-2405`, `2418`); a divided lead keeps one pair (`:1842`, `:1905`) | Over the same P1, with degree and mask prefilters; F at insertion (`pairs.rs:1488-1545`) |
| Selection | A linear pass for the least sugar, a sort by key, and the lcms interned from the inline words (`src/pairs.rs:3621-3736`) | Heap pops of boxed pairs. The chain criterion tests every lead against each selected pair (`pairs.rs:2075-2096`) |

### 2.4 Matrix rows

| | grobx | Zeebra |
|---|---|---|
| Columns | Round-local indexes written during preprocessing. The round's monomials are sorted once by `u128` key, or merged with the kept matrix's, and each final column is written into `Seen.column`; no monomial → column map exists (`src/matrix.rs:1224-1314`, `1464`, `1502`) | The closure turns every key into a full-width `Monomial<N>` (`sparse_symbolic.rs:428`), and `covered` receives full-width reducer leads (`:429`). Construction re-derives support keys from those and copies them into a second full-width `columns` vector (`macaulay.rs:243-256`, `sorting.rs:38-54`) |
| Row storage | `u16` column entries up to 2^16 columns, `u32` past that (`src/columns.rs:36-52`). Coefficients are the element's, never copied (`src/matrix.rs:45-48`) | `Vec<(usize, F)>` per row, with coefficients copied from the store (`macaulay.rs:262-289`) |
| Pivot / new-row test | On the table entry | A full-width hash probe of `leading_monomials` per column and per row lead (`reduction.rs:372-379`, `592-595`) |
| Extraction | `Reduced::poly` rewrites each local column to its `MonoId` in place, already in order, with no sort and no hash (`src/matrix.rs:1681-1698`, `src/sweep.rs:21-26`) | `SparseKey::of(&columns[c])`, a full N-exponent scan per column read (`reduction.rs:721-738`) |
| Lifetime | `Buffers` keeps the last matrix for reuse, drops unused kept rows and compacts (`src/matrix.rs:645`, `968-1078`) | Rebuilt per batch |
| Between rounds | `tails` re-reduces `G_min` whenever a degree-1 member joins it, over members whose tails a new lead divides (`src/f4.rs:1057-1101`, `1141-1251`) | Nothing until the final interreduction (`mod.rs:1319-1350`) |

At chain 2's largest batch (13,093 columns, N = 612) the two full-width writes come to 64 MB, and there are three full-width reads besides. grobx keeps ≤ 612 bytes per distinct monomial, in one place for the whole run.

## 3. Ranked differences, each one M49 build

Stage shares come from the last clocked reads. [`m48-w-air-small-heights.md`](m48-w-air-small-heights.md) §2 is height 2 at 8 workers before #2522 (1,049 ms). Of that call, pair update was 157 ms, symbolic 152, extraction 141, basis update 72, elimination 63, construction 53 and setup 206. #2522 then took the call to 632 ms, mostly out of setup and extraction; no stage split was taken after it. [`2157-air-options.md`](2157-air-options.md) §5 is height 3 at one worker with all four options (5.66 s): pairs 1.01 s, 18%. Shares "after #2522" below are those same milliseconds over 632 ms, which is an inference.

| Rank | Difference (§) | Stage it acts on | Share it could explain | Build | Count gate before timing |
|--:|---|---|---|---|---|
| 1 | Pair update over every element, and criterion B over the heap with SipHash probes and boxed full-width lcms (2.3) | pair update, selection | 157 ms: 15% of the pre-#2522 call, about 25% after; 18% at height 3 | Keep a `G_min` list (redundant elements leave it when a new lead divides theirs, as `src/poly.rs:478-557`). Pair a new lead only with members that share a support bit, through a per-variable index. Hold pending pairs as flat arrays (degree, folded mask, sparse lcm) with a free list, and run B as a mask scan; drop `removed` and the box | visits per insert equal to the P1 size (today, `added`); B tests per insert; pairs and basis digest unchanged |
| 2 | Columns written and read at full width five times per batch (2.1, 2.4) | symbolic (materialization, `covered`, pair-row seeding), construction, extraction | symbolic 152 + construction 53 ms = 20% of the pre-#2522 call and about a third after; plus extraction's remainder | Keep the batch on `SparseKey` from the closure through extraction. Columns as keys, sorted on the keys; `covered` and the pivot test as a key set or a per-handle flag; pair lcms and pair-row multipliers as keys. Write full width only for output | full-width monomials written per batch → leads only; rows, columns and digest identical |
| 3 | The reducer is the first applicable element in index order, not the sparsest `G_min` member, and there is no tail reduction between rounds (2.2, 2.4) | work: every per-term stage | #1909 §3: initial nonzeros 539,516 against 387,658 (1.39×), rows ≤ 1.16×, pairs 1,217 against 1,185 | Two builds. (a) `FewestTerms` over `G_min` inside the sparse closure, which today serves first-applicable only. (b) `tails`: when a linear lead joins, reduce the tails of the members it divides. Take (a) first: it is an existing rule on a new path | matrix nonzeros and rows per batch against grobx's `round` lines (#1909's probe); basis digest unchanged |
| 4 | No reducer row reused from the previous round (2.2) | symbolic, construction | bounded by the rows reused; not counted on this route | Let the sparse closure read a keyed row cache, as `CacheMode` does on the full-width path | `reducer_rows_reused` over `reducer_rows` |

Folded into rank 1, not separate builds:

- **The reducer scan length** (727 and 1,494 steps per query) falls to |G_min| once the list exists. After #1937 the search was 0.6–0.8% of the call (#2148 §4), so alone it is not worth a build.
- **Pair records** move 3 × 4N bytes per pair (#2148: 35 and 139 MB). #1938's memory premise failed there, but the bytes are inside rank 1's walk.

Nothing to build:

- **Monomial width.** Zeebra's key is already narrower than grobx's lanes above about 32 variables. #268's packed keys and #1942's run-wide ids stay rejected ([`f4-hash-reuse.md`](f4-hash-reuse.md): 43.5% of hash calls re-seen, against a 50% gate). grobx's run-wide table is not where its speed on this row comes from. What matters is that a column is a 4-byte id with a stamp, and rank 2 gets that within one batch without interning.
- **Setup and the dispatcher's scan** are input-side and not grobx structures. #2522 and #2642 (merged after the final tree, `07cb6579`) address them.

**Guards for every rank:** the AIR chain's digests at heights 1–4, and #2590's guard protocol on the narrow rows (Cyclic-7, Katsura-11, planted MQ-20). Ranks 1, 2 and 4 install above 32 variables only, as `sparse_leads` and `sparse_symbolic` do. Rank 3(a) changes the rows, so it needs the full guard read.

## 4. Limits

- Source reading. No share here has been measured after #2522. The first M49 step for ranks 1 and 2 is a `--stages` split at the current tree.
- The grobx side was read for the plain run. The default run (signatures on) shares the table and matrix code but not the pair set.
- The work gap in rank 3 is #1909's at `d048561f` and grobx 0.202.1. Neither engine's pair, row or nonzero count on this row has been re-read since.
- grobx's table-compaction threshold and its restart into a wider format were not traced. Neither is reached on the AIR chain: its degree is at most 3.
