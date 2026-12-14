# #1909: grobx's lead on the AIR chain basis is per-monomial bookkeeping, not work, elimination or route

**Verdict:** reference: no-go on the next plan's build as #1909 framed it (a basis-speed build for sparse structured systems); go on a narrower one. Neither work, nor elimination throughput, nor route accounts for the gap. On `poseidon2-air-chain-1@babybear` conventional F4 and grobx's plain F4 do the same algorithm at the same size: 49 batches, about 1,200 pairs, the same largest matrix (4,416 × 6,547), and degree 3 at most. Zeebra's elimination takes 21 ms of a 2.07 s call. The gap is the cost per monomial of everything around the matrix: the reducer search in symbolic preprocessing, the pair update and the term sorts. Each of these walks a dense `[u32; N]` exponent vector, and N is 314 here. From chain 1 to chain 2 the work doubles but N also doubles, and the ratio to grobx rises from 83× to 173×. The build this supports is wide-N monomial handling in conventional F4's bookkeeping (§5), not a different engine.

**Status:** laptop stage, 2026-12-12. The bench host's throughput read is [`m43-c-throughput.md`](m43-c-throughput.md): the verdict stands there, at 17× and 30× against grobx's default engine at one worker.

**Measured at:** Zeebra `d048561f` (`main`), `m34_matrix` and `air_chain` built `--release --features research-sigf4` with thin LTO and 16 codegen units, rustc 1.95.0. grobx 0.202.1 at `0ac297af`, through a scratch probe (`research/1909-air-chain-attribution/probe/`) built against the driver's lockfile and toolchain under the same profile. A development laptop (Apple M4 Pro, 48 GiB), unpinned, macOS 15.7.3: **development figures**. Chain 1 is three alternating repetitions per arm; chain 2 is one attempt per arm.

**Records:** [`research/1909-air-chain-attribution/`](../../research/1909-air-chain-attribution/README.md).

**Issue:** #1909, M43 package C ([`MILESTONE-PARALLEL-FRONTIER.md`](../MILESTONE-PARALLEL-FRONTIER.md) §4). Follows [`1855-grobx-air-chain.md`](1855-grobx-air-chain.md).

## 1. The arms

Both rows are as `tools/campaign_manifest.py catalog` builds them from the pinned Plonky3 export (normalized input digests `04377913…` and `8db9b1d7…`). Every arm computes the reduced grevlex basis at one worker, which is 314 or 612 linear elements, one per variable.

- **Zeebra, conventional F4**: `m34_matrix --engine f4 --task gb --stages`. This is the route package R adopts for this family (`sparse_cubic`, #1878, #1895).
- **grobx, plain F4**: `echelon` off, `signatures` off, `exact_reduction` on. This is the engine closest to Zeebra's arm.
- **grobx, default with exact reduction**: `echelon` on and `signatures` on, as `grobx-driver` runs it. That is the configuration #1855 compared.
- Two more grobx arms change one switch at a time: echelon only, signatures only, and exact reduction off (`grobx.jsonl.gz`).

## 2. Time

Call seconds at one worker. Chain 1 is the median of three runs (spread under 1%); chain 2 is a single run.

| Row | Zeebra F4 | grobx plain | grobx default | Zeebra ÷ plain | Zeebra ÷ default |
|---|--:|--:|--:|--:|--:|
| chain 1 (314 variables) | 2.066 | 0.0250 | 0.0636 | 83 | 32 |
| chain 2 (612 variables) | 14.69 | 0.0851 | 0.1985 | 173 | 74 |

grobx's own switches cost it time on this family. Substituting the linear generators (`echelon`) and the signature run each make grobx slower, and its plain F4 is its fastest arm: 0.025 s against 0.032 s with echelon off and signatures on, 0.038 s with signatures off and echelon on, and 0.064 s with both on. So no preprocessing step and no criterion explains the gap. The same holds at 8 workers: grobx's times do not change, and Zeebra's call is 1.83 s.

Peak process RSS: Zeebra 2.97 GB on chain 1 and 13.7 GB on chain 2 (`/usr/bin/time -l`, including the harness's JSON parse). grobx: 27 MB and 59 MB (its report's `process-rss-peak`).

## 3. Work

Totals over the run. grobx's figures are sums of the `round` lines in its report (`grobx_sum.py`); Zeebra's are `m34_matrix`'s always-on counters.

| | Zeebra F4, chain 1 | grobx plain, chain 1 | Zeebra F4, chain 2 | grobx plain, chain 2 |
|---|--:|--:|--:|--:|
| Batches (rounds) | 49 | 49 | 97 | 97 |
| Pairs reduced | 1,217 | 1,185 | 2,448 | 2,384 |
| Reductions to zero | 120 | 87 | 240 | 174 |
| Matrix rows, all batches | 13,591¹ | 11,748 | 27,197¹ | 23,511 |
| Initial nonzeros, all batches | 539,516 | 387,658 | 1,091,707 | 787,452 |
| Largest matrix | 4,416 × 6,547 | 4,416 × 6,547 | 4,416 × 13,093 | 4,416 × 13,092 |
| Highest degree | 3 | 3 | 3 | 3 |

¹ Reducer rows plus two rows per pair. This is an upper bound, because Zeebra's counters do not give the pair rows after deduplication.

The work is within 1.4× on every count, and it grows the same way on both sides from chain 1 to chain 2. grobx's default arm does less work than its plain arm (1,005 pairs and 255,905 entries on chain 1), yet it takes longer. Work is not where the 83× comes from.

## 4. Where Zeebra's call goes

The stage clocks (`--stages`), in seconds:

| Row | Call | Symbolic | Construction | Elimination | Extraction | Interreduction | Not in a stage clock |
|---|--:|--:|--:|--:|--:|--:|--:|
| chain 1 | 2.04 | 0.49 | 0.03 | 0.021 | 0.17 | 0.10 | 1.23 |
| chain 2 | 14.69 | 5.85 | 0.13 | 0.064 | 0.76 | 0.48 | 7.41 |

Elimination is 1.0% and 0.4% of the call. Most of the unclocked time sits between batches. macOS `sample` on the same binary splits the call as follows (`sample.txt.gz` and `sample2.txt.gz`, share of the call's samples):

| Site | chain 1 | chain 2 |
|---|--:|--:|
| Symbolic preprocessing (`symbolic_preprocessing_seeded`) | 23% | 40% |
| of which the reducer search (`MonicBasis::find_divisor_with`) | 15% | 34% |
| of which zero-filling the quotient inside that search (`memset`) | – | 18% |
| The pair update (`PairQueue::push_pairs_from_leads`) | 27% | 32% |
| Sorting a new element's terms (`MonicBasis::push`) | 11% | 7% |
| A second term sort in the F4 loop (site not resolved) | 10% | 5% |
| Row extraction (`MacaulayMatrix::sparse_row_polynomial`) | 8% | 5% |

Three mechanisms account for these shares:

- **The reducer search scans the whole basis and builds a full quotient at every step.** Under
  the shipping `ReducerSelection::FirstApplicable`, `find_divisor_with` tries basis elements in
  index order. For each one, `Monomial::checked_div` writes all N exponents of a quotient before
  it knows whether the division succeeds. #1411 removed the early exit so that the loop
  vectorizes, which pays at the small N it was measured on. At N = 612 every failed test writes
  2.4 KB. No divisibility
  mask filters the scan: `F4Options::measure_divmask` only counts what one would decide.
- **The pair update** forms each new pair's lcm and runs the criteria on full-width monomials, so
  its cost grows with the number of pairs times N.
- **Sorts and hashes** compare by `grevlex`. It sums all N exponents for the degree, then walks
  them from the end. A monomial is 1,256 bytes at N = 314, and every move copies all of it
  (`memmove` is 10% of chain 2's samples).

grobx holds the same monomial in 8-bit lanes: 314 bytes, with its total degree stored beside it, a 128-bit grevlex key and a 128-bit support mask (`src/monomial.rs` at `0ac297af`). Its F4 rounds reach the same matrices (§3).

From chain 1 to chain 2 the work doubles and Zeebra's symbolic stage grows 12×: twice the queries, each scanning twice the basis, at twice the width. grobx's call grows 3.4×.

## 5. Go or no-go

- **No-go: a basis-speed build for sparse structured systems** in general, which is how #1909
  framed the question. Zeebra already runs the right algorithm at the right size.
- **Go: wide-N bookkeeping in conventional F4**, as one bounded build with counts first. In
  order of expected yield on this row:
  1. A divisibility test that writes nothing until it succeeds, plus a support or divmask
     prefilter on the reducer scan. #585 rejected the mask because the search was 2.5% to 4.7%
     of symbolic on Katsura-6, Katsura-7 and Cyclic-5. It named a larger share as what would reopen the question
     (`msolve-implementation.md` §4 H2). Here the search is 15% and 34% of the whole call.
  2. Monomials with their degree cached, and narrower exponents where the input allows, in the
     pair queue and in the term sorts. This is #268 (H12), which now has a row on which it is
     not marginal.
- **Gate for the build:** chain 1 and chain 2 under `sparse_cubic`. Every digest must be
  unchanged, and a small-N guard (Katsura-7, Cyclic-5, MQ-20) must stay within 1.02×, because
  the #1411 vectorization is the reason the current form wins at small N.

## 6. What this does not say

- These are laptop figures. The 17× and 38× in #1855 were bench-host basis times of grobx's lex
  route at 16 workers, which includes its FGLM. The ratios here compare grevlex at one worker
  and are a different quotient. The bench host's throughput read would pin the ratios and the
  shares. It is not needed for the verdict, because elimination is at most 1% of the call
  either way.
- Package R's other row, Poseidon2 at KoalaBear (2.5× in #1878), was not read. It has 48
  variables, so this mechanism should be much weaker there.
- The `sample` shares come from one profiled run per row, and inlined callees fold into their
  callers.
