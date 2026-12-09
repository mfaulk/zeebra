# Bounded degree-growth estimates on the M34 pilot (#1010)

**Verdict:** rejected as a memory predictor. Keep the model as an offline feature candidate for #1013.
**Status:** laptop study complete.

The conditional degree model comes within one degree on all 14 comparable
cells, but its affine width estimate is 1.59–124× the observed maximum F4
column count. The 14 cells cover four families and all are inhomogeneous.
Use the model as a candidate covariate for solver selection. A separate
held-out read would be needed before using it to set limits or select a route.

## Model and extraction cost

From the cached histogram of nonzero generator degrees, compute through degree
64 the coefficients of the formal series
`∏ᵢ (1 − t^dᵢ) / (1 − t)^n`. Take the first nonpositive coefficient as a
degree proxy. The series models homogeneous regular or semiregular behavior
under the corresponding assumptions. For inhomogeneous inputs this is a
hypothesis about the top homogeneous parts. The observed label is the largest
total degree among the critical pairs F4 processed, which also depends on
selection, reductions, and termination.

The proxy accepts at most 24 variables and 64 nonzero generators with degrees
from 1 through 64. Multiplying each factor in descending degree order takes
at most 64 coefficient updates per generator, or 4,096 per input. The model
abstains when the input exceeds these limits or the series has no crossing
through degree 64. At degree `d`, the complete homogeneous Macaulay
construction has `C(n+d-1,d)` columns and `Σᵢ C(n+d-dᵢ-1,d-dᵢ)` rows,
with out-of-range terms zero. The affine capacity is `C(n+d,d)`. These
formulas count complete constructions. F4 chooses a subset of the rows and
columns in each batch.

On the M4 Pro, the Python model plus capacity calculation took about 23.5 µs
median and 70.1 µs maximum per cell from the cached histogram. Each reading
is the median of seven batches of 32 calls. The maximum observed update
count was 1,515. Histogram extraction is charged in the size/degree baseline.
The runner checks the input digest and reconstructed histogram against #1009
where those frozen records overlap.

## Coverage and prediction error

The [pilot records](../../research/1010-degree-growth/pilot.jsonl) cover all
124 field cells of the M34 public catalog, including the 78 originally read
for #1009. The proxy returns a degree on 94 cells. Of the 30 abstentions,
28 had no crossing and two exceeded an input cap. Only two catalog cells
are homogeneous, both field twins of Raksanyi, and neither had a crossing.

We joined the existing exact conventional grevlex observations from #1192 by
catalog ID. Twenty cells have a completed observation, and fourteen also have
a model estimate. On those fourteen the signed error against maximum pair
degree is −1 throughout. Using the maximum input degree on the same cells
has median absolute error eight. The nested Schwarz and Chandrasekhar-H
rungs account for twelve of the fourteen cells. The join is a retrospective
overlap, so the apparent degree accuracy needs independent validation.

The affine capacity at the estimated degree exceeds actual maximum F4 columns
by a median 18.8×. Neither the one-degree error nor the width ratio supports
a stopping rule. The historical detector timings in #1192 already cover
positive-weight searches. This read takes up the degree and capacity
candidates. It adds no new weight or support-geometry extractor.

## Ablation for #1013

Use the same completed and censored solve records for every arm, with whole
families held out and field twins grouped. Start with size and degree,
then add incidence and linear rank. Add the capped grading and degree proxies
next, with an explicit abstention indicator, then add early observed matrix
rank and degree only after charging that work. Evaluate degree error and
coverage alongside held-out route regret and feature cost. Report errors
by family and keep budget stops as censored observations. The figures here
support testing the degree proxy in that ablation.

Reproduce with `python3 research/1010-degree-growth/study.py` from the repo
root. The work counts and input digests are deterministic. The laptop sample
times vary across runs.
