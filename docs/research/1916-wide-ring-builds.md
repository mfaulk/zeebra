# What the wide-ring builds bought on the AIR chain (#1916)

**Verdict:** adopted: six changes to conventional F4's bookkeeping take the Poseidon2 AIR chain basis at 8 workers to 2.09, 2.22, 2.28 and 2.47 times the v0.11.0 binary at heights 1 to 4, with the basis digests unchanged and the narrow guards inside 1.02. That is the milestone's Successful line on a development read; the Strong line (4 times) is not reached, and a seventh change was measured and left out.
**Measured at:** `f63e1d4fbc4242762c7059878083af75b6fd6317` (the tree before the builds) and the heads tagged `measured/1916-materialize`, `measured/1916-column-sort`, `measured/1916-pair-scan`, `measured/1916-team-setup-2`, `measured/1916-boxed-pairs`, `measured/1916-coprime-lcms` and `measured/1916-purge-pairs` (`82e9401fc6`, the head of the stack). `m34_matrix` built `--release --locked` from a `git archive` of each commit in an empty target directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`. Z0 is v0.11.0's pinned binary (`13aef68bbaa3`).
**Machine and mode:** the bench host (Threadripper PRO 5995WX), 2026-12-27. `tools/bench-job` in dev mode, **pinned beside other sessions**: CCDs 1 and 2 reserved, 8 workers on CPUs 8-15, arms interleaved with the order rotated, 9 repetitions. The ratios are paired per repetition and are the result; every wall here is a development figure. The publication read is still owed (§7).
**Records:** [`research/1916-wide-ring/`](../../research/1916-wide-ring/README.md) (`ab.jsonl.gz`, the two job manifests, `ab.py`).
**Issues:** #1916 (M46 package W, `docs/MILESTONE-WORKING-CORES.md` §3), #2339 (the point probe). The counts these builds follow are in [`1916-wide-ring-counts.md`](1916-wide-ring-counts.md).

## 1. The steps

The time is the Gröbner call `m34_matrix --task gb --engine adaptive` reports (`call_ns`). A cell
is the median over the repetitions of the earlier tree's time over the later one's in that
repetition, leaving out any attempt the job flagged. The last column is the lowest such ratio
over the narrow guards: Katsura-7, Cyclic-5 and Cyclic-7 over M31, Katsura-12 over BabyBear, and
(for the head of each job) dense MQ-20 over M31.

| Step | PR | Job | Height 1 | Height 2 | Height 3 | Height 4 | Guards, worst |
|---|---|---|---:|---:|---:|---:|---:|
| Kept leads by degree and support; only kept elements built | #2472 | `8b4c6687` | 1.365 | 1.412 | 1.572 | 1.477 | 0.999 |
| Column sort on support keys | #2508 | `8b4c6687` | 1.053 | 1.035 | 1.078 | 1.065 | 0.991 |
| Degree before the probe; support walks (not merged) | #2474 | `8b4c6687` | 1.001 | 1.051 | 0.942 | 1.017 | 0.996 |
| Setup on the caller's team | #2475 | `caeef028` | 1.112 | 1.157 | 1.006 | 1.153 | 0.987 |
| Pending pair behind a pointer | #2513 | `caeef028` | 1.015 | 0.994 | 1.050 | 0.993 | 0.993 |
| Coprime pair's lcm left unmerged | #2514 | `caeef028` | 1.024 | 1.056 | 1.020 | 1.065 | 0.995 |
| Deleted pairs purged from the heap | #2515 | `caeef028` | 1.263 | 1.214 | 1.302 | 1.274 | 0.985 |

Each step is measured against the tree before it, so the columns multiply down a job. The two
jobs meet at `main` with the first two steps merged.

- **Kept leads.** `minimal_materialized` built a polynomial for every basis element and then
  tested every pair of leads at full width. It now decides the kept leads from degree and a
  folded support mask, and builds only a kept element, from terms known to be distinct.
- **Column sort.** Matrix construction sorts a wide ring's columns on support keys, as the setup
  sort has since #2262.
- **Setup on the team.** The monic copy of each generator and each basis element's term sort run
  on the caller's workers when the input holds 8 MB of monomials. Height 3 gains least in both
  jobs that read it: 1.060 stacked on #2474's branch in the first, 1.006 here.
- **Pending pair behind a pointer.** A pending pair is three monomials, 3.7 to 14.5 kB. The heap
  entry keeps the pair boxed with its degree and indices beside it. On its own it is inside the
  noise except at height 3; it is in the stack because the purge rebuilds the heap.
- **Coprime lcms.** The sparse pair update merged the two supports for every older lead, 996,166
  merges a call at height 1. Disjoint support masks prove a pair coprime, and a coprime pair's
  lcm is never read, so only the 26,052 pairs that share a variable are merged.
- **Purge.** §2.

## 2. What the pair update was paying for

The pair update was 13% of the call in the counts note and did not move through the first four
steps, which made it 29% and 37% of the call at heights 1 and 2 by the research driver's stage
clocks. The first two attempts on it
guessed and were wrong; a count settled it. Criterion B walks the whole pending heap for each new
element, and a pair it deletes is only marked in a hashed set until its entry reaches the top:

| | Height 1 | Height 2 |
|---|---:|---:|
| Heap entries visited a call | 3,935,566 | 16,295,789 |
| already deleted | 3,501,410 (89%) | 13,951,275 (86%) |
| turned away by the degree test | 0 | 0 |
| live, and tested against the new lead | 434,156 | 2,344,514 |

So nine walk steps in ten were a hash probe that found a deleted entry. Rebuilding the heap
without its deleted entries, once they outnumber the pending pairs, took the pair stage from 95
to 32 ms at height 1 and from 454 to 155 ms at height 2, and selection (which popped the deleted
entries) from 8.6 to 1.1 ms and from 27 to 4.3 ms (stage clocks of the research driver, a loaded
host, development figures). `PairUpdateCounts` and the criterion counts are the same before and
after every step: no step changes which pairs are stored, removed or selected.

## 3. What did not hold

- **Reading the degree before the probe, and support walks where a monomial is made sparse**
  (#2474, not merged): 1.001, 1.051, 0.942 and 1.017. The table above is why the first half does
  nothing: the degree test never rejects on this system. The second half was not separated from
  it, and the pair read 6% slow at height 3.
- **A flag on each heap entry**, so that a walk probes the set only for an entry that was ever
  deleted: nothing at height 1 and about a tenth of the pair stage at height 2, because the
  probes were on deleted entries. The purge removes them instead. Not sent.
- **Writing a stored pair from the two supports** in place of `CriticalPair::from_leads`, which
  reads the leads and the lcm six times at full width: no change in the pair stage (9,230 pairs a
  call at height 1). Not sent.

## 4. Against Z0, and where the time is now

Z0 against the head of the stack (`82e9401f`), job `caeef02806b0`, milliseconds and the paired ratio:

| Row | `4d6333ae` ms | `82e9401f` ms | ratio | range | pairs | one digest |
|---|---:|---:|---:|---|---:|---|
| `babybear/poseidon2-air-chain-1` | 609 | 293 | 2.087 | 2.052 to 2.155 | 8 | yes |
| `babybear/poseidon2-air-chain-2` | 2,624 | 1,188 | 2.223 | 2.176 to 2.401 | 9 | yes |
| `babybear/poseidon2-air-chain-3` | 5,225 | 2,283 | 2.281 | 2.210 to 2.373 | 9 | yes |
| `babybear/poseidon2-air-chain-4` | 11,285 | 4,575 | 2.470 | 2.452 to 2.534 | 7 | yes |

The narrow guards over the four later steps together, `main` (`0c7f205a`) against the same head:

| Row | `0c7f205a` ms | `82e9401f` ms | ratio | range | pairs | one digest |
|---|---:|---:|---:|---|---:|---|
| `m31/katsura-7` | 3.21 | 3.19 | 1.002 | 0.890 to 1.172 | 8 | yes |
| `m31/cyclic-5` | 1.24 | 1.25 | 0.993 | 0.975 to 1.013 | 9 | yes |
| `m31/cyclic-7` | 75.67 | 76.39 | 0.991 | 0.972 to 1.006 | 9 | yes |
| `babybear/katsura-12` | 364 | 363 | 1.009 | 0.988 to 1.019 | 9 | yes |
| `m31/mq-dense-20-s20` | 19,953 | 19,875 | 1.001 | 0.996 to 1.012 | 9 | yes |

`main` before the builds read 0.992 to 1.006 against the Z0 binary on the four rows in the first
job, as it should: nothing under `src/grobner` differed.

A profile of the head of the stack at height 2 (`perf record -e cycles:u`, all threads, the
call's share taken by differencing runs of one and six calls; a development profile):

| Share of the call's cycles | |
|---:|---|
| 24% | `memmove`: terms carried as full-width monomials, 2.4 kB each at this height |
| 12% | the lead scan of each generator's term map, on the team |
| 11% | kernel, mostly page faults of the same copies |
| 11% | the support-key sorts, setup and columns |
| 6% | the pair update |
| 5% | indexing a new element's terms for the reducer search |
| 4% | the dispatcher's own loop |
| 3% | iterating term maps |
| 2.5% | the reducer search |

Cycles on eight threads overweight what the team shares out, so the two team rows are less of the
wall than of this column. The stage clocks at the same head put setup at 21 to 22% of the call,
symbolic preprocessing at 14 to 17% and the pair update at 13 to 17%. What is left is no longer a
scan that can be skipped: it is that a term of a wide ring is carried, copied and hashed at the
ring's width. The step that would move the 4 times line is a sparse term for wide rings in
`src/poly`, or in the basis elements alone; #2339 names the first as its second candidate, and
#2522 holds both.

## 5. The point probe (#2339)

#2339 asks whether the one-point probe's two remaining reads of the dense input are worth a
build. Its first candidate, both passes on the caller's team, is PR #2517: the copy of each
generator to (variable, exponent) lists and the final substitution of the point, with the worker
count F4's setup uses, so a narrow system runs the code it ran before. Its A/B is job
`054700c0cdbd` (`--task point`, the same rows less MQ-20), and the figure and the decision are
recorded in that PR and on the issue, not here. The second candidate is #2522's.

## 6. The instrument

The `research-wide-ring` feature, `src/grobner/wide_census.rs`, its `cfg` sites, its set in
`tools/ci-research.sh` and `examples/wide_ring_counts.rs` are deleted with this note, as
*Retiring a research instrument* asks. The last commit that carried them is
`4110063b4b67f47ec54ebbfd27690141dda524e1`; `measured/1916-purge-pairs` carries them with every build in place.

## 7. Reproducing, and the read still owed

```bash
# The tables of this note, from the committed records:
python3 research/1916-wide-ring/ab.py table research/1916-wide-ring/ab.jsonl.gz caeef02806b0 z0 purge-pairs

# The publication read: Z0 against a build of main, heights 1 to 4, 8 workers.
git archive <commit> | tar -x -C <empty dir> && cd <empty dir>
RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked --example m34_matrix
python3 research/1916-wide-ring/pinned_manifest.py <path to m34_matrix> <commit> > manifest.json
tools/bench-job submit --unattended manifest.json
tools/bench-job report <job-id> --baseline z0 --bound 1.02
```

The two development jobs were submitted from manifests kept under
`research/1916-wide-ring/jobs/`. A dev-mode ratio beside other sessions is publishable as a
paired ratio; the milestone's line is stated on walls, which need the publication read.
