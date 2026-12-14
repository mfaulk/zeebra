# Can shrinking the pending pair heap halve AIR memory? (#1938)

**Verdict:** rejected for the memory target. Including the extra lead
cache, queue storage fell more than tenfold on both chains. Yet the
original heap occupied only 29.875 MiB against about 1,856 MiB of
process peak on chain 1. Even eliminating it entirely would leave most
of that peak to explain. Keep the shipping queue.

**Measured at:** `4673cc51eb2ff554cf4f69d6e248f73231092dc2` with the
private prototype from `942d7f6d`, 2026-12-14 UTC. Apple M4 Pro, macOS
15.7.3 arm64, rustc 1.95.0. Release without LTO, one worker, unpinned
development runs. [Reproduction](../../research/1938-pairs/README.md)
and [per-batch records](../../research/1938-pairs/runs.jsonl.gz).

## Solver results with tracing off

| Input | Stock → slim RSS (MiB) | Paired RSS ratio (range) | Stock → slim wall (s) | Paired wall ratio (range) |
|---|---:|---:|---:|---:|
| AIR 1, BabyBear | 1,855.695 → 1,858.234 | 0.998 (0.971–1.029) | 1.412 → 1.385 | 0.982 (0.971–0.988) |
| AIR 2, BabyBear | 6,729.695 → 6,649.297 | 0.987 (0.980–0.994) | 6.976 → 6.784 | 0.972 (0.968–0.976) |
| Cyclic-7, M31 | 24.750 → 25.062 | 1.014 (0.695–1.417) | 0.129 → 0.128 | 0.998 (0.984–1.004) |

Each entry reports the median over four runs per arm. Ratios use the
median of the four paired slim / stock ratios. The two arms alternate
order and share a private heap wrapper. The RSS read includes startup
and compact catalog parsing. It precedes output rendering. Compare only
within this build. The input format differs from the [original AIR
profile](1909-air-chain-attribution.md).

Cyclic-7 keeps the full heap in both arms because the switch applies
only at N ≥ 300. It checks repeatability on an unchanged path. The
first adoption requirement was a chain-1 RSS ratio at most 0.50.
Every pair missed it. The planted MQ-20 guard and pinned bench-host
read have not run. These figures do not qualify a speed change.

## What moved

| Chain | Batches | Selected | Pushes / pops each | Slot changes | Stock → slim bytes per entry |
|---|---:|---:|---:|---:|---:|
| 1 | 49 | 1,217 | 9,230 | 140,749 | 3,824 → 48 |
| 2 | 97 | 2,448 | 18,786 | 300,325 | 7,400 → 48 |

The trace compares the array slots of all surviving pairs immediately
before and after each push and pop, including lazy deletions. It charges
a pair once when it changes index. Multiplying by entry size estimates
logical movement. It excludes temporary copies, allocation moves at
unchanged indices and traffic outside the heap. These counts cannot
attribute a sampled `memmove` to the queue.

| Chain | Peak slots | Stock heap | Slim heap | Slim heap + cached leads | Stock → slim logical movement |
|---|---:|---:|---:|---:|---:|
| 1 | 8,192 | 29.875 | 0.375 | 2.828 | 513.291 → 6.443 |
| 2 | 16,384 | 115.625 | 0.750 | 10.312 | 2,119.451 → 13.748 |

Sizes in MiB. Heap capacity includes unused slots. The prototype keeps a
separate append-only copy of the leading monomials so that a pop can
recreate the public pair. The table charges its vector capacity too.
The handled set, removed set, deferred pairs and update scratch are
unchanged. Selected batches still carry full pairs.

## Which fields determine the order?

In [pairs.rs](../../src/grobner/pairs.rs), `ScheduledPair::cmp` first
compares degrees. The default `DegreeThenLcm` then orders by the LCM's
derived lexicographic exponent-array order and the two basis indices.
The heap key needs no multiplier for that schedule.

- `SmallMultiplierDegree` and `LargeMultiplierDegree` use both multiplier
  degree accessors. Those sum the stored exponents.
- `SmallMultiplierMonomial` and `LargeMultiplierMonomial` compare both
  multipliers in the configured monomial order. The constructor breaks
  equal-degree ties in favor of the left multiplier.
- `ShortPair` and `LongPair` read the pair length. All schedules use the
  same final LCM and index tie-break.
- The debug invariant checker recomputes both multipliers. Derived
  equality and ordering on the public pair include them too. The
  prototype retains the public pair at the boundary and limits compact
  storage to the default schedule.

## Equivalence and limits

Each nonzero exponent becomes a word with the complemented variable
index in the upper 16 bits and the exponent in the lower 16. Words are
in increasing variable order, padded with zeros to six slots. At the
first unequal slot the earlier index wins because its exponent is
positive where the other vector has zero. At equal indices the larger
exponent wins. Any occupied slot exceeds padding. Thus the word array
has exactly the dense lexicographic order. The [width census](f4-exponent-width.md)
motivated six slots. This private runner refuses a seventh slot or
out-of-range index or exponent. Production use would require a fallback.

The [Gebauer–Möller update](1936-pair-update-lcms.md) still constructs
full pairs before insertion. Criterion B expands the compact LCM after
the degree test. On selection, the original constructor derives the LCM
and multipliers from the two stored leads. Because leads are immutable
at those indices, the public pair is identical. Stale pops discard the
entry directly.

Both AIR runs agreed at every selection before filtering, including
batch boundaries, pushes, pops, remaining entries and slot changes.
Forcing the compact heap even on small inputs in the quick equality
corpus reproduced 21,062 ordered selections in 3,230 batches across
the sweep. The corpus's basis comparisons passed on both arms. All
three measurement inputs and result digests matched #1939.
