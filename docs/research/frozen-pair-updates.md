# Can conventional F4 update pairs against a frozen basis? (#1955)

**Verdict:** reference: a census or count, not a switch ([`m45-a-baseline.md`](m45-a-baseline.md) §4). Measure the two AIR chains and Cyclic-8 at 32 workers first. At eight workers the pair update and selection took 21–31% on those rows and under 0.4% on the other two.

**Measured at:** `0a01386ff78f8f482323c10ce9f3573ce59db2fa`, 2026-12-13.
Apple M4 Pro, macOS 15.7.3, rustc 1.95.0. Release with LTO off and
`research-sigf4`. Unpinned development runs, one timing per input.
[Reproduction and records](../../research/1955-frozen/README.md) ·
[Per-batch counts](../../research/1955-frozen/tables.md).

## Eight-worker screen

| Input | Update / wall | Selection / wall | Frozen survivors lost | New–new survivors |
|---|---|---|---|---|
| Cyclic-8, M31 | 26.90% | 0.20% | 4,801 / 10,264 | 3,146 |
| Poseidon2 AIR chain 1, BabyBear | 19.64% | 1.28% | 879 / 3,637 | 5,169 |
| Poseidon2 AIR chain 2, BabyBear | 29.46% | 1.25% | 1,782 / 7,370 | 10,608 |
| Katsura-12, M31 | 0.38% | 0.008% | 7,394 / 18,873 | 10,267 |
| Poseidon2 RF2 RP3 seed 0, Goldilocks | 0.13% | 0.002% | 8,526 / 16,944 | 8,369 |

On AIR chain 2 the update alone took 1.94 s of 6.59 s. Selection took
83 ms. Cyclic-8 shows the same concentration in the update. Poseidon2 RP3
took 147 s, of which the two operations together took only 188 ms.

The effect of interactions looks small relative to all candidates but large
relative to the output. On chain 2 only 1,782 of 3,711,476 old–new candidates
change fate. That removes 24% of the 7,370 pairs an independent update
would keep. The 10,608 surviving pairs between new elements outnumber the
5,588 surviving old–new pairs. No row gained an old–new pair in this sample.
A small fraction of changed decisions alone gives no bound on the time
required to resolve them.

## How much does another insertion change?

For each nonempty matrix, let B be the basis size immediately before
inserting its k candidates. Count Bk pairs joining a new lead to an old
lead and k(k−1)/2 pairs joining two new leads. The initial N leads contribute
N(N−1)/2 candidates to the engine's LCM total. The
tables exclude this seeding step, which belongs to setup.

For each new lead independently, append just that lead to the B old ones
and run the current [Gebauer–Möller update](1936-pair-update-lcms.md)
on an empty queue. Map the temporary index B back to its real basis index.
This reproduces the old–new candidates and the M and F filters without
any other insertion from that batch. The empty queue is sufficient because
criterion B only deletes already pending pairs. Its deletions of old–old
pairs depend on the lead being inserted and the two old leads alone.
Multiple new leads can delete the same old pair without changing its fate.

Compare the union of those independent outputs with the old–new part of
the actual live queue after the entire batch. **Lost** counts pairs only
in the independent set. **Gained** counts pairs only in the actual set.
The symmetric difference counts changed decisions, including later deletions
by criterion B. It cannot identify redundant witnesses that lead to the same
decision. **Internal** counts surviving new–new pairs separately. None can
appear in the independent outputs.

The [per-batch tables](../../research/1955-frozen/tables.md) give both
denominators. Every trace checks the LCM total against the sum of candidates
plus seeding. The comparison covers insertion through the end of the batch.
Selection can still reject a surviving pair later.

## Timing scope

The [stage clocks](1935-f4-remainder-clocks.md) measure the update after
each insertion and the selection of the next batch. Their sum divided by
the whole forced conventional solve is the issue's share. Selection-time
criteria are reported separately. Each time comes from one development call
with the trace disabled. The two trace runs per input also compare ordered
pair indices before and after selection filtering and the sorted pending
set after each matrix. The traces matched across all 235 matrices.
All three runs per input produced the same ordered output digest. The independent outputs are observations only
and never feed the solver.

## Remaining gate

The 10% threshold on two rows applies at 32 workers. These laptop timings
prioritize that measurement. They do not establish how the numerator or
the rest of each solve scales. Keep the existing update and defer a parallel
design until the bench-host run. Any candidate must reproduce the pending
sets and ordered selections, including ties.
