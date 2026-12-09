# Dense MQ at one worker on the laptop (#1736, M41 Q)

**Verdict:** pending. The laptop screen points to final-interreduction throughput and the existing lane switch. The workstation census and adoption gate remain open.

**Status:** laptop census complete, 2026-12-08.

**Measured at:** Zeebra `868175b632f66fce809cb215f172f9644d81965b`, grobx 0.202.1 `0ac297af`, M4 Pro macOS arm64, Rust 1.99.1 release builds. See the [recipe and records](../../research/1736-mq-census/README.md) and the [per-degree tables](../../research/1736-mq-census/tables.md).

## Work census

All four exact comparisons agreed on the canonical reduced grevlex basis digest. The two fields gave identical work counts for each engine on these seed-zero rows.

| Variables | Zeebra batch products | Zeebra products on zero rows | grobx batch subtraction charges | Zeebra final rows / products | grobx final rows / subtraction charges |
|---:|---:|---:|---:|---:|---:|
| 12 | 12,269,906,657 | 6,127,941,732 | 12,309,690,558 | 1,463 / 556,355,256 | 1,463 / 556,506,115 |
| 13 | 83,078,728,088 | 39,697,350,143 | 83,167,352,941 | 2,708 / 3,673,965,044 | 2,708 / 3,674,476,171 |

The heavy late rounds have similar row and zero counts. On MQ-12, every degree from 7 through 13 has the same target and zero counts in both engines. Nearly half of Zeebra's batch products go into zero rows, but the grobx report lacks a product count split by row outcome. Subtraction charges include implicit leading entries, so their numerical proximity is evidence about matrix work and gives no exact scalar-product ratio. The final matrices have the same row counts with closely aligned work counters.

## Candidate and gate

Final interreduction accounts for 52–56% of the observed one-worker call gap on the four development rows. The share is the difference in the interreduction clocks divided by the difference in the full-call clocks. grobx's interreduction clock sums symbolic, encode, reduce and decode. These are single, unpinned reads with the Zeebra stage census enabled. M40's pinned BabyBear MQ-12 stage table independently places 0.772 s of a 2.265 s call gap in final interreduction, about 34%. [M40 stage table](../../research/1657-m40-integration/stage-tables.md)

The existing `--interreduction-lane` switch from [#1571](m38-n-interreduction.md) targets the same field-to-lane sweep. M38 set it aside because the gain was concentrated in one family. Q asks for two rungs of dense MQ. With the switch on, the four basis digests and the recorded work counters matched the off arm. The observed sweep improvement put Zeebra’s final interreduction between 0.170 and 0.952 s, versus 1.062 to 6.948 s with the switch off. The development runs reused the existing implementation.

For the workstation phase, extend the counts to MQ-14 and above. Confirm the attribution before entering the paired adoption read. Price the existing switch with the stage census disabled, which is required to exercise the actual team interreduction at the fastest count. Use the M41 §6 held-out rule, both scored fields and the fastest-count guard. The laptop records establish work and basis equality for the one-worker arm.
