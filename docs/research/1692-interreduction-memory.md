# Smaller blocks leave the final interreduction storage peak nearly unchanged (#1692)

**Measured at:** `b0ae251d` (tag `measured/1692-interreduction-memory`) on a Mac16,7,
macOS 15.7.3, rustc 1.95.0. Narrow matrix runner, release profile, unreserved development runs.

**Verdict:** rejected for a smaller fixed block on these two controls.

At eight workers, reducing the block to 32 seeds cut the largest block's output entries by
75% on both Eco-13 and Katsura-13 at Mersenne31. The largest combined storage estimate fell
by only 0.26 MiB and 0.82 MiB respectively. At that peak more than 99% of the reduced output
entries were already live. The matrix had mostly been freed, so reducing the block further
could only affect the small overlap near the end. The 32-seed arm also needed roughly four
times as many team launches.

| Row | Seeds per block | Blocks | Most output entries in one block | Accounted peak (MiB) | Process peak RSS (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Eco-13 | 128 (default) | 12 | 262,102 | 84.21 | 516.39 |
| Eco-13 | 64 | 23 | 131,136 | 84.00 | 510.14 |
| Eco-13 | 32 | 46 | 65,568 | 83.95 | 531.42 |
| Katsura-13 | 131 (default) | 16 | 528,847 | 311.24 | 1,169.22 |
| Katsura-13 | 64 | 33 | 261,394 | 310.60 | 1,170.70 |
| Katsura-13 | 32 | 66 | 130,788 | 310.42 | 1,205.33 |

Each block record counts surviving matrix row capacities, the configured workspace payload
and both the completed block and previously retained output. The estimate combines matrix
capacity bytes, the workspace bytes per thread times the configured count and 56 bytes per
polynomial term for its 13 exponents and coefficient. That is a block-level payload estimate.
Hash-table slack, in-flight row construction, allocation overhead and the rest of the solve
are outside its scope. The caller's unused workspace and the eight worker workspaces together
account for at most 0.51 MiB on either row.

All eight attempts completed through Adaptive's signature route. On each row, all three team
arms and the serial-interreduction arm returned the same reduced basis digest. The serial
arms' whole-process peaks were 562.53 MiB on Eco and 1,213.91 MiB on Katsura. These single,
unreserved attempts leave the workstation RSS difference from #1655 unresolved.

The block-size sweep did not justify a shipping cap change. A workstation follow-up under
#1735 can locate the whole-process peak before attributing it to interreduction or designing
a new release policy around it.

[Raw block records and reproduction commands](../../research/1692-interreduction-memory/README.md)
