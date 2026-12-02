# The sketch zero test in the signature engine: prototype and development read (#1184 item 2)

**Status:** M37 package E, the prototype, 2026-12-02. Gate stated; the read follows this commit.

**Follows:** [`m37-row-zero-test-count.md`](m37-row-zero-test-count.md), the count that earned the
prototype. **Records:** [`research/1184-row-zero-test/prototype/`](../../research/1184-row-zero-test/prototype/README.md).

## 1. The gate, stated before the read

Adopt `sig_f4_monte_carlo` as an opt-in mode if, at one worker, against the exact signature engine
in the same binary:

1. it is at least **1.20x faster** (`call_ns` medians, exact over sketch) on **two families at each
   field size** (m31 and w59), of Eco-13, Katsura-12, Chandrasekhar-H 12 and dense MQ 12;
2. **Noon-9 is no slower than 1.02x** at either field; and
3. **every digest equals** the exact arm's.

One corrective iteration at most. A failure is reported as a reject.

A pilot of one round on three rows (Chandrasekhar-H 12, Katsura-12, Noon-9) was run before this
section was written, to check that the arm completes. Its figures are in the records as
`pilot.jsonl` and are not part of the read.
