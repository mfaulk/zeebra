# #2596: 43 zeros over a 4-byte field, and a balanced subproduct tree

**Verdict:** rejected. The tree's shape does not cause the 43-zero loss, and a balanced tree
makes the build slower. At 43 zeros every product in the tree is schoolbook, below the 4-byte
Karatsuba base case of 48. The 33 × 12 root costs fewer coefficient products than the neighbours'
roots, and the whole build does about as many as a balanced tree would (1188 against 1182). The
extra time is inside the schoolbook kernel's vector loop. It moves with where the allocator places
the tree's levels: depending on one unrelated allocation held across the loop, 43 runs 1.15–1.46×
its neighbour 42's time, and 47 moves from 1.0× to 1.24× its neighbour 45's. A balanced tree
(top-down halving) was built and timed against the shipped carried shape in one process. Over
KoalaBear and Mersenne-31 from 20 to 300 zeros its root averages 0.86–0.92× the carried root's
speed and falls to 0.69×, and interpolation and evaluation fall to 0.80×. It fails the 1.02× gate
at more than 100 sizes on every field but BN254, and at dozens there, so it is not adopted. `FROM_ZEROS_CROSSOVER` stays at 48 on aarch64, because the shipped build still
loses at 43. Nothing in the library changes. Development figures.

**Measured at:** Zeebra `9d4cad33` (origin/main, #2597 merged) for the shipped tree's sweeps and
profile. `626d482d` (origin/main, which changes only the macOS debug link) for the allocator
probes. `0179ea1c` for the shape A/B and the kernel probe. Each of these builds adds one of the
instruments that commit carries. Apple M4 Pro (aarch64, 14 cores, 48 GB), macOS 15.7.3, rustc
1.95.0, `--release` (Thin LTO, 16 codegen units, as `Cargo.toml` sets it), one worker, unpinned
and unreserved, load average 6.5–14 (another session was building), 2026-12-28. Every ratio comes
from one process with its arms interleaved. The tag `measured/2596-subproduct-43-zeros`
(`0179ea1c`) keeps the instruments and the balanced tree reachable after a squash merge.
Records: [`research/2596-subproduct-43-zeros/`](../../research/2596-subproduct-43-zeros/README.md).

**Issue:** #2596, from #2583 ([`2583-subproduct-crossovers.md`](2583-subproduct-crossovers.md) §2).
**Follow-ups:** #2614 (the schoolbook kernel's layout-dependent slowdown).

## 1. The loss is real on the shipped build

`examples/subproduct_crossover koalabear,mersenne31 every=20..80 sweeps=from_zeros`, three runs
at `9d4cad33` (`records/main_fz_r*.txt`), fold / tree:

| n | KoalaBear | Mersenne-31 |
|---:|---:|---:|
| 42 | 1.11–1.18 | 1.23–1.39 |
| 43 | 0.67–0.68 | 0.75–0.88 |
| 44 | 0.98–1.02 | 1.10–1.23 |

43 is the only size from 20 to 80 below 0.9 in all three runs. That matches #2583. A fixed-size
loop over `product_of_factors_unstable` reads 1637–1703 ns at 42, 2178–2785 ns at 43 and
1736–1959 ns at 44 over KoalaBear. The loss does not depend on the zeros: three seeds per size
give the same picture.

## 2. Where the time goes

Every product here is schoolbook, because both operands are shorter than the 4-byte Karatsuba
base case of 48. The coefficient-product counts of the three builds are:

| n | level products, leaves up | root | total |
|---:|---|---:|---:|
| 42 | 21 × (2×2), 10 × (3×3), 5 × (5×5), 2 × (9×9) + 9×3, 17×17 | 33×11 = 363 | 1140 |
| 43 | 21 × (2×2), 10 × (3×3) + 3×2, 5 × (5×5), 2 × (9×9) + 9×4, 17×17 | 33×12 = 396 | 1188 |
| 44 | 22 × (2×2), 11 × (3×3), 5 × (5×5), 2 × (9×9) + 9×5, 17×17 | 33×13 = 429 | 1237 |

So 43 does 4% more work than 42 and 4% less than 44, and its root product is cheaper than 44's.
The balanced tree over 43 zeros (22 + 21 at the root) would do 1182. Neither of the issue's
candidate causes holds. The root is not an unbalanced Karatsuba product, because it is not a
Karatsuba product at all, and no product crosses a base-case tier.

A time profile of the loop (`records/profile-43-vs-42.txt`, about 3000 samples each) puts 48.7% of
43's samples in `multiply_into_with_base_case` against 38.1% of 42's. Allocation, `memset`,
dispatch and `Level::zeroed` take about the same share. Inside the kernel, the extra samples land
in the vector body, around the load and store of `out`, the accumulator the kernel reads back and
rewrites once per outer iteration. The scalar tail does not account for them.

**A layout effect, not a work effect.** Three observations:

- **An unrelated code change removed it.** A first stage instrument let the build stop after a
  given number of levels. That change returned the level shapes instead of the root polynomial.
  In that build 43 was *faster* than 42 (1609 against 1746 ns), and the from_zeros sweep read
  1.16 and 1.23 at 43.
- **The allocator moves it** (`records/allocator-pad.txt`, `626d482d`). Holding one `Vec<u8>` of
  0–1200 bytes across the loop changes which addresses the tree's levels get. 43 then reads
  1931–2517 ns, 1.15–1.46× its neighbour 42, which stays at 1645–1725 ns. 47 goes from 1899 to
  2267 ns while 45 stays at 1812–1852 ns.
- **The mechanism is not one of the usual suspects.** No allocation in a 43-zero call straddles a
  16 KB page (`records/allocations.txt`, 35 allocations logged per call). In isolation, the
  kernel does not slow down at any offset of `out` within a cache line, nor with its long operand
  4 KB from `out` at any of 25 offsets. Building with `-C llvm-args=-align-loops=64` did not move
  43 (2287–2583 ns). The kernel *is* sensitive to its output straddling a page: 17 × 17 runs
  131–313 ns and 9 × 4 21–80 ns, depending on where the boundary falls
  (`records/page-boundary.txt`). But nothing in the tree straddles a page here, so this note
  leaves the exact mechanism open.

What is certain is that the 43-zero loss belongs to the kernel and the allocator. It does not
belong to the tree's shape, so another shape can only move it.

## 3. The balanced tree

The balanced tree was built anyway, so that shape could be ruled out by measurement rather than
by argument. It halves the leaves top-down, `n` into `ceil(n/2)` and `floor(n/2)`, so the nodes of
one level differ by at most one leaf. Halving reaches nodes of one or two leaves at one depth, so
only level 1 carries anything, and every level above keeps the `2j`, `2j + 1` indexing. At a power
of two it is the same tree as the carried one. `examples/subproduct_crossover sweeps=shape` at
`0179ea1c` times the carried tree, kept verbatim beside it, against the balanced one: root,
interpolation and evaluation, interleaved and checked equal first. Ratios are carried / balanced,
so above 1 means the balanced tree is faster. `every=20..300` (two runs for the 4-byte fields) and
four sizes per octave from 256 to 4096:

| field, sizes | root: geomean, worst | interpolation | evaluation | sizes slower than 1.02× (root / interp / eval) |
|---|---|---|---|---|
| KoalaBear, 20–300 | 0.92, 0.69 at 45 | 0.99, 0.82 at 46 | 1.03, 0.83 at 46 | 219–222 / 111–128 / 43 of 281 |
| Mersenne-31, 20–300 | 0.86–0.87, 0.69 at 45 | 0.93–0.94, 0.80 at 46 | 0.99, 0.80 at 46 | 269–281 / 215–243 / 112–136 of 281 |
| Goldilocks, 20–300 | 0.96, 0.67 at 23 | 0.98, 0.82 at 23 | 1.00, 0.83 at 23 | 167 / 156 / 110 of 281 |
| BN254, 20–300 | 1.06, 0.92 at 126 | 1.00, 0.95 at 159 | 1.00, 0.94 at 159 | 9 / 45 / 62 of 281 |
| KoalaBear, 256–4096 | 0.86, 0.64 at 2435 | 0.96, 0.84 at 1448 | 0.97, 0.82 at 1722 | 16 / 8 / 6 of 17 |
| Mersenne-31, 256–4096 | 0.99, 0.92 at 512 | 1.01, 0.94 at 256 | 1.04, 0.98 at 1722 | 9 / 5 / 1 of 17 |
| Goldilocks, 256–4096 | 0.95, 0.77 at 2435 | 0.99, 0.87 at 2435 | 1.01, 0.87 at 2435 | 8 / 3 / 5 of 17 |
| BN254, 256–4096 | 0.99, 0.77 at 2435 | 0.99, 0.87 at 2896 | 1.01, 0.87 at 2896 | 5 / 6 / 5 of 17 |

At 43 itself the balanced root reads 0.82–0.98× the carried one, so it does not even recover the
loss it was meant to fix. At the powers of two, where the two trees coincide, the ratios are
0.92–1.06. That bounds what the implementation itself costs (it keeps level 1's leaf ranges) plus
the noise. The losses elsewhere, down to 0.64, are well beyond it. The carried shape has nodes of
`2^k` leaves, whose `2^k + 1` coefficients are the lengths the schoolbook's four-lane loop, the
Karatsuba split and the transform sizes all handle well. The balanced shape gives up those lengths
everywhere to fix an imbalance that, in the schoolbook regime, costs no extra products. That is
the likely reason it loses, though the note did not isolate it.

BN254 is the one field where the balanced root is ahead on average, 6% from 20 to 300. Its
interpolation and evaluation are level, and its root is 0.77× at 2435, so a wide-tier-only shape
would not pass the gate either.

## 4. The crossover

#2583 placed the aarch64 4-byte `from_zeros` crossover at 48, past the 43-zero hole. The hole is
still there on the shipped build (§1), so moving the constant toward 23 would send 43 zeros to a
route 1.3–1.5× slower than the fold. The constant stays at 48, and x86 keeps 256 (#2594).

## 5. What would fix it

The slowdown belongs to the schoolbook kernel's read-modify-write of `out`, under some placements
of the tree's buffers. An accumulator-in-registers form (each output coefficient summed once and
stored once) would take the repeated reloads of `out` away. Any change there touches every short
product in the library, across every width, and needs its own gate. #2614 carries it.
