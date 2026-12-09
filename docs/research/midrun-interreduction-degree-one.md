# Mid-run interreduction when a degree-1 element joins (#1422)

**Verdict:** rejected. No tested row met the count gate for midrun interreduction at degree one.

**Status:** Counted. **No-go**: the gate is not met on any of the four rows, so there is no
prototype and no library change.
**Measured at:** `4921c60a`, `cargo build --release --features external-runners --example
midrun_interreduction_census` with thin LTO and 16 codegen units, rustc 1.95.0, Apple M4 Pro
laptop, one worker. Every figure is an
entry, row or product count: deterministic and independent of the machine (`laptop-dev`). No
wall is reported.
**Instrument:** [`examples/midrun_interreduction_census.rs`](../../examples/midrun_interreduction_census.rs).

## 1. Answer

**Conventional F4 never appends a degree-1 element on Eco-12, Katsura-12, MQ11 or
Chandrasekhar-H 11.** There are no batches after one joins, so the gate (removable entries at
least 20% of the later batches' reducer entries on two families) has nothing to count, and grobx's
trigger would never fire on these rows.

That follows from the ideal, not from the run. Grevlex is degree-compatible, so the basis holds an
element of degree 1 only if the ideal contains an affine-linear polynomial. For a radical
zero-dimensional ideal, that means every solution lies on one hyperplane, which a system with many
more solutions than variables rarely satisfies. The count confirms that none of these ideals
contains a linear polynomial beyond the inputs. Katsura-12 and Eco-12 each have one linear
*generator*, and the run never finds a second. Chandrasekhar-H 11 ends with 2,047 elements and
none of degree 1.

The issue's premise, that linear elements arrive "in the tail of most zero-dimensional solves",
holds for systems with few solutions, such as a planted overdetermined MQ with one solution. There
the linear elements arrive together, in the batch where the basis collapses. What follows is under
1% of the run's products (§3).

## 2. Counts on the M36 rows

Exact conventional F4, default options, one worker, grevlex. Rows and fields are the M36 panel's:
Eco-12, Katsura-12 and Chandrasekhar-H 11 at 2^31 − 1 (the last is M34's
`gen-chandrasekhar-h-11@p31`, input digest `c20326c0…`), and MQ11 at Goldilocks (the wide corpus's
dense `mq-random-11`, not the MQ10 ladder). The example replays every batch's default elimination
and asserts that its row operations and candidate products equal the run's. Total products match
`exact-pass-promotion.md` §2 on the three rows the two notes share.

A reducer row `t·g` has an entry **removable** when it comes from a tail term of `g` that a
degree-1 leading monomial in the basis divides. Those are the entries an interreduction against
the degree-1 elements would remove.

| Row | Batches | Degree-1 elements: inputs → end | Batches after one joins | Their share of products | Reducer entries (whole run) | Removable |
|---|---:|---:|---:|---:|---:|---:|
| Eco-12 | 23 | 1 → 1 | 0 | 0 | 22,067,095 | 0 |
| Katsura-12 | 12 | 1 → 1 | 0 | 0 | 36,566,500 | 89,182 (0.24%) |
| MQ11 / Goldilocks | 12 | 0 → 0 | 0 | 0 | 22,635,318 | 0 |
| Chandrasekhar-H 11 | 11 | 0 → 0 | 0 | 0 | 16,212,537 | 0 |

The products for the four rows are 5,923.7 M, 41,079.5 M, 20,377.0 M and 2,806.3 M.

Katsura-12 is the one row where a degree-1 lead divides anything, and that lead is its input
generator `u0 + 2u1 + … − 1`. It is a question for the inputs (grobx handles it separately, under
**The linear generators substituted**), not for a mid-run trigger. The whole run counts as the
window here, and the figures are small:

- The removable entries cost 48.7 M products where their rows are subtracted: 0.12% of the run.
- 14,173 reducer rows (176,347 entries) come from elements whose leading monomial `u0` divides, so
  a minimal basis would drop them. They cost 79.2 M products, 0.19% of the run.
- Reducing every such element's tail by the linear element substitutes, and does not just delete.
  The reducer entries would rise from 36,566,500 to 37,431,422 (+2.4%).

Eco-12's linear generator divides no tail term of any reducer row.

## 3. Where degree-1 elements do join

#945's planted dense MQ (`corpus::dense_mq_instance`, m = 2n, seed = n, 2^31 − 1) has one
solution, so its reduced basis is n linear elements. These rows are outside the panel and the
gate. They show what the trigger would meet.

| Row | Batches | First batch with a degree-1 element | Later batches' share of products | Later reducer entries | Removable | Products on removable entries |
|---|---:|---:|---:|---:|---:|---:|
| Planted dense MQ, n = 12 | 6 | 4th (12 at once) | 0.70% | 160 | 0 | 0 |
| Planted dense MQ, n = 14 | 7 | 5th (14 at once) | 0.71% | 20,120 | 19,320 (96.0%) | 1.95 M (0.40% of the run) |

At n = 14 the entry share clears 20% many times over, but the window is 0.71% of the run. The
removable entries are almost all in rows of elements that a degree-1 lead makes non-minimal
(20,036 of the 20,120 later entries). The work after the collapse is mostly pair rows of the old
quadratic elements: 71,063 of their 73,383 entries are removable. Even if an interreduction
removed every product in those batches, the run would be 0.7% cheaper.

## 4. Verdict

No-go. No prototype was built, and `src/grobner/f4` is unchanged.

- On the panel there is no window to trigger in. A mid-run interreduction keyed to degree-1
  elements is dead code on every M36 row.
- On systems where the window exists, it comes after the basis collapses and is under 1% of the
  products.
- Katsura's input linear generator is worth at most 0.31% of its products (removable entries plus
  non-minimal rows), before the +2.4% fill that substitution adds back. No follow-up is filed.

The issue's own caveat stands as well: the signature engine is the route on these rows
(`m36-handover.md` §1). This count closes the question for conventional F4 regardless of #1417.

## 5. Reproduce

```bash
cargo run --release --features external-runners --example midrun_interreduction_census -- --target eco12-m31 --per-batch
```

Targets: `eco12-m31`, `katsura12-m31`, `mq11-goldilocks`, `chandra11-m31`, `mqdense12-m31` and
`mqdense14-m31`. Katsura-12 takes 83 s on the laptop, the rest under 50 s. Each run prints one JSON
line per batch with `--per-batch`, then a summary line for the whole run and for the batches after
the first appended degree-1 element.
