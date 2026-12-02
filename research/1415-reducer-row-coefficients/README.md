# Reducer rows that share their element's coefficients (#1415, steps 2 and 3)

Note: [`docs/research/m37-reducer-row-coefficients.md`](../../docs/research/m37-reducer-row-coefficients.md).

## Go rule, written before the re-count

Step 1's count (`../1415-row-coefficient-count/`) was taken at `wide64` with full stored terms and a
hash-map output. Since then id-backed terms are the default (#1240) and the basis can be returned
as rows over shared columns (#1342), so the count is repeated on current `main` before any code.

- **Rows:** Eco-13, Chandrasekhar-H 13 and Katsura-12 at `m31` and `w59`, one worker,
  `--engine adaptive --column-basis`.
- **Counted:** what holds the library's peak, and what each of the issue's three steps removes
  from it: (1) columns and values in separate arrays, (2) a reducer row as columns and a reference
  to its element's coefficients, (3) 2-byte columns in a batch of at most 2^16 columns.
- **Go to the prototype only if** the counted cut in the library's peak from steps 1–3 is at
  least 20% on two of the three rows at either field. The share is of the sampled library peak,
  as in step 1's note.
- **Otherwise stop:** the note records the reject and no engine code is written.
