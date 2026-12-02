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

The re-count went: `recount-tables.md`, from `recount.py` over `records/recount-*.jsonl.gz`.

## Gate for the default, written before the development read

`SigF4Options::shared_coefficients` off against on from one `--release` binary,
`--engine adaptive --column-basis`, each arm's flag explicit, `taskset`:

- ten rows at `m31` and `w59` on one worker, 5 rounds, the arm order alternating by round;
- Eco-13, Katsura-12, MQ-full 12 and Noon-9 at both fields on 16 workers, 3 rounds.

The default flips only if all of these hold:

1. the library's peak (`call_peak_rss_bytes`, median) is down at least 20% on two of Eco-13,
   Chandrasekhar-H 13 and Katsura-12, at `m31` and at `w59`, on one worker;
2. no row's paired median of on ÷ off exceeds 1.02 at 1 or 16 workers;
3. one basis digest per row across arms and worker counts, and the forced engine's work counters
   equal between the arms on every row.

One corrective iteration at most.

**Control, added before the read.** A two-row pre-check showed the off arm is not the code it
replaces: the change moves both forms of the pivot loop out of line (see the note, §4). So a third
arm runs a binary built at the re-count commit (`main` plus a harness-only edit) with neither
flag, and condition 2 is read on all three pairs: on ÷ off, off ÷ main and on ÷ main.
