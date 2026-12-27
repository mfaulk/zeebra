# #2374: a size rule for the FGLM dependence team

The note is
[`docs/research/2374-dependence-team-rule.md`](../../docs/research/2374-dependence-team-rule.md).
The rule is `DependenceTeam::Sized` (`src/grobner/fglm/options.rs`), asked for with
`m34_matrix --sized-dependence-team`. Plan: `docs/MILESTONE-WORKING-CORES.md` §3 R. The pinned
read of the rule beside the other candidates is #2459.

**Measured at:** `ab-first.jsonl.gz` at `11eecaf2` (the branch with the narrow dimension at 4,096)
and `ab.jsonl.gz` at `cd17ee58` (the final rule), each beside `c5687429` (`main`, the `base` binary,
which also took `routes-main.tsv`). Each binary is
`cargo build --release --locked -j24 --example m34_matrix` with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, from one worktree and one private target directory.

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
**development mode**: `taskset` on the first *w* of CPUs 8–39, no reservation, other sessions
building on the box (load averages of 2 to 60 over the session). Arms are interleaved and rotated
one place a repetition, and a ratio is paired by repetition. Nothing here is a publication figure.

## What ran, and what did not

Publication jobs took the bench host partway through, so the read is partial; the note's §6 lists
what is owed to #2459 with the commands.

- **`ab-first.jsonl.gz`** (222 attempts, box near idle): groups `blocking`, `wide`, `narrow` and
  `held` on the first candidate. Its `team16` arm on the BabyBear rows moved the narrow dimension
  from 4,096 to 2,048.
- **`ab.jsonl.gz`** (165 attempts, load averages near 30): `blocking` in full and part of `wide` on
  the final rule, cut where a publication job began. Attempts that overlapped the job are left out.
- **`routes-main.tsv`**: `--task lex --stages` on the `base` binary at 8 workers with a 150 s
  wall, six rows at a time on CPUs 40–87, untimed: the route and dimension of each of the 43 rows.
  `fires` is derived from them by the rule, not read from a binary.
- **Not run:** `read.py census` (the rule's own reply at 1, 8 and 32 workers), and the groups
  `narrow`, `held`, `k13` and `k13walk` on the final rule.
- **`tables.md`**: `read.py tables routes-main.tsv ab.jsonl.gz --first ab-first.jsonl.gz`.

Arms: `base` (`main`, no flag), `off` (the branch, no flag), `rule`
(`--sized-dependence-team`), `team16` (`--dependence-workers 16`, the global default #2376 took
back). Groups are declared at the top of `read.py`.

The two derived records `eco-12` at 2^31 − 1 and at 32003 that §2 of the note quotes were made
in a scratch directory from the `eco-12@w59` record by reducing its coefficients; they are not
committed and those lines are a probe, not a read.
