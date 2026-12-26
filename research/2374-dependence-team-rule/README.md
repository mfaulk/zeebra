# #2374: a size rule for the FGLM dependence team

The note is
[`docs/research/2374-dependence-team-rule.md`](../../docs/research/2374-dependence-team-rule.md).
The rule is `DependenceTeam::Sized` (`src/grobner/fglm/options.rs`), asked for with
`m34_matrix --sized-dependence-team`. Plan: `docs/MILESTONE-WORKING-CORES.md` §3 R. The pinned
read of the rule beside the other candidates is #2459.

**Measured at:** `11eecaf2` (this branch, the `cand` binary) beside `c5687429` (`main`, the `base`
binary). Each is `cargo build --release --locked -j24 --example m34_matrix` with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, from one worktree and one private target directory.

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
**development mode**: `taskset` on the first *w* of CPUs 8–39, no reservation, other sessions
building on the box (load averages of 2 to 60 over the session). Arms are interleaved and rotated
one place a repetition, and a ratio is paired by repetition. Nothing here is a publication figure.

## What ran

```sh
python3 research/2374-dependence-team-rule/read.py census --cand CAND > census.tsv
for g in blocking wide narrow held k13 k13walk; do
  python3 research/2374-dependence-team-rule/read.py ab $g --base BASE --cand CAND >> ab.jsonl
done
gzip ab.jsonl
python3 research/2374-dependence-team-rule/read.py tables census.tsv ab.jsonl.gz > tables.md
```

- **`census.tsv`**: every row of M40's 24 guards (`research/2277-combined`), M45's panel
  (`research/2279-panel/inputs.json`) and #2276's point read (`research/2276-point-switches`),
  from the pinned store, under `--task lex --stages --sized-dependence-team` at 1, 8 and 32
  workers with a 150 s wall. Nothing is timed. `team` is the reply's `fglm.dependence_team`: the
  team the options ask for on the classical walk, null where the conversion took another route
  or the attempt stopped before the walk. A guard's own task is `gb`, which runs no conversion;
  the census reads what its conversion would be.
- **`ab.jsonl.gz`**: one line an attempt. Arms: `base` (`main`, no flag), `off` (the branch, no
  flag), `rule` (`--sized-dependence-team`), `team16` (`--dependence-workers 16`, the global
  default #2376 took back). Groups are declared at the top of `read.py`.
- **`tables.md`**: both, as tables.

The two derived records `eco-12` at 2^31 − 1 and at 32003 that §2 of the note quotes were made
in a scratch directory from the `eco-12@w59` record by reducing its coefficients; they are not
committed and those two lines are a probe, not a read.
