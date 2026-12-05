# `main` against Z0 on Noon (#1626): records

The note is [`docs/research/1626-main-vs-z0.md`](../../docs/research/1626-main-vs-z0.md). This
directory holds what it was read from.

| File | What |
|---|---|
| `chain.py` | Writes the manifest, extracts a job's attempts, renders the tables, and counts a binary's out-of-line call sites of the monomial product, quotient and signature mask |
| `records.jsonl.gz` | One line an attempt: job `4607a058bbd9` (nine arms, eight rows, 10 repetitions) and job `ea70093d713f` (three arms, three Noon rows, 25 repetitions) |
| `tables.md` | `chain.py tables records.jsonl.gz` |
| `callsites.txt` | `chain.py callsites` over the nine binaries |

Arms: `z0` is `6cf14a21`; `m1-clocks`, `m2-census`, `m3-flat` and `m4-interning` are `main` at
`cd9020dc`, `5b9e17ba`, `9ec3a06b` and `b0f670b0`; `main` is `7765e4ae`; `main-incremental` is
`39a6747c` built with `CARGO_INCREMENTAL=1`; `fix` and `fix-incremental` are the inlining
candidate `dc792392` (tag `measured/1626-inline`), which is not merged.

## Reproducing

```sh
B=/buildcache/cargo-target/zeebra-1626            # never under $HOME or the worktree
git archive -o $B/src.tar <commit> && mkdir $B/src-<commit> && tar -xf $B/src.tar -C $B/src-<commit>
cd $B/src-<commit>
RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 TMPDIR=$B/tmp CARGO_TARGET_DIR=$B/target-<commit> \
    cargo build -j24 --release --locked --example m34_matrix

research/1626-main-vs-z0/chain.py manifest --inputs babybear=DIR --inputs w59=DIR --agent ID \
    --arm z0=6cf14a21=BIN --arm main=7765e4ae=BIN \
    --arm main-incremental=39a6747c=BIN=incremental > manifest.json
tools/bench-job submit --unattended manifest.json
research/1626-main-vs-z0/chain.py extract /buildcache/bench-jobs/<job-id> records.jsonl.gz
research/1626-main-vs-z0/chain.py tables records.jsonl.gz
research/1626-main-vs-z0/chain.py callsites BIN...
```

An `=incremental` arm is one built with `CARGO_INCREMENTAL=1` in place of `0`; the manifest's
build recipe says so.

**One target directory a commit.** A `git archive` stamps every file with its commit's time, which
is older than the last build, so cargo takes a second commit's sources for unchanged unless
`Cargo.toml` differs. `b0f670b0` built that way after `5b9e17ba` came back in 0.15 s as
`5b9e17ba`'s binary. Check the build time and the hash.
