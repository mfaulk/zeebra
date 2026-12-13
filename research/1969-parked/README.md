# Reusing the Wiedemann team (#1969)

**Measured at:** `4134a829caffe3f89fd421a80fbf043524da0fdc`, 2026-12-13.
Apple M4 Pro (14 logical CPUs, 48 GiB), macOS 15.7.3, rustc 1.95.0,
release with LTO off, default features plus research-sigf4. Unpinned development
figures. [Findings](../../docs/research/parked-wiedemann.md) and [tables](tables.md).

From that checkout with this record directory added, use a scratch directory
outside the repository. The private harness restricts dispatch to the two
field/arity combinations, builds the graded basis once per row and checks each
conversion's complete lex basis against the initial default conversion. The
outer harness wall and CPU fields include all repeats and must be discarded.
Only the inner conversion clocks are used here.

```sh
set -e
study="$PWD/research/1969-parked"
scratch=$(mktemp -d)
python3 tools/permutation_corpus.py catalog --task T-PT1 \
    --revision 922369a9ccc5677a7a8d7a59372e177a273e2557 \
    poseidon2-rf2-rp2-s0@goldilocks poseidon2-rf2-rp3-s0@koalabear > "$scratch/catalog"
python3 "$study/prepare.py" "$scratch/work"
cd "$scratch/work"
CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=false CARGO_BUILD_JOBS=7 RUSTC_WRAPPER="" \
    cargo build --release --locked --features research-sigf4 --example m34_matrix
for id in poseidon2-rf2-rp2-s0@goldilocks poseidon2-rf2-rp3-s0@koalabear
do
    conversion=adaptive
    case "$id" in *@koalabear) conversion=wiedemann ;; esac
    target/release/examples/m34_matrix --catalog ../catalog --id "$id" --conversion "$conversion" --task lex \
        --stages --engine adaptive --workers 8 --wiedemann-workers 16 --wall-s 600 \
        --matrix-side 100000000 --live-budget-mb 8192 --conversion-mb 8192 \
        --conversion-dimension 40000 >../"$id".json 2>../"$id".log
done
cat ../poseidon*.log | python3 "$study/summarize.py" extract >../runs.jsonl
gzip -nc ../runs.jsonl >../runs.jsonl.gz
python3 "$study/summarize.py" ../runs.jsonl.gz
```

Each of three passes uses the arm order in trials.rs.in, reversed in pass two.
Gate zero in the records denotes the default path with no builder call. All
times are nanoseconds in the records. The products column counts only parallel dispatches.
The probe observes the number of blocks and counts the default path's spawns
as one per noncaller block per dispatch. The parked path counts actual worker
starts at the spawn site. The caller times dispatch until the first remote
member claims the timestamp, before its block computation. This includes the
shared input copy when parked and excludes the initial team setup. The full
conversion clock includes operator construction, worker setup and join.

The initial conversions returned these basis SHA-256 values.

- Goldilocks RP2 `c0479e569253e875a32d7a9a058ac7d90c0fa9114728467ac89541e3801cc363`
- KoalaBear RP3 `96c8a33627c741d4f16ceaae0909f99f2ea82b8325058e70d0cd67b54df490c5`
