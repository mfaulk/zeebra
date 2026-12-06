# M40 package P: the gate reads for the band in the parallel cascade (#1641)

The note is [`docs/research/1641-cascade-band.md`](../../docs/research/1641-cascade-band.md), §6
and, for the corrective iteration on top of packages E and S, §7.

**Measured at:** P `c642e8bf` (tag `measured/1641-pinned`), `m34_matrix` SHA-256
`6c5d65af7730c7814356ff04d2faf6b28281a90bee497b954e438012fdecad41`, built from a `git archive` of
that commit in an empty target directory with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build
--release --locked --example m34_matrix` (stamp `incremental=false`). Z0 `ddee8418` (tag
`measured/1651-z0`), SHA-256 `e8119a5108db94c17036d8da4f537bf18f90a06775fac6df1a2dd56c03d07f0b`
(`../1651-m40-a/README.md`). The corrective job's arm: `main` at `683b7a29` (tag
`measured/1641-corrective`), built the same way, SHA-256
`06883d717a41678e2fe2075fd309a011f410fbbb360527e07ec028716fc95627`. `tools/bench-job` in publication mode on CPUs 8–23 of the reserved
bench host (Threadripper PRO 5995WX), started by the unattended drain, 2026-12-06 UTC.

| File | What |
|---|---|
| `read.py` | `inputs` writes the rows' records, `manifest` the two jobs, `extract` and `tables` as `../1573-m38-integration/tables.py` |
| `records.jsonl.gz` | one line per attempt of both jobs |
| `tables.md` | every ratio of both reads, with its interval, the seconds and the gate |

## The jobs

| Job | Read | Arms | Rows | Workers | Repetitions |
|---|---|---|---|---|--:|
| `0fc1892fa6ec` | `m40-p-off-arm` | `z0`; `p-off`, P with default arguments | the six BabyBear rows of `../1602-main-vs-z0/chain.py` | 1 | 7 |
| `076e8bb11838` | `m40-p-adoption` | `z0`; `p-off` = P `--no-band-cascade`; `p-on` = P `--band-cascade` | Eco-13, Katsura-13, Chandrasekhar-H 13, dense MQ-12, Noon-9 at 2³¹ − 1 and KoalaBear | 1, 8, 16 | 5 |
| `7e3f30111535` | `m40-p-corrective` | `z0`; `p-off` = `main` at `683b7a29` `--no-band-cascade`; `p-on` = the same binary `--band-cascade` | as the adoption job | 1, 8, 16 | 5 |

Every arm runs `m34_matrix --engine adaptive`. The records are byte-for-byte the ones M39's and
M40's packages read: `read.py inputs` cuts them from M37's 80-record panel catalog
(`../1424-m37-panel/README.md`; this copy's SHA-256 `6ae2ca2e…82d4`), and they equal
`zeebra-1549`'s, `zeebra-1573`'s and `zb-m39/1607`'s.

## Reproducing

```sh
C=c642e8bff82256c5639b37619e21b2b410c03a7b
B=/buildcache/cargo-target/zeebra-1641; S=$B/src-${C:0:8}; mkdir -p "$S" "$B/tmp" "$B/bin/p-${C:0:8}"
git archive -o "$S.tar" "$C"; tar -xf "$S.tar" -C "$S"
(cd "$S" && RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 TMPDIR="$B/tmp" CARGO_TARGET_DIR=$B/target-p \
   cargo build -j24 --release --locked --example m34_matrix)
cp $B/target-p/release/examples/m34_matrix $B/bin/p-${C:0:8}/
R=research/1641-cascade-band/read.py
python3 $R inputs --catalog <M37's panel catalog.json> --inputs $B/inputs
for READ in off-arm adoption; do   # corrective: the same, with C and --p for 683b7a29
  python3 $R manifest $READ --inputs $B/inputs --z0 /buildcache/cargo-target/zb-m40/z0/m34_matrix \
    --p $B/bin/p-${C:0:8}/m34_matrix --p-commit $C --agent "$(scripts/agent/zb-claim.sh id)" > $READ.json
  tools/bench-job submit --unattended $READ.json
done
python3 $R extract /buildcache/bench-jobs/<off-arm> /buildcache/bench-jobs/<adoption> \
  /buildcache/bench-jobs/<corrective> \
  research/1641-cascade-band/records.jsonl.gz
python3 $R tables research/1641-cascade-band/records.jsonl.gz > research/1641-cascade-band/tables.md
```

The build took 8 minutes 32 seconds. The off-arm job ran 8 minutes, the pinned job 67 and the corrective job 64.
