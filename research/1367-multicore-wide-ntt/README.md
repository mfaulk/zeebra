# #1367: multicore wide-field NTT, development reads

Reported by [`docs/research/1367-multicore-wide-ntt.md`](../../docs/research/1367-multicore-wide-ntt.md).

Built from the tree of `c83d4f61` (the binaries were built before the commit, from sources that
differ from it only in `#[cfg(test)]` code), `--release` with `CARGO_INCREMENTAL=0`, target
`x86-64-v3`. AMD Threadripper PRO 5995WX bench host, 2026-12-16, load average 3–8, no CCD
reservation; `taskset` only, after checking `Cpus_allowed_list` was `0-127`.

| File | What | Pinning |
|---|---|---|
| `layout1.tsv`, `layout2.tsv` | `examples/ntt_layout.rs`, blocked / reference at one thread; block `0` is the default plan | cpu 40, cpu 41 |
| `serial1.tsv` | `examples/poly_vs_arkworks.rs stage3 ops=fft,ifft poly-max=0`, Zeebra serial against serial `ark-poly` | cpu 40 |
| `par8.tsv`, `par8b.tsv`, `par8c.tsv` | the same harness built by `tools/external/ark-poly-driver`, `RAYON_NUM_THREADS=8 ... zworkers=8` | cpus 48–55 |

Commands:

```text
taskset -c 40 target/release/examples/ntt_layout min=10 max=22 blocks=0,1024,16384 rounds=5
taskset -c 41 target/release/examples/ntt_layout min=10 max=22 blocks=0 rounds=9
taskset -c 40 target/release/examples/poly_vs_arkworks stage3 bn254_fr bls12_381_fr \
    ops=fft,ifft min=10 max=22 poly-max=0
RAYON_NUM_THREADS=8 taskset -c 48-55 <ark-poly-driver>/release/poly_vs_arkworks_parallel stage3 \
    bn254_fr bls12_381_fr zworkers=8 ops=fft,ifft min=10 max=22 poly-max=0
```

`serial1.tsv`'s BLS12-381 2^20 rows overlapped for under a minute with a second process started by
mistake on the same cpu; its ratios are paired per round and agree with the neighbouring rows.
