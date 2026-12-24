# #2329: what the one-point probe costs on the AIR chain

The finding is [`docs/research/2329-point-probe-cost.md`](../../docs/research/2329-point-probe-cost.md).

`records.jsonl.gz` holds 66 replies of `m34_matrix`, one a line, with `session`, `height`, `arm`
and `rep` added and `coordinates` dropped. Every reply is `point: found`, returned by
`propagation`, `point_verified: true`.

| Arm | Commit | Tag | `m34_matrix` SHA-256 |
|---|---|---|---|
| `a`, the default entry of #2331 | `a8731311661e7d031d4dad2a2a76153b1ab6c6f9` | `measured/2329-probe-entry` | `bf099c0d7d4d093f9dd4e03c59e4b5b9d32616b25f92b9e198a55440cf9cef26` |
| `b`, with sparse rows | `4774ce7247d1809eb13bd3bfa501bb518a9cd70c` | `measured/2329-probe-sparse-rows` | `07e2cdbb71b07b51545e38ce796619127373b88a33e7593473fc0a5c6dc9221d` |
| `c`, with the zero-run skip as well | `5c678e6d6446db6319efd72d0e86248a26bff1fd` | `measured/2329-probe-zero-runs` | `2aec5d611469921b0b3ea41bc07857fdd079f18ea15af522bee968235edf541a` |
| `complete`, arm `a` with `--point-route complete` | as `a` | | as `a` |

Each binary is `git archive` of the commit, then
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24 --example m34_matrix`,
rustc 1.99.1. The three builds shared one target directory, in the order a, b, c.

Run on the bench host (Threadripper PRO 5995WX) on 2026-12-24, under the exclusive benchlock,
pinned to CPUs 8-39. **Development figures**: not `tools/bench-job`, no reserved-CCD check per
attempt, no retry rule. Session 1 interleaved `a` and `b`; session 2, in the same lock hold,
interleaved `b` and `c`. Five repetitions at heights 1 and 2, three at heights 3 and 4, one of
`complete` at heights 1 and 2.

The command. The records are pinned-store entries (`tools/pinned_store.py get <sha256>`):
heights 1 and 2 are the ones `research/2276-point-switches/inputs.json` names (`eb421da8…`,
`33fcca7f…`), heights 3 and 4 are `a3a9e55538464dcd2464278b4d0d37d9b33a3e1b42adc095d48b9c9a593f62a4`
and `ff281b7a3bb714459ae3f04062df6462d8a26b6de00ef750bed889bc8f721011`.

```sh
m34_matrix --catalog <record> --id poseidon2-air-chain-<h>@babybear --workers 32 --task point \
  --engine adaptive --wall-s 120 --live-budget-mb 68720 --matrix-side 100000000 \
  --conversion-mb 68720 --conversion-dimension 40000 --stages
```
