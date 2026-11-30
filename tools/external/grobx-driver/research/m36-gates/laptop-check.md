# grobx control arms: laptop correctness check (#1332)

Commit: the PR that added this file, based on `342f53ac`. grobx `8005a2a` (0.155.1), macOS aarch64.
Output of `check.py --rows 16`, with no timings. `Digest` is the first 12 hex digits of `basis_m33`;
`Draws` is the gated build's count of random draws.

| Row | Arm | Run modes | Draws | Digest | Check |
|---|---|---|--:|---|---|
| `sd-geometry-heron-1@p31` | grobx | signature/tests |  | `5521283554e6` | ok |
| `sd-geometry-heron-1@p31` | grobx-plain | plain/combinations |  | `5521283554e6` | ok |
| `sd-geometry-heron-1@p31` | grobx-gated | signature/rows | 0 | `5521283554e6` | ok |
| `sd-geometry-heron-1@p64` | grobx | signature/tests |  | `3bc6d0facb92` | ok |
| `sd-geometry-heron-1@p64` | grobx-plain | plain/combinations |  | `3bc6d0facb92` | ok |
| `sd-geometry-heron-1@p64` | grobx-gated | signature/rows | 0 | `3bc6d0facb92` | ok |
| `sd-heron@p31` | grobx | signature/tests |  | `262a32186f28` | ok |
| `sd-heron@p31` | grobx-plain | plain/combinations |  | `262a32186f28` | ok |
| `sd-heron@p31` | grobx-gated | signature/rows | 0 | `262a32186f28` | ok |
| `sd-weispfenning-94@p31` | grobx | plain/combinations, signature/tests |  | `c9965d4778a5` | ok |
| `sd-weispfenning-94@p31` | grobx-plain | plain/combinations |  | `c9965d4778a5` | ok |
| `sd-weispfenning-94@p31` | grobx-gated | plain/rows, signature/rows | 0 | `c9965d4778a5` | ok |
| `sd-heron@p64` | grobx | signature/tests |  | `67b3287c12d4` | ok |
| `sd-heron@p64` | grobx-plain | plain/combinations |  | `67b3287c12d4` | ok |
| `sd-heron@p64` | grobx-gated | signature/rows | 0 | `67b3287c12d4` | ok |
| `sd-weispfenning-94@p64` | grobx | plain/combinations, signature/tests |  | `b5372260ce2a` | ok |
| `sd-weispfenning-94@p64` | grobx-plain | plain/combinations |  | `b5372260ce2a` | ok |
| `sd-weispfenning-94@p64` | grobx-gated | plain/rows, signature/rows | 0 | `b5372260ce2a` | ok |
| `sd-ellipsoid-2@p31` | grobx | signature/tests |  | `00a1cc547671` | ok |
| `sd-ellipsoid-2@p31` | grobx-plain | plain/combinations |  | `00a1cc547671` | ok |
| `sd-ellipsoid-2@p31` | grobx-gated | signature/rows | 0 | `00a1cc547671` | ok |
| `sd-ellipsoid-4@p31` | grobx | plain/combinations, signature/tests |  | `0ae5b559217b` | ok |
| `sd-ellipsoid-4@p31` | grobx-plain | plain/combinations |  | `0ae5b559217b` | ok |
| `sd-ellipsoid-4@p31` | grobx-gated | plain/rows, signature/rows | 0 | `0ae5b559217b` | ok |
| `sd-ellipsoid-m2@p31` | grobx | signature/tests |  | `3f98e0ac639f` | ok |
| `sd-ellipsoid-m2@p31` | grobx-plain | plain/combinations |  | `3f98e0ac639f` | ok |
| `sd-ellipsoid-m2@p31` | grobx-gated | signature/rows | 0 | `3f98e0ac639f` | ok |
| `sd-ellipsoid-2@p64` | grobx | signature/tests |  | `8cb8bf807fcc` | ok |
| `sd-ellipsoid-2@p64` | grobx-plain | plain/combinations |  | `8cb8bf807fcc` | ok |
| `sd-ellipsoid-2@p64` | grobx-gated | signature/rows | 0 | `8cb8bf807fcc` | ok |
| `sd-ellipsoid-4@p64` | grobx | plain/combinations, signature/tests |  | `21a2e1f58f93` | ok |
| `sd-ellipsoid-4@p64` | grobx-plain | plain/combinations |  | `21a2e1f58f93` | ok |
| `sd-ellipsoid-4@p64` | grobx-gated | plain/rows, signature/rows | 0 | `21a2e1f58f93` | ok |
| `sd-schiele-1-1@p31` | grobx | plain/combinations, signature/tests |  | `901f16fff3fc` | ok |
| `sd-schiele-1-1@p31` | grobx-plain | plain/combinations |  | `901f16fff3fc` | ok |
| `sd-schiele-1-1@p31` | grobx-gated | plain/rows, signature/rows | 0 | `901f16fff3fc` | ok |
| `sd-ellipsoid-m2@p64` | grobx | signature/tests |  | `9828d354cd7c` | ok |
| `sd-ellipsoid-m2@p64` | grobx-plain | plain/combinations |  | `9828d354cd7c` | ok |
| `sd-ellipsoid-m2@p64` | grobx-gated | signature/rows | 0 | `9828d354cd7c` | ok |
| `sd-schiele-1-1@p64` | grobx | plain/combinations, signature/tests |  | `7a695615c392` | ok |
| `sd-schiele-1-1@p64` | grobx-plain | plain/combinations |  | `7a695615c392` | ok |
| `sd-schiele-1-1@p64` | grobx-gated | plain/rows, signature/rows | 0 | `7a695615c392` | ok |
| `sd-hairer-1@p31` | grobx | signature/tests |  | `7cfeacfb652b` | ok |
| `sd-hairer-1@p31` | grobx-plain | plain/combinations |  | `7cfeacfb652b` | ok |
| `sd-hairer-1@p31` | grobx-gated | signature/rows | 0 | `7cfeacfb652b` | ok |
| `sd-hairer-1@p64` | grobx | signature/tests |  | `bddf7cb9cf5a` | ok |
| `sd-hairer-1@p64` | grobx-plain | plain/combinations |  | `bddf7cb9cf5a` | ok |
| `sd-hairer-1@p64` | grobx-gated | signature/rows | 0 | `bddf7cb9cf5a` | ok |

16 rows, 0 failures.
