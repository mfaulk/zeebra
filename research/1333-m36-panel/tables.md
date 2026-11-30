# #1333: counts, band check and reference digests (development rows only)

**Measured at:** `a99610ad` for `m34_matrix` and `m33_qualify` (release, thin LTO, #1359); `9dbe9a7c` for `sig_f4_study` (release, fat LTO). The only library change between them is #1337's opt-in false-zero injection, off unless `SigF4Options::false_zero` is set, so the counts hold at `a99610ad`. grobx is 0.155.1 (`8005a2a`), the M33 pin, through the normal driver.

**Across profiles:** Zeebra times are from the thin-LTO release build and counts from the fat one. Counts do not depend on the profile; the times are a band check, not a ratio.

One worker, macOS aarch64, three streams at once, 300 s cap. Laptop times decide nothing; they check that a row completes within 150 s on both sides (README.md). A count on a stopped row is the count at the stop. Regenerate with `catalog.py table records/*.jsonl.gz`.


### R3: wide/dense-mq

| Row | Status | Reducer rows | Largest matrix | Products (G) | On zero rows | Peak nonzeros | Zeebra exact (s) | grobx (s) |
|---|---|--:|---|--:|--:|--:|--:|--:|
| `mq-full-11-s0@w59` | complete | 11513 | 2130 × 3836 | 1.74 | 52% | 1269810 | 3.47 | 6.84 |
| `mq-full-11-s0@goldilocks` | complete | 11513 | 2130 × 3836 | 1.74 | 52% | 1269810 | 3.47 | 9.36 |
| `mq-full-11-s0@m31` | complete | 11513 | 2130 × 3836 | 1.74 | 52% | 1269810 | 3.43 | 0.27 |
| `mq-full-12-s0@w59` | complete | 22672 | 3783 × 7382 | 12.27 | 50% | 4881745 | 24.18 | 48.34 |
| `mq-full-12-s0@goldilocks` | complete | 22672 | 3783 × 7382 | 12.27 | 50% | 4881745 | 24.26 | 66.29 |
| `mq-full-12-s0@m31` | complete | 22672 | 3783 × 7382 | 12.27 | 50% | 4881745 | 24.06 | 1.95 |
| `mq-full-13-s0@w59` (frontier) | stopped: live-entry budget (512 MB) | 21148 | 7067 × 14594 | 19.86 | 46% | — | stopped | stopped |
| `mq-full-13-s0@goldilocks` (frontier) | stopped: live-entry budget (512 MB) | 21148 | 7067 × 14594 | 19.86 | 46% | — | stopped | stopped |
| `mq-full-13-s0@m31` (frontier) | stopped: live-entry budget (512 MB) | 21148 | 7067 × 14594 | 19.86 | 46% | — | stopped | 13.14 |
| `mq-full-14-s0@w59` (frontier) | stopped: live-entry budget (512 MB) | 14490 | 7150 × 16706 | 4.57 | 44% | — | stopped | stopped |
| `mq-full-14-s0@goldilocks` (frontier) | stopped: live-entry budget (512 MB) | 14490 | 7150 × 16706 | 4.57 | 44% | — | stopped | stopped |
| `mq-full-14-s0@m31` (frontier) | stopped: live-entry budget (512 MB) | 14490 | 7150 × 16706 | 4.57 | 44% | — | stopped | 90.77 |

### R4: noon

| Row | Status | Reducer rows | Largest matrix | Products (G) | On zero rows | Peak nonzeros | Zeebra exact (s) | grobx (s) |
|---|---|--:|---|--:|--:|--:|--:|--:|
| `noon-9@w59` | complete | 370582 | 110547 × 123343 | 0.02 | 4% | 2795154 | 0.70 | 0.52 |
| `noon-9@goldilocks` | complete | 370582 | 110547 × 123343 | 0.02 | 4% | 2795154 | 0.70 | 0.58 |
| `noon-9@m31` | complete | 370582 | 110547 × 123343 | 0.02 | 4% | 2795154 | 0.70 | 0.34 |
| `noon-10@w59` | not run: no instantiation for w59 with 10 variables | — | — | — | — | — | 5.76 | 25.79 |
| `noon-10@goldilocks` | complete | 1713310 | 526074 × 563373 | 0.13 | 3% | 17406118 | 5.74 | 31.18 |
| `noon-10@m31` | complete | 1713310 | 526074 × 563373 | 0.13 | 3% | 17406118 | 5.73 | 8.69 |
| `noon-11@w59` (frontier) | stopped: live-entry budget (512 MB) | 644727 | 182313 × 315941 | 0.09 | 15% | — | stopped | 166.80 |
| `noon-11@goldilocks` (frontier) | stopped: live-entry budget (512 MB) | 644727 | 182313 × 315941 | 0.09 | 15% | — | stopped | 199.41 |
| `noon-11@m31` (frontier) | stopped: live-entry budget (512 MB) | 644727 | 182313 × 315941 | 0.09 | 15% | — | stopped | 78.29 |

### Exact reference digests (development rows)

| Row | Scored | Status | Route | Zeebra exact (s) | `reduced-basis-v1` |
|---|---|---|---|--:|---|
| `gen-chandrasekhar-h-11@w59` | yes | complete | Signature | 0.80 | `493feda84e9beb52283c9c58dce2aecbd629adb794a26b8d172151b1b3937fb0` |
| `gen-chandrasekhar-h-11@goldilocks` | yes | complete | Signature | 0.80 | `05919387daea8ac554a7f54cd1057646a04ed92712ff08226a8488e744bdf577` |
| `gen-chandrasekhar-h-11@m31` | yes | complete | Signature | 0.78 | `0f820a8e0df248e18432794f08e1ccad8d29d2e7289e5ae9e254ff44aa652433` |
| `gen-chandrasekhar-h-12@w59` | yes | complete | Signature | 4.16 | `e44d016a54ebf1968ef25757a091753c1b0aeff20c0d58e21a1c61c9fc5a1e1b` |
| `gen-chandrasekhar-h-12@goldilocks` | yes | complete | Signature | 4.18 | `73a70018fec4fe2ddd6fcad5e39212157c1779820af96833107305815e06ee0a` |
| `gen-chandrasekhar-h-12@m31` | yes | complete | Signature | 4.08 | `4f575cf525bb10de86d81fdd7d6c840f8c7262a22571ba51028d9194183b438c` |
| `gen-chandrasekhar-h-13@w59` | yes | complete | Signature | 22.28 | `abf806358947389a5631fc490568bda0437da2e6154a1e601f6a90c61e7eb132` |
| `gen-chandrasekhar-h-13@goldilocks` | yes | complete | Signature | 22.23 | `07e04ebc3f371bc97d21118ba946009f63dfc139740463323d0efc565342d166` |
| `gen-chandrasekhar-h-13@m31` | yes | complete | Signature | 21.76 | `b75e71a8f9ef86291c288266cdaa30dcf3bc34e133f1d656580366fa30d9d609` |
| `gen-chandrasekhar-h-14@goldilocks` | yes | stopped | shipping fallback: live-entry budget (512 MB) | — | `—` |
| `gen-chandrasekhar-h-14@m31` | yes | stopped | shipping fallback: live-entry budget (512 MB) | — | `—` |
| `katsura-12@w59` | yes | complete | Signature | 2.99 | `bdc6785816a0de295cb874cc2a952745c757cf2396c66da00ba6245db0402e92` |
| `katsura-12@goldilocks` | yes | complete | Signature | 3.01 | `d02dcfae187f0b5f8296292616c50c10ec2994c5a0cd8bbc9e94d60110c8b9bb` |
| `katsura-12@m31` | yes | complete | Signature | 2.96 | `1e081f09a60c05fae0be07aa2ad8bdbd0b7fdd2a98a0c650d6719c6d98ddf46b` |
| `katsura-13@goldilocks` | yes | complete | Signature | 22.74 | `a3f39baaf237363bad4c35fb7604465f2be5420e47f67bcc04a1930e7fd1a2ba` |
| `katsura-13@m31` | yes | complete | Signature | 22.49 | `6ed046bfd4ee76703a1b9fe81d0125df70354fe1b54a59187e43855c99b7514d` |
| `eco-12@w59` | yes | complete | Signature | 1.45 | `b4b9df3bc7b5b581b4f7d7cc4fbba141acfd2ae085be5472bb26332874ca0a8b` |
| `eco-12@goldilocks` | yes | complete | Signature | 1.47 | `8fd030e63ee65bd66f5aa4ab3edf126246bddcd3f6cf391f2ae9b114779a8804` |
| `eco-12@m31` | yes | complete | Signature | 1.41 | `2170d65c80a3b554fa769a062872d303005929555321cd674bb23e8ba704e5d6` |
| `eco-13@w59` | yes | complete | Signature | 9.91 | `b839d54a4e409e9405348050dc6423634de89bf4dd912659e8ce2d09013f04c9` |
| `eco-13@goldilocks` | yes | complete | Signature | 9.98 | `ffe0b88c0e62f928ce3119a3fb5a7f6441453d64bf5b30092c5f47a0b3a4d50e` |
| `eco-13@m31` | yes | complete | Signature | 9.72 | `6f68124ace9d656a06ba97f6cd3c76ff2631bd552545b59683165eb28be197e2` |
| `eco-14@goldilocks` | yes | stopped | shipping fallback: live-entry budget (512 MB) | — | `—` |
| `eco-14@m31` | yes | stopped | shipping fallback: live-entry budget (512 MB) | — | `—` |
| `mq-full-11-s0@w59` | yes | complete | Signature | 3.47 | `d22d79fdeb356f503dfdfddbe588478055ee25e8e2edb7c351f20669b2aee659` |
| `mq-full-11-s0@goldilocks` | yes | complete | Signature | 3.47 | `e1eab9b84c0e45b2fd9ad6efcfcf88db5973e3316c7cd1304b90b485e434c912` |
| `mq-full-11-s0@m31` | yes | complete | Signature | 3.43 | `7240c525cc9f2568b8aae7c025f5f5dbad2e7c7768c225e3b60ab209e5bcf267` |
| `mq-full-12-s0@w59` | yes | complete | Signature | 24.18 | `03d84913cbc83604b7ec91b4eb3cdda9714200ad68dbc863fa65e111d9d18aaf` |
| `mq-full-12-s0@goldilocks` | yes | complete | Signature | 24.26 | `0133c9f5ce31771a00bea8420e5d9f9a6147947d72df0fcf1679374bba380fd6` |
| `mq-full-12-s0@m31` | yes | complete | Signature | 24.06 | `696cc04532d62a976fc1b14426591b5b91e6a01a0667c572938a905170d4c270` |
| `mq-full-13-s0@w59` | frontier | stopped | shipping fallback: live-entry budget (512 MB) | — | `—` |
| `mq-full-13-s0@goldilocks` | frontier | stopped | shipping fallback: live-entry budget (512 MB) | — | `—` |
| `mq-full-13-s0@m31` | frontier | stopped | shipping fallback: live-entry budget (512 MB) | — | `—` |
| `mq-full-14-s0@w59` | frontier | stopped | shipping fallback: live-entry budget (512 MB) | — | `—` |
| `mq-full-14-s0@goldilocks` | frontier | stopped | shipping fallback: live-entry budget (512 MB) | — | `—` |
| `mq-full-14-s0@m31` | frontier | stopped | shipping fallback: live-entry budget (512 MB) | — | `—` |
| `noon-9@w59` | yes | complete | Signature | 0.70 | `3acc1f01a8c29200e9eb2faee36bec959b202fed5880a9b67994324806486fa2` |
| `noon-9@goldilocks` | yes | complete | Signature | 0.70 | `03aec208ca2e356fa4fadcb36f05fcc1b882e3bd52ac757e04c8c654741be025` |
| `noon-9@m31` | yes | complete | Signature | 0.70 | `f4d0af9c4958baa75cb1b3f88316201d66b68c0448d0a9ce3897271521a9dc18` |
| `noon-10@w59` | yes | complete | Signature | 5.76 | `0106560c304eaf5d6c3faa46046d6d0354a73c04cfe14829159fdfe225c56cdf` |
| `noon-10@goldilocks` | yes | complete | Signature | 5.74 | `1ff1dd267e7d0e172e49df9206cd9566b66c5788e3c5951e3bbc2ad6ed2e86b2` |
| `noon-10@m31` | yes | complete | Signature | 5.73 | `10a120ebc28fdbd2d09f510315488254d98679625ce78f563125c9cae38e20c2` |
| `noon-11@w59` | frontier | stopped | shipping fallback: live-entry budget (512 MB) | — | `—` |
| `noon-11@goldilocks` | frontier | stopped | shipping fallback: live-entry budget (512 MB) | — | `—` |
| `noon-11@m31` | frontier | stopped | shipping fallback: live-entry budget (512 MB) | — | `—` |
