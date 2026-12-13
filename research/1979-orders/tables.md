# Grevlex variable orders (#1979)

**Measured at:** `a72b1980`, 2026-12-13. [Definitions](README.md).

Record SHA-256 51debd3490e0c5d3beca59d7b90662424ed7f637353a47e315f5febc5c96bc7d

| Fixture | Orders | F4 ms | Speedup | Largest matrix | Peak MiB | D | Missing / border | FGLM ms | F4 + FGLM ms | Outcome or stop |
|---|---|---:|---:|---|---:|---:|---:|---:|---:|---|
| k2 | import, early, incidence, width | 1047.0278 | 1.000 | 3774 × 4020 | 397.2 | 729 | 0 / 165 | 247.298 | 1294.325 | none |
| k2 | reverse | 73.3970 | 14.265 | 7265 × 7931 | 2746.5 | 729 | 490 / 505 | 1134.402 | 1207.799 | none |
| k2 | late | 75.0960 | 13.943 | 7748 × 8414 | 2807.9 | 729 | 490 / 505 | 1145.075 | 1220.171 | none |
| k3 | import, early, incidence, width | — | — | 11139 × 11972 | 534.1 | — | — | — | — | basis TimeBudgetExceeded |
| k3 | reverse | 305.7339 | — | 26896 × 28861 | 2986.9 | 2187 | 1489 / 1509 | — | — | conversion BorderBatchExceeded |
| k3 | late | 313.3865 | — | 28845 × 30810 | 2995.6 | 2187 | 1489 / 1509 | — | — | conversion BorderBatchExceeded |
| g2 | import, early, incidence, width | 4255.8191 | 1.000 | 18088 × 19464 | 570.5 | 2401 | 0 / 258 | 5013.007 | 9268.826 | point |
| g2 | reverse | 25.7699 | 165.147 | 24798 × 26174 | 84.8 | 2401 | 2051 / 2058 | 1852.397 | 1878.167 | point |
| g2 | late | 25.6644 | 165.826 | 24798 × 26174 | 77.8 | 2401 | 2051 / 2058 | 1851.666 | 1877.330 | point |
| g3 | import, early, incidence, width | — | — | 30955 × 41396 | 1114.1 | — | — | — | — | basis TimeBudgetExceeded |
| g3 | reverse | 61.3889 | — | 39379 × 42476 | 1090.3 | 16807 | 14399 / 14406 | — | — | conversion DeadlineExceeded |
| g3 | late | 60.5929 | — | 39379 × 42476 | 1091.8 | 16807 | 14399 / 14406 | — | — | conversion DeadlineExceeded |
| m7 | import, early, width | 0.1166 | 1.000 | 0 × 0 | 16.1 | 2187 | 728 / 729 | 95.175 | 95.292 | none |
| m7 | reverse, late | 0.1168 | 0.998 | 0 × 0 | 11.9 | 2187 | 728 / 729 | 93.113 | 93.230 | none |
| m7 | incidence | 0.0986 | 1.183 | 0 × 0 | 12.9 | 2187 | 728 / 729 | 91.323 | 91.422 | none |
| m8 | import, early, width | 0.1046 | 1.000 | 0 × 0 | 23.9 | 6561 | 2186 / 2187 | 626.579 | 626.684 | extraction dimension |
| m8 | reverse, late | 0.1098 | 0.953 | 0 × 0 | 25.0 | 6561 | 2186 / 2187 | 628.197 | 628.307 | extraction dimension |
| m8 | incidence | 0.1040 | 1.006 | 0 × 0 | 22.4 | 6561 | 2186 / 2187 | 621.903 | 622.007 | extraction dimension |
| m9 | import, early, width | 0.1031 | 1.000 | 0 × 0 | 88.0 | 19683 | 6560 / 6561 | 4618.965 | 4619.068 | extraction dimension |
| m9 | reverse, late | 0.1131 | 0.911 | 0 × 0 | 80.2 | 19683 | 6560 / 6561 | 4626.597 | 4626.711 | extraction dimension |
| m9 | incidence | 0.1043 | 0.988 | 0 × 0 | 83.0 | 19683 | 6560 / 6561 | 4631.285 | 4631.389 | extraction dimension |
| air | import, early | 1416.6016 | 1.000 | 4416 × 5277 | 2201.3 | 1 | 0 / 1 | 5.104 | 1421.706 | point |
| air | reverse | 1079.4062 | 1.312 | 4388 × 9539 | 1862.3 | 1 | 0 / 1 | 4.590 | 1083.996 | point |
| air | late | 1439.1598 | 0.984 | 4388 × 9539 | 2156.5 | 1 | 0 / 1 | 4.576 | 1443.735 | point |
| air | incidence | 1617.0189 | 0.876 | 4388 × 9539 | 1956.6 | 1 | 0 / 1 | 4.726 | 1621.745 | point |
| air | width | 1215.0217 | 1.166 | 4416 × 5277 | 2102.2 | 1 | 0 / 1 | 4.437 | 1219.459 | point |
| katsura | import, early, late, incidence, width | 10.0769 | 1.000 | 838 × 864 | 11.9 | 128 | 0 / 43 | 2.889 | 12.966 | point |
| katsura | reverse | 8.4014 | 1.199 | 508 × 558 | 10.9 | 128 | 0 / 35 | 2.538 | 10.940 | point |
| mq | import, early, late, incidence, width | 48.5661 | 1.000 | 959 × 1038 | 29.7 | 256 | 0 / 70 | 11.557 | 60.123 | point |
| mq | reverse | 48.7221 | 0.997 | 959 × 1038 | 29.9 | 256 | 0 / 70 | 11.562 | 60.284 | point |
