### cancel

p = 2130706433, 4 variables, 10 basis elements; N up to 1000; skipped seeds none; workers 1 Julia + 1 BLAS = 2.

Process: startup 0.08 s, package load 0.92 s, JIT on the proxy 3.39 s, first calls on the source 0.95 s, process wall 8.2 s, peak RSS 838 MiB.

Source, warm median ms: deterministic 0.130, randomized 0.038, certify 0.044; learn 0.084; trace 34 KiB after learn, 53 KiB at the end.

Destinations 999: apply succeeded 900, failed 99, wrong 0; randomized cold disagreed 0. Median ms: apply 0.023, failed apply 0.016, cold deterministic 0.036, cold randomized 0.035, validation 0.037, certificate 0.129; certificates held 10/10.

Batch 8: 124 batches, 99 failed, 0 wrong lanes; median per lane 0.010 ms.

Batch 32: 31 batches, 31 failed, 0 wrong lanes; median per lane 0.010 ms.

msolve agreed on 4/4 bases.

| N | cold-deterministic ms | cold-randomized ms | apply ms | checked ms | certified ms | batch-8 ms | batch-32 ms | apply / cold-det | failures |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0.130 | 0.038 | 0.084 | 0.084 | 0.084 | 0.084 | 0.084 | 0.645 | 0 |
| 10 | 0.560 | 0.395 | 0.455 | 0.894 | 1.724 | 0.295 | 0.455 | 0.813 | 0 |
| 100 | 4.002 | 3.688 | 2.977 | 6.914 | — | 4.162 | 4.967 | 0.744 | 9 |
| 1000 | 37.140 | 35.850 | 26.305 | 63.907 | — | 39.609 | 46.760 | 0.708 | 99 |

Crossover N, apply: 1 against cold deterministic, 29 against cold randomized; batch-8: 1 against cold deterministic, 9 against cold randomized; batch-32: 1 against cold deterministic, 29 against cold randomized.

### feistel-mimc-r7@w59/target

p = 18446744073709551557, 7 variables, 7 basis elements; N up to 1000; skipped seeds none; workers 1 Julia + 1 BLAS = 2.

Process: startup 0.08 s, package load 0.93 s, JIT on the proxy 2.17 s, first calls on the source 0.59 s, process wall 6.5 s, peak RSS 763 MiB.

Source, warm median ms: deterministic 0.111, randomized 0.047, certify 0.046; learn 0.086; trace 32 KiB after learn, 31 KiB at the end.

Destinations 999: apply succeeded 999, failed 0, wrong 0; randomized cold disagreed 0. Median ms: apply 0.034, failed apply —, cold deterministic 0.046, cold randomized 0.045, validation 0.047, certificate 0.112; certificates held 10/10.

Batch 8: refused (MethodError: no method matching typemin(::Type{BigInt})
The function `typemin` exists, but no method is defined for this).

Batch 32: refused (MethodError: no method matching typemin(::Type{BigInt})
The function `typemin` exists, but no method is defined for this).

| N | cold-deterministic ms | cold-randomized ms | apply ms | checked ms | certified ms | apply / cold-det | failures |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0.111 | 0.047 | 0.086 | 0.086 | 0.086 | 0.774 | 0 |
| 10 | 0.619 | 0.480 | 0.563 | 1.078 | 1.662 | 0.910 | 0 |
| 100 | 4.984 | 4.771 | 3.803 | 8.735 | — | 0.763 | 0 |
| 1000 | 47.521 | 46.812 | 35.413 | 83.335 | — | 0.745 | 0 |

Crossover N, apply: 1 against cold deterministic, 22 against cold randomized.

### feistel-mimc-r8@w59/target

p = 18446744073709551557, 8 variables, 8 basis elements; N up to 1000; skipped seeds none; workers 1 Julia + 1 BLAS = 2.

Process: startup 0.08 s, package load 0.94 s, JIT on the proxy 2.48 s, first calls on the source 0.59 s, process wall 7.0 s, peak RSS 778 MiB.

Source, warm median ms: deterministic 0.119, randomized 0.049, certify 0.048; learn 0.092; trace 38 KiB after learn, 37 KiB at the end.

Destinations 999: apply succeeded 999, failed 0, wrong 0; randomized cold disagreed 0. Median ms: apply 0.038, failed apply —, cold deterministic 0.049, cold randomized 0.049, validation 0.049, certificate 0.122; certificates held 10/10.

Batch 8: refused (MethodError: no method matching typemin(::Type{BigInt})
The function `typemin` exists, but no method is defined for this).

Batch 32: refused (MethodError: no method matching typemin(::Type{BigInt})
The function `typemin` exists, but no method is defined for this).

| N | cold-deterministic ms | cold-randomized ms | apply ms | checked ms | certified ms | apply / cold-det | failures |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0.119 | 0.049 | 0.092 | 0.092 | 0.092 | 0.774 | 0 |
| 10 | 0.637 | 0.496 | 0.602 | 1.128 | 1.781 | 0.944 | 0 |
| 100 | 5.156 | 4.951 | 4.114 | 9.211 | — | 0.798 | 0 |
| 1000 | 50.352 | 49.930 | 39.453 | 90.273 | — | 0.784 | 0 |

Crossover N, apply: 1 against cold deterministic, 23 against cold randomized.

### feistel-mimc-r9@w59/target

p = 18446744073709551557, 9 variables, 9 basis elements; N up to 1000; skipped seeds none; workers 1 Julia + 1 BLAS = 2.

Process: startup 0.09 s, package load 0.94 s, JIT on the proxy 2.50 s, first calls on the source 0.60 s, process wall 7.0 s, peak RSS 784 MiB.

Source, warm median ms: deterministic 0.136, randomized 0.055, certify 0.054; learn 0.101; trace 40 KiB after learn, 39 KiB at the end.

Destinations 999: apply succeeded 999, failed 0, wrong 0; randomized cold disagreed 0. Median ms: apply 0.044, failed apply —, cold deterministic 0.057, cold randomized 0.057, validation 0.058, certificate 0.140; certificates held 10/10.

Batch 8: refused (MethodError: no method matching typemin(::Type{BigInt})
The function `typemin` exists, but no method is defined for this).

Batch 32: refused (MethodError: no method matching typemin(::Type{BigInt})
The function `typemin` exists, but no method is defined for this).

| N | cold-deterministic ms | cold-randomized ms | apply ms | checked ms | certified ms | apply / cold-det | failures |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0.136 | 0.055 | 0.101 | 0.101 | 0.101 | 0.747 | 0 |
| 10 | 0.707 | 0.561 | 0.652 | 1.234 | 1.990 | 0.923 | 0 |
| 100 | 5.865 | 5.619 | 4.641 | 10.439 | — | 0.791 | 0 |
| 1000 | 56.344 | 55.651 | 43.748 | 100.599 | — | 0.776 | 0 |

Crossover N, apply: 1 against cold deterministic, 22 against cold randomized.

### poseidon2-rf2-rp2-s0@goldilocks/generic

p = 18446744069414584321, 11 variables, 335 basis elements; N up to 10; skipped seeds none; workers 1 Julia + 1 BLAS = 2.

Process: startup 0.08 s, package load 0.97 s, JIT on the proxy 2.19 s, first calls on the source 25.04 s, process wall 206.5 s, peak RSS 1820 MiB.

Source, warm median ms: deterministic 5448.452, randomized 1028.308, certify 5940.984; learn 5429.281; trace 81996 KiB after learn, 77605 KiB at the end.

Destinations 9: apply succeeded 9, failed 0, wrong 0; randomized cold disagreed 0. Median ms: apply 533.706, failed apply —, cold deterministic 5408.574, cold randomized 1103.704, validation 5412.698, certificate 5787.676; certificates held 9/9.

Batch 8: refused (MethodError: no method matching typemin(::Type{BigInt})
The function `typemin` exists, but no method is defined for this).

| N | cold-deterministic ms | cold-randomized ms | apply ms | checked ms | certified ms | apply / cold-det | failures |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 5448.452 | 1028.308 | 5429.281 | 5429.281 | 5429.281 | 0.996 | 0 |
| 10 | 54139.425 | 10886.932 | 10435.485 | 59163.419 | 62382.596 | 0.193 | 0 |

Crossover N, apply: 1 against cold deterministic, 10 against cold randomized.

### poseidon2-rf2-rp2-s0@goldilocks/target

p = 18446744069414584321, 11 variables, 335 basis elements; N up to 10; skipped seeds [0]; workers 1 Julia + 1 BLAS = 2.

Process: startup 0.09 s, package load 0.97 s, JIT on the proxy 2.19 s, first calls on the source 25.06 s, process wall 206.4 s, peak RSS 1820 MiB.

Source, warm median ms: deterministic 5385.733, randomized 1030.269, certify 5953.341; learn 5421.032; trace 81997 KiB after learn, 77605 KiB at the end.

Destinations 9: apply succeeded 9, failed 0, wrong 0; randomized cold disagreed 0. Median ms: apply 533.129, failed apply —, cold deterministic 5402.954, cold randomized 1112.878, validation 5407.472, certificate 5744.748; certificates held 9/9.

Batch 8: refused (MethodError: no method matching typemin(::Type{BigInt})
The function `typemin` exists, but no method is defined for this).

| N | cold-deterministic ms | cold-randomized ms | apply ms | checked ms | certified ms | apply / cold-det | failures |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 5385.733 | 1030.269 | 5421.032 | 5421.032 | 5421.032 | 1.007 | 0 |
| 10 | 54126.307 | 10779.922 | 10296.418 | 59077.597 | 62054.994 | 0.190 | 0 |

Crossover N, apply: 2 against cold deterministic, 10 against cold randomized.

### poseidon2-rf2-rp2-s0@koalabear/generic

p = 2130706433, 20 variables, 285 basis elements; N up to 100; skipped seeds none; workers 1 Julia + 1 BLAS = 2.

Process: startup 0.09 s, package load 0.97 s, JIT on the proxy 4.78 s, first calls on the source 4.55 s, process wall 146.9 s, peak RSS 1508 MiB.

Source, warm median ms: deterministic 560.173, randomized 107.775, certify 614.698; learn 563.856; trace 23082 KiB after learn, 70228 KiB at the end.

Destinations 99: apply succeeded 99, failed 0, wrong 0; randomized cold disagreed 0. Median ms: apply 43.749, failed apply —, cold deterministic 560.877, cold randomized 107.861, validation 562.287, certificate 755.902; certificates held 10/10.

Batch 8: 12 batches, 0 failed, 0 wrong lanes; median per lane 14.036 ms.

Batch 32: 3 batches, 0 failed, 0 wrong lanes; median per lane 19.896 ms.

msolve agreed on 4/4 bases.

| N | cold-deterministic ms | cold-randomized ms | apply ms | checked ms | certified ms | batch-8 ms | batch-32 ms | apply / cold-det | failures |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 560.173 | 107.775 | 563.856 | 563.856 | 563.856 | 563.856 | 563.856 | 1.007 | 0 |
| 10 | 5634.615 | 1083.552 | 958.247 | 6045.050 | 7767.925 | 720.400 | 958.247 | 0.170 | 0 |
| 100 | 56114.651 | 10803.126 | 4896.237 | 60579.664 | — | 2042.255 | 2629.320 | 0.087 | 0 |

Crossover N, apply: 2 against cold deterministic, 9 against cold randomized; batch-8: 2 against cold deterministic, 9 against cold randomized; batch-32: 2 against cold deterministic, 9 against cold randomized.

### poseidon2-rf2-rp2-s0@koalabear/target

p = 2130706433, 20 variables, 285 basis elements; N up to 1000; skipped seeds [0]; workers 1 Julia + 1 BLAS = 2.

Process: startup 0.08 s, package load 0.94 s, JIT on the proxy 4.57 s, first calls on the source 4.45 s, process wall 1241.8 s, peak RSS 2016 MiB.

Source, warm median ms: deterministic 553.377, randomized 105.296, certify 606.286; learn 552.993; trace 23082 KiB after learn, 70223 KiB at the end.

Destinations 999: apply succeeded 999, failed 0, wrong 0; randomized cold disagreed 0. Median ms: apply 43.789, failed apply —, cold deterministic 560.972, cold randomized 106.616, validation 562.374, certificate 764.342; certificates held 10/10.

Batch 8: 124 batches, 0 failed, 0 wrong lanes; median per lane 14.041 ms.

Batch 32: 31 batches, 0 failed, 0 wrong lanes; median per lane 19.852 ms.

msolve agreed on 4/4 bases.

| N | cold-deterministic ms | cold-randomized ms | apply ms | checked ms | certified ms | batch-8 ms | batch-32 ms | apply / cold-det | failures |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 553.377 | 105.296 | 552.993 | 552.993 | 552.993 | 552.993 | 552.993 | 0.999 | 0 |
| 10 | 5560.105 | 1065.273 | 943.065 | 5962.227 | 7744.099 | 708.728 | 943.065 | 0.170 | 0 |
| 100 | 55908.162 | 10689.343 | 4868.269 | 60354.439 | — | 2031.872 | 2590.412 | 0.087 | 0 |
| 1000 | 560499.674 | 106692.614 | 44294.356 | 605593.674 | — | 14794.700 | 20560.004 | 0.079 | 0 |

Crossover N, apply: 1 against cold deterministic, 9 against cold randomized; batch-8: 1 against cold deterministic, 9 against cold randomized; batch-32: 1 against cold deterministic, 9 against cold randomized.

### poseidon2-rf2-rp3-s0@koalabear/target

p = 2130706433, 21 variables, 695 basis elements; N up to 10; skipped seeds [0]; workers 1 Julia + 1 BLAS = 2.

Process: startup 0.09 s, package load 0.97 s, JIT on the proxy 2.92 s, first calls on the source 50.87 s, process wall 411.2 s, peak RSS 2382 MiB.

Source, warm median ms: deterministic 10840.477, randomized 1444.215, certify 11662.338; learn 10848.357; trace 179619 KiB after learn, 248365 KiB at the end.

Destinations 9: apply succeeded 9, failed 0, wrong 0; randomized cold disagreed 0. Median ms: apply 729.276, failed apply —, cold deterministic 10848.279, cold randomized 1450.906, validation 10865.309, certificate 11889.437; certificates held 9/9.

Batch 8: 1 batches, 0 failed, 0 wrong lanes; median per lane 275.503 ms.

msolve agreed on 4/4 bases.

| N | cold-deterministic ms | cold-randomized ms | apply ms | checked ms | certified ms | batch-8 ms | apply / cold-det | failures |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 10840.477 | 1444.215 | 10848.357 | 10848.357 | 10848.357 | 10848.357 | 1.001 | 0 |
| 10 | 108484.175 | 14329.779 | 17423.664 | 115268.858 | 124531.732 | 13781.654 | 0.161 | 0 |

Crossover N, apply: 2 against cold deterministic, None against cold randomized; batch-8: 2 against cold deterministic, 10 against cold randomized.

