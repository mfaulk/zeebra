## Census (`flat` and `flat-gated` records; identical in every repetition)

| row | set | batches | batches kept (gated) | terms in kept batches | probes skipped: flat | probes skipped: gated | flat peak buffer | gated peak buffer |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| mq10-32003 | development | 11 | 7 | 99.6% | 51.8% | 51.6% | 12.38 MiB | 12.38 MiB |
| mq10-m31 | development | 11 | 7 | 99.6% | 51.8% | 51.6% | 12.38 MiB | 12.38 MiB |
| katsura11-m31 | development | 11 | 7 | 99.3% | 60.7% | 60.2% | 16.09 MiB | 16.09 MiB |
| eco12-wide64 | development | 25 | 19 | 98.5% | 52.4% | 52.2% | 12.19 MiB | 12.19 MiB |
| mq11-goldilocks | development | 11 | 8 | 99.5% | 58.4% | 58.2% | 32.09 MiB | 32.09 MiB |
| grid5x5-m31 | nothing to serve | 9 | 0 | 0.0% | 0.0% | 0.0% | 22.00 MiB | 6.00 MiB |
| noon9-m31 | development | 17 | 9 | 97.5% | 33.6% | 33.3% | 35.00 MiB | 35.00 MiB |
| cyclic7-wide64 | nothing to serve | 21 | 2 | 29.1% | 5.1% | 3.1% | 2.09 MiB | 1.09 MiB |
| noon8-wide64 | adverse control | 15 | 8 | 94.2% | 30.2% | 29.4% | 4.75 MiB | 4.75 MiB |
| mq12-goldilocks | held out | 12 | 9 | 99.8% | 60.1% | 60.0% | 128.19 MiB | 128.19 MiB |
| dmq-n14-m28-m31-s0 | held out | 5 | 2 | 71.3% | 9.7% | 0.5% | 10.05 MiB | 8.11 MiB |

## Timed arms (medians over repetitions; ratios paired per repetition, 95% bootstrap; unpinned laptop)

| row | set | n | call ms (off) | symbolic share (off) | symbolic: flat ÷ off | symbolic: gated ÷ off | call: flat ÷ off | call: gated ÷ off | call: gated ÷ flat |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| mq10-32003 | development | 9 | 105.6 | 28.3% | 1.073 [1.049, 1.089] | 1.075 [1.064, 1.099] | 1.020 [1.009, 1.027] | 1.023 [1.008, 1.030] | 1.002 [0.980, 1.020] |
| mq10-m31 | development | 9 | 102.2 | 29.4% | 1.082 [1.044, 1.090] | 1.073 [1.048, 1.117] | 1.027 [1.006, 1.032] | 1.029 [1.006, 1.056] | 1.000 [0.989, 1.028] |
| katsura11-m31 | development | 9 | 171.2 | 17.9% | 1.004 [0.991, 1.033] | 0.997 [0.969, 1.021] | 1.002 [0.991, 1.023] | 1.001 [0.977, 1.008] | 0.995 [0.982, 1.006] |
| eco12-wide64 | development | 9 | 888.4 | 10.3% | 1.100 [1.074, 1.107] | 1.098 [1.074, 1.113] | 1.015 [1.011, 1.026] | 1.019 [1.014, 1.027] | 1.002 [0.999, 1.010] |
| mq11-goldilocks | development | 9 | 1,638.0 | 5.1% | 1.004 [1.002, 1.011] | 1.008 [1.004, 1.026] | 0.999 [0.996, 1.011] | 0.997 [0.990, 1.000] | 0.994 [0.990, 1.004] |
| grid5x5-m31 | nothing to serve | 9 | 496.3 | 70.2% | 1.115 [1.087, 1.158] | 1.085 [1.059, 1.124] | 1.082 [1.060, 1.118] | 1.064 [1.034, 1.095] | 0.970 [0.959, 1.009] |
| noon9-m31 | development | 9 | 562.4 | 43.8% | 1.101 [1.087, 1.113] | 1.075 [1.071, 1.110] | 1.052 [1.047, 1.057] | 1.032 [1.027, 1.061] | 0.981 [0.976, 1.003] |
| cyclic7-wide64 | nothing to serve | 9 | 42.8 | 14.5% | 1.224 [1.221, 1.232] | 1.191 [1.180, 1.216] | 1.027 [1.022, 1.034] | 1.029 [1.019, 1.040] | 0.998 [0.986, 1.017] |
| noon8-wide64 | adverse control | 9 | 84.3 | 46.2% | 1.082 [1.057, 1.128] | 1.076 [1.057, 1.101] | 1.042 [1.015, 1.085] | 1.032 [1.021, 1.053] | 0.998 [0.955, 1.026] |
| mq12-goldilocks | held out | 9 | 11,103.9 | 3.3% | 0.979 [0.963, 0.989] | 0.990 [0.963, 0.999] | 0.998 [0.990, 1.009] | 0.999 [0.997, 1.003] | 1.001 [0.992, 1.008] |
| dmq-n14-m28-m31-s0 | held out | 9 | 480.0 | 2.4% | 1.515 [1.435, 1.531] | 1.545 [1.514, 1.604] | 1.015 [0.998, 1.022] | 1.013 [0.991, 1.031] | 0.993 [0.985, 1.012] |

## Decision (rules in this script's docstring)

**reject the gate**: a nothing-to-serve row still regresses (rule 1)

Rules: 1 fails, 2 fails, 3 fails
