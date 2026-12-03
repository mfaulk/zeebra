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
| mq10-32003 | development | 9 | 107.3 | 28.1% | 0.936 [0.899, 0.972] | 0.960 [0.931, 0.975] | 0.979 [0.964, 1.000] | 0.992 [0.979, 1.006] | 1.001 [0.990, 1.021] |
| mq10-m31 | development | 9 | 102.2 | 29.4% | 0.948 [0.941, 0.965] | 0.948 [0.934, 0.969] | 0.988 [0.978, 0.991] | 0.984 [0.976, 0.996] | 1.002 [0.993, 1.006] |
| katsura11-m31 | development | 9 | 172.9 | 18.0% | 0.783 [0.764, 0.819] | 0.785 [0.765, 0.795] | 0.963 [0.945, 0.976] | 0.954 [0.950, 0.970] | 0.985 [0.973, 1.014] |
| eco12-wide64 | development | 9 | 897.2 | 10.5% | 0.901 [0.883, 0.915] | 0.897 [0.888, 0.909] | 0.994 [0.980, 1.005] | 0.993 [0.984, 1.004] | 0.997 [0.986, 1.014] |
| mq11-goldilocks | development | 9 | 1,642.6 | 5.1% | 0.772 [0.761, 0.781] | 0.780 [0.762, 0.797] | 0.988 [0.980, 0.997] | 0.985 [0.979, 0.993] | 0.996 [0.988, 1.005] |
| grid5x5-m31 | nothing to serve | 9 | 503.5 | 69.8% | 1.065 [1.021, 1.085] | 1.045 [1.040, 1.062] | 1.051 [1.004, 1.073] | 1.037 [1.029, 1.049] | 0.990 [0.965, 1.031] |
| noon9-m31 | development | 9 | 570.5 | 44.2% | 0.998 [0.981, 1.022] | 1.011 [0.988, 1.020] | 1.008 [0.986, 1.021] | 1.009 [0.984, 1.021] | 0.994 [0.985, 1.024] |
| cyclic7-wide64 | nothing to serve | 9 | 43.9 | 14.5% | 1.204 [1.176, 1.216] | 1.169 [1.149, 1.178] | 1.031 [1.009, 1.035] | 1.025 [1.014, 1.037] | 1.003 [0.986, 1.010] |
| noon8-wide64 | adverse control | 9 | 85.8 | 46.7% | 1.008 [1.000, 1.032] | 1.006 [0.963, 1.022] | 1.002 [0.992, 1.014] | 0.994 [0.966, 1.015] | 1.001 [0.971, 1.004] |
| mq12-goldilocks | held out | 9 | 11,109.9 | 3.3% | 0.788 [0.779, 0.793] | 0.792 [0.784, 0.800] | 0.997 [0.990, 1.001] | 0.992 [0.992, 1.000] | 0.998 [0.992, 1.004] |
| dmq-n14-m28-m31-s0 | held out | 9 | 479.8 | 2.4% | 1.411 [1.364, 1.431] | 1.479 [1.410, 1.496] | 1.008 [0.990, 1.026] | 1.019 [0.999, 1.022] | 0.996 [0.986, 1.014] |

## Decision (rules in this script's docstring)

**reject the gate**: a nothing-to-serve row still regresses (rule 1)

Rules: 1 fails, 2 fails, 3 holds
