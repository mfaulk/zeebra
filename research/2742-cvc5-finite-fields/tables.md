## Verdicts by arm

| Arm | Questions | Right | Closure only | No answer | Wrong |
|---|--:|--:|--:|--:|--:|
| `zeebra` | 228 | 146 | 17 | 65 | 0 |
| `cvc5-gb` | 228 | 186 | 0 | 42 | 0 |
| `cvc5-split` | 228 | 191 | 0 | 37 | 0 |

## Every question

Process wall in seconds, least of the repetitions; `(inner)` is the library call alone.

| Question | n | Truth | Zeebra | (inner) | cvc5 gb | cvc5 split |
|---|--:|---|--:|--:|--:|--:|
| `noir-is-zero/witness` | 4 | sat | 0.010 | 0.000 | 0.032 | 0.034 |
| `noir-is-zero/invert` | 4 | sat | unsupported | — | 0.033 | 0.033 |
| `noir-is-zero/at` | 4 | unsat | 0.010 | 0.000 | 0.035 | 0.036 |
| `noir-is-zero/everywhere` | 4 | unsat | 0.012 | 0.001 | 0.042 | 0.042 |
| `noir-is-zero-bug/witness` | 3 | sat | unsupported | — | 0.026 | 0.026 |
| `noir-is-zero-bug/invert` | 3 | sat | unsupported | — | 0.025 | 0.026 |
| `noir-is-zero-bug/at` | 3 | sat | 0.011 | 0.000 | 0.028 | 0.029 |
| `noir-is-zero-bug/everywhere` | 3 | sat | 0.011 (closure) | 0.001 | 0.029 | 0.029 |
| `noir-cubic/witness` | 3 | sat | 0.010 | 0.000 | 0.033 | 0.034 |
| `noir-cubic/invert` | 3 | sat | 0.011 | 0.001 | 0.034 | 0.034 |
| `noir-cubic/at` | 3 | unsat | 0.011 | 0.000 | 0.035 | 0.035 |
| `noir-cubic/everywhere` | 3 | unsat | 0.013 | 0.001 | 0.042 | 0.042 |
| `noir-memory/witness` | 9 | sat | 0.011 | 0.000 | 0.055 | 0.057 |
| `noir-memory/invert` | 9 | sat | unsupported | — | 0.051 | 0.052 |
| `noir-memory/at` | 9 | unsat | 0.011 | 0.000 | 0.057 | 0.058 |
| `noir-memory/everywhere` | 9 | unsat | 0.011 | 0.000 | 0.076 | 0.075 |
| `noir-sum/witness` | 28 | sat | 0.043 | 0.031 | 0.507 | 0.202 |
| `noir-sum/invert` | 28 | sat | timeout | — | timeout | 0.194 |
| `noir-sum/at` | 28 | unsat | 0.012 | 0.001 | 0.167 | 0.169 |
| `noir-sum/everywhere` | 28 | unsat | 0.014 | 0.003 | 0.311 | 0.313 |
| `noir-logic/witness` | 39 | sat | 0.170 | 0.157 | timeout | 0.324 |
| `noir-logic/invert` | 39 | sat | refused | — | timeout | timeout |
| `noir-logic/at` | 39 | unsat | timeout | — | timeout | 0.248 |
| `noir-logic/everywhere` | 39 | unsat | refused | — | timeout | 0.504 |
| `circom-multiplier/witness` | 3 | sat | 0.012 | 0.000 | 0.029 | 0.029 |
| `circom-multiplier/invert` | 3 | sat | unsupported | — | 0.026 | 0.027 |
| `circom-multiplier/at` | 3 | unsat | 0.010 | 0.000 | 0.030 | 0.030 |
| `circom-multiplier/everywhere` | 3 | unsat | 0.011 | 0.000 | 0.028 | 0.028 |
| `circom-roles/witness` | 4 | sat | 0.010 | 0.000 | 0.032 | 0.032 |
| `circom-roles/invert` | 4 | sat | unsupported | — | 0.033 | 0.030 |
| `circom-roles/at` | 4 | unsat | 0.011 | 0.000 | 0.034 | 0.034 |
| `circom-roles/everywhere` | 4 | unsat | 0.012 | 0.001 | 0.036 | 0.035 |
| `air-is-zero/witness` | 3 | sat | 0.011 | 0.000 | 0.018 | 0.018 |
| `air-is-zero/invert` | 3 | sat | unsupported | — | 0.020 | 0.020 |
| `air-is-zero/at` | 3 | unsat | 0.011 | 0.000 | 0.019 | 0.019 |
| `air-is-zero/everywhere` | 3 | unsat | 0.012 | 0.001 | 0.019 | 0.019 |
| `air-is-zero-bug/witness` | 3 | sat | unsupported | — | 0.019 | 0.019 |
| `air-is-zero-bug/invert` | 3 | sat | unsupported | — | 0.018 | 0.019 |
| `air-is-zero-bug/at` | 3 | sat | 0.011 | 0.000 | 0.018 | 0.018 |
| `air-is-zero-bug/everywhere` | 3 | sat | 0.010 (closure) | 0.000 | 0.019 | 0.019 |
| `air-fibonacci/witness` | 11 | sat | 0.010 | 0.000 | 0.019 | 0.020 |
| `air-fibonacci/invert` | 11 | sat | unsupported | — | 0.019 | 0.020 |
| `air-fibonacci/at` | 11 | unsat | 0.012 | 0.002 | 0.019 | 0.019 |
| `air-fibonacci/everywhere` | 11 | unsat | 0.012 | 0.002 | 0.019 | 0.019 |
| `air-rounds-bb/witness` | 4 | sat | 0.010 | 0.000 | 0.019 | 0.018 |
| `air-rounds-bb/invert` | 4 | sat | unsupported | — | 0.018 | 0.018 |
| `air-rounds-bb/at` | 4 | unsat | 0.010 | 0.000 | 0.019 | 0.019 |
| `air-rounds-bb/everywhere` | 4 | unsat | 0.011 | 0.000 | 0.019 | 0.019 |
| `air-rounds-m31/witness` | 4 | sat | 0.010 | 0.000 | 0.019 | 0.019 |
| `air-rounds-m31/invert` | 4 | sat | unsupported | — | 0.019 | 0.018 |
| `air-rounds-m31/at` | 4 | unsat | 0.010 | 0.000 | 0.018 | 0.018 |
| `air-rounds-m31/everywhere` | 4 | unsat | 0.011 | 0.001 | 0.019 | 0.019 |
| `halo2-is-zero/witness` | 3 | sat | 0.011 | 0.000 | 0.025 | 0.027 |
| `halo2-is-zero/invert` | 3 | sat | unsupported | — | 0.027 | 0.026 |
| `halo2-is-zero/at` | 3 | unsat | 0.011 | 0.000 | 0.027 | 0.027 |
| `halo2-is-zero/everywhere` | 3 | unsat | 0.012 | 0.002 | 0.028 | 0.029 |
| `halo2-is-zero-bug/witness` | 3 | sat | unsupported | — | 0.024 | 0.025 |
| `halo2-is-zero-bug/invert` | 3 | sat | unsupported | — | 0.024 | 0.024 |
| `halo2-is-zero-bug/at` | 3 | sat | 0.011 | 0.000 | 0.026 | 0.027 |
| `halo2-is-zero-bug/everywhere` | 3 | sat | 0.011 (closure) | 0.000 | 0.026 | 0.027 |
| `halo2-gadget/witness` | 141 | sat | refused | — | timeout | timeout |
| `halo2-gadget/at` | 141 | unsat | refused | — | timeout | timeout |
| `halo2-gadget/everywhere` | 141 | unsat | refused | — | timeout | timeout |
| `gf7-is-zero/witness` | 4 | sat | 0.011 | 0.000 | 0.019 | 0.019 |
| `gf7-is-zero/invert` | 4 | sat | unsupported | — | 0.019 | 0.019 |
| `gf7-is-zero/at` | 4 | unsat | 0.011 | 0.000 | 0.018 | 0.019 |
| `gf7-is-zero/everywhere` | 4 | unsat | 0.011 | 0.001 | 0.018 | 0.019 |
| `gf7-is-zero-bug/witness` | 3 | sat | unsupported | — | 0.018 | 0.018 |
| `gf7-is-zero-bug/invert` | 3 | sat | unsupported | — | 0.018 | 0.018 |
| `gf7-is-zero-bug/at` | 3 | sat | 0.010 | 0.000 | 0.019 | 0.020 |
| `gf7-is-zero-bug/everywhere` | 3 | sat | 0.011 (closure) | 0.000 | 0.020 | 0.020 |
| `gf7-bits-2/witness` | 3 | sat | 0.011 | 0.000 | 0.019 | 0.019 |
| `gf7-bits-2/invert` | 3 | sat | 0.010 | 0.000 | 0.019 | 0.019 |
| `gf7-bits-2/at` | 3 | unsat | 0.011 | 0.000 | 0.018 | 0.018 |
| `gf7-bits-2/everywhere` | 3 | unsat | 0.011 | 0.001 | 0.019 | 0.019 |
| `gf7-bits-2-bug/witness` | 3 | sat | 0.011 | 0.000 | 0.019 | 0.019 |
| `gf7-bits-2-bug/invert` | 3 | sat | unsupported | — | 0.019 | 0.019 |
| `gf7-bits-2-bug/at` | 3 | sat | 0.010 | 0.000 | 0.019 | 0.019 |
| `gf7-bits-2-bug/everywhere` | 3 | sat | 0.011 (closure) | 0.001 | 0.020 | 0.020 |
| `gf7-chain-3/witness` | 4 | sat | 0.010 | 0.000 | 0.018 | 0.019 |
| `gf7-chain-3/invert` | 4 | sat | 0.010 | 0.000 | 0.019 | 0.019 |
| `gf7-chain-3/invert-none` | 4 | unsat | 0.010 | 0.000 | 0.018 | 0.028 |
| `gf7-chain-3/at` | 4 | unsat | 0.011 | 0.000 | 0.018 | 0.019 |
| `gf7-chain-3/everywhere` | 4 | unsat | 0.012 | 0.002 | 0.019 | 0.019 |
| `gf7-chain-3-bug/witness` | 4 | sat | 0.011 | 0.000 | 0.018 | 0.019 |
| `gf7-chain-3-bug/invert` | 4 | sat | 0.010 | 0.000 | 0.018 | 0.019 |
| `gf7-chain-3-bug/at` | 4 | sat | 0.010 | 0.000 | 0.018 | 0.019 |
| `gf7-chain-3-bug/everywhere` | 4 | sat | 0.012 (closure) | 0.002 | 0.018 | 0.032 |
| `gf7-extension/witness` | 4 | sat | 0.010 | 0.000 | 0.018 | 0.019 |
| `gf7-extension/invert` | 4 | sat | unsupported | — | 0.018 | 0.018 |
| `gf7-extension/at` | 4 | unsat | 0.010 | 0.001 | 0.019 | 0.019 |
| `gf7-extension/everywhere` | 4 | unsat | 0.012 (closure) | 0.002 | 0.050 | 2.928 |
| `bb-bits-4/witness` | 5 | sat | 0.012 | 0.000 | 0.019 | 0.019 |
| `bb-bits-4/invert` | 5 | sat | 0.011 | 0.000 | 0.019 | 0.019 |
| `bb-bits-4/at` | 5 | unsat | 0.012 | 0.001 | 0.019 | 0.019 |
| `bb-bits-4/everywhere` | 5 | unsat | 0.011 | 0.001 | 0.025 | 0.019 |
| `bb-bits-6/witness` | 7 | sat | 0.011 | 0.001 | 0.021 | 0.019 |
| `bb-bits-6/invert` | 7 | sat | 0.011 | 0.000 | 0.018 | 0.019 |
| `bb-bits-6/at` | 7 | unsat | 0.012 | 0.002 | 0.019 | 0.018 |
| `bb-bits-6/everywhere` | 7 | unsat | 0.051 | 0.040 | 3.843 | 0.020 |
| `bb-bits-8/witness` | 9 | sat | 0.012 | 0.001 | 0.066 | 0.020 |
| `bb-bits-8/invert` | 9 | sat | 0.011 | 0.001 | 0.019 | 0.021 |
| `bb-bits-8/at` | 9 | unsat | 0.011 | 0.001 | 0.031 | 0.020 |
| `bb-bits-8/everywhere` | 9 | unsat | 13.1 | 13.1 | timeout | 0.024 |
| `bb-bits-8-bug/witness` | 9 | sat | 0.013 | 0.001 | 0.022 | 0.022 |
| `bb-bits-8-bug/invert` | 9 | sat | unsupported | — | 0.021 | 0.022 |
| `bb-bits-8-bug/at` | 9 | sat | 0.012 | 0.001 | 0.021 | 0.023 |
| `bb-bits-8-bug/everywhere` | 9 | sat | 0.013 (closure) | 0.001 | timeout | 0.027 |
| `bb-bits-16/witness` | 17 | sat | timeout | — | timeout | 0.026 |
| `bb-bits-16/invert` | 17 | sat | 0.012 | 0.001 | 0.022 | 0.027 |
| `bb-bits-16/at` | 17 | unsat | 8.450 | 8.433 | timeout | 0.023 |
| `bb-bits-16/everywhere` | 17 | unsat | refused | — | timeout | 0.023 |
| `bb-bits-16-bug/witness` | 17 | sat | 0.013 | 0.001 | 0.023 | 0.030 |
| `bb-bits-16-bug/invert` | 17 | sat | unsupported | — | 0.022 | 0.028 |
| `bb-bits-16-bug/at` | 17 | sat | 0.013 | 0.002 | 0.023 | 0.032 |
| `bb-bits-16-bug/everywhere` | 17 | sat | 0.014 (closure) | 0.003 | timeout | 0.046 |
| `bb-bits-30/witness` | 31 | sat | refused | — | timeout | 0.049 |
| `bb-bits-30/invert` | 31 | sat | 0.013 | 0.002 | 0.028 | 0.052 |
| `bb-bits-30/at` | 31 | unsat | refused | — | timeout | 0.022 |
| `bb-bits-30/everywhere` | 31 | unsat | refused | — | timeout | 0.025 |
| `bb-bits-31-alias/witness` | 32 | sat | timeout | — | timeout | timeout |
| `bb-bits-31-alias/invert` | 32 | sat | 0.013 | 0.002 | 0.029 | 0.049 |
| `bb-bits-31-alias/at` | 32 | sat | timeout | — | timeout | timeout |
| `bb-bits-31-alias/everywhere` | 32 | sat | refused | — | timeout | timeout |
| `bn-bits-4/witness` | 5 | sat | 0.014 | 0.003 | 0.047 | 0.049 |
| `bn-bits-4/invert` | 5 | sat | 0.015 | 0.005 | 0.048 | 0.048 |
| `bn-bits-4/at` | 5 | unsat | 0.012 | 0.001 | 0.049 | 0.049 |
| `bn-bits-4/everywhere` | 5 | unsat | 0.013 | 0.002 | 0.080 | 0.069 |
| `bn-bits-6/witness` | 7 | sat | 0.016 | 0.005 | 0.062 | 0.061 |
| `bn-bits-6/invert` | 7 | sat | 0.018 | 0.007 | 0.060 | 0.060 |
| `bn-bits-6/at` | 7 | unsat | 0.013 | 0.002 | 0.061 | 0.059 |
| `bn-bits-6/everywhere` | 7 | unsat | 0.287 | 0.275 | 7.187 | 0.091 |
| `bn-bits-8/witness` | 9 | sat | 0.019 | 0.008 | 0.160 | 0.073 |
| `bn-bits-8/invert` | 9 | sat | 0.020 | 0.009 | 0.071 | 0.071 |
| `bn-bits-8/at` | 9 | unsat | 0.013 | 0.002 | 0.093 | 0.071 |
| `bn-bits-8/everywhere` | 9 | unsat | timeout | — | timeout | 0.113 |
| `bn-bits-8-bug/witness` | 9 | sat | 0.020 | 0.009 | 0.070 | 0.068 |
| `bn-bits-8-bug/invert` | 9 | sat | unsupported | — | 0.067 | 0.068 |
| `bn-bits-8-bug/at` | 9 | sat | 0.019 | 0.008 | 0.070 | 0.071 |
| `bn-bits-8-bug/everywhere` | 9 | sat | 0.012 (closure) | 0.002 | timeout | 0.113 |
| `bn-bits-16/witness` | 17 | sat | timeout | — | timeout | 0.122 |
| `bn-bits-16/invert` | 17 | sat | 0.033 | 0.023 | 0.120 | 0.121 |
| `bn-bits-16/at` | 17 | unsat | timeout | — | timeout | 0.113 |
| `bn-bits-16/everywhere` | 17 | unsat | refused | — | timeout | 0.200 |
| `bn-bits-16-bug/witness` | 17 | sat | 0.035 | 0.023 | 0.119 | 0.121 |
| `bn-bits-16-bug/invert` | 17 | sat | unsupported | — | 0.115 | 0.117 |
| `bn-bits-16-bug/at` | 17 | sat | 0.034 | 0.023 | 0.118 | 0.124 |
| `bn-bits-16-bug/everywhere` | 17 | sat | 0.014 (closure) | 0.002 | timeout | 0.223 |
| `bn-bits-32/witness` | 33 | sat | refused | — | timeout | 0.240 |
| `bn-bits-32/invert` | 33 | sat | 0.063 | 0.053 | 0.222 | 0.241 |
| `bn-bits-32/at` | 33 | unsat | refused | — | timeout | 0.201 |
| `bn-bits-32/everywhere` | 33 | unsat | refused | — | timeout | 0.378 |
| `bb-chain-4/witness` | 5 | sat | 0.011 | 0.000 | 0.019 | 0.019 |
| `bb-chain-4/invert` | 5 | sat | 0.011 | 0.000 | 0.019 | 0.019 |
| `bb-chain-4/invert-none` | 5 | unsat | 0.011 | 0.000 | 0.019 | timeout |
| `bb-chain-4/at` | 5 | unsat | 0.011 | 0.001 | 0.019 | 0.019 |
| `bb-chain-4/everywhere` | 5 | unsat | 0.011 | 0.000 | 0.019 | 0.019 |
| `bb-chain-4-bug/witness` | 5 | sat | 0.011 | 0.000 | 0.019 | timeout |
| `bb-chain-4-bug/invert` | 5 | sat | 0.011 | 0.000 | 0.019 | 0.020 |
| `bb-chain-4-bug/at` | 5 | sat | 0.012 | 0.001 | 0.019 | 0.020 |
| `bb-chain-4-bug/everywhere` | 5 | sat | 0.011 (closure) | 0.000 | 0.020 | timeout |
| `bb-chain-8/witness` | 9 | sat | 0.010 | 0.000 | 0.019 | 0.020 |
| `bb-chain-8/invert` | 9 | sat | 0.011 | 0.000 | 0.020 | 0.022 |
| `bb-chain-8/invert-none` | 9 | unsat | 0.010 | 0.000 | 0.019 | timeout |
| `bb-chain-8/at` | 9 | unsat | 0.011 | 0.000 | 0.019 | 0.020 |
| `bb-chain-8/everywhere` | 9 | unsat | 0.012 | 0.002 | 0.020 | 0.019 |
| `bb-chain-8-bug/witness` | 9 | sat | 0.011 | 0.000 | 0.020 | timeout |
| `bb-chain-8-bug/invert` | 9 | sat | 0.011 | 0.000 | 0.020 | 0.021 |
| `bb-chain-8-bug/at` | 9 | sat | 0.011 | 0.000 | 0.019 | 0.021 |
| `bb-chain-8-bug/everywhere` | 9 | sat | 0.014 (closure) | 0.003 | 0.035 | timeout |
| `bn-chain-4/witness` | 5 | sat | 0.011 | 0.000 | 0.052 | 0.054 |
| `bn-chain-4/invert` | 5 | sat | 0.013 | 0.003 | 0.059 | 0.054 |
| `bn-chain-4/invert-none` | 5 | unsat | 0.011 | 0.001 | 0.053 | timeout |
| `bn-chain-4/at` | 5 | unsat | 0.011 | 0.001 | 0.054 | 0.054 |
| `bn-chain-4/everywhere` | 5 | unsat | 0.011 | 0.000 | 0.081 | 0.080 |
| `bn-chain-4-bug/witness` | 5 | sat | 0.013 | 0.002 | 0.056 | timeout |
| `bn-chain-4-bug/invert` | 5 | sat | 0.014 | 0.003 | 0.061 | 0.054 |
| `bn-chain-4-bug/at` | 5 | sat | 0.013 | 0.001 | 0.054 | 0.056 |
| `bn-chain-4-bug/everywhere` | 5 | sat | 0.011 (closure) | 0.000 | 0.088 | timeout |
| `bn-chain-8/witness` | 9 | sat | 0.010 | 0.000 | 0.081 | 0.084 |
| `bn-chain-8/invert` | 9 | sat | 0.017 | 0.007 | 0.105 | 0.086 |
| `bn-chain-8/invert-none` | 9 | unsat | 0.011 | 0.001 | 0.082 | timeout |
| `bn-chain-8/at` | 9 | unsat | 0.012 | 0.000 | 0.082 | 0.082 |
| `bn-chain-8/everywhere` | 9 | unsat | 0.013 | 0.002 | 0.137 | 0.138 |
| `bn-chain-8-bug/witness` | 9 | sat | 0.013 | 0.002 | 0.082 | timeout |
| `bn-chain-8-bug/invert` | 9 | sat | 0.019 | 0.008 | 0.109 | 0.086 |
| `bn-chain-8-bug/at` | 9 | sat | 0.011 | 0.000 | 0.083 | 0.087 |
| `bn-chain-8-bug/everywhere` | 9 | sat | 0.015 (closure) | 0.004 | 0.175 | timeout |
| `bb-random-6/witness` | 10 | sat | 0.011 | 0.000 | 0.020 | 0.021 |
| `bb-random-6/invert` | 10 | sat | unsupported | — | 2.742 | timeout |
| `bb-random-6/at` | 10 | unsat | 0.013 | 0.002 | 0.020 | 0.020 |
| `bb-random-6/everywhere` | 10 | unsat | 6.122 | 6.107 | 0.231 | 0.049 |
| `bb-random-6-bug/witness` | 10 | sat | unsupported | — | 0.020 | 0.021 |
| `bb-random-6-bug/invert` | 10 | sat | unsupported | — | 14.1 | timeout |
| `bb-random-6-bug/at` | 10 | sat | 0.014 | 0.003 | 0.020 | 0.020 |
| `bb-random-6-bug/everywhere` | 10 | sat | timeout | — | timeout | timeout |
| `bb-random-12/witness` | 16 | sat | 0.010 | 0.000 | 0.020 | 0.022 |
| `bb-random-12/invert` | 16 | sat | timeout | — | timeout | timeout |
| `bb-random-12/at` | 16 | unsat | 0.014 | 0.004 | 0.020 | 0.020 |
| `bb-random-12/everywhere` | 16 | unsat | 15.1 | 15.1 | timeout | timeout |
| `bb-random-12-bug/witness` | 16 | sat | unsupported | — | 0.163 | 0.037 |
| `bb-random-12-bug/invert` | 16 | sat | timeout | — | timeout | timeout |
| `bb-random-12-bug/at` | 16 | sat | 0.024 | 0.013 | 0.170 | 0.039 |
| `bb-random-12-bug/everywhere` | 16 | sat | timeout | — | timeout | timeout |
| `bn-random-6/witness` | 10 | sat | 0.011 | 0.000 | 0.140 | 0.143 |
| `bn-random-6/invert` | 10 | sat | unsupported | — | 5.476 | timeout |
| `bn-random-6/at` | 10 | unsat | 0.013 | 0.002 | 0.141 | 0.142 |
| `bn-random-6/everywhere` | 10 | unsat | timeout | — | 0.629 | 0.336 |
| `bn-random-6-bug/witness` | 10 | sat | unsupported | — | 0.141 | 0.143 |
| `bn-random-6-bug/invert` | 10 | sat | unsupported | — | timeout | timeout |
| `bn-random-6-bug/at` | 10 | sat | 0.016 | 0.005 | 0.143 | 0.146 |
| `bn-random-6-bug/everywhere` | 10 | sat | timeout | — | timeout | timeout |
| `bn-random-12/witness` | 16 | sat | 0.011 | 0.000 | 0.253 | 0.259 |
| `bn-random-12/invert` | 16 | sat | timeout | — | timeout | timeout |
| `bn-random-12/at` | 16 | unsat | 0.015 | 0.004 | 0.255 | 0.255 |
| `bn-random-12/everywhere` | 16 | unsat | 13.5 | 13.5 | timeout | timeout |
| `bn-random-12-bug/witness` | 16 | sat | unsupported | — | 0.527 | 0.320 |
| `bn-random-12-bug/invert` | 16 | sat | timeout | — | timeout | timeout |
| `bn-random-12-bug/at` | 16 | sat | 0.036 | 0.024 | 0.540 | 0.326 |
| `bn-random-12-bug/everywhere` | 16 | sat | timeout | — | timeout | timeout |
| `m31-extension/witness` | 4 | sat | 0.011 | 0.000 | 0.019 | 0.019 |
| `m31-extension/invert` | 4 | sat | unsupported | — | 0.019 | 0.019 |
| `m31-extension/at` | 4 | unsat | 0.011 | 0.001 | 0.019 | timeout |
| `m31-extension/everywhere` | 4 | unsat | 0.012 (closure) | 0.001 | timeout | timeout |
| `bn-extension/witness` | 4 | sat | 0.011 | 0.001 | 0.034 | 0.035 |
| `bn-extension/invert` | 4 | sat | unsupported | — | 0.034 | 0.034 |
| `bn-extension/at` | 4 | unsat | 0.011 | 0.000 | 0.035 | timeout |
| `bn-extension/everywhere` | 4 | unsat | 0.013 (closure) | 0.002 | timeout | timeout |
