## The tuned rows, default gate, seeds 1 to 3

| Row | Exact products (M) | Zero rows | Ruled | Batches sketched | Saved | Sketch cost | Saved, ungated | Exact ÷ sketch, `call_ns` | Sketch MiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| eco-13@m31 | 4,320.1 | 2036 | 1924 | 13 / 27 | +49.9% | 3.2% | — | 1.95 | 73 |
| katsura-12@m31 | 1,460.1 | 273 | 228 | 4 / 12 | +29.7% | 4.5% | — | 0.90 | 42 |
| gen-chandrasekhar-h-12@m31 | 1,489.6 | 4017 | 3289 | 6 / 13 | +66.7% | 4.5% | — | 1.19 | 53 |
| mq-full-12-s0@m31 | 12,269.9 | 1029 | 940 | 7 / 12 | +40.0% | 7.3% | — | 1.18 | 74 |
| noon-9@m31 | 17.4 | 683 | 0 | 0 / 17 | +0.0% | 0.0% | — | 1.00 | 0 |
| eco-13@w59 | 4,320.1 | 2036 | 1966 | 16 / 27 | +51.9% | 1.7% | — | 1.39 | 111 |
| katsura-12@w59 | 1,460.1 | 273 | 241 | 5 / 12 | +33.9% | 2.5% | — | 1.85 | 62 |
| gen-chandrasekhar-h-12@w59 | 1,489.6 | 4017 | 2992 | 6 / 13 | +67.6% | 2.2% | — | 1.62 | 81 |
| mq-full-12-s0@w59 | 12,269.9 | 1029 | 940 | 7 / 12 | +43.6% | 3.6% | — | 1.53 | 119 |
| noon-9@w59 | 17.4 | 683 | 0 | 0 / 17 | +0.0% | 0.0% | — | 0.98 | 0 |

## The untuned rows, default gate, seed 1

| Row | Exact products (M) | Zero rows | Ruled | Batches sketched | Saved | Sketch cost | Saved, ungated | Exact ÷ sketch, `call_ns` | Sketch MiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| gen-chandrasekhar-h-11@m31 | 274.4 | 1981 | 1474 | 5 / 12 | +62.3% | 6.2% | +68.1% | 1.42 | 15 |
| gen-chandrasekhar-h-13@m31 | 8,094.6 | 8100 | 7007 | 6 / 14 | +61.9% | 2.6% | +72.8% | 1.05 | 188 |
| mq-full-13-s0@m31 | 83,078.7 | 1796 | 1683 | 8 / 13 | +39.8% | 5.9% | +41.7% | 1.18 | 284 |
| gen-phosphorylation-3@m31 | 0.0 | 20 | 0 | 0 / 5 | +0.0% | 0.0% | -80.7% | 0.95 | 0 |
| sd-hairer-2@m31 | 751.0 | 339 | 0 | 0 / 29 | +0.0% | 0.0% | -45.4% | 1.10 | 0 |
| sd-verschelde-chemkin@m31 | 0.1 | 29 | 0 | 0 / 9 | +0.0% | 0.0% | -49.0% | 1.00 | 0 |
| sd-signaltheory-f744@m31 | 1.8 | 195 | 0 | 0 / 9 | +0.0% | 0.0% | +21.8% | 0.93 | 0 |
| sd-singular-schwarz-11@m31 | 3.1 | 346 | 0 | 0 / 11 | +0.0% | 0.0% | -13.6% | 0.98 | 0 |
| sd-robot-romin@m31 | 0.0 | 4 | 0 | 0 / 6 | +0.0% | 0.0% | -445.4% | 0.92 | 0 |
| gen-chandrasekhar-h-11@w59 | 274.4 | 1981 | 1804 | 6 / 12 | +66.4% | 3.2% | +72.5% | 1.43 | 22 |
| gen-chandrasekhar-h-13@w59 | 8,094.6 | 8100 | 6513 | 7 / 14 | +70.7% | 1.6% | +74.8% | 1.10 | 284 |
| mq-full-13-s0@w59 | 83,078.7 | 1796 | 1683 | 8 / 13 | +42.7% | 3.0% | +44.8% | 1.81 | 441 |
| gen-phosphorylation-3@w59 | 0.0 | 20 | 0 | 0 / 5 | +0.0% | 0.0% | -13.8% | 0.85 | 0 |
| sd-hairer-2@w59 | 751.0 | 339 | 0 | 0 / 29 | +0.0% | 0.0% | -21.9% | 0.95 | 0 |
| sd-verschelde-chemkin@w59 | 0.1 | 29 | 8 | 1 / 9 | +6.6% | 5.1% | -2.6% | 1.02 | 0 |
| sd-signaltheory-f744@w59 | 1.8 | 195 | 0 | 0 / 9 | +0.0% | 0.0% | +40.5% | 0.97 | 0 |
| sd-singular-schwarz-11@w59 | 3.1 | 346 | 86 | 1 / 11 | +6.2% | 6.0% | +12.2% | 0.99 | 1 |
| sd-robot-romin@w59 | 0.0 | 4 | 0 | 0 / 6 | +0.0% | 0.0% | -212.3% | 1.04 | 0 |

Every digest, batch count and zero-row count of the 66 complete sketch runs equals the exact arm's.


30 of the tuned rows' sketch runs rule the same rows in the same number of batches as at the tag.
