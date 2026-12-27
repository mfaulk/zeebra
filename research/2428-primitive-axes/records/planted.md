zeebra binary: <target>/release/examples/univariate_primitives
flint driver: flint-primitives-driver contract 2
flint driver: flint 3.6.0 (headers 3.6.0), gmp 6.3.0
flint driver: driver cflags: -O2 -std=gnu17 -mcpu=native
flint driver: flint threads: 1
ntl driver: ntl-primitives-driver contract 2
ntl driver: ntl 11.6.0
ntl driver: driver cflags: -O2 -std=c++17 -mcpu=native
affinity: unpinned
rounds: 2, cap: 2s a call, threads: 1

| field | structure | primitive | n | threads | Zeebra (ms) | FLINT (ms) | NTL (ms) | Zeebra / FLINT | Zeebra / NTL |
|---|---|---|--:|--:|--:|--:|--:|--:|--:|
| koalabear | gcdhalf | gcd | 1024 | 1 | 0.536 | 0.293 | 0.511 | 1.83 | 1.05 |
| koalabear | gcdhalf | gcd | 8192 | 1 | 8.671 | 6.131 | 7.029 | 1.41 | 1.23 |
| koalabear | gcdhalf | gcd | 32768 | 1 | 43.452 | 28.940 | 39.333 | 1.50 | 1.10 |
| koalabear | gcdhalf | resultant | 1024 | 1 | 0.530 | 0.306 | 0.518 | 1.73 | 1.02 |
| koalabear | gcdhalf | resultant | 8192 | 1 | 28.787 | 6.147 | 7.130 | 4.68 | 4.04 |
| koalabear | gcdhalf | resultant | 32768 | 1 | 463.587 | 29.276 | 39.169 | 15.83 | 11.84 |
| koalabear | gcdone | gcd | 1024 | 1 | 0.768 | 0.442 | 0.707 | 1.74 | 1.09 |
| koalabear | gcdone | gcd | 8192 | 1 | 15.244 | 10.411 | 11.799 | 1.46 | 1.29 |
| koalabear | gcdone | gcd | 32768 | 1 | 78.238 | 52.867 | 66.356 | 1.48 | 1.18 |
| koalabear | gcdone | resultant | 1024 | 1 | 0.778 | 0.440 | 0.721 | 1.77 | 1.08 |
| koalabear | gcdone | resultant | 8192 | 1 | 38.896 | 10.415 | 12.513 | 3.73 | 3.11 |
| koalabear | gcdone | resultant | 32768 | 1 | 619.814 | 53.301 | 65.951 | 11.63 | 9.40 |
| koalabear | gcdnear | gcd | 1024 | 1 | 0.775 | 0.442 | 0.714 | 1.75 | 1.09 |
| koalabear | gcdnear | gcd | 8192 | 1 | 15.257 | 10.429 | 11.998 | 1.46 | 1.27 |
| koalabear | gcdnear | gcd | 32768 | 1 | 78.064 | 52.748 | 67.083 | 1.48 | 1.16 |
| koalabear | gcdnear | resultant | 1024 | 1 | 0.778 | 0.441 | 0.723 | 1.76 | 1.08 |
| koalabear | gcdnear | resultant | 8192 | 1 | 38.947 | 10.445 | 12.078 | 3.73 | 3.22 |
| koalabear | gcdnear | resultant | 32768 | 1 | 617.904 | 53.208 | 68.453 | 11.61 | 9.03 |
| koalabear | sqfree | gcd | 1024 | 1 | 0.006 | 0.004 | 0.081 | 1.59 | 0.08 |
| koalabear | sqfree | gcd | 8192 | 1 | 0.088 | 0.126 | 0.894 | 0.70 | 0.10 |
| koalabear | sqfree | gcd | 32768 | 1 | 0.325 | 0.741 | 4.451 | 0.44 | 0.07 |
| koalabear | sqfree | resultant | 1024 | 1 | 0.006 | 0.004 | 0.080 | 1.58 | 0.07 |
| koalabear | sqfree | resultant | 8192 | 1 | 0.042 | 0.125 | 0.892 | 0.34 | 0.05 |
| koalabear | sqfree | resultant | 32768 | 1 | 0.168 | 0.717 | 3.928 | 0.23 | 0.04 |
| m31 | gcdhalf | gcd | 1024 | 1 | 0.271 | 0.308 | 0.514 | 0.88 | 0.53 |
| m31 | gcdhalf | gcd | 8192 | 1 | 9.657 | 6.288 | 6.966 | 1.54 | 1.39 |
| m31 | gcdhalf | gcd | 32768 | 1 | 84.889 | 34.976 | 38.553 | 2.43 | 2.20 |
| m31 | gcdhalf | resultant | 1024 | 1 | 0.272 | 0.301 | 0.509 | 0.90 | 0.54 |
| m31 | gcdhalf | resultant | 8192 | 1 | 13.177 | 6.330 | 7.572 | 2.08 | 1.74 |
| m31 | gcdhalf | resultant | 32768 | 1 | 219.430 | 35.501 | 37.513 | 6.18 | 5.85 |
| m31 | gcdone | gcd | 1024 | 1 | 0.418 | 0.447 | 0.711 | 0.94 | 0.59 |
| m31 | gcdone | gcd | 8192 | 1 | 14.941 | 10.666 | 12.185 | 1.40 | 1.23 |
| m31 | gcdone | gcd | 32768 | 1 | 128.054 | 61.439 | 68.190 | 2.08 | 1.88 |
| m31 | gcdone | resultant | 1024 | 1 | 0.419 | 0.445 | 0.721 | 0.94 | 0.58 |
| m31 | gcdone | resultant | 8192 | 1 | 17.828 | 10.541 | 12.850 | 1.69 | 1.39 |
| m31 | gcdone | resultant | 32768 | 1 | 287.397 | 61.159 | 67.745 | 4.70 | 4.24 |
| m31 | gcdnear | gcd | 1024 | 1 | 0.421 | 0.442 | 0.711 | 0.95 | 0.59 |
| m31 | gcdnear | gcd | 8192 | 1 | 14.932 | 10.676 | 11.817 | 1.40 | 1.26 |
| m31 | gcdnear | gcd | 32768 | 1 | 125.019 | 60.164 | 65.044 | 2.08 | 1.92 |
| m31 | gcdnear | resultant | 1024 | 1 | 0.418 | 0.443 | 0.724 | 0.94 | 0.58 |
| m31 | gcdnear | resultant | 8192 | 1 | 17.757 | 10.565 | 12.256 | 1.68 | 1.45 |
| m31 | gcdnear | resultant | 32768 | 1 | 290.930 | 61.503 | 67.777 | 4.73 | 4.29 |
| m31 | sqfree | gcd | 1024 | 1 | 0.003 | 0.004 | 0.081 | 0.86 | 0.04 |
| m31 | sqfree | gcd | 8192 | 1 | 0.045 | 0.128 | 0.893 | 0.35 | 0.05 |
| m31 | sqfree | gcd | 32768 | 1 | 0.159 | 0.781 | 4.104 | 0.20 | 0.04 |
| m31 | sqfree | resultant | 1024 | 1 | 0.003 | 0.004 | 0.080 | 0.87 | 0.04 |
| m31 | sqfree | resultant | 8192 | 1 | 0.022 | 0.125 | 0.887 | 0.18 | 0.03 |
| m31 | sqfree | resultant | 32768 | 1 | 0.089 | 0.736 | 3.885 | 0.12 | 0.02 |
| goldilocks | gcdhalf | gcd | 1024 | 1 | 0.717 | 0.560 | 2.358 | 1.28 | 0.30 |
| goldilocks | gcdhalf | gcd | 8192 | 1 | 15.957 | 12.356 | 26.742 | 1.29 | 0.60 |
| goldilocks | gcdhalf | gcd | 32768 | 1 | 90.243 | 67.011 | 131.729 | 1.35 | 0.69 |
| goldilocks | gcdhalf | resultant | 1024 | 1 | 0.717 | 0.552 | 2.346 | 1.30 | 0.31 |
| goldilocks | gcdhalf | resultant | 8192 | 1 | 38.509 | 12.417 | 26.318 | 3.10 | 1.46 |
| goldilocks | gcdhalf | resultant | 32768 | 1 | 617.665 | 65.984 | 131.769 | 9.36 | 4.69 |
| goldilocks | gcdone | gcd | 1024 | 1 | 1.066 | 0.794 | 4.021 | 1.34 | 0.27 |
| goldilocks | gcdone | gcd | 8192 | 1 | 26.778 | 20.223 | 47.727 | 1.32 | 0.56 |
| goldilocks | gcdone | gcd | 32768 | 1 | 154.120 | 116.660 | 237.761 | 1.32 | 0.65 |
| goldilocks | gcdone | resultant | 1024 | 1 | 1.065 | 0.793 | 4.058 | 1.34 | 0.26 |
| goldilocks | gcdone | resultant | 8192 | 1 | 53.055 | 20.264 | 48.159 | 2.62 | 1.10 |
| goldilocks | gcdone | resultant | 32768 | 1 | 814.669 | 116.284 | 240.791 | 7.01 | 3.38 |
| goldilocks | gcdnear | gcd | 1024 | 1 | 1.066 | 0.798 | 4.044 | 1.34 | 0.26 |
| goldilocks | gcdnear | gcd | 8192 | 1 | 27.139 | 20.214 | 47.014 | 1.34 | 0.58 |
| goldilocks | gcdnear | gcd | 32768 | 1 | 155.482 | 115.626 | 238.128 | 1.34 | 0.65 |
| goldilocks | gcdnear | resultant | 1024 | 1 | 1.072 | 0.793 | 4.100 | 1.35 | 0.26 |
| goldilocks | gcdnear | resultant | 8192 | 1 | 52.667 | 20.594 | 49.078 | 2.56 | 1.07 |
| goldilocks | gcdnear | resultant | 32768 | 1 | 820.710 | 115.854 | 239.656 | 7.08 | 3.42 |
| goldilocks | sqfree | gcd | 1024 | 1 | 0.008 | 0.006 | 0.290 | 1.35 | 0.03 |
| goldilocks | sqfree | gcd | 8192 | 1 | 0.122 | 0.205 | 2.484 | 0.60 | 0.05 |
| goldilocks | sqfree | gcd | 32768 | 1 | 0.545 | 1.032 | 10.868 | 0.53 | 0.05 |
| goldilocks | sqfree | resultant | 1024 | 1 | 0.008 | 0.006 | 0.280 | 1.36 | 0.03 |
| goldilocks | sqfree | resultant | 8192 | 1 | 0.055 | 0.200 | 2.443 | 0.28 | 0.02 |
| goldilocks | sqfree | resultant | 32768 | 1 | 0.212 | 1.042 | 10.429 | 0.20 | 0.02 |
| p64m59 | gcdhalf | gcd | 1024 | 1 | 0.942 | 0.558 | 2.340 | 1.69 | 0.40 |
| p64m59 | gcdhalf | gcd | 8192 | 1 | 31.679 | 12.392 | 26.791 | 2.56 | 1.18 |
| p64m59 | gcdhalf | gcd | 32768 | 1 | 220.267 | 65.725 | 127.652 | 3.35 | 1.73 |
| p64m59 | gcdhalf | resultant | 1024 | 1 | 0.922 | 0.550 | 2.352 | 1.68 | 0.39 |
| p64m59 | gcdhalf | resultant | 8192 | 1 | 53.611 | 12.408 | 26.985 | 4.32 | 1.99 |
| p64m59 | gcdhalf | resultant | 32768 | 1 | 822.499 | 66.502 | 132.156 | 12.37 | 6.22 |
| p64m59 | gcdone | gcd | 1024 | 1 | 1.379 | 0.795 | 3.967 | 1.74 | 0.35 |
| p64m59 | gcdone | gcd | 8192 | 1 | 48.923 | 20.524 | 47.000 | 2.38 | 1.04 |
| p64m59 | gcdone | gcd | 32768 | 1 | 355.206 | 116.557 | 231.018 | 3.05 | 1.54 |
| p64m59 | gcdone | resultant | 1024 | 1 | 1.381 | 0.790 | 4.086 | 1.75 | 0.34 |
| p64m59 | gcdone | resultant | 8192 | 1 | 71.226 | 20.264 | 48.784 | 3.51 | 1.46 |
| p64m59 | gcdone | resultant | 32768 | 1 | 1095.437 | 115.084 | 234.389 | 9.52 | 4.67 |
| p64m59 | gcdnear | gcd | 1024 | 1 | 1.361 | 0.800 | 4.044 | 1.70 | 0.34 |
| p64m59 | gcdnear | gcd | 8192 | 1 | 47.824 | 20.556 | 47.837 | 2.33 | 1.00 |
| p64m59 | gcdnear | gcd | 32768 | 1 | 352.632 | 116.643 | 236.343 | 3.02 | 1.49 |
| p64m59 | gcdnear | resultant | 1024 | 1 | 1.357 | 0.793 | 4.066 | 1.71 | 0.33 |
| p64m59 | gcdnear | resultant | 8192 | 1 | 71.084 | 20.300 | 48.479 | 3.50 | 1.47 |
| p64m59 | gcdnear | resultant | 32768 | 1 | 1097.155 | 114.490 | 235.839 | 9.58 | 4.65 |
| p64m59 | sqfree | gcd | 1024 | 1 | 0.011 | 0.006 | 0.293 | 1.69 | 0.04 |
| p64m59 | sqfree | gcd | 8192 | 1 | 0.169 | 0.206 | 2.411 | 0.82 | 0.07 |
| p64m59 | sqfree | gcd | 32768 | 1 | 0.737 | 1.070 | 10.897 | 0.69 | 0.07 |
| p64m59 | sqfree | resultant | 1024 | 1 | 0.010 | 0.006 | 0.285 | 1.70 | 0.04 |
| p64m59 | sqfree | resultant | 8192 | 1 | 0.072 | 0.200 | 2.413 | 0.36 | 0.03 |
| p64m59 | sqfree | resultant | 32768 | 1 | 0.282 | 1.019 | 10.395 | 0.28 | 0.03 |
