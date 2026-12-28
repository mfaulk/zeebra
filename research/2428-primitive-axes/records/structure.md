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
| koalabear | dense | mul | 1024 | 1 | 0.050 | 0.034 | 0.054 | 1.50 | 0.94 |
| koalabear | dense | mul | 8192 | 1 | 0.434 | 0.145 | 0.508 | 3.00 | 0.86 |
| koalabear | dense | mul | 65536 | 1 | 3.771 | 1.354 | 5.945 | 2.78 | 0.63 |
| koalabear | dense | divrem | 1024 | 1 | 0.252 | 0.111 | 0.339 | 2.27 | 0.74 |
| koalabear | dense | divrem | 8192 | 1 | 2.005 | 0.566 | 3.246 | 3.54 | 0.62 |
| koalabear | dense | divrem | 65536 | 1 | 17.667 | 4.782 | 35.083 | 3.69 | 0.50 |
| koalabear | dense | gcd | 1024 | 1 | 0.776 | 0.445 | 0.711 | 1.75 | 1.09 |
| koalabear | dense | gcd | 8192 | 1 | 14.885 | 10.347 | 11.815 | 1.44 | 1.26 |
| koalabear | dense | gcd | 65536 | 1 | 172.160 | 115.834 | 146.058 | 1.49 | 1.18 |
| koalabear | dense | resultant | 1024 | 1 | 0.780 | 0.435 | 0.709 | 1.79 | 1.10 |
| koalabear | dense | resultant | 8192 | 1 | 38.211 | 10.194 | 11.907 | 3.75 | 3.21 |
| koalabear | dense | resultant | 65536 | 1 | 2458.375 | 115.314 | 145.569 | 21.32 | 16.89 |
| koalabear | sparse16 | mul | 1024 | 1 | 0.052 | 0.034 | 0.053 | 1.52 | 0.99 |
| koalabear | sparse16 | mul | 8192 | 1 | 0.424 | 0.147 | 0.511 | 2.88 | 0.83 |
| koalabear | sparse16 | mul | 65536 | 1 | 3.830 | 1.403 | 5.946 | 2.73 | 0.64 |
| koalabear | sparse16 | divrem | 1024 | 1 | 0.255 | 0.106 | 0.336 | 2.40 | 0.76 |
| koalabear | sparse16 | divrem | 8192 | 1 | 2.007 | 0.577 | 3.244 | 3.48 | 0.62 |
| koalabear | sparse16 | divrem | 65536 | 1 | 17.566 | 4.780 | 34.705 | 3.67 | 0.51 |
| koalabear | sparse16 | gcd | 1024 | 1 | 0.756 | 0.441 | 0.708 | 1.71 | 1.07 |
| koalabear | sparse16 | gcd | 8192 | 1 | 14.910 | 10.116 | 11.765 | 1.47 | 1.27 |
| koalabear | sparse16 | gcd | 65536 | 1 | 172.728 | 113.816 | 147.473 | 1.52 | 1.17 |
| koalabear | sparse16 | resultant | 1024 | 1 | 0.765 | 0.441 | 0.719 | 1.73 | 1.06 |
| koalabear | sparse16 | resultant | 8192 | 1 | 38.264 | 10.385 | 11.822 | 3.68 | 3.24 |
| koalabear | sparse16 | resultant | 65536 | 1 | 2461.576 | 114.943 | 147.687 | 21.42 | 16.67 |
| koalabear | sparse256 | mul | 1024 | 1 | 0.051 | 0.034 | 0.054 | 1.50 | 0.95 |
| koalabear | sparse256 | mul | 8192 | 1 | 0.423 | 0.144 | 0.496 | 2.94 | 0.85 |
| koalabear | sparse256 | mul | 65536 | 1 | 3.728 | 1.388 | 6.037 | 2.69 | 0.62 |
| koalabear | sparse256 | divrem | 1024 | 1 | 0.250 | 0.109 | 0.294 | 2.30 | 0.85 |
| koalabear | sparse256 | divrem | 8192 | 1 | 2.035 | 0.578 | 3.256 | 3.52 | 0.62 |
| koalabear | sparse256 | divrem | 65536 | 1 | 17.901 | 4.771 | 34.100 | 3.75 | 0.52 |
| koalabear | sparse256 | gcd | 1024 | 1 | 0.618 | 0.344 | 0.615 | 1.80 | 1.00 |
| koalabear | sparse256 | gcd | 8192 | 1 | 14.843 | 10.128 | 11.670 | 1.47 | 1.27 |
| koalabear | sparse256 | gcd | 65536 | 1 | 170.636 | 115.348 | 146.673 | 1.48 | 1.16 |
| koalabear | sparse256 | resultant | 1024 | 1 | 0.483 | 0.267 | 0.547 | 1.81 | 0.88 |
| koalabear | sparse256 | resultant | 8192 | 1 | 37.169 | 10.225 | 11.793 | 3.63 | 3.15 |
| koalabear | sparse256 | resultant | 65536 | 1 | 2438.317 | 113.846 | 146.059 | 21.42 | 16.69 |
| goldilocks | dense | mul | 1024 | 1 | 0.152 | 0.060 | 0.138 | 2.51 | 1.10 |
| goldilocks | dense | mul | 8192 | 1 | 1.451 | 0.542 | 1.202 | 2.68 | 1.21 |
| goldilocks | dense | mul | 65536 | 1 | 15.755 | 5.065 | 12.476 | 3.11 | 1.26 |
| goldilocks | dense | divrem | 1024 | 1 | 0.665 | 0.176 | 0.540 | 3.78 | 1.23 |
| goldilocks | dense | divrem | 8192 | 1 | 6.516 | 1.678 | 4.993 | 3.88 | 1.31 |
| goldilocks | dense | divrem | 65536 | 1 | 71.052 | 15.194 | 47.568 | 4.68 | 1.49 |
| goldilocks | dense | gcd | 1024 | 1 | 1.064 | 0.798 | 3.992 | 1.33 | 0.27 |
| goldilocks | dense | gcd | 8192 | 1 | 26.996 | 20.473 | 48.314 | 1.32 | 0.56 |
| goldilocks | dense | gcd | 65536 | 1 | 361.283 | 264.401 | 518.070 | 1.37 | 0.70 |
| goldilocks | dense | resultant | 1024 | 1 | 1.068 | 0.783 | 4.107 | 1.36 | 0.26 |
| goldilocks | dense | resultant | 8192 | 1 | 52.471 | 20.263 | 48.124 | 2.59 | 1.09 |
| goldilocks | dense | resultant | 65536 | 1 | 3259.093 | 266.446 | 529.928 | 12.23 | 6.15 |
| goldilocks | sparse16 | mul | 1024 | 1 | 0.153 | 0.057 | 0.126 | 2.70 | 1.21 |
| goldilocks | sparse16 | mul | 8192 | 1 | 1.455 | 0.533 | 1.149 | 2.73 | 1.27 |
| goldilocks | sparse16 | mul | 65536 | 1 | 15.585 | 4.996 | 12.300 | 3.12 | 1.27 |
| goldilocks | sparse16 | divrem | 1024 | 1 | 0.665 | 0.176 | 0.509 | 3.77 | 1.31 |
| goldilocks | sparse16 | divrem | 8192 | 1 | 6.442 | 1.643 | 4.854 | 3.92 | 1.33 |
| goldilocks | sparse16 | divrem | 65536 | 1 | 73.236 | 15.231 | 48.187 | 4.81 | 1.52 |
| goldilocks | sparse16 | gcd | 1024 | 1 | 1.046 | 0.786 | 3.994 | 1.33 | 0.26 |
| goldilocks | sparse16 | gcd | 8192 | 1 | 27.195 | 20.465 | 47.060 | 1.33 | 0.58 |
| goldilocks | sparse16 | gcd | 65536 | 1 | 364.876 | 265.371 | 522.691 | 1.37 | 0.70 |
| goldilocks | sparse16 | resultant | 1024 | 1 | 1.005 | 0.745 | 4.072 | 1.35 | 0.25 |
| goldilocks | sparse16 | resultant | 8192 | 1 | 52.810 | 20.628 | 48.481 | 2.56 | 1.09 |
| goldilocks | sparse16 | resultant | 65536 | 1 | 3251.468 | 266.676 | 522.591 | 12.19 | 6.22 |
| goldilocks | sparse256 | mul | 1024 | 1 | 0.151 | 0.054 | 0.097 | 2.82 | 1.56 |
| goldilocks | sparse256 | mul | 8192 | 1 | 1.450 | 0.484 | 0.921 | 2.99 | 1.57 |
| goldilocks | sparse256 | mul | 65536 | 1 | 16.050 | 4.890 | 11.007 | 3.28 | 1.46 |
| goldilocks | sparse256 | divrem | 1024 | 1 | 0.690 | 0.167 | 0.412 | 4.13 | 1.67 |
| goldilocks | sparse256 | divrem | 8192 | 1 | 6.441 | 1.602 | 4.426 | 4.02 | 1.46 |
| goldilocks | sparse256 | divrem | 65536 | 1 | 72.302 | 15.125 | 46.760 | 4.78 | 1.55 |
| goldilocks | sparse256 | gcd | 1024 | 1 | 0.442 | 0.231 | 1.786 | 1.92 | 0.25 |
| goldilocks | sparse256 | gcd | 8192 | 1 | 26.750 | 20.067 | 46.907 | 1.33 | 0.57 |
| goldilocks | sparse256 | gcd | 65536 | 1 | 357.879 | 262.751 | 512.647 | 1.36 | 0.70 |
| goldilocks | sparse256 | resultant | 1024 | 1 | 0.926 | 0.659 | 3.821 | 1.41 | 0.24 |
| goldilocks | sparse256 | resultant | 8192 | 1 | 47.788 | 19.818 | 46.219 | 2.41 | 1.03 |
| goldilocks | sparse256 | resultant | 65536 | 1 | 3145.274 | 262.855 | 518.655 | 11.97 | 6.06 |
| p64m59 | dense | mul | 1024 | 1 | 0.193 | 0.059 | 0.130 | 3.29 | 1.48 |
| p64m59 | dense | mul | 8192 | 1 | 5.178 | 0.524 | 1.150 | 9.89 | 4.50 |
| p64m59 | dense | mul | 65536 | 1 | 47.686 | 4.909 | 11.839 | 9.71 | 4.03 |
| p64m59 | dense | divrem | 1024 | 1 | 1.151 | 0.171 | 0.515 | 6.72 | 2.24 |
| p64m59 | dense | divrem | 8192 | 1 | 22.221 | 1.613 | 4.690 | 13.78 | 4.74 |
| p64m59 | dense | divrem | 65536 | 1 | 225.701 | 15.676 | 47.274 | 14.40 | 4.77 |
| p64m59 | dense | gcd | 1024 | 1 | 1.334 | 0.770 | 3.885 | 1.73 | 0.34 |
| p64m59 | dense | gcd | 8192 | 1 | 47.055 | 19.761 | 46.442 | 2.38 | 1.01 |
| p64m59 | dense | gcd | 65536 | 1 | 864.522 | 258.111 | 500.755 | 3.35 | 1.73 |
| p64m59 | dense | resultant | 1024 | 1 | 1.330 | 0.771 | 3.962 | 1.73 | 0.34 |
| p64m59 | dense | resultant | 8192 | 1 | 69.438 | 19.811 | 46.718 | 3.51 | 1.49 |
| p64m59 | dense | resultant | 65536 | 1 | 4189.293 | 258.207 | 500.442 | 16.22 | 8.37 |
| p64m59 | sparse16 | mul | 1024 | 1 | 0.193 | 0.055 | 0.123 | 3.52 | 1.57 |
| p64m59 | sparse16 | mul | 8192 | 1 | 5.174 | 0.515 | 1.127 | 10.04 | 4.59 |
| p64m59 | sparse16 | mul | 65536 | 1 | 47.880 | 4.909 | 11.622 | 9.75 | 4.12 |
| p64m59 | sparse16 | divrem | 1024 | 1 | 1.149 | 0.170 | 0.487 | 6.77 | 2.36 |
| p64m59 | sparse16 | divrem | 8192 | 1 | 22.214 | 1.616 | 4.626 | 13.75 | 4.80 |
| p64m59 | sparse16 | divrem | 65536 | 1 | 200.917 | 15.608 | 45.741 | 12.87 | 4.39 |
| p64m59 | sparse16 | gcd | 1024 | 1 | 1.308 | 0.763 | 3.895 | 1.71 | 0.34 |
| p64m59 | sparse16 | gcd | 8192 | 1 | 47.403 | 19.791 | 46.071 | 2.40 | 1.03 |
| p64m59 | sparse16 | gcd | 65536 | 1 | 864.974 | 258.005 | 499.650 | 3.35 | 1.73 |
| p64m59 | sparse16 | resultant | 1024 | 1 | 1.313 | 0.758 | 3.977 | 1.73 | 0.33 |
| p64m59 | sparse16 | resultant | 8192 | 1 | 69.178 | 19.953 | 46.526 | 3.47 | 1.49 |
| p64m59 | sparse16 | resultant | 65536 | 1 | 4284.031 | 263.413 | 512.970 | 16.26 | 8.35 |
| p64m59 | sparse256 | mul | 1024 | 1 | 0.195 | 0.055 | 0.097 | 3.56 | 2.02 |
| p64m59 | sparse256 | mul | 8192 | 1 | 5.346 | 0.481 | 0.905 | 11.12 | 5.91 |
| p64m59 | sparse256 | mul | 65536 | 1 | 50.739 | 4.965 | 11.078 | 10.22 | 4.58 |
| p64m59 | sparse256 | divrem | 1024 | 1 | 1.193 | 0.166 | 0.430 | 7.17 | 2.77 |
| p64m59 | sparse256 | divrem | 8192 | 1 | 22.707 | 1.618 | 4.442 | 14.03 | 5.11 |
| p64m59 | sparse256 | divrem | 65536 | 1 | 212.810 | 15.931 | 47.188 | 13.36 | 4.51 |
| p64m59 | sparse256 | gcd | 1024 | 1 | 0.757 | 0.341 | 2.257 | 2.22 | 0.34 |
| p64m59 | sparse256 | gcd | 8192 | 1 | 48.514 | 20.348 | 47.094 | 2.38 | 1.03 |
| p64m59 | sparse256 | gcd | 65536 | 1 | 895.154 | 262.629 | 527.105 | 3.41 | 1.70 |
| p64m59 | sparse256 | resultant | 1024 | 1 | 1.201 | 0.693 | 3.619 | 1.73 | 0.33 |
| p64m59 | sparse256 | resultant | 8192 | 1 | 70.572 | 20.418 | 48.600 | 3.46 | 1.45 |
| p64m59 | sparse256 | resultant | 65536 | 1 | 4428.485 | 265.709 | 540.451 | 16.67 | 8.19 |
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
| koalabear | dense | interpolate | 1024 | 1 | 1.357 | 0.618 | 5.646 | 2.20 | 0.24 |
| koalabear | dense | interpolate | 8192 | 1 | 19.850 | 8.190 | 364.737 | 2.42 | 0.05 |
| koalabear | sparse16 | interpolate | 1024 | 1 | 1.347 | 0.617 | 5.716 | 2.18 | 0.24 |
| koalabear | sparse16 | interpolate | 8192 | 1 | 19.777 | 8.223 | 362.210 | 2.41 | 0.05 |
| goldilocks | dense | interpolate | 1024 | 1 | 1.673 | 1.002 | 55.110 | 1.67 | 0.03 |
| goldilocks | dense | interpolate | 8192 | 1 | 23.642 | 14.853 | 3530.973 | 1.59 | 0.01 |
| goldilocks | sparse16 | interpolate | 1024 | 1 | 1.685 | 1.007 | 54.913 | 1.67 | 0.03 |
| goldilocks | sparse16 | interpolate | 8192 | 1 | 23.438 | 14.798 | 3552.324 | 1.58 | 0.01 |
| p64m59 | dense | interpolate | 1024 | 1 | 2.498 | 1.004 | 55.875 | 2.49 | 0.04 |
| p64m59 | dense | interpolate | 8192 | 1 | 56.395 | 14.589 | 3566.611 | 3.87 | 0.02 |
| p64m59 | sparse16 | interpolate | 1024 | 1 | 2.529 | 0.988 | 55.261 | 2.56 | 0.05 |
| p64m59 | sparse16 | interpolate | 8192 | 1 | 57.178 | 14.712 | 3544.378 | 3.89 | 0.02 |
