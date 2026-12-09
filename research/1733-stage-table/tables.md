## 1. The call

Seconds of the library call. ¹ marks a cell whose attempts were all flagged.

| Row | 1 | 8 | 8 (wb) | 32 | 64 | 128 threads |
|---|---:|---:|---:|---:|---:|---:|
| babybear/bilinear-4x12-s1 | 74.1 | 36.5 | 36.1 | 28.5 | 29.0 | 32.7 |
| babybear/mq-full-14-s0 | 267.5 | 47.1 | 46.6 | 18.3 | 15.3¹ | 15.2 |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | 444.4 | 63.4 | 63.3 | 18.9 | 13.0¹ | 13.7 |
| goldilocks/mq-full-13-s0 | 123.4 | 18.1 | 18.1 | 5.9 | 4.3 | 4.4 |

## 2. Occupancy

CPU seconds of the call over (call seconds × threads): the share of the threads the call kept busy.

| Row | 1 | 8 | 8 (wb) | 32 | 64 | 128 threads |
|---|---:|---:|---:|---:|---:|---:|
| babybear/bilinear-4x12-s1 | 0.99 | 0.44 | 0.45 | 0.19 | 0.15 | 0.18 |
| babybear/mq-full-14-s0 | 0.99 | 0.90 | 0.90 | 0.70 | 0.63 | 0.61 |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | 0.99 | 0.96 | 0.96 | 0.84 | 0.74 | 0.71 |
| goldilocks/mq-full-13-s0 | 0.99 | 0.94 | 0.95 | 0.79 | 0.68 | 0.65 |

## 3. Stages

Seconds of each part of the call (M39 T's ten parts). The three team parts are marked; the others ran on the calling thread at M39.

**babybear/bilinear-4x12-s1**

| Part | 1 | 8 | 8 (wb) | 32 | 64 | 128 threads |
|---|---:|---:|---:|---:|---:|---:|
| bookkeeping | 8.72 | 8.88 | 8.72 | 8.77 | 8.76 | 8.91 |
| symbolic | 3.09 | 0.94 | 0.93 | 0.99 | 1.08 | 1.27 |
| setup | 0.76 | 0.82 | 0.83 | 0.69 | 0.42 | 0.27 |
| phase A (team) | 0.00 | 6.69 | 6.68 | 2.18 | 1.77 | 2.19 |
| cascade (team) | 0.00 | 1.26 | 1.25 | 1.28 | 1.80 | 3.11 |
| redo pass (team) | 0.00 | 4.63 | 4.61 | 1.39 | 1.02 | 1.17 |
| serial pass | 55.62 | 12.04 | 11.84 | 12.51 | 13.56 | 15.24 |
| settle | 0.30 | 0.31 | 0.29 | 0.32 | 0.32 | 0.29 |
| interreduction | 5.44 | 0.82 | 0.82 | 0.26 | 0.17 | 0.17 |
| other | 0.11 | 0.11 | 0.11 | 0.11 | 0.10 | 0.10 |
| call | 74.05 | 36.50 | 36.08 | 28.51 | 29.00 | 32.72 |

**babybear/mq-full-14-s0**

| Part | 1 | 8 | 8 (wb) | 32 | 64 | 128 threads |
|---|---:|---:|---:|---:|---:|---:|
| bookkeeping | 0.45 | 0.51 | 0.50 | 0.50 | 0.51 | 0.51 |
| symbolic | 11.77 | 2.16 | 2.12 | 1.89 | 1.91 | 1.96 |
| setup | 2.76 | 2.55 | 2.51 | 2.16 | 1.78 | 1.78 |
| phase A (team) | 0.00 | 31.40 | 31.12 | 9.32 | 7.59 | 6.98 |
| cascade (team) | 0.00 | 3.14 | 3.12 | 1.83 | 1.63 | 2.16 |
| redo pass (team) | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 |
| serial pass | 205.37 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 |
| settle | 0.40 | 0.47 | 0.47 | 0.47 | 0.46 | 0.42 |
| interreduction | 46.72 | 6.80 | 6.75 | 2.06 | 1.40 | 1.34 |
| other | 0.06 | 0.06 | 0.06 | 0.06 | 0.06 | 0.07 |
| call | 267.52 | 47.10 | 46.65 | 18.29 | 15.34 | 15.22 |

**gamba/gamba-minrank_d_3_p_2_q_8_r_2-15**

| Part | 1 | 8 | 8 (wb) | 32 | 64 | 128 threads |
|---|---:|---:|---:|---:|---:|---:|
| bookkeeping | 0.21 | 0.23 | 0.23 | 0.23 | 0.23 | 0.23 |
| symbolic | 9.78 | 1.94 | 1.93 | 1.69 | 1.68 | 1.83 |
| setup | 0.13 | 0.12 | 0.12 | 0.13 | 0.13 | 0.14 |
| phase A (team) | 0.00 | 51.75 | 51.59 | 13.33 | 8.30 | 8.64 |
| cascade (team) | 0.00 | 5.07 | 5.08 | 1.99 | 1.53 | 1.74 |
| redo pass (team) | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 |
| serial pass | 406.67 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 |
| settle | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 |
| interreduction | 27.53 | 4.02 | 4.02 | 1.21 | 0.84 | 0.82 |
| other | 0.12 | 0.28 | 0.29 | 0.31 | 0.30 | 0.28 |
| call | 444.44 | 63.41 | 63.25 | 18.89 | 13.02 | 13.67 |

**goldilocks/mq-full-13-s0**

| Part | 1 | 8 | 8 (wb) | 32 | 64 | 128 threads |
|---|---:|---:|---:|---:|---:|---:|
| bookkeeping | 0.12 | 0.13 | 0.13 | 0.13 | 0.13 | 0.13 |
| symbolic | 2.90 | 0.57 | 0.56 | 0.57 | 0.59 | 0.65 |
| setup | 0.10 | 0.11 | 0.11 | 0.11 | 0.11 | 0.12 |
| phase A (team) | 0.00 | 14.37 | 14.35 | 3.78 | 2.39 | 2.40 |
| cascade (team) | 0.00 | 1.64 | 1.63 | 0.78 | 0.61 | 0.67 |
| redo pass (team) | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 |
| serial pass | 112.84 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 |
| settle | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 |
| interreduction | 7.42 | 1.20 | 1.19 | 0.44 | 0.34 | 0.34 |
| other | 0.06 | 0.13 | 0.13 | 0.10 | 0.11 | 0.11 |
| call | 123.44 | 18.14 | 18.10 | 5.92 | 4.28 | 4.43 |

## 4. The one-thread parts, ranked

Each part outside the claim elimination's team, largest first, as seconds and as a share of the call.

**32 workers**

| Row | All one-thread parts | First | Second | Third | Fourth |
|---|---:|---:|---:|---:|---:|
| babybear/bilinear-4x12-s1 | 83% | serial pass 12.51 s (44%) | bookkeeping 8.77 s (31%) | symbolic 0.99 s (3%) | setup 0.69 s (2%) |
| babybear/mq-full-14-s0 | 39% | setup 2.16 s (12%) | interreduction 2.06 s (11%) | symbolic 1.89 s (10%) | bookkeeping 0.50 s (3%) |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | 19% | symbolic 1.69 s (9%) | interreduction 1.21 s (6%) | other 0.31 s (2%) | bookkeeping 0.23 s (1%) |
| goldilocks/mq-full-13-s0 | 23% | symbolic 0.57 s (10%) | interreduction 0.44 s (7%) | bookkeeping 0.13 s (2%) | setup 0.11 s (2%) |

**64 workers**

| Row | All one-thread parts | First | Second | Third | Fourth |
|---|---:|---:|---:|---:|---:|
| babybear/bilinear-4x12-s1 | 84% | serial pass 13.56 s (47%) | bookkeeping 8.76 s (30%) | symbolic 1.08 s (4%) | setup 0.42 s (1%) |
| babybear/mq-full-14-s0¹ | 40% | symbolic 1.91 s (12%) | setup 1.78 s (12%) | interreduction 1.40 s (9%) | bookkeeping 0.51 s (3%) |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15¹ | 24% | symbolic 1.68 s (13%) | interreduction 0.84 s (6%) | other 0.30 s (2%) | bookkeeping 0.23 s (2%) |
| goldilocks/mq-full-13-s0 | 30% | symbolic 0.59 s (14%) | interreduction 0.34 s (8%) | bookkeeping 0.13 s (3%) | setup 0.11 s (3%) |

**The team parts against the count**

Seconds of the three team parts together, and how far they fall per doubling of the count twice over (8 to 32) and once (32 to 64).

| Row | 8 | 32 | 64 | 128 threads | 8 ÷ 32 | 32 ÷ 64 |
|---|---:|---:|---:|---:|---:|---:|
| babybear/bilinear-4x12-s1 | 12.54 | 4.85 | 4.59 | 6.47 | 2.58 | 1.06 |
| babybear/mq-full-14-s0 | 34.24 | 11.15 | 9.22 | 9.14 | 3.07 | 1.21 |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | 56.67 | 15.32 | 9.84 | 10.38 | 3.70 | 1.56 |
| goldilocks/mq-full-13-s0 | 15.98 | 4.55 | 3.00 | 3.08 | 3.51 | 1.52 |

## 5. Hardware counters

User-mode counts over the whole process, per thousand instructions (PKI) where stated. The GHz columns are the runner's samples of the attempt's cores: the median counts a core while its worker is parked, the highest is a busy core.

| Cell | Instructions per cycle | L1d misses PKI | Cache misses PKI | dTLB load misses PKI | Cycles (10¹²) | Instructions (10¹²) | GHz, median | GHz, highest |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| babybear/bilinear-4x12-s1, 1 | 4.11 | 50.4 | 2.47 | 0.11 | 0.3 | 1.4 | 4.54 | 4.54 |
| babybear/bilinear-4x12-s1, 8 | 3.68 | 49.2 | 3.21 | 0.15 | 0.5 | 1.9 | 2.10 | 3.99 |
| babybear/bilinear-4x12-s1, 8 (wb) | 3.69 | 49.2 | 3.21 | 0.15 | 0.5 | 1.9 | 1.82 | 4.29 |
| babybear/bilinear-4x12-s1, 32 | 3.52 | 45.2 | 3.09 | 0.15 | 0.6 | 2.0 | 1.53 | 3.99 |
| babybear/bilinear-4x12-s1, 64 | 3.44 | 37.1 | 2.88 | 0.14 | 0.7 | 2.4 | 1.48 | 3.93 |
| babybear/bilinear-4x12-s1, 128 threads | 2.09 | 30.6 | 3.62 | 0.14 | 1.4 | 2.9 | 1.49 | 3.97 |
| babybear/mq-full-14-s0, 1 | 2.84 | 48.7 | 2.33 | 0.26 | 1.3 | 3.8 | 4.54 | 4.54 |
| babybear/mq-full-14-s0, 8 | 2.53 | 48.7 | 2.36 | 0.26 | 1.5 | 3.8 | 3.18 | 3.99 |
| babybear/mq-full-14-s0, 8 (wb) | 2.55 | 48.7 | 2.37 | 0.26 | 1.5 | 3.8 | 3.56 | 4.18 |
| babybear/mq-full-14-s0, 32 | 2.41 | 46.6 | 2.28 | 0.25 | 1.6 | 3.9 | 1.53 | 3.99 |
| babybear/mq-full-14-s0, 64 | 2.28 | 40.1 | 2.18 | 0.22 | 2.0 | 4.5 | 1.48 | 3.97 |
| babybear/mq-full-14-s0, 128 threads | 1.53 | 40.2 | 2.52 | 0.23 | 3.0 | 4.6 | 1.49 | 3.87 |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15, 1 | 3.68 | 10.0 | 1.76 | 0.10 | 2.0 | 7.4 | 4.54 | 4.54 |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15, 8 | 3.68 | 10.0 | 2.50 | 0.10 | 2.0 | 7.4 | 3.99 | 3.99 |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15, 8 (wb) | 3.68 | 10.0 | 2.50 | 0.10 | 2.0 | 7.4 | 3.99 | 4.15 |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15, 32 | 3.64 | 10.1 | 2.50 | 0.10 | 2.0 | 7.4 | 1.60 | 3.99 |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15, 64 | 3.60 | 10.1 | 2.58 | 0.10 | 2.1 | 7.4 | 1.48 | 3.93 |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15, 128 threads | 2.03 | 10.3 | 2.17 | 0.10 | 3.7 | 7.4 | 1.50 | 3.86 |
| goldilocks/mq-full-13-s0, 1 | 3.93 | 13.5 | 2.16 | 0.13 | 0.6 | 2.3 | 4.54 | 4.54 |
| goldilocks/mq-full-13-s0, 8 | 3.96 | 13.5 | 3.07 | 0.12 | 0.6 | 2.3 | 3.99 | 3.99 |
| goldilocks/mq-full-13-s0, 8 (wb) | 3.95 | 13.5 | 2.92 | 0.12 | 0.6 | 2.3 | 3.99 | 4.02 |
| goldilocks/mq-full-13-s0, 32 | 3.85 | 13.6 | 2.84 | 0.13 | 0.6 | 2.3 | 1.53 | 3.99 |
| goldilocks/mq-full-13-s0, 64 | 3.79 | 13.6 | 3.18 | 0.12 | 0.6 | 2.3 | 1.48 | 3.93 |
| goldilocks/mq-full-13-s0, 128 threads | 2.27 | 13.9 | 3.15 | 0.13 | 1.0 | 2.3 | 1.49 | 3.79 |

## 6. Packed against spread

The same count on whole CCDs (packed) and on an equal share of every CCD (spread), both in the whole-box session.

| Cell | Packed (s) | Spread (s) | Spread ÷ packed | Phase A packed (s) | Phase A spread (s) | Cache misses PKI packed | spread |
|---|---:|---:|---:|---:|---:|---:|---:|
| babybear/bilinear-4x12-s1, 8 | 36.1 | 36.9 | 1.02 | 6.7 | 6.7 | 3.21 | 3.18 |
| babybear/bilinear-4x12-s1, 32 | 28.5 | 28.8 | 1.01 | 2.2 | 2.2 | 3.09 | 2.96 |
| babybear/mq-full-14-s0, 8 | 46.6 | 64.4 | 1.38 | 31.1 | 45.6 | 2.37 | 2.27 |
| babybear/mq-full-14-s0, 32 | 18.3 | 20.5 | 1.12 | 9.3 | 11.1 | 2.28 | 2.11 |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15, 8 | 63.3 | 66.9 | 1.06 | 51.6 | 52.2 | 2.50 | 1.77 |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15, 32 | 18.9 | 19.6 | 1.04 | 13.3 | 13.4 | 2.50 | 2.30 |
| goldilocks/mq-full-13-s0, 8 | 18.1 | 19.3 | 1.07 | 14.3 | 14.5 | 2.92 | 2.66 |
| goldilocks/mq-full-13-s0, 32 | 5.9 | 6.1 | 1.03 | 3.8 | 3.8 | 2.84 | 2.69 |

## 7. Memory against the count

Peak resident size of the call in GiB, and the growth from the lowest count read as a share of the peak at 64 workers.

| Row | 1 | 8 | 8 (wb) | 32 | 64 | 128 threads | Growth ÷ peak at 64 |
|---|---:|---:|---:|---:|---:|---:|---:|
| babybear/bilinear-4x12-s1 | 0.85 | 1.19 | 1.19 | 1.27 | 1.28 | 1.28 | 34% |
| babybear/mq-full-14-s0 | 7.20 | 7.26 | 7.37 | 8.17 | 8.25 | 8.12 | 13% |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | 3.24 | 3.71 | 3.71 | 4.02 | 4.04 | 4.02 | 20% |
| goldilocks/mq-full-13-s0 | 1.93 | 2.11 | 2.11 | 2.31 | 2.33 | 2.33 | 17% |

## 8. The dispatcher's route

Seconds, under the dispatcher (`--engine adaptive`).

**The point task (`T-PT1`).** The sequence and certificate columns are parts of conversion.

| Cell | Route | Call | Occupancy | Basis | Conversion | FGLM: sequence | FGLM: certificate | Search | Peak RSS (GiB) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| goldilocks/pt-poseidon2-rf2-rp2-s0, 1 | Signature | 78.04 | 0.99 | 71.32 | 6.45 | 4.65 | 1.68 | 0.26 | 4.22 |
| goldilocks/pt-poseidon2-rf2-rp2-s0, 8 | Signature | 35.04 | 0.39 | 28.31 | 6.47 | 4.66 | 1.68 | 0.26 | 4.42 |
| goldilocks/pt-poseidon2-rf2-rp2-s0, 32 (wb) | Signature | 31.90 | 0.13 | 25.23 | 6.41 | 4.63 | 1.65 | 0.26 | 4.84 |
| goldilocks/pt-poseidon2-rf2-rp2-s0, 64 (wb) | Signature | 31.79 | 0.08 | 25.07 | 6.46 | 4.65 | 1.68 | 0.26 | 5.20 |

**The Gröbner-basis row the signature route does not finish.** The dispatcher starts on the signature route, which stops on the live-byte limit, and finishes on F4. The abandoned attempt is the call less F4's own total.

| Cell | Route | Call | Occupancy | Abandoned attempt | F4 | F4: symbolic | F4: construction | F4: forward | F4: backward | F4: interreduction | Peak RSS (GiB) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| goldilocks/poseidon2-rf2-rp3-s0, 8 | Shipping | 853.25 | 0.70 | 551.33 | 301.92 | 7.49 | 2.77 | 257.83 | 20.12 | 6.94 | 34.06 |
| goldilocks/poseidon2-rf2-rp3-s0, 32 (wb) | Shipping | 521.27 | 0.38 | 415.91 | 105.35 | 5.47 | 2.97 | 71.85 | 11.45 | 6.81 | 35.35 |
| goldilocks/poseidon2-rf2-rp3-s0, 64 (wb) | Shipping | 504.94¹ | 0.24 | 418.89 | 86.05 | 7.22 | 3.20 | 50.28 | 11.64 | 6.88 | 36.60 |

