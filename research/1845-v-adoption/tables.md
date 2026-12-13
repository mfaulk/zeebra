# #1845: M43 package V, the tables of the pinned read

**Measured at:** Zeebra `9b61b17146f98443ad2b1c0fb4346b9183c4b0ba` (Z0, tag `measured/1908-z0`), `--release`, package A's frozen `m34_matrix`; the bench host, CCDs 1–4 reserved, 2026-12-13, dev mode, pinned beside other sessions. Written by `tables.py records.jsonl.gz 8bf25783a907:0=66ad786e9097:2`. The finding is [`docs/research/m43-v-adoption.md`](../../docs/research/m43-v-adoption.md).

## 0. Jobs

| Job | Label | Mode | CPUs | Attempts | Complete | Flagged | Child wall (min) | Load on the other CPUs |
|---|---|---|---|--:|--:|--:|--:|---|
| `94dbd09808ed` | m43-adoption-v-small | dev | 8-39 | 120 | 120 | 0 | 5.6 | 0–64 |
| `66ad786e9097` | m43-adoption-v-point | dev | 8-39 | 12 | 12 | 0 | 70.6 | 3–14 |
| `8bf25783a907` | m43-adoption-v-point-fix | dev | 8-39 | 3 | 3 | 0 | 16.2 | 0–12 |
| `81cad4084db0` | m43-adoption-v-k13 | dev | 8-39 | 36 | 36 | 0 | 26.6 | 0–17 |
| `c889b2b2c55c` | m43-adoption-v-k14-w8 | dev | 8-39 | 3 | 3 | 0 | 44.0 | 1–4 |
| `36332adcd5d7` | m43-adoption-v-k14-guard | dev | 8-39 | 6 | 6 | 0 | 10.5 | 0–1 |
| `3faa07966c7a` | m43-adoption-v-k14-stop | dev | 8-39 | 1 | 0 | 1 | 0.7 | 1–1 |
| `335d40eb9d98` | m43-adoption-v-k14-w16 | dev | 8-39 | 2 | 2 | 0 | 25.4 | 0–1 |
| `63da0d9eae50` | m43-adoption-v-point-w8 | dev | 8-39 | 2 | 2 | 0 | 20.3 | 0–0 |

Child wall in all: 3.66 hours.

## 1. Cells

Medians of the kept attempts, in seconds; the peak is the largest attempt.

| Row | Workers | Arm | Kept / run | Conversion | Operators | Dependence stage | of which sequence | certificate | Call | Peak GiB | Peak ÷ operators | Route | Outcomes | Lex digest |
|---|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|---|---|---|
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | 8 | flip | 1 / 1 | 298.32 | 1.17 | 296.32 | 207.67 | 87.74 | 608.69 | 7.53 | 37.30 | Wiedemann | complete ×1 | 5a19eea56abd |
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | 8 | z0 | 1 / 1 | 296.51 | 1.17 | 294.51 | 206.37 | 87.23 | 606.23 | 7.55 | 37.36 | Wiedemann | complete ×1 | 5a19eea56abd |
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | 16 | flip | 3 / 3 | 202.32 | 1.28 | 200.31 | 129.44 | 69.96 | 377.45 | 7.57 | 37.50 | Wiedemann | complete ×3 | 5a19eea56abd |
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | 16 | z0 | 3 / 3 | 206.06 | 1.17 | 204.04 | 129.83 | 70.18 | 381.48 | 7.57 | 37.47 | Wiedemann | complete ×3 | 5a19eea56abd |
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | 32 | flip | 3 / 3 | 199.47 | 1.19 | 197.46 | 129.19 | 67.31 | 314.56 | 7.61 | 37.69 | Wiedemann | complete ×3 | 5a19eea56abd |
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | 32 | ww32 | 3 / 3 | 216.67 | 1.29 | 214.48 | 137.44 | 73.70 | 335.82 | 7.62 | 37.72 | Wiedemann | complete ×3 | 5a19eea56abd |
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | 32 | z0 | 3 / 3 | 196.75 | 1.19 | 194.72 | 127.17 | 66.58 | 319.04 | 7.61 | 37.67 | Wiedemann | complete ×3 | 5a19eea56abd |
| `wide64/conv-katsura-10` | 1 | flip | 5 / 5 | 0.23 | 0.00 | 0.22 | 0.13 | 0.08 | 0.30 | 0.03 | 54.33 | Wiedemann | complete ×5 | 688847724beb |
| `wide64/conv-katsura-10` | 1 | z0 | 5 / 5 | 0.23 | 0.00 | 0.22 | 0.13 | 0.09 | 0.30 | 0.03 | 54.91 | Wiedemann | complete ×5 | 688847724beb |
| `wide64/conv-katsura-10` | 8 | flip | 5 / 5 | 0.28 | 0.07 | 0.19 | – | – | 0.30 | 0.17 | 12.70 | Classical | complete ×5 | 688847724beb |
| `wide64/conv-katsura-10` | 8 | z0 | 5 / 5 | 0.30 | 0.07 | 0.22 | – | – | 0.33 | 0.16 | 12.57 | Classical | complete ×5 | 688847724beb |
| `wide64/conv-katsura-10` | 16 | flip | 5 / 5 | 0.29 | 0.09 | 0.19 | – | – | 0.33 | 0.22 | 16.75 | Classical | complete ×5 | 688847724beb |
| `wide64/conv-katsura-10` | 16 | z0 | 5 / 5 | 0.32 | 0.09 | 0.22 | – | – | 0.35 | 0.22 | 16.76 | Classical | complete ×5 | 688847724beb |
| `wide64/conv-katsura-10` | 32 | flip | 5 / 5 | 0.30 | 0.10 | 0.20 | – | – | 0.36 | 0.21 | 16.42 | Classical | complete ×5 | 688847724beb |
| `wide64/conv-katsura-10` | 32 | z0 | 5 / 5 | 0.33 | 0.10 | 0.22 | – | – | 0.38 | 0.21 | 16.15 | Classical | complete ×5 | 688847724beb |
| `wide64/conv-katsura-11` | 1 | flip | 5 / 5 | 1.59 | 0.02 | 1.55 | 0.92 | 0.60 | 1.99 | 0.17 | 68.64 | Wiedemann | complete ×5 | 1904e5580f20 |
| `wide64/conv-katsura-11` | 1 | z0 | 5 / 5 | 1.59 | 0.02 | 1.55 | 0.92 | 0.60 | 1.99 | 0.10 | 38.66 | Wiedemann | complete ×5 | 1904e5580f20 |
| `wide64/conv-katsura-11` | 8 | flip | 5 / 5 | 0.73 | 0.02 | 0.68 | 0.40 | 0.25 | 0.83 | 0.10 | 38.83 | Wiedemann | complete ×5 | 1904e5580f20 |
| `wide64/conv-katsura-11` | 8 | z0 | 5 / 5 | 0.73 | 0.02 | 0.68 | 0.40 | 0.25 | 0.84 | 0.18 | 72.51 | Wiedemann | complete ×5 | 1904e5580f20 |
| `wide64/conv-katsura-11` | 16 | flip | 5 / 5 | 0.82 | 0.02 | 0.77 | 0.46 | 0.28 | 0.93 | 0.09 | 37.60 | Wiedemann | complete ×5 | 1904e5580f20 |
| `wide64/conv-katsura-11` | 16 | z0 | 5 / 5 | 0.83 | 0.02 | 0.78 | 0.47 | 0.28 | 0.93 | 0.09 | 37.52 | Wiedemann | complete ×5 | 1904e5580f20 |
| `wide64/conv-katsura-11` | 32 | flip | 5 / 5 | 0.89 | 0.02 | 0.84 | 0.51 | 0.30 | 1.02 | 0.09 | 34.09 | Wiedemann | complete ×5 | 1904e5580f20 |
| `wide64/conv-katsura-11` | 32 | z0 | 5 / 5 | 0.89 | 0.02 | 0.84 | 0.51 | 0.31 | 1.01 | 0.09 | 34.22 | Wiedemann | complete ×5 | 1904e5580f20 |
| `wide64/conv-katsura-12` | 1 | flip | 5 / 5 | 12.32 | 0.07 | 12.16 | 7.40 | 4.68 | 14.80 | 0.32 | 32.53 | Wiedemann | complete ×5 | bae68e465bf8 |
| `wide64/conv-katsura-12` | 1 | z0 | 5 / 5 | 12.48 | 0.07 | 12.32 | 7.36 | 4.86 | 14.92 | 0.32 | 32.52 | Wiedemann | complete ×5 | bae68e465bf8 |
| `wide64/conv-katsura-12` | 8 | flip | 5 / 5 | 2.96 | 0.07 | 2.78 | 1.64 | 1.06 | 3.54 | 0.32 | 32.58 | Wiedemann | complete ×5 | bae68e465bf8 |
| `wide64/conv-katsura-12` | 8 | z0 | 5 / 5 | 2.96 | 0.07 | 2.79 | 1.63 | 1.06 | 3.54 | 0.32 | 32.80 | Wiedemann | complete ×5 | bae68e465bf8 |
| `wide64/conv-katsura-12` | 16 | flip | 5 / 5 | 3.34 | 0.06 | 3.16 | 1.92 | 1.16 | 3.80 | 0.32 | 32.24 | Wiedemann | complete ×5 | bae68e465bf8 |
| `wide64/conv-katsura-12` | 16 | z0 | 5 / 5 | 3.34 | 0.06 | 3.16 | 1.90 | 1.17 | 3.79 | 0.32 | 32.35 | Wiedemann | complete ×5 | bae68e465bf8 |
| `wide64/conv-katsura-12` | 32 | flip | 5 / 5 | 3.59 | 0.07 | 3.41 | 2.07 | 1.25 | 4.03 | 0.31 | 31.55 | Wiedemann | complete ×5 | bae68e465bf8 |
| `wide64/conv-katsura-12` | 32 | z0 | 5 / 5 | 3.59 | 0.07 | 3.41 | 2.07 | 1.24 | 4.02 | 0.39 | 39.76 | Wiedemann | complete ×5 | bae68e465bf8 |
| `wide64/conv-katsura-13` | 8 | flip | 3 / 3 | 17.17 | 0.28 | 16.39 | 9.83 | 6.33 | 20.51 | 1.37 | 35.00 | Wiedemann | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-13` | 8 | team8 | 3 / 3 | 73.33 | 45.84 | 26.63 | – | – | 76.60 | 5.48 | 5.21 | Classical | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-13` | 8 | walk | 3 / 3 | 152.39 | 46.27 | 105.28 | – | – | 155.67 | 5.60 | 5.32 | Classical | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-13` | 8 | z0 | 3 / 3 | 17.21 | 0.27 | 16.44 | 9.86 | 6.33 | 20.58 | 1.37 | 35.02 | Wiedemann | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-13` | 16 | flip | 3 / 3 | 12.53 | 0.24 | 11.81 | 6.97 | 4.59 | 14.74 | 1.36 | 34.86 | Wiedemann | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-13` | 16 | team16 | 3 / 3 | 44.90 | 24.85 | 19.18 | – | – | 47.06 | 8.51 | 8.09 | Classical | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-13` | 16 | team8 | 3 / 3 | 52.50 | 25.10 | 26.54 | – | – | 54.65 | 8.54 | 8.12 | Classical | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-13` | 16 | z0 | 3 / 3 | 12.42 | 0.24 | 11.71 | 6.91 | 4.57 | 14.64 | 1.36 | 34.94 | Wiedemann | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-13` | 32 | flip | 3 / 3 | 13.11 | 0.24 | 12.41 | 7.30 | 4.86 | 14.92 | 1.36 | 34.80 | Wiedemann | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-13` | 32 | team16 | 3 / 3 | 50.12 | 22.48 | 26.84 | – | – | 51.88 | 8.43 | 8.02 | Classical | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-13` | 32 | team32 | 3 / 3 | 46.12 | 21.57 | 23.52 | – | – | 47.89 | 8.41 | 7.99 | Classical | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-13` | 32 | z0 | 3 / 3 | 13.15 | 0.24 | 12.45 | 7.33 | 4.87 | 14.92 | 1.36 | 34.77 | Wiedemann | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-14` | 8 | team8 | 3 / 3 | 856.69 | 665.45 | 189.49 | – | – | 882.83 | 26.02 | 5.78 | Classical | complete ×3 | ae892d2f132f |
| `wide64/conv-katsura-14` | 8 | walk-no-ceiling | 0 / 1 | – | – | – | – | – | – | – | – | – | no-reply (exit -9) flagged ×1 | – |
| `wide64/conv-katsura-14` | 16 | flip | 3 / 3 | 87.65 | 0.96 | 84.91 | 56.23 | 28.09 | 104.30 | 5.23 | 33.84 | Wiedemann | complete ×3 | ae892d2f132f |
| `wide64/conv-katsura-14` | 16 | team16 | 1 / 1 | 720.56 | 585.91 | 131.51 | – | – | 737.04 | 29.79 | 6.62 | Classical | complete ×1 | ae892d2f132f |
| `wide64/conv-katsura-14` | 16 | team8 | 1 / 1 | 764.14 | 573.76 | 187.75 | – | – | 780.62 | 27.36 | 6.08 | Classical | complete ×1 | ae892d2f132f |
| `wide64/conv-katsura-14` | 16 | z0 | 3 / 3 | 87.68 | 0.96 | 84.93 | 55.79 | 28.47 | 104.42 | 5.23 | 33.83 | Wiedemann | complete ×3 | ae892d2f132f |

## 2. Against Z0, paired by repetition inside a job

| Row | Workers | Arm ÷ `z0` | Pairs | Conversion: median [95% interval] | min–max | Peak: median ratio | Peak: largest ÷ largest |
|---|--:|---|--:|---|---|--:|--:|
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | 8 | flip | 1 | 1.006 | 1.006–1.006 | 0.998 | 0.998 |
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | 16 | flip | 3 | 0.993 [0.982, 1.013] | 0.982–1.013 | 1.000 | 1.001 |
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | 32 | flip | 3 | 1.000 [0.968, 1.048] | 0.968–1.048 | 1.001 | 1.001 |
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | 32 | ww32 | 3 | 1.094 [1.052, 1.121] | 1.052–1.121 | 1.001 | 1.001 |
| `wide64/conv-katsura-10` | 1 | flip | 5 | 0.999 [0.950, 1.049] | 0.950–1.049 | 1.000 | 0.989 |
| `wide64/conv-katsura-10` | 8 | flip | 5 | 0.915 [0.906, 0.924] | 0.906–0.924 | 1.002 | 1.010 |
| `wide64/conv-katsura-10` | 16 | flip | 5 | 0.924 [0.915, 0.929] | 0.915–0.929 | 1.001 | 0.999 |
| `wide64/conv-katsura-10` | 32 | flip | 5 | 0.925 [0.903, 0.940] | 0.903–0.940 | 0.983 | 1.017 |
| `wide64/conv-katsura-11` | 1 | flip | 5 | 0.997 [0.993, 1.032] | 0.993–1.032 | 1.001 | 1.775 |
| `wide64/conv-katsura-11` | 8 | flip | 5 | 0.997 [0.978, 1.004] | 0.978–1.004 | 1.007 | 0.536 |
| `wide64/conv-katsura-11` | 16 | flip | 5 | 0.995 [0.990, 0.998] | 0.990–0.998 | 0.994 | 1.002 |
| `wide64/conv-katsura-11` | 32 | flip | 5 | 1.005 [0.984, 1.008] | 0.984–1.008 | 1.002 | 0.996 |
| `wide64/conv-katsura-12` | 1 | flip | 5 | 0.990 [0.984, 1.026] | 0.984–1.026 | 1.000 | 1.000 |
| `wide64/conv-katsura-12` | 8 | flip | 5 | 1.001 [0.993, 1.008] | 0.993–1.008 | 1.000 | 0.993 |
| `wide64/conv-katsura-12` | 16 | flip | 5 | 1.000 [0.983, 1.007] | 0.983–1.007 | 1.003 | 0.996 |
| `wide64/conv-katsura-12` | 32 | flip | 5 | 1.001 [0.996, 1.350] | 0.996–1.350 | 0.994 | 0.794 |
| `wide64/conv-katsura-13` | 8 | flip | 3 | 0.997 [0.989, 0.997] | 0.989–0.997 | 1.000 | 0.999 |
| `wide64/conv-katsura-13` | 8 | team8 | 3 | 4.250 [4.229, 4.260] | 4.229–4.260 | 4.015 | 4.010 |
| `wide64/conv-katsura-13` | 8 | walk | 3 | 8.759 [8.571, 8.857] | 8.571–8.857 | 4.018 | 4.098 |
| `wide64/conv-katsura-13` | 16 | flip | 3 | 0.997 [0.981, 1.012] | 0.981–1.012 | 0.998 | 0.998 |
| `wide64/conv-katsura-13` | 16 | team16 | 3 | 3.617 [3.614, 3.620] | 3.614–3.620 | 6.209 | 6.239 |
| `wide64/conv-katsura-13` | 16 | team8 | 3 | 4.215 [4.067, 4.240] | 4.067–4.240 | 6.111 | 6.264 |
| `wide64/conv-katsura-13` | 32 | flip | 3 | 0.999 [0.998, 1.003] | 0.998–1.003 | 1.000 | 1.001 |
| `wide64/conv-katsura-13` | 32 | team16 | 3 | 3.808 [3.171, 3.927] | 3.171–3.927 | 6.213 | 6.215 |
| `wide64/conv-katsura-13` | 32 | team32 | 3 | 3.504 [3.085, 3.618] | 3.085–3.618 | 6.183 | 6.198 |
| `wide64/conv-katsura-14` | 16 | flip | 3 | 1.000 [0.983, 1.005] | 0.983–1.005 | 1.000 | 1.000 |

## 3. Across worker counts, one arm, paired by repetition inside a job

| Row | Arm | Workers | Clock | Pairs | of which across two jobs | Median [95% interval] | min–max |
|---|---|---|---|--:|--:|---|---|
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | flip | 32 ÷ 16 | conversion | 3 | 1 | 0.986 [0.969, 0.987] | 0.969–0.987 |
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | flip | 32 ÷ 16 | sequence | 3 | 1 | 0.998 [0.977, 0.998] | 0.977–0.998 |
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | flip | 32 ÷ 16 | certificate | 3 | 1 | 0.962 [0.953, 0.968] | 0.953–0.968 |
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | flip | 32 ÷ 16 | dependence | 3 | 1 | 0.986 [0.968, 0.987] | 0.968–0.987 |
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | z0 | 32 ÷ 16 | conversion | 3 | 1 | 0.962 [0.954, 1.000] | 0.954–1.000 |
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | z0 | 32 ÷ 16 | sequence | 3 | 1 | 0.970 [0.956, 1.021] | 0.956–1.021 |
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | z0 | 32 ÷ 16 | certificate | 3 | 1 | 0.949 [0.942, 0.963] | 0.942–0.963 |
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | z0 | 32 ÷ 16 | dependence | 3 | 1 | 0.960 [0.954, 1.000] | 0.954–1.000 |
| `wide64/conv-katsura-10` | flip | 16 ÷ 8 | conversion | 5 | 0 | 1.055 [1.053, 1.063] | 1.053–1.063 |
| `wide64/conv-katsura-10` | flip | 16 ÷ 8 | dependence | 5 | 0 | 1.007 [0.999, 1.011] | 0.999–1.011 |
| `wide64/conv-katsura-10` | z0 | 16 ÷ 8 | conversion | 5 | 0 | 1.044 [1.029, 1.063] | 1.029–1.063 |
| `wide64/conv-katsura-10` | z0 | 16 ÷ 8 | dependence | 5 | 0 | 0.992 [0.977, 1.008] | 0.977–1.008 |
| `wide64/conv-katsura-10` | flip | 32 ÷ 16 | conversion | 5 | 0 | 1.048 [1.019, 1.052] | 1.019–1.052 |
| `wide64/conv-katsura-10` | flip | 32 ÷ 16 | dependence | 5 | 0 | 1.015 [1.013, 1.026] | 1.013–1.026 |
| `wide64/conv-katsura-10` | z0 | 32 ÷ 16 | conversion | 5 | 0 | 1.038 [1.016, 1.073] | 1.016–1.073 |
| `wide64/conv-katsura-10` | z0 | 32 ÷ 16 | dependence | 5 | 0 | 1.008 [0.998, 1.045] | 0.998–1.045 |
| `wide64/conv-katsura-11` | flip | 16 ÷ 8 | conversion | 5 | 0 | 1.125 [1.108, 1.128] | 1.108–1.128 |
| `wide64/conv-katsura-11` | flip | 16 ÷ 8 | sequence | 5 | 0 | 1.141 [1.123, 1.153] | 1.123–1.153 |
| `wide64/conv-katsura-11` | flip | 16 ÷ 8 | certificate | 5 | 0 | 1.136 [1.114, 1.145] | 1.114–1.145 |
| `wide64/conv-katsura-11` | flip | 16 ÷ 8 | dependence | 5 | 0 | 1.133 [1.115, 1.136] | 1.115–1.136 |
| `wide64/conv-katsura-11` | z0 | 16 ÷ 8 | conversion | 5 | 0 | 1.129 [1.095, 1.136] | 1.095–1.136 |
| `wide64/conv-katsura-11` | z0 | 16 ÷ 8 | sequence | 5 | 0 | 1.152 [1.098, 1.157] | 1.098–1.157 |
| `wide64/conv-katsura-11` | z0 | 16 ÷ 8 | certificate | 5 | 0 | 1.130 [1.109, 1.144] | 1.109–1.144 |
| `wide64/conv-katsura-11` | z0 | 16 ÷ 8 | dependence | 5 | 0 | 1.137 [1.098, 1.144] | 1.098–1.144 |
| `wide64/conv-katsura-11` | flip | 32 ÷ 16 | conversion | 5 | 0 | 1.077 [1.067, 1.086] | 1.067–1.086 |
| `wide64/conv-katsura-11` | flip | 32 ÷ 16 | sequence | 5 | 0 | 1.091 [1.066, 1.100] | 1.066–1.100 |
| `wide64/conv-katsura-11` | flip | 32 ÷ 16 | certificate | 5 | 0 | 1.080 [1.063, 1.091] | 1.063–1.091 |
| `wide64/conv-katsura-11` | flip | 32 ÷ 16 | dependence | 5 | 0 | 1.081 [1.073, 1.090] | 1.073–1.090 |
| `wide64/conv-katsura-11` | z0 | 32 ÷ 16 | conversion | 5 | 0 | 1.075 [1.056, 1.087] | 1.056–1.087 |
| `wide64/conv-katsura-11` | z0 | 32 ÷ 16 | sequence | 5 | 0 | 1.087 [1.074, 1.090] | 1.074–1.090 |
| `wide64/conv-katsura-11` | z0 | 32 ÷ 16 | certificate | 5 | 0 | 1.078 [1.040, 1.101] | 1.040–1.101 |
| `wide64/conv-katsura-11` | z0 | 32 ÷ 16 | dependence | 5 | 0 | 1.080 [1.059, 1.091] | 1.059–1.091 |
| `wide64/conv-katsura-12` | flip | 16 ÷ 8 | conversion | 5 | 0 | 1.126 [1.124, 1.133] | 1.124–1.133 |
| `wide64/conv-katsura-12` | flip | 16 ÷ 8 | sequence | 5 | 0 | 1.172 [1.168, 1.178] | 1.168–1.178 |
| `wide64/conv-katsura-12` | flip | 16 ÷ 8 | certificate | 5 | 0 | 1.091 [1.089, 1.102] | 1.089–1.102 |
| `wide64/conv-katsura-12` | flip | 16 ÷ 8 | dependence | 5 | 0 | 1.135 [1.133, 1.143] | 1.133–1.143 |
| `wide64/conv-katsura-12` | z0 | 16 ÷ 8 | conversion | 5 | 0 | 1.132 [1.119, 1.140] | 1.119–1.140 |
| `wide64/conv-katsura-12` | z0 | 16 ÷ 8 | sequence | 5 | 0 | 1.167 [1.159, 1.184] | 1.159–1.184 |
| `wide64/conv-katsura-12` | z0 | 16 ÷ 8 | certificate | 5 | 0 | 1.103 [1.091, 1.139] | 1.091–1.139 |
| `wide64/conv-katsura-12` | z0 | 16 ÷ 8 | dependence | 5 | 0 | 1.142 [1.128, 1.151] | 1.128–1.151 |
| `wide64/conv-katsura-12` | flip | 32 ÷ 16 | conversion | 5 | 0 | 1.079 [1.063, 1.460] | 1.063–1.460 |
| `wide64/conv-katsura-12` | flip | 32 ÷ 16 | sequence | 5 | 0 | 1.080 [1.063, 1.482] | 1.063–1.482 |
| `wide64/conv-katsura-12` | flip | 32 ÷ 16 | certificate | 5 | 0 | 1.075 [1.073, 1.322] | 1.073–1.322 |
| `wide64/conv-katsura-12` | flip | 32 ÷ 16 | dependence | 5 | 0 | 1.083 [1.065, 1.409] | 1.065–1.409 |
| `wide64/conv-katsura-12` | z0 | 32 ÷ 16 | conversion | 5 | 0 | 1.071 [1.064, 1.078] | 1.064–1.078 |
| `wide64/conv-katsura-12` | z0 | 32 ÷ 16 | sequence | 5 | 0 | 1.085 [1.072, 1.090] | 1.072–1.090 |
| `wide64/conv-katsura-12` | z0 | 32 ÷ 16 | certificate | 5 | 0 | 1.068 [1.030, 1.101] | 1.030–1.101 |
| `wide64/conv-katsura-12` | z0 | 32 ÷ 16 | dependence | 5 | 0 | 1.074 [1.065, 1.081] | 1.065–1.081 |
| `wide64/conv-katsura-13` | flip | 16 ÷ 8 | conversion | 3 | 0 | 0.728 [0.724, 0.738] | 0.724–0.738 |
| `wide64/conv-katsura-13` | flip | 16 ÷ 8 | sequence | 3 | 0 | 0.709 [0.701, 0.718] | 0.701–0.718 |
| `wide64/conv-katsura-13` | flip | 16 ÷ 8 | certificate | 3 | 0 | 0.725 [0.720, 0.726] | 0.720–0.726 |
| `wide64/conv-katsura-13` | flip | 16 ÷ 8 | dependence | 3 | 0 | 0.720 [0.713, 0.725] | 0.713–0.725 |
| `wide64/conv-katsura-13` | team8 | 16 ÷ 8 | conversion | 3 | 0 | 0.717 [0.710, 0.722] | 0.710–0.722 |
| `wide64/conv-katsura-13` | team8 | 16 ÷ 8 | dependence | 3 | 0 | 0.997 [0.978, 1.000] | 0.978–1.000 |
| `wide64/conv-katsura-13` | z0 | 16 ÷ 8 | conversion | 3 | 0 | 0.724 [0.712, 0.751] | 0.712–0.751 |
| `wide64/conv-katsura-13` | z0 | 16 ÷ 8 | sequence | 3 | 0 | 0.701 [0.682, 0.734] | 0.682–0.734 |
| `wide64/conv-katsura-13` | z0 | 16 ÷ 8 | certificate | 3 | 0 | 0.721 [0.719, 0.741] | 0.719–0.741 |
| `wide64/conv-katsura-13` | z0 | 16 ÷ 8 | dependence | 3 | 0 | 0.713 [0.701, 0.740] | 0.701–0.740 |
| `wide64/conv-katsura-13` | flip | 32 ÷ 16 | conversion | 3 | 0 | 1.047 [1.029, 1.062] | 1.029–1.062 |
| `wide64/conv-katsura-13` | flip | 32 ÷ 16 | sequence | 3 | 0 | 1.048 [1.031, 1.066] | 1.031–1.066 |
| `wide64/conv-katsura-13` | flip | 32 ÷ 16 | certificate | 3 | 0 | 1.056 [1.048, 1.071] | 1.048–1.071 |
| `wide64/conv-katsura-13` | flip | 32 ÷ 16 | dependence | 3 | 0 | 1.051 [1.037, 1.067] | 1.037–1.067 |
| `wide64/conv-katsura-13` | team16 | 32 ÷ 16 | conversion | 3 | 0 | 1.116 [0.882, 1.152] | 0.882–1.152 |
| `wide64/conv-katsura-13` | team16 | 32 ÷ 16 | dependence | 3 | 0 | 1.391 [1.016, 1.450] | 1.016–1.450 |
| `wide64/conv-katsura-13` | z0 | 32 ÷ 16 | conversion | 3 | 0 | 1.059 [1.006, 1.062] | 1.006–1.062 |
| `wide64/conv-katsura-13` | z0 | 32 ÷ 16 | sequence | 3 | 0 | 1.062 [1.004, 1.065] | 1.004–1.065 |
| `wide64/conv-katsura-13` | z0 | 32 ÷ 16 | certificate | 3 | 0 | 1.071 [1.019, 1.071] | 1.019–1.071 |
| `wide64/conv-katsura-13` | z0 | 32 ÷ 16 | dependence | 3 | 0 | 1.064 [1.010, 1.066] | 1.010–1.066 |

## 4. Between arms of one cell, paired by repetition inside a job

| Row | Workers | Arms | Clock | Pairs | Median [95% interval] | min–max |
|---|--:|---|---|--:|---|---|
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | 32 | ww32 ÷ z0 | dependence | 3 | 1.095 [1.051, 1.122] | 1.051–1.122 |
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | 32 | ww32 ÷ z0 | conversion | 3 | 1.094 [1.052, 1.121] | 1.052–1.121 |
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | 32 | ww32 ÷ z0 | sequence | 3 | 1.081 [1.039, 1.133] | 1.039–1.133 |
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | 32 | ww32 ÷ z0 | certificate | 3 | 1.104 [1.075, 1.122] | 1.075–1.122 |
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | 32 | ww32 ÷ flip | dependence | 3 | 1.086 [1.070, 1.095] | 1.070–1.095 |
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | 32 | ww32 ÷ flip | conversion | 3 | 1.086 [1.070, 1.094] | 1.070–1.094 |
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | 32 | ww32 ÷ flip | sequence | 3 | 1.084 [1.064, 1.090] | 1.064–1.090 |
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | 32 | ww32 ÷ flip | certificate | 3 | 1.116 [1.035, 1.131] | 1.035–1.131 |
| `wide64/conv-katsura-13` | 8 | team8 ÷ walk | dependence | 3 | 0.254 [0.253, 0.263] | 0.253–0.263 |
| `wide64/conv-katsura-13` | 8 | team8 ÷ walk | conversion | 3 | 0.485 [0.481, 0.493] | 0.481–0.493 |
| `wide64/conv-katsura-13` | 16 | team16 ÷ team8 | dependence | 3 | 0.724 [0.721, 0.727] | 0.721–0.727 |
| `wide64/conv-katsura-13` | 16 | team16 ÷ team8 | conversion | 3 | 0.857 [0.854, 0.889] | 0.854–0.889 |
| `wide64/conv-katsura-13` | 32 | team32 ÷ team16 | dependence | 3 | 0.883 [0.846, 0.946] | 0.846–0.946 |
| `wide64/conv-katsura-13` | 32 | team32 ÷ team16 | conversion | 3 | 0.921 [0.920, 0.973] | 0.920–0.973 |
| `wide64/conv-katsura-14` | 16 | team16 ÷ team8 | dependence | 1 | 0.700 | 0.700–0.700 |
| `wide64/conv-katsura-14` | 16 | team16 ÷ team8 | conversion | 1 | 0.943 | 0.943–0.943 |

## 5. Digests

6 rows completed an attempt; 6 returned one lex digest from every arm and count.
- `goldilocks/pt-poseidon2-rf2-rp3-s0`: 5a19eea56abd
- `wide64/conv-katsura-10`: 688847724beb
- `wide64/conv-katsura-11`: 1904e5580f20
- `wide64/conv-katsura-12`: bae68e465bf8
- `wide64/conv-katsura-13`: 0db8cc0c4398
- `wide64/conv-katsura-14`: ae892d2f132f
