#!/usr/bin/env bash
# Development A/Bs of #2459's rules: A = no flag, B = the flag. Not publication figures.
# Waits while a publication job is live; runs on CPUs outside CCDs 1-4.   dev-ab.sh BINARY > dev-ab.txt
B=${1:?usage: dev-ab.sh /path/to/m34_matrix}
here="$(cd "$(dirname "$0")" && pwd)"
quiet() { while "$here/../../tools/bench-job" quiet-needed >/dev/null; do sleep 60; done; }
ab() { quiet; local line; line=$(python3 "$here/ab.py" "$B" "$@" 2>&1 | tail -1); if "$here/../../tools/bench-job" quiet-needed >/dev/null; then echo "CONTAMINATED (a job went live) $line"; else echo "$line"; fi; }
C8=40-47; C1=48; C32=0-7,40-63
F4="--task gb --engine f4 --wall-s 900 --live-budget-mb 68720 --matrix-side 100000000"
echo "# coprime"; R=--coprime-stop-on-overdetermined
ab gf31/planted-16x29-s1 8 5 $C8 -- -- $R
ab gf32003/planted-15x30-s1 8 5 $C8 -- -- $R
ab gf31/planted-16x29-s1 1 3 $C1 -- -- $R
ab gamba/gamba-minrank_d_3_p_2_q_7_r_2-15 8 5 $C8 -- -- $R
ab gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 8 3 $C8 -- -- $R
ab gf31/mq-dense-18-s18 8 3 $C8 -- -- $R
ab m31/mq-dense-14-s14 8 3 $C8 -- -- $R
ab babybear/bilinear-7x7-s3-m17-d50 1 3 $C1 -- -- $R
ab babybear/bilinear-7x7-s4-m21-d100 4 3 40-43 -- -- $R
echo "# lane"; R=--interreduction-lane-by-occupancy
ab gamba/gamba-minrank_d_3_p_2_q_7_r_2-15 1 3 $C1 -- -- $R
ab gamba/gamba-minrank_d_3_p_2_q_7_r_2-15 8 5 $C8 -- -- $R
ab gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 8 3 $C8 -- -- $R
ab babybear/mq-full-12-s0 1 3 $C1 -- -- $R
ab babybear/mq-full-12-s0 8 3 $C8 -- -- $R
ab babybear/mq-full-11-s0 8 5 $C8 -- -- $R
ab babybear/noon-9 1 5 $C1 -- -- $R
ab babybear/noon-10 1 3 $C1 -- -- $R
ab babybear/noon-10 8 3 $C8 -- -- $R
ab babybear/katsura-12 8 5 $C8 -- -- $R
echo "# bilinear"; R=--sparse-bilinear-parallel
ab babybear/bilinear-7x7-s3-m17-d50 8 3 $C8 -- -- $R
ab babybear/bilinear-6x8-s6-m21-d150 8 3 $C8 -- -- $R
ab babybear/bilinear-7x7-s6-m20-d150 8 3 $C8 -- -- $R
ab babybear/bilinear-7x7-s4-m17-d100 8 3 $C8 -- -- $R
ab babybear/bilinear-7x7-s3-m17-d50 32 3 $C32 -- -- $R
ab babybear/bilinear-7x7-s3-m17-d50 1 3 $C1 -- -- $R
echo "# promote"; R=--promote-first-on-quadratic
ab gf31/minrank-ks-m7-n7-k4-r4-s1 8 3 $C8 -- -- $R
ab gf31/minrank-ks-m8-n8-k4-r4-s1 8 3 $C8 -- -- $R
ab m31/minrank-ks-m8-n8-k5-r4-s1 8 3 $C8 -- -- $R
ab gf31/minrank-ks-m6-n6-k6-r3-s1 8 5 $C8 -- -- $R
ab m31/mq-random-10-s1 8 5 $C8 -- -- $R
ab m31/mq-random-10-s3 32 5 $C32 -- -- $R
ab m31/katsura-11 1 3 $C1 $F4 -- -- $R
ab m31/cyclic-7 8 5 $C8 -- -- $R
echo "# forward (F4, F5)"; R="--uncounted-forward --lane31 --f4-lane64"
ab m31/katsura-11 1 3 $C1 $F4 -- -- $R
ab m31/mq-random-10-s3 1 3 $C1 $F4 -- -- $R
ab gf31/minrank-ks-m7-n7-k4-r4-s1 1 3 $C1 -- -- $R
echo "# all rules"; R=--m46-rules
for g in babybear/eco-13 babybear/katsura-12 babybear/noon-9 babybear/gen-chandrasekhar-h-12 babybear/mq-full-11-s0 w59/katsura-12 w59/eco-12; do ab $g 8 3 $C8 -- -- $R; done
ab m31/katsura-11 1 3 $C1 $F4 -- -- $R
ab gf31/minrank-ks-m7-n7-k4-r4-s1 8 3 $C8 -- -- $R
ab babybear/poseidon2-air-chain-2 8 3 $C8 -- -- $R
ab babybear/bilinear-7x7-s3-m17-d50 8 3 $C8 -- -- $R
ab babybear/bilinear-7x7-s6-m20-d150 8 3 $C8 -- -- $R
ab babybear/bilinear-7x7-s6-m20-d150 8 3 $C8 -- -- --coprime-stop-on-overdetermined
ab gamba/gamba-minrank_d_3_p_2_q_7_r_2-15 8 5 $C8 -- -- $R
ab gf31/planted-16x29-s1 8 5 $C8 -- -- $R
echo "# done"
