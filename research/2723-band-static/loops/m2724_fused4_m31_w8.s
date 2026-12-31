.text
.Lloop:
vpbroadcastd (%rax,%rcx,4), %ymm11
vpmovzxdq 0x10(%rdi), %ymm10
vpmovzxdq (%rdi), %ymm9
vpbroadcastd (%r9,%rcx,4), %ymm13
vpmuludq %ymm1, %ymm11, %ymm12
vpmuludq %ymm2, %ymm11, %ymm11
vpmuludq %ymm5, %ymm13, %ymm14
vpaddq %ymm10, %ymm11, %ymm10
vpbroadcastd (%r8,%rcx,4), %ymm11
vpaddq %ymm9, %ymm12, %ymm9
vpmuludq %ymm3, %ymm11, %ymm12
vpmuludq %ymm4, %ymm11, %ymm11
vpaddq %ymm12, %ymm14, %ymm12
vpaddq %ymm9, %ymm12, %ymm9
vpmuludq %ymm6, %ymm13, %ymm12
vpaddq %ymm11, %ymm12, %ymm11
vpaddq %ymm10, %ymm11, %ymm10
vpbroadcastd (%rsi,%rcx,4), %ymm11
incq %rcx
vpmuludq %ymm7, %ymm11, %ymm12
vpmuludq %ymm11, %ymm8, %ymm11
vpaddq %ymm9, %ymm12, %ymm9
vpaddq %ymm10, %ymm11, %ymm10
vpand %ymm0, %ymm9, %ymm11
vpsrlq $0x1f, %ymm9, %ymm9
vpaddq %ymm9, %ymm11, %ymm9
vpand %ymm0, %ymm9, %ymm11
vpsrlq $0x1f, %ymm9, %ymm9
vpaddq %ymm9, %ymm11, %ymm9
vpand %ymm0, %ymm10, %ymm11
vpsrlq $0x1f, %ymm10, %ymm10
vpaddq %ymm10, %ymm11, %ymm10
vpand %ymm0, %ymm10, %ymm11
vpsrlq $0x1f, %ymm10, %ymm10
vpaddq %ymm10, %ymm11, %ymm10
vshufps $0x88, %ymm10, %ymm9, %ymm9
vpermpd $0xd8, %ymm9, %ymm9
vpsubd %ymm0, %ymm9, %ymm10
vpminud %ymm10, %ymm9, %ymm9
vmovdqa %ymm9, (%rdi)
addq $0x20, %rdi
cmpq %rcx, %rdx
jne .Lloop
