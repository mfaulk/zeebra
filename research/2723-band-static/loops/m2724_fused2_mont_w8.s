.text
.Lloop:
vpbroadcastd (%rsi,%rax,4), %ymm8
vpmovzxdq (%rdi), %ymm6
vpmovzxdq 0x10(%rdi), %ymm7
vpbroadcastd (%rdx,%rax,4), %ymm9
incq %rax
vpmuludq %ymm2, %ymm8, %ymm10
vpmuludq %ymm3, %ymm8, %ymm8
vpaddq %ymm6, %ymm10, %ymm6
vpmuludq %ymm4, %ymm9, %ymm10
vpaddq %ymm7, %ymm8, %ymm7
vpmuludq %ymm5, %ymm9, %ymm8
vpaddq %ymm6, %ymm10, %ymm6
vpaddq %ymm7, %ymm8, %ymm7
vpmuludq %ymm0, %ymm6, %ymm10
vpmuludq %ymm0, %ymm7, %ymm8
vpmuludq %ymm1, %ymm10, %ymm10
vpmuludq %ymm1, %ymm8, %ymm8
vpaddq %ymm6, %ymm10, %ymm6
vpaddq %ymm7, %ymm8, %ymm7
vshufps $0xdd, %ymm7, %ymm6, %ymm6
vpermpd $0xd8, %ymm6, %ymm6
vpsubd %ymm1, %ymm6, %ymm7
vpminud %ymm7, %ymm6, %ymm6
vmovdqa %ymm6, (%rdi)
addq $0x20, %rdi
cmpq %rax, %rcx
jne .Lloop
