.text
.Lloop:
vpbroadcastd (%rsi,%r9,4), %ymm5
vpbroadcastd (%rdx,%r9,4), %ymm6
vpmuludq %ymm4, %ymm5, %ymm5
vpaddq -0x20(%r8), %ymm5, %ymm5
vpmuludq %ymm3, %ymm6, %ymm6
vpaddq %ymm6, %ymm5, %ymm5
vpxor %ymm0, %ymm5, %ymm6
vpsubq %ymm2, %ymm5, %ymm7
vpcmpgtq %ymm1, %ymm6, %ymm6
vpblendvb %ymm6, %ymm7, %ymm5, %ymm5
vmovdqa %ymm5, -0x20(%r8)
vpbroadcastd 0x4(%rsi,%r9,4), %ymm5
vpbroadcastd 0x4(%rdx,%r9,4), %ymm6
leaq 0x2(%r9), %r9
vpmuludq %ymm4, %ymm5, %ymm5
vpaddq (%r8), %ymm5, %ymm5
vpmuludq %ymm3, %ymm6, %ymm6
vpaddq %ymm6, %ymm5, %ymm5
vpxor %ymm0, %ymm5, %ymm6
vpsubq %ymm2, %ymm5, %ymm7
vpcmpgtq %ymm1, %ymm6, %ymm6
vpblendvb %ymm6, %ymm7, %ymm5, %ymm5
vmovdqa %ymm5, (%r8)
addq $0x40, %r8
cmpq %r9, %rax
jne .Lloop
