.text
.Lloop:
vpbroadcastd (%rcx,%rsi,4), %ymm4
vpmuludq %ymm1, %ymm4, %ymm4
vpaddq -0x20(%r8), %ymm4, %ymm4
vpxor %ymm3, %ymm4, %ymm5
vpcmpgtq %ymm2, %ymm5, %ymm5
vpsubq %ymm0, %ymm4, %ymm6
vpblendvb %ymm5, %ymm6, %ymm4, %ymm4
vmovdqa %ymm4, -0x20(%r8)
vpbroadcastd 0x4(%rcx,%rsi,4), %ymm4
addq $0x2, %rsi
vpmuludq %ymm1, %ymm4, %ymm4
vpaddq (%r8), %ymm4, %ymm4
vpxor %ymm3, %ymm4, %ymm5
vpcmpgtq %ymm2, %ymm5, %ymm5
vpsubq %ymm0, %ymm4, %ymm6
vpblendvb %ymm5, %ymm6, %ymm4, %ymm4
vmovdqa %ymm4, (%r8)
addq $0x40, %r8
cmpq %rsi, %r11
jne .Lloop
