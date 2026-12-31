.text
.Lloop:
vpbroadcastd (%rax,%rdx,4), %ymm5
vpmuludq %ymm0, %ymm5, %ymm6
vpaddq -0x20(%rcx), %ymm6, %ymm6
incq %rdx
vpxor %ymm4, %ymm6, %ymm7
vpcmpgtq %ymm3, %ymm7, %ymm7
vpsubq %ymm2, %ymm6, %ymm8
vpblendvb %ymm7, %ymm8, %ymm6, %ymm6
vmovdqa %ymm6, -0x20(%rcx)
vpmuludq %ymm1, %ymm5, %ymm5
vpaddq (%rcx), %ymm5, %ymm5
vpxor %ymm4, %ymm5, %ymm6
vpcmpgtq %ymm3, %ymm6, %ymm6
vpsubq %ymm2, %ymm5, %ymm7
vpblendvb %ymm6, %ymm7, %ymm5, %ymm5
vmovdqa %ymm5, (%rcx)
addq $0x40, %rcx
cmpq %rdx, %r11
jne .Lloop
