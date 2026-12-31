.text
.Lloop:
movl (%r11,%rdi,4), %r8d
shlq $0x5, %r8
vpbroadcastd (%rax,%rdi,4), %ymm4
vpmuludq %ymm0, %ymm4, %ymm4
vpaddq (%rdx,%r8), %ymm4, %ymm4
vpxor %ymm3, %ymm4, %ymm5
vpcmpgtq %ymm2, %ymm5, %ymm5
vpsubq %ymm1, %ymm4, %ymm6
vpblendvb %ymm5, %ymm6, %ymm4, %ymm4
vmovdqa %ymm4, (%rdx,%r8)
movl 0x4(%r11,%rdi,4), %r8d
shlq $0x5, %r8
vpbroadcastd 0x4(%rax,%rdi,4), %ymm4
vpmuludq %ymm0, %ymm4, %ymm4
vpaddq (%rdx,%r8), %ymm4, %ymm4
vpxor %ymm3, %ymm4, %ymm5
vpcmpgtq %ymm2, %ymm5, %ymm5
vpsubq %ymm1, %ymm4, %ymm6
vpblendvb %ymm5, %ymm6, %ymm4, %ymm4
addq $0x2, %rdi
vmovdqa %ymm4, (%rdx,%r8)
cmpq %rdi, %rsi
jne .Lloop
